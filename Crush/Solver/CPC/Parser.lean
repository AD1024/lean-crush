import Crush.Solver.Replay.Certificate

/-!
CPC parsing for cvc5's explicit-conclusion output. Terms are normalized to the
shared SMT term language; rule names and arguments remain CPC names and payloads.
cvc5 shares repeated terms through `define` and `let`; the parsed terms share them in memory.
Each `assume-push`/`step-pop` pair becomes a scoped implication. Free proof
variables in rewrite conclusions are universally closed, never assumed inhabited.
-/

namespace Crush.CPC
open Crush.SMT

/-- A normalized term, the proof variables free in it as a bit mask over
`ParseState.variables`, and its nesting depth. -/
private structure Normal where
  term : Sexp
  free : Nat := 0
  depth : Nat := 0
  deriving Inhabited

private structure ParseState where
  /-- Shared terms, each normalized once. -/
  definitions : Std.HashMap String Normal := {}
  variables : Array (String × Sexp) := #[]
  variableIndex : Std.HashMap String Nat := {}
  /-- The name whose definition is being read; it may not occur in its own value. -/
  defining : Option String := none

private abbrev ParseM := StateT ParseState (Except String)

/-- Terms nested deeper than this are refused, not traversed. -/
private def maxDepth : Nat := 256

private def variableBit (name : String) : ParseM Nat := do
  match (← get).variableIndex.get? name with
  | some index => return 1 <<< index
  | none => return 0

private def bindVariable (name : String) (sort : Sexp) : ParseM Normal := do
  let state ← get
  match state.variableIndex.get? name with
  | some index =>
    unless state.variables[index]!.2 == sort do
      throw "CPC variable name reused at different sorts"
    return { term := .atom name, free := 1 <<< index }
  | none =>
    let index := state.variables.size
    set { state with
      variables := state.variables.push (name, sort)
      variableIndex := state.variableIndex.insert name index }
    return { term := .atom name, free := 1 <<< index }

/-- Shared terms are substituted by reference: `define`d names and `let`-bound names stand
for terms that are already normalized, so the work follows the certificate's text. -/
private partial def normalize (term : Sexp) (lets : Std.HashMap String Normal := {}) :
    ParseM Normal := do
  match term with
  | .atom name =>
    if let some value := lets.get? name then return value
    let state ← get
    if let some value := state.definitions.get? name then return value
    if state.defining == some name then throw "recursive CPC definition"
    return { term, free := ← variableBit name }
  | .str _ => return { term }
  | .list #[.atom "let", .list bindings, body] =>
    let mut inner := lets
    for binding in bindings do
      let .list #[.atom name, value] := binding | throw "malformed CPC let binding"
      inner := inner.insert name (← normalize value lets)
    normalize body inner
  | .list parts =>
    if parts[0]? == some (Sexp.atom "@var") then
      let #[_, .str name, sort] := parts
        | throw "malformed CPC bound variable"
      return ← bindVariable name (← normalize sort lets).term
    if parts[0]? == some (Sexp.atom "!") then
      -- `(! t :kw v …)`: the annotation is a printing device.
      if let some payload := parts[1]? then return ← normalize payload lets
    let parts : Array Normal ← parts.mapM (normalize · lets)
    let depth := parts.foldl (fun depth part => max depth part.depth) 0 + 1
    if depth > maxDepth then throw "CPC term nesting exceeds the depth limit"
    let free := parts.foldl (fun free part => free ||| part.free) 0
    let terms : Array Sexp := parts.map (·.term)
    if terms[0]? == some (Sexp.atom "forall") || terms[0]? == some (Sexp.atom "exists") ||
        terms[0]? == some (Sexp.atom "lambda") then
      let #[head, Sexp.list binders, body] := terms
        | throw "malformed CPC binder"
      let binders ← if binders[0]? == some (Sexp.atom "@list") then
        (binders.extract 1 binders.size).mapM fun binder => do
          let .atom name := binder | throw "malformed CPC binder variable"
          let state ← get
          let some index := state.variableIndex.get? name
            | throw "unknown CPC binder variable"
          return Sexp.list #[.atom name, state.variables[index]!.2]
      else
        binders.mapM fun binder => do
          let .list #[.atom _, _] := binder | throw "malformed CPC binder list"
          return binder
      let mut bound := 0
      for binder in binders do
        if let Sexp.list #[Sexp.atom name, _] := binder then
          bound := bound ||| (← variableBit name)
      let inBody := parts[2]!.free
      return {
        term := .list #[head, .list binders, body]
        free := inBody ^^^ (inBody &&& bound)
        depth }
    if let #[Sexp.atom "@bit", index, value] := terms then
      return { term := .list #[.list #[.atom "_", .atom "@bit_of", index], value], free, depth }
    if terms[0]? == some (Sexp.atom "@from_bools") then
      return { term := .list (#[.atom "@bbterm"] ++ terms.extract 1 terms.size), free, depth }
    return { term := .list terms, free, depth }

/-- Close a step's conclusion over the proof variables free in it, in order of appearance. -/
private def closeVariables (value : Normal) : ParseM Sexp := do
  if value.free == 0 then return value.term
  let variables := (← get).variables
  let mut binders := #[]
  for index in [:variables.size] do
    if value.free.testBit index then
      let (name, sort) := variables[index]!
      binders := binders.push (Sexp.list #[.atom name, sort])
  return .list #[.atom "forall", .list binders, value.term]

/-- CPC proves formulas; top-level disjunctions become clauses for structural replay. -/
def formulaClause (term : Sexp) : Array Sexp :=
  match term with
  | .atom "false" => #[]
  | .list parts =>
    if parts[0]? == some (Sexp.atom "or") then parts.extract 1 parts.size
    else #[term]
  | _ => #[term]

private def keywords (parts : Array Sexp) : Except String (Std.HashMap String Sexp) := do
  if parts.size % 2 != 0 then throw "malformed CPC step attributes"
  let mut out := {}
  for i in [:parts.size / 2] do
    let .atom key := parts[2 * i]! | throw "malformed CPC attribute name"
    unless key.startsWith ":" do throw "malformed CPC attribute name"
    if out.contains key then throw "duplicate CPC step attribute"
    out := out.insert key parts[2 * i + 1]!
  return out

private def atomArray (term : Sexp) : Except String (Array String) := do
  let .list values := term | throw "CPC premises must be a list"
  values.mapM fun
    | .atom name => pure name
    | _ => throw "unsupported CPC parameterized proof reference"

private structure Scope where
  anchor : Nat
  assumptionId : String
  assumption : Sexp
  conclusions : Std.HashMap String Sexp

private def parseBody (body : Array Sexp) : ParseM Replay.Proof := do
  let mut commands := #[]
  let mut conclusions : Std.HashMap String Sexp := {}
  let mut scopes : Array Scope := #[]
  for command in body do
    let Sexp.list parts := command | throw "CPC command must be a list"
    let some (Sexp.atom head) := parts[0]? | throw "missing CPC command name"
    if head == "declare-const" || head == "declare-sort" ||
        head == "declare-datatypes" || head == "declare-datatype" then
      continue
    if head == "define" then
      let #[_, .atom name, .list params, value] := parts
        | throw "malformed CPC definition"
      unless params.isEmpty do throw "unsupported CPC parameterized definition"
      if (← get).definitions.contains name then throw "duplicate CPC definition"
      modify fun s => { s with defining := some name }
      let value ← normalize value
      modify fun s => { s with definitions := s.definitions.insert name value, defining := none }
      continue
    let some (Sexp.atom id) := parts[1]? | throw "missing CPC proof identifier"
    if conclusions.contains id then throw s!"duplicate CPC proof identifier `{id}`"
    if head == "assume" || head == "assume-push" then
      let #[_, _, term] := parts | throw "malformed CPC assumption"
      let term := (← normalize term).term
      if head == "assume-push" then
        scopes := scopes.push {
          anchor := commands.size
          assumptionId := id
          assumption := term
          conclusions := conclusions }
        commands := commands.push (.anchor id #[])
      else if !scopes.isEmpty then
        throw "unscoped CPC assumption inside a subproof"
      commands := commands.push (.assume id term)
      conclusions := conclusions.insert id term
      continue
    unless head == "step" || head == "step-pop" do
      throw s!"unsupported CPC command `{head}`"
    let offset := if head == "step" then 3 else 2
    if parts.size < offset then throw "missing CPC step conclusion"
    let attrs ← keywords (parts.extract offset parts.size)
    let some (Sexp.atom rule) := attrs.get? ":rule" | throw "missing CPC rule"
    let premises ← atomArray (attrs.getD ":premises" (.list #[]))
    for premise in premises do
      unless conclusions.contains premise do
        throw s!"CPC premise `{premise}` is missing or out of scope"
    let .list args := attrs.getD ":args" (.list #[]) | throw "malformed CPC arguments"
    let args ← args.mapM fun arg => return (← normalize arg).term
    if head == "step-pop" then
      unless rule == "scope" && premises.size == 1 do
        throw "unsupported CPC scope closing rule"
      let some scope := scopes.back? | throw "CPC scope close without an assumption"
      scopes := scopes.pop
      let inner := conclusions.getD premises[0]! (.atom "false")
      let conclusion := Sexp.list #[.atom "=>", scope.assumption, inner]
      -- The closing premise need not be the last command in the block.
      let bodyId := id ++ ".body"
      if conclusions.contains bodyId then throw "CPC scope helper identifier collision"
      commands := commands.push (.step bodyId (formulaClause inner) "scope_body" premises #[])
      commands := commands.set! scope.anchor (.anchor id #[])
      commands := commands.push (.step id #[conclusion] "scope" #[] #[] #[scope.assumptionId])
      conclusions := scope.conclusions.insert id conclusion
    else
      let conclusion ← closeVariables (← normalize parts[2]!)
      commands := commands.push (.step id (formulaClause conclusion) rule premises args)
      conclusions := conclusions.insert id conclusion
  unless scopes.isEmpty do throw "unclosed CPC assumption scope"
  if commands.isEmpty then throw "empty CPC certificate"
  return { commands }

/-- Parse one CPC certificate, refusing missing conclusions and unsupported proof macros. -/
def parseProofSexps (tops : Array Sexp) : Except String Replay.Proof := do
  if let some message := Replay.proofError? tops then throw message
  for top in tops do
    if let .list body := top then
      if body.any (fun command => command.list?.any fun parts =>
          parts[0]? == some (Sexp.atom "assume") || parts[0]? == some (Sexp.atom "step")) then
        return (← (parseBody body).run {}).1
  throw "no CPC command list found"

def parseProof (text : String) : Except String Replay.Proof :=
  parseProofSexps (parseSexps text)

end Crush.CPC

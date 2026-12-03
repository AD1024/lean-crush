import Lean
import Crush.SMT.Sexp
import Crush.Solver.Replay.Attr
import Crush.Translation.Monad
import Crush.Translation.FiniteArrayView

/-!
# Certificate terms → Lean `Expr`

Recover Lean expressions from translation's symbol provenance and the supported
theory operators. Decoding returns `none` when a faithful mapping is unavailable;
returned expressions still require Lean proofs during replay.
Collect named subterms from the original certificate before stripping annotations,
including definitions nested inside terms that later steps reference.
-/

open Lean Meta

namespace Crush.Replay

open Crush.SMT

/-- The `(! t :named @p_k)` bindings in a proof, mapped `@p_k ↦ t` (nested annotations
kept, so a definition may itself mention earlier names).

Must run on the *unstripped* S-expressions: the parser's `stripAnnot` removes exactly the
information this collects. -/
partial def collectNamed (s : Sexp) (acc : Std.HashMap String Sexp := {}) :
    Std.HashMap String Sexp :=
  match s with
  | .list xs =>
    -- `(! t :named @p_k …)` — bind `@p_k ↦ t`, then descend into `t`.
    let acc :=
      if xs.size ≥ 4 && xs[0]? == some (.atom "!") && xs[2]? == some (.atom ":named") then
        match xs[1]?, xs[3]? with
        | some t, some (Sexp.atom nm) => acc.insert nm t
        | _, _ => acc
      else acc
    xs.foldl (fun a x => collectNamed x a) acc
  | _ => acc

/-- Strip `(! t :kw v …)` annotation wrappers, keeping the payload. Mirrors the parser's
`stripAnnot`, repeated here because `collectNamed` must run on unstripped input. -/
partial def stripAnnots : Sexp → Sexp
  | .list xs =>
    if xs.size ≥ 2 && xs[0]? == some (.atom "!") then
      match xs[1]? with
      | some t => stripAnnots t
      | none => .list (xs.map stripAnnots)
    else .list (xs.map stripAnnots)
  | s => s

/-- Decoded `:named` references for one binder scope, with the fuel each decoding needs,
and the largest need among references decoded under the current one (shared by scopes). -/
structure NamedCache where
  values : IO.Ref (Std.HashMap String (Expr × Nat))
  need : IO.Ref Nat
  /-- Decoded compound terms. Later steps repeat large subterms of earlier ones; decoding
  each once also makes the repeats one shared `Expr`. -/
  terms : IO.Ref (Std.HashMap Sexp Expr)
  /-- Head of the innermost term that failed to decode since the last reset, for
  term-gap reports. Shared by every binder scope. -/
  undecoded : IO.Ref (Option String)

def NamedCache.new : BaseIO NamedCache :=
  return { values := ← IO.mkRef {}, need := ← IO.mkRef 0, terms := ← IO.mkRef {},
           undecoded := ← IO.mkRef none }

/-- Context for translating certificate terms back to Lean. -/
structure TermCtx where
  /-- Emitted SMT symbol → Lean head term (from `TranslateState.nameToExpr`). -/
  symbols : Std.HashMap String Expr
  /-- `:named` sharing bindings, `@p_k ↦ term`. -/
  named   : Std.HashMap String Sexp
  /-- Certificate-bound variables (from `forall`/`choice` binders) in scope. -/
  locals  : Std.HashMap String Expr := {}
  /-- Inverse term handlers, resolved once for this replay. -/
  decoders : ReplayTermRegistry := {}
  format : ReplayFormat := .alethe
  /-- `:named` references being expanded on the current path; re-entering one is a
  cycle, which only a malformed certificate can contain. -/
  expanding : Std.HashSet String := {}
  /-- Proofs of `Nonempty T`, for decoding `choice` over a type without a
  `Nonempty` instance (see `nonemptyEvidence`). -/
  nonempty : Array Expr := #[]
  /-- Decoded `:named` references for the current binder scope, with the fuel each
  decoding needs. Every `@p_k` reference would otherwise re-decode its definition, which
  is exponential in a shared DAG. A scope that binds a new local gets a fresh cache
  (`TermCtx.bindLocal`). -/
  namedCache : Option NamedCache := none

/-- Bind an Alethe variable for a nested scope, with a fresh `:named` cache: a named
term may decode differently once the variable is in scope. -/
def TermCtx.bindLocal (ctx : TermCtx) (name : String) (value : Expr) : BaseIO TermCtx := do
  let namedCache ← ctx.namedCache.mapM fun cache =>
    return { cache with values := ← IO.mkRef {}, terms := ← IO.mkRef {} }
  return { ctx with locals := ctx.locals.insert name value, namedCache }

/-- Record that the term being decoded needs `need` fuel. -/
private def TermCtx.noteNeed (ctx : TermCtx) (need : Nat) : BaseIO Unit := do
  if let some cache := ctx.namedCache then cache.need.modify (max · need)

/-- Run `k`, which decodes a `:named` definition, and record its need: one more than the
largest need noted while it ran. -/
private def TermCtx.decodingNamed {α : Type} (ctx : TermCtx) (k : MetaM α) :
    MetaM (α × Nat) := do
  let some cache := ctx.namedCache | return (← k, 0)
  let outer ← cache.need.get
  cache.need.set 0
  let result ← k
  let need := (← cache.need.get) + 1
  cache.need.set (max outer need)
  return (result, need)

/-- Decode an SMT-LIB string literal's escapes in one left-to-right pass: `\u{h…}`
(one to five hex digits) and `\uhhhh` denote code points; any other backslash is a
literal character. One pass matters: the printer writes a backslash as `\u{5c}`, so
the Lean string `\u{41}` arrives as `\u{5c}u{41}` and must not become `A`. -/
def decodeSmtString (s : String) : String := Id.run do
  let chars := s.toList.toArray
  let hexValue? (c : Char) : Option Nat :=
    if c.isDigit then some (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
    else none
  -- The code point of the hex digits `chars[start:stop]`, if all are hex.
  let hexRun? (start stop : Nat) : Option Nat := Id.run do
    let mut value := 0
    for i in [start:stop] do
      let some digit := chars[i]?.bind hexValue? | return none
      value := value * 16 + digit
    return some value
  let mut out := ""
  let mut i := 0
  while i < chars.size do
    let c := chars[i]!
    if c == '\\' && chars[i + 1]? == some 'u' then
      -- `\u{h…}` with one to five hex digits.
      if chars[i + 2]? == some '{' then
        let mut close := i + 3
        while close < chars.size && close < i + 9 && chars[close]! != '}' do
          close := close + 1
        if chars[close]? == some '}' && close > i + 3 && close ≤ i + 8 then
          if let some code := hexRun? (i + 3) close then
            if code ≤ 0x2FFFF then
              out := out.push (Char.ofNat code)
              i := close + 1
              continue
      -- `\uhhhh` with exactly four hex digits.
      else if i + 6 ≤ chars.size then
        if let some code := hexRun? (i + 2) (i + 6) then
          out := out.push (Char.ofNat code)
          i := i + 6
          continue
    out := out.push c
    i := i + 1
  return out

/-- A type with a value `¬ ∀ x, p x` refutes is inhabited. -/
theorem nonempty_of_not_forall.{u} {α : Sort u} {p : α → Prop} (h : ¬ ∀ x, p x) :
    Nonempty α :=
  Classical.byContradiction fun empty => h fun x => absurd ⟨x⟩ empty

/-- A type with a witness is inhabited. -/
theorem nonempty_of_witness.{u} {α : Sort u} {p : α → Prop} (h : ∃ x, p x) : Nonempty α :=
  let ⟨x, _⟩ := h; ⟨x⟩

/-- `Nonempty T` proofs derivable from `proofs`: `Nonempty T` itself, `∃ x : T, _`, and
`¬ ∀ x : T, _`, plus `⟨x⟩` for each data local `x : T` in context. cvc5 skolemizes
exactly such quantifiers into `choice` terms, so this seeds their decoding when `T` has
no `Nonempty` instance. -/
def nonemptyEvidence (proofs : Array Expr) : MetaM (Array Expr) := do
  let mut out := #[]
  for proof in proofs do
    try
      let type ← whnfR (← instantiateMVars (← inferType proof))
      if type.isAppOfArity ``Nonempty 1 then
        out := out.push proof
      else if type.isAppOfArity ``Exists 2 then
        out := out.push (← mkAppM ``nonempty_of_witness #[proof])
      else if type.isAppOfArity ``Not 1 then
        if (← whnfR type.appArg!).isForall then
          out := out.push (← mkAppM ``nonempty_of_not_forall #[proof])
    catch _ => pure ()
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    try
      let type ← instantiateMVars decl.type
      if (← isProp type) || (← whnf type).isSort then continue
      out := out.push (← mkAppM ``Nonempty.intro #[decl.toExpr])
    catch _ => pure ()
  return out

/-- A proof of `Nonempty ty`: an instance, or evidence from the replay context. -/
def nonemptyProof? (ctx : TermCtx) (ty : Expr) : MetaM (Option Expr) :=
  nonemptyFrom? ctx.nonempty ty

/-- `∀ x, P x` is equivalent to `P` at the choice of a counterexample (`sko_forall`). -/
theorem forall_iff_epsilon.{u} {α : Sort u} (h : Nonempty α) (P : α → Prop) :
    (∀ x, P x) ↔ P (@Classical.epsilon α h fun x => ¬ P x) :=
  ⟨fun all => all _, fun atChoice x => Classical.byContradiction fun hx =>
    Classical.epsilon_spec (p := fun x => ¬ P x) ⟨x, hx⟩ atChoice⟩

/-- `∃ x, P x` is equivalent to `P` at the choice of a witness (`sko_ex`). -/
theorem exists_iff_epsilon.{u} {α : Sort u} (h : Nonempty α) (P : α → Prop) :
    (∃ x, P x) ↔ P (@Classical.epsilon α h P) :=
  ⟨fun ex => Classical.epsilon_spec ex, fun atChoice => ⟨_, atChoice⟩⟩

/-- Integer literal, if `s` is one. cvc5 uses both `(- n)` and signed atoms such as `-1`
in Alethe certificates. -/
private def intLit? (s : String) : Option Int := s.toInt?

/-- Alethe prints rational coefficients as fractions, including integral `n/1`. -/
private def rationalLit? (s : String) : Option Rat := do
  match s.splitOn "/" with
  | [numerator, denominator] =>
    let numerator ← numerator.toInt?
    let denominator ← denominator.toNat?
    if denominator == 0 then none else some (mkRat numerator denominator)
  | _ => none

register_crush_replay term low <<
  (to_real (term value : Int)) => (value : Rat)
>>

@[crush_replay "to_int" low]
private def replayToInt : ReplayTermHandler := fun ctx => do
  let #[value] := ctx.args | return none
  unless ctx.indices.isEmpty && (← whnf (← inferType value)).isConstOf ``Rat do
    return none
  if let some literal ← getRatValue? value then
    return some (Lean.toExpr literal.floor)
  return some (← mkAppM ``Rat.floor #[value])

register_crush_replay term low <<
  ("/" (term numerator : Rat) (term denominator : Rat)) => numerator / denominator
>>

/-- Parse an unsigned numeral in the given radix. -/
private def parseRadix? (radix : Nat) (digits : String) : Option Nat := do
  let mut value := 0
  for char in digits.toList do
    let digit ←
      if char.isDigit then some (char.toNat - '0'.toNat)
      else if 'a' ≤ char && char ≤ 'f' then some (char.toNat - 'a'.toNat + 10)
      else if 'A' ≤ char && char ≤ 'F' then some (char.toNat - 'A'.toNat + 10)
      else none
    if digit ≥ radix then failure
    value := value * radix + digit
  return value

/-- A binary or hexadecimal SMT bit-vector atom. -/
private def bitVecAtom? (atom : String) : Option (Nat × Nat) := do
  if atom.startsWith "#b" then
    let digits := (atom.drop 2).toString
    return (digits.length, ← parseRadix? 2 digits)
  if atom.startsWith "#x" then
    let digits := (atom.drop 2).toString
    return (4 * digits.length, ← parseRadix? 16 digits)
  none

/-- Construct a bit-vector literal. -/
private def mkBitVecLit (width value : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit width) (mkNatLit value)

/-- The statically known width of a reconstructed bit-vector expression. -/
private def bitVecWidth? (value : Expr) : MetaM (Option Nat) := do
  let type ← whnf (← inferType value)
  let .app (.const ``BitVec _) width := type | return none
  getNatValue? (← whnf width)

/-- A nonnegative concrete index printed as either an SMT integer or a Lean natural. -/
private def indexValue? (value : Expr) : MetaM (Option Nat) := do
  if let some natural ← getNatValue? value then return some natural
  let some integer ← getIntValue? value | return none
  if integer < 0 then return none
  return some integer.toNat

/-- Lean counterpart of SMT-LIB `str.substr`, whose indices count codepoints. -/
def stringSubstr (s : String) (start count : Int) : String :=
  if start < 0 then ""
  else ((s.drop start.toNat).take count.toNat).copy

/-- Apply trailing instance arguments left unapplied after the explicit arguments. -/
private partial def applyTrailingInstances (e : Expr) : MetaM Expr := do
  let type ← whnf (← inferType e)
  match type with
  | .forallE _ domain _ binderInfo =>
    if binderInfo.isInstImplicit then
      applyTrailingInstances (mkApp e (← synthInstance domain))
    else
      return e
  | _ =>
    return e

/-- Build a fully applied Lean constant and reject ill-typed applications. -/
private def mkAppChecked? (name : Name) (args : Array Expr) : MetaM (Option Expr) := do
  try
    let e ← applyTrailingInstances (← mkAppM name args)
    let e ← instantiateMVars e
    let _ ← inferType e
    return some e
  catch _ =>
    return none

/-- Rebuild `String.contains` with the same canonical dependent searcher dictionaries
accepted by the string lowering. Lean cannot infer the searcher family from the two value
arguments alone when this application is assembled with `mkAppM`. -/
private def stringContains? (value pattern : Expr) : MetaM (Option Expr) := do
  try
    let searcher :=
      mkApp
        (mkConst ``String.Slice.Pattern.ForwardSliceSearcher.instToForwardSearcher_1)
        pattern
    let e := mkAppN (mkConst ``String.contains) #[
      mkConst ``String,
      mkConst ``String.Slice.Pattern.ForwardSliceSearcher,
      mkConst ``String.Slice.Pattern.ForwardSliceSearcher.instIteratorIdSearchStep,
      mkConst
        ``String.Slice.Pattern.ForwardSliceSearcher.instIteratorLoopIdSearchStep [.zero],
      value,
      pattern,
      searcher]
    let _ ← inferType e
    return some e
  catch _ =>
    return none

/-- SMT string concatenation is variadic. Fold it left so cvc5's flattened
`(str.++ a b c)` matches the binary Lean term `(a ++ b) ++ c`. -/
private def stringAppend? (args : Array Expr) : MetaM (Option Expr) := do
  if args.isEmpty then return some (Lean.toExpr "")
  let mut result := args[0]!
  for i in [1:args.size] do
    let some next ← mkAppChecked? ``HAppend.hAppend #[result, args[i]!]
      | return none
    result := next
  return some result

/-- Fold an n-ary arithmetic application using Lean's binary operation. -/
private def foldArithmetic? (op : Name) (args : Array Expr) (unit : Int) :
    MetaM (Option Expr) := do
  if args.isEmpty then return some (Lean.toExpr unit)
  let mut result := args[0]!
  for i in [1:args.size] do
    let some next ← mkAppChecked? op #[result, args[i]!]
      | return none
    result := next
  return some result

/-- Keep source-level `Nat` terms at `Nat` when cvc5 prints their nonnegative SMT
integer constants without type information. -/
private def alignNatNumerals (args : Array Expr) : MetaM (Array Expr) := do
  let types ← args.mapM fun arg => do whnf (← inferType arg)
  unless types.any (·.isConstOf ``Nat) do return args
  let mut aligned := #[]
  for (arg, type) in args.zip types do
    if type.isConstOf ``Int then
      let some value ← getIntValue? arg | return args
      if value < 0 then return args
      aligned := aligned.push (mkNatLit value.toNat)
    else
      aligned := aligned.push arg
  return aligned

/-- SMT arithmetic numerals acquire the rational type of their other operands. -/
private def alignRationalNumerals (args : Array Expr) : MetaM (Array Expr) := do
  unless ← args.anyM (fun arg => return (← whnf (← inferType arg)).isConstOf ``Rat) do
    return args
  args.mapM fun arg => do
    if let some value ← getIntValue? arg then
      return Lean.toExpr (Rat.ofInt value)
    return arg

/-- Integer absolute value used by cvc5's nonlinear-arithmetic certificates. -/
def intAbs (value : Int) : Int :=
  if value < 0 then -value else value

/-- The datatype tester for the constructor `ctorValue` names, as `value.ctorIdx = i`. -/
def testerProp? (ctorValue value : Expr) : MetaM (Option Expr) := do
  let some ctorName := ctorValue.getAppFn.constName? | return none
  let some (.ctorInfo info) := (← getEnv).find? ctorName | return none
  try
    let index ← mkAppM (info.induct ++ `ctorIdx) #[value]
    return some (← mkEq index (mkNatLit info.cidx))
  catch _ => return none

/-- The `FinArrayView` of a Lean array, as the SMT encoding sees it. -/
def arrayView? (value : Expr) : MetaM (Option Expr) := do
  let type ← whnf (← inferType value)
  unless type.isAppOfArity ``Array 1 do return none
  let elem := type.appArg!
  try
    let some u := (← getLevel elem).dec | return none
    let inst ← synthInstance (mkApp (mkConst ``Nonempty [.succ u]) elem)
    let outside := mkApp2 (mkConst ``FinArrayView.outside [u]) elem inst
    return some (mkApp3 (mkConst ``FinArrayView.ofArray [u]) elem outside value)
  catch _ => return none

private def symbolValue (value : Expr) : MetaM Expr := do
  let type ← whnf (← inferType value)
  if type.isConstOf ``Nat then
    return mkApp (mkConst ``Int.ofNat) value
  -- Arrays are encoded as finite views (see `FinArrayView`), like `Nat` as `Int`.
  if let some view ← arrayView? value then return view
  return value

/-- Recover a source `Nat` argument from its SMT integer representation. -/
private def natArgument? (arg : Expr) : MetaM (Option Expr) := do
  let type ← whnf (← inferType arg)
  if type.isConstOf ``Nat then return some arg
  unless type.isConstOf ``Int do return none
  if arg.isAppOfArity ``Int.ofNat 1 then
    return some arg.getAppArgs[0]!
  if let some value ← getIntValue? arg then
    if value < 0 then return none
    return some (mkNatLit value.toNat)
  return some (mkApp (mkConst ``Int.toNat) arg)

/-- Recover a source `Bool` argument from an SMT formula. -/
private def boolArgument? (arg : Expr) : MetaM (Option Expr) := do
  let type ← whnf (← inferType arg)
  if type.isConstOf ``Bool then return some arg
  unless type.isProp do return none
  if arg.isConstOf ``True then return some (mkConst ``Bool.true)
  if arg.isConstOf ``False then return some (mkConst ``Bool.false)
  let decision := mkApp (mkConst ``Classical.propDecidable) arg
  return some (mkApp2 (mkConst ``decide) arg decision)

/-- Convert a decoded SMT value to the source-level type `domain` expects: `Int` back to
`Nat`, a formula to `Bool`, an array view to its array. -/
private def alignValue (domain arg : Expr) : MetaM Expr := do
  let domain ← whnf domain
  if domain.isConstOf ``Nat then
    return (← natArgument? arg).getD arg
  else if domain.isConstOf ``Bool then
    return (← boolArgument? arg).getD arg
  else if domain.isAppOfArity ``Array 1 then
    if arg.isAppOfArity ``FinArrayView.ofArray 3 then return arg.appArg!
    else if (← whnf (← inferType arg)).isAppOfArity ``FinArrayView 1 then
      mkAppM ``FinArrayView.toArray #[arg]
    else return arg
  else
    return arg

/-- Align SMT integer arguments with source-level `Nat` domains before applying a
recorded Lean function. -/
private partial def alignFunctionArgs (fn : Expr) (args : Array Expr) :
    MetaM (Option (Array Expr)) := do
  go (← inferType fn) 0 #[]
where
  go (type : Expr) (index : Nat) (aligned : Array Expr) :
      MetaM (Option (Array Expr)) := do
    if index == args.size then return some aligned
    match ← whnf type with
    | .forallE _ domain body .default =>
      let domain ← whnf domain
      let arg ← alignValue domain args[index]!
      unless ← isDefEq domain (← inferType arg) do return none
      go (body.instantiate1 arg) (index + 1) (aligned.push arg)
    | .forallE _ domain body _ =>
      let implicit ← mkFreshExprMVar domain
      go (body.instantiate1 implicit) index aligned
    | _ => return none

/-- Coerce a term into a `Prop`, for a position where SMT expects a formula.

SMT-LIB has one `Bool` sort where Lean distinguishes `Bool` from `Prop`, so a `Bool`-sorted
operand must be lifted (`b` ↦ `b = true`) before it can sit under `Not`/`Or`/`And`.
Without this the kernel rejects `¬q` for `q : Bool` — sound, but a lost replay. -/
private def toProp (e : Expr) : MetaM Expr := do
  let ty ← whnf (← inferType e)
  if ty.isProp then return e
  else if ty.isConstOf ``Bool then mkEq e (mkConst ``Bool.true)
  else return e

/-- Rebuild SMT's overloaded Boolean xor at either Lean's `Bool` or `Prop` level. -/
private def xor? (args : Array Expr) : MetaM (Option Expr) := do
  if args.isEmpty then return some (mkConst ``False)
  let argTypes ← args.mapM fun arg => do whnf (← inferType arg)
  if argTypes.all (·.isConstOf ``Bool) then
    let mut result := args[0]!
    for arg in args.extract 1 args.size do
      result ← mkAppM ``Bool.xor #[result, arg]
    return some result
  let props ← args.mapM toProp
  let mut result := props[0]!
  for prop in props.extract 1 props.size do
    result ← mkAppM ``Not #[← mkAppM ``Iff #[result, prop]]
  return some result

/-- Rebuild SMT's pairwise `distinct`. -/
private def distinct? (args : Array Expr) : MetaM (Option Expr) := do
  let mut inequalities := #[]
  for i in [:args.size] do
    for j in [i + 1:args.size] do
      let neq ← mkAppM ``Not #[← mkEq args[i]! args[j]!]
      inequalities := inequalities.push neq
  if inequalities.isEmpty then return some (mkConst ``True)
  let mut result := inequalities.back!
  for i in [1:inequalities.size] do
    result ← mkAppM ``And #[inequalities[inequalities.size - 1 - i]!, result]
  return some result

/-- Rebuild an SMT `ite`, lifting mixed Lean `Bool`/`Prop` branches to propositions. -/
private def ite? (condition thenBranch elseBranch : Expr) : MetaM (Option Expr) := do
  let condition ← toProp condition
  let thenType ← whnf (← inferType thenBranch)
  let elseType ← whnf (← inferType elseBranch)
  let (thenBranch, elseBranch) ←
    if thenType.isProp != elseType.isProp &&
        (thenType.isProp || thenType.isConstOf ``Bool) &&
        (elseType.isProp || elseType.isConstOf ``Bool) then
      pure (← toProp thenBranch, ← toProp elseBranch)
    else
      pure (thenBranch, elseBranch)
  mkAppChecked? ``ite #[condition, thenBranch, elseBranch]

/-- Rebuild a source-level bit-vector theory application. -/
private def bitVecApp? (head : String) (args : Array Expr) : MetaM (Option Expr) := do
  match head, args.size with
  | "bvadd", 2 => mkAppChecked? ``BitVec.add args
  | "bvsub", 2 => mkAppChecked? ``BitVec.sub args
  | "bvmul", 2 => mkAppChecked? ``BitVec.mul args
  | "bvand", 2 => mkAppChecked? ``BitVec.and args
  | "bvor", 2 => mkAppChecked? ``BitVec.or args
  | "bvxor", 2 => mkAppChecked? ``BitVec.xor args
  | "bvnot", 1 => mkAppChecked? ``BitVec.not args
  | "bvneg", 1 => mkAppChecked? ``BitVec.neg args
  | "bvudiv", 2 => mkAppChecked? ``BitVec.udiv args
  | "bvurem", 2 => mkAppChecked? ``BitVec.umod args
  | "bvsdiv", 2 => mkAppChecked? ``BitVec.sdiv args
  | "bvsrem", 2 => mkAppChecked? ``BitVec.srem args
  | "bvsmod", 2 => mkAppChecked? ``BitVec.smod args
  | "bvult", 2 => mkAppChecked? ``BitVec.ult args
  | "bvule", 2 => mkAppChecked? ``BitVec.ule args
  | "bvugt", 2 => mkAppChecked? ``BitVec.ult #[args[1]!, args[0]!]
  | "bvuge", 2 => mkAppChecked? ``BitVec.ule #[args[1]!, args[0]!]
  | "bvslt", 2 => mkAppChecked? ``BitVec.slt args
  | "bvsle", 2 => mkAppChecked? ``BitVec.sle args
  | "bvsgt", 2 => mkAppChecked? ``BitVec.slt #[args[1]!, args[0]!]
  | "bvsge", 2 => mkAppChecked? ``BitVec.sle #[args[1]!, args[0]!]
  | "bvshl", 2 =>
    let shift ← mkAppM ``BitVec.toNat #[args[1]!]
    mkAppChecked? ``BitVec.shiftLeft #[args[0]!, shift]
  | "bvlshr", 2 =>
    let shift ← mkAppM ``BitVec.toNat #[args[1]!]
    mkAppChecked? ``BitVec.ushiftRight #[args[0]!, shift]
  | "bvashr", 2 =>
    let shift ← mkAppM ``BitVec.toNat #[args[1]!]
    mkAppChecked? ``BitVec.sshiftRight #[args[0]!, shift]
  | "concat", 2 => mkAppChecked? ``BitVec.append args
  | "bv2nat", 1 | "ubv_to_int", 1 =>
    let value ← mkAppM ``BitVec.toNat args
    return some (mkApp (mkConst ``Int.ofNat) value)
  | "sbv_to_int", 1 => mkAppChecked? ``BitVec.toInt args
  | "rotate_left", 2 | "rotate_right", 2 =>
    let some amount ← indexValue? args[0]! | return none
    let operation :=
      if head == "rotate_left" then ``BitVec.rotateLeft else ``BitVec.rotateRight
    mkAppChecked? operation #[args[1]!, mkNatLit amount]
  | "extract", 3 =>
    let some high ← indexValue? args[0]! | return none
    let some low ← indexValue? args[1]! | return none
    mkAppChecked? ``BitVec.extractLsb #[mkNatLit high, mkNatLit low, args[2]!]
  | "zero_extend", 2 | "sign_extend", 2 =>
    let some amount ← indexValue? args[0]! | return none
    let some width ← bitVecWidth? args[1]! | return none
    let operation :=
      if head == "zero_extend" then ``BitVec.zeroExtend else ``BitVec.signExtend
    mkAppChecked? operation #[mkNatLit (width + amount), args[1]!]
  | "int2bv", 2 | "int_to_bv", 2 =>
    let some width ← indexValue? args[0]! | return none
    mkAppChecked? ``BitVec.ofInt #[mkNatLit width, args[1]!]
  | _, _ => return none

/-! ### Whole-vector operations from decoded bits -/

/-- A decoded bit without the `b = true` coercion of a `Bool` operand to `Prop`. -/
private def stripTrue (bit : Expr) : Expr :=
  match bit.eq? with
  | some (type, b, value) =>
    if type.isConstOf ``Bool && value.isConstOf ``Bool.true then b else bit
  | none => bit

/-- Bit `index` of `vector`, as `((_ @bit_of index) vector)` decodes. -/
private def bitOf? (vector : Expr) (index : Nat) : MetaM (Option Expr) := do
  -- The application `mkAppM` would build, without its unification.
  let type ← inferType vector
  if type.isAppOfArity ``BitVec 1 then
    return some (mkApp3 (mkConst ``BitVec.getLsbD) type.appArg! vector (mkNatLit index))
  mkAppChecked? ``BitVec.getLsbD #[vector, mkNatLit index]

/-- `t` if `bits` are `((_ @bit_of i) t)` for each position `i`, as cvc5 writes the bits of
a variable. -/
private def sameBitOperand? (bits : Array Sexp) : Option Sexp := do
  let mut operand? := none
  for h : i in [:bits.size] do
    let .list #[.list #[.atom "_", .atom "@bit_of", .atom index], t] := bits[i] | none
    guard (index == toString i)
    if let some operand := operand? then guard (t == operand) else operand? := some t
  operand?

/-- `(v, i)` for a decoded `@bit_of`, which is `v.getLsbD i`. -/
private def lsbOperand? (bit : Expr) : Option (Expr × Nat) := do
  guard (bit.isAppOfArity ``BitVec.getLsbD 3)
  let index ← bit.appArg!.nat? <|> bit.appArg!.rawNatLit?
  return (bit.appFn!.appArg!, index)

/-- A decoded Boolean connective as the bitwise operation it is a bit of, with its operands. -/
private def bitConnective? (bit : Expr) : Option (String × Array Expr) :=
  if bit.isAppOfArity ``Not 1 then
    let inner := bit.appArg!
    -- SMT `xor` on `Prop` operands decodes as `¬(p ↔ q)`.
    if inner.isAppOfArity ``Iff 2 then some ("bvxor", #[inner.appFn!.appArg!, inner.appArg!])
    else some ("bvnot", #[inner])
  else if bit.isAppOfArity ``And 2 then some ("bvand", #[bit.appFn!.appArg!, bit.appArg!])
  else if bit.isAppOfArity ``Or 2 then some ("bvor", #[bit.appFn!.appArg!, bit.appArg!])
  else if bit.isAppOfArity ``Bool.xor 2 then some ("bvxor", #[bit.appFn!.appArg!, bit.appArg!])
  else none

/-- The operands of `vector` if it is the bitwise operation `head` (`bitVecApp?`). -/
private def bitwiseOperands? (head : String) (vector : Expr) : Option (Array Expr) :=
  match head with
  | "bvnot" => if vector.isAppOfArity ``BitVec.not 2 then some #[vector.appArg!] else none
  | "bvand" => binary ``BitVec.and
  | "bvor" => binary ``BitVec.or
  | "bvxor" => binary ``BitVec.xor
  | _ => none
where
  binary (name : Name) : Option (Array Expr) :=
    if vector.isAppOfArity name 3 then some #[vector.appFn!.appArg!, vector.appArg!] else none

/-- The bitwise operation on whole vectors whose bit 0 is the decoded `bit`. `memo` holds
results by bit, so a shared connective is visited once. -/
private partial def bitZeroVector? (memo : IO.Ref (Std.HashMap Expr (Option Expr)))
    (bit : Expr) : MetaM (Option Expr) := do
  let bit := stripTrue bit
  if let some result := (← memo.get)[bit]? then return result
  let result ← (do
    if let some (operand, 0) := lsbOperand? bit then return some operand
    let some (head, parts) := bitConnective? bit | return none
    let mut operands := #[]
    for part in parts do
      let some operand ← bitZeroVector? memo part | return none
      operands := operands.push operand
    bitVecApp? head operands)
  memo.modify (·.insert bit result)
  return result

/-- Whether the decoded `bit` is bit `index` of `vector`, a result of `bitZeroVector?`. `memo`
holds results by vector and bit, so a shared connective is visited once. -/
private partial def isBitOf (memo : IO.Ref (Std.HashMap (Expr × Expr) Bool)) (index : Nat)
    (vector bit : Expr) : BaseIO Bool := do
  let bit := stripTrue bit
  if let some result := (← memo.get)[(vector, bit)]? then return result
  let result ← (do
    if let some (operand, actual) := lsbOperand? bit then
      return actual == index && operand == vector
    let some (head, parts) := bitConnective? bit | return false
    let some operands := bitwiseOperands? head vector | return false
    unless operands.size == parts.size do return false
    for (operand, part) in operands.zip parts do
      unless ← isBitOf memo index operand part do return false
    return true)
  memo.modify (·.insert (vector, bit) result)
  return result

/-- The bitwise operation on whole vectors whose bits, least significant first, are the
decoded `bits`: each applies the same connectives to bit `i` of the same operands. -/
private def wholeVector? (bits : Array Expr) : MetaM (Option Expr) := do
  let some first := bits[0]? | return none
  let some vector ← bitZeroVector? (← IO.mkRef {}) first | return none
  unless (← bitVecWidth? vector) == some bits.size do return none
  for h : i in [1:bits.size] do
    unless ← isBitOf (← IO.mkRef {}) i vector bits[i] do return none
  return some vector

/-- Binary SMT-LIB theory operators, mapped to the Lean constant to apply. `=` and `=>` are
handled separately (`=` is `Iff` on `Prop`-sorted operands; `=>` is a Lean arrow). -/
private def binOp? : String → Option Name
  | "+"  => some ``HAdd.hAdd
  | "-"  => some ``HSub.hSub
  | "*"  => some ``HMul.hMul
  | "<"  => some ``LT.lt
  | "<=" => some ``LE.le
  | ">"  => some ``GT.gt
  | ">=" => some ``GE.ge
  | _    => none

/-- The Lean type an SMT sort denotes, for a quantifier binder. Theory sorts are fixed; an
opaque sort (`declare-sort`) is looked up in the symbol map, where the translator recorded
the Lean type it came from. `none` declines the enclosing quantifier rather than guessing. -/
partial def sortToType? (ctx : TermCtx) : Sexp → MetaM (Option Expr)
  | .atom "Int"  => return some (mkConst ``Int)
  | .atom "Bool" => return some (mkConst ``Bool)
  | .atom "String" => return some (mkConst ``String)
  | .atom s => return ctx.symbols.get? s
  | .list parts => do
    -- An SMT array is a total function (the data of a `FinArrayView`).
    if parts.size == 3 && parts[0]? == some (.atom "Array") then
      let some key ← sortToType? ctx parts[1]! | return none
      let some value ← sortToType? ctx parts[2]! | return none
      return some (← mkArrow key value)
    if parts.size == 3 && parts[0]? == some (.atom "_") &&
        parts[1]? == some (.atom "BitVec") then
      match parts[2]? with
      | some (Sexp.atom width) => do
        let some width := width.toNat? | return none
        return some (mkApp (mkConst ``BitVec) (mkNatLit width))
      | _ => return none
    return none
  | .str _ => return none

/-- The operator a term is built with, as a short label. -/
private def termHead : Sexp → String
  | .atom name => name
  | .str _ => "<string literal>"
  | .list parts =>
    match parts[0]? with
    | some (Sexp.atom head) => head
    | some (Sexp.list inner) =>
      match inner[0]?, inner[1]? with
      | some (Sexp.atom "_"), some (Sexp.atom name) => s!"(_ {name})"
      | some (Sexp.atom head), _ => s!"({head} …)"
      | _, _ => "<application>"
    | _ => "<empty list>"

/-- Forget the recorded undecodable term before a decoding whose failure will be reported. -/
def TermCtx.resetUndecoded (ctx : TermCtx) : BaseIO Unit := do
  if let some cache := ctx.namedCache then cache.undecoded.set none

/-- Suffix naming the innermost term that failed to decode, for a term-gap report. -/
def TermCtx.undecodedNote (ctx : TermCtx) : BaseIO String := do
  let some cache := ctx.namedCache | return ""
  match ← cache.undecoded.get with
  | some head => return s!" (undecoded: `{head}`)"
  | none => return ""

mutual
/-- Translate an Alethe term to the Lean term it denotes, or `none` if any part of it
cannot be mapped. Operators are matched by their SMT-LIB names and rebuilt with the
standard instances, matching what the translator consumed on the way out. `fuel` bounds
nested `:named` expansions, and re-entering a name being expanded (a cycle, possible
only in a malformed proof) declines. Term nesting is bounded by `maxRecDepth`.
Compound terms are memoized per binder scope. -/
partial def toExpr? (ctx : TermCtx) (fuel : Nat) (s : Sexp) : MetaM (Option Expr) := do
  let some cache := ctx.namedCache | toExprCore? ctx fuel s
  if s matches .list _ then
    if let some value := (← cache.terms.get).get? s then return some value
  let result ← toExprCore? ctx fuel s
  match result with
  | some value => if s matches .list _ then cache.terms.modify (·.insert s value)
  | none =>
    -- The innermost failure returns first; keep it.
    cache.undecoded.modify fun known => known.orElse fun _ => some (termHead s)
  return result

/-- `toExpr?` without the memo table. -/
partial def toExprCore? (ctx : TermCtx) (fuel : Nat) (s : Sexp) : MetaM (Option Expr) :=
    withIncRecDepth do
  match s with
  | .str value => return some (Lean.toExpr (decodeSmtString value))
  | .atom a =>
    -- A `:named` reference expands to its definition.
    if a.startsWith "@" then
      match ctx.named.get? a with
      | some t =>
        if fuel == 0 || ctx.expanding.contains a then return none
        let inner := { ctx with expanding := ctx.expanding.insert a }
        let some cache := ctx.namedCache
          | toExpr? inner (fuel - 1) (stripAnnots t)
        -- A cached value is used only within its fuel need, as a fresh decoding would.
        if let some (value, need) := (← cache.values.get).get? a then
          if need > fuel then return none
          ctx.noteNeed need
          return some value
        let (decoded, need) ← inner.decodingNamed (toExpr? inner (fuel - 1) (stripAnnots t))
        if let some value := decoded then
          cache.values.modify (·.insert a (value, need))
        return decoded
      | none => return none
    else if a == "true" then return some (mkConst ``True)
    else if a == "false" then return some (mkConst ``False)
    -- An Alethe-bound variable, then a translated symbol, then a numeral.
    else if let some e := ctx.locals.get? a then return some e
    else if let some e := ctx.symbols.get? a then return some (← symbolValue e)
    else if let some (width, value) := bitVecAtom? a then
      return some (mkBitVecLit width value)
    else if let some i := intLit? a then
      return some (Lean.toExpr i)
    else if let some r := rationalLit? a then
      return some (Lean.toExpr r)
    else return none
  | .list xs =>
    if let some (Sexp.list ident) := xs[0]? then
      if ident[0]? == some (.atom "_") then
        return ← indexedApp ident (xs.extract 1 xs.size)
    -- A lambda in head position (an expanded `define-fun`) is applied and beta-reduced.
    if let some (Sexp.list lambdaParts) := xs[0]? then
      if lambdaParts[0]? == some (.atom "lambda") then
        let some fn ← toExpr? ctx fuel xs[0]! | return none
        let mut applied := fn
        for arg in xs.extract 1 xs.size do
          let some value ← toExpr? ctx fuel arg | return none
          applied := mkApp applied value
        try
          let reduced := applied.headBeta
          discard <| inferType reduced
          return some reduced
        catch _ => return none
    let some (Sexp.atom head) := xs[0]? | return none
    let args := xs.extract 1 xs.size
    -- SMT arrays are the total functions of `FinArrayView`.
    if head == "select" then
      let #[array, index] := args | return none
      let some f ← toExpr? ctx fuel array | return none
      let some i ← toExpr? ctx fuel index | return none
      try
        let e := mkApp f i
        discard <| inferType e
        -- An element is a value like any other: `Nat` as `Int`, an array as its view.
        return some (← symbolValue e)
      catch _ => return none
    if head == "store" then
      let #[array, index, value] := args | return none
      let some f ← toExpr? ctx fuel array | return none
      let some i ← toExpr? ctx fuel index | return none
      let some v ← toExpr? ctx fuel value | return none
      try
        let .forallE _ _ elem _ ← whnf (← inferType f) | return none
        return some (← mkAppM ``FinArrayView.store #[f, i, ← alignValue elem v])
      catch _ => return none
    if head == "lambda" then
      let some (Sexp.list binders) := args[0]? | return none
      let some body := args[1]? | return none
      let rec goLambda (i : Nat) (ctx : TermCtx) (fvars : Array Expr) : MetaM (Option Expr) := do
        if i ≥ binders.size then
          let some b ← toExpr? ctx fuel body | return none
          return some (← mkLambdaFVars fvars b)
        let some (Sexp.list bind) := binders[i]? | return none
        let some (Sexp.atom vname) := bind[0]? | return none
        let some sortSexp := bind[1]? | return none
        let some ty ← sortToType? ctx sortSexp | return none
        withLocalDeclD (Name.mkSimple vname) ty fun v => do
          goLambda (i + 1) (← ctx.bindLocal vname v) (fvars.push v)
      return ← goLambda 0 ctx #[]
    -- CPC prints a datatype tester as `(is C x)`.
    if head == "is" then
      if let #[.atom ctorSym, value] := args then
        if let some ctorValue := ctx.symbols.get? ctorSym then
          let some value ← toExpr? ctx fuel value | return none
          return ← testerProp? ctorValue value
    -- Handle quantifiers before the argument pass can mistake binder lists for terms.
    if head == "forall" || head == "exists" then
      let some (Sexp.list binders) := args[0]? | return none
      let some body := args[1]? | return none
      -- Introduce one Lean fvar per binder, then rebuild the quantifier over them.
      let rec goBinders (i : Nat) (ctx : TermCtx) (fvars : Array Expr) :
          MetaM (Option Expr) := do
        if i ≥ binders.size then
          let some b ← toExpr? ctx fuel body | return none
          let b ← toProp b
          if head == "forall" then return some (← mkForallFVars fvars b)
          else
            -- `∃` is not a binder former in `Expr`; build it with `Exists`.
            let mut e := b
            for v in fvars.reverse do
              e ← mkAppM ``Exists #[← mkLambdaFVars #[v] e]
            return some e
        else
          let some (Sexp.list bind) := binders[i]? | return none
          let some (Sexp.atom vname) := bind[0]? | return none
          let some sortSexp := bind[1]? | return none
          let some ty ← sortToType? ctx sortSexp | return none
          withLocalDeclD (Name.mkSimple vname) ty fun v => do
            goBinders (i + 1) (← ctx.bindLocal vname v) (fvars.push v)
      return ← goBinders 0 ctx #[]
    if head == "choice" then
      let some (Sexp.list binders) := args[0]? | return none
      let some body := args[1]? | return none
      let some (Sexp.list bind) := binders[0]? | return none
      if binders.size != 1 then return none
      let some (Sexp.atom vname) := bind[0]? | return none
      let some sortSexp := bind[1]? | return none
      let some ty ← sortToType? ctx sortSexp | return none
      let predicate? ← withLocalDeclD (Name.mkSimple vname) ty fun v => do
        let localCtx ← ctx.bindLocal vname v
        let some predicate ← toExpr? localCtx fuel body | return none
        return some (← mkLambdaFVars #[v] (← toProp predicate))
      let some predicate := predicate? | return none
      -- Without a `Nonempty` instance, use inhabitation evidence from the replay context.
      let some nonempty ← nonemptyProof? ctx ty | return none
      let level ← getLevel ty
      return some (mkApp3 (mkConst ``Classical.epsilon [level]) ty nonempty predicate)
    if head == "let" then
      let some (Sexp.list bindings) := args[0]? | return none
      let some body := args[1]? | return none
      let mut localCtx := ctx
      let mut values : Array (String × Expr) := #[]
      for binding in bindings do
        let Sexp.list pair := binding | return none
        let some (Sexp.atom name) := pair[0]? | return none
        let some value := pair[1]? | return none
        let some value ← toExpr? ctx fuel value | return none
        values := values.push (name, value)
      for (name, value) in values do
        localCtx ← localCtx.bindLocal name value
      return ← toExpr? localCtx fuel body
    if head == "@bbterm" then
      return ← bitBlastTerm args
    if head == "@bv" && args.size == 2 then
      let some (Sexp.atom value) := args[0]? | return none
      let some (Sexp.atom width) := args[1]? | return none
      let some value := value.toNat? | return none
      let some width := width.toNat? | return none
      return some (mkBitVecLit width value)
    if head == "@bvsize" && args.size == 1 then
      let some value ← toExpr? ctx fuel args[0]! | return none
      let some width ← bitVecWidth? value | return none
      return some (Lean.toExpr (Int.ofNat width))
    -- CPC's higher-order application `(_ f x)`, beta-reduced when `f` is a lambda.
    let bitVecLiteral := match args[0]? with
      | some (Sexp.atom name) => name.startsWith "bv"
      | _ => false
    if head == "_" && args.size == 2 && !bitVecLiteral then
      let some fn ← toExpr? ctx fuel args[0]! | return none
      let some arg ← toExpr? ctx fuel args[1]! | return none
      let applied := (mkApp fn arg).headBeta
      return if ← isTypeCorrect applied then some applied else none
    if head == "_" && args.size == 2 then
      let some (Sexp.atom valueName) := args[0]? | return none
      let some (Sexp.atom widthName) := args[1]? | return none
      unless valueName.startsWith "bv" do return none
      let some value := (valueName.drop 2).toString.toNat? | return none
      let some width := widthName.toNat? | return none
      return some (mkBitVecLit width value)
    -- Translate all arguments; any untranslatable argument fails the whole term.
    let mkArgs : MetaM (Option (Array Expr)) := do
      let mut out := #[]
      for a in args do
        let some e ← toExpr? ctx fuel a | return none
        out := out.push e
      return some out
    let some as ← mkArgs | return none
    let as ← alignNatNumerals as
    let as ←
      if ["+", "-", "*", "/", "=", "<", "<=", ">", ">=", "ite", "distinct"].contains head then
        alignRationalNumerals as
      else pure as
    -- Right-nest connectives and lift every operand from Bool to Prop as needed.
    let nary (c : Name) (unit : Expr) : MetaM Expr := do
      if as.isEmpty then return unit
      let ps ← as.mapM toProp
      let mut e := ps.back!
      for i in [1:ps.size] do
        e ← mkAppM c #[ps[ps.size - 1 - i]!, e]
      return e
    match head, as.size with
    | "not", 1 => return some (mkApp (mkConst ``Not) (← toProp as[0]!))
    | "=", 2 =>
      -- Use Iff only when both decoded sides are Prop; Bool data equality remains Eq.
      let t0 ← whnf (← inferType as[0]!)
      let t1 ← whnf (← inferType as[1]!)
      if t0.isProp && t1.isProp then return some (← mkAppM ``Iff #[as[0]!, as[1]!])
      else if t0.isProp != t1.isProp then
        -- Mixed `Prop`/`Bool`: lift both so the equation is well-formed as an `Iff`.
        return some (← mkAppM ``Iff #[← toProp as[0]!, ← toProp as[1]!])
      else return some (← mkEq as[0]! as[1]!)
    | "or", _  => return some (← nary ``Or (mkConst ``False))
    | "and", _ => return some (← nary ``And (mkConst ``True))
    | "=>", 2  => return some (← mkArrow (← toProp as[0]!) (← toProp as[1]!))
    | "-", 1   => return some (← mkAppM ``Neg.neg #[as[0]!])
    | "-", _   =>
      if as.size < 2 then return none
      foldArithmetic? ``HSub.hSub as 0
    | "+", _ => foldArithmetic? ``HAdd.hAdd as 0
    | "*", _ => foldArithmetic? ``HMul.hMul as 1
    | "div", 2 => mkAppChecked? ``HDiv.hDiv as
    | "mod", 2 => mkAppChecked? ``HMod.hMod as
    | "abs", 1 => mkAppChecked? ``intAbs as
    | "int.pow2", 1 => do
      let some exponent ← getIntValue? as[0]! | return none
      if exponent < 0 then return none
      return some (Lean.toExpr (Int.ofNat (2 ^ exponent.toNat)))
    | "int.ispow2", 1 => do
      let some value ← getIntValue? as[0]! | return none
      if value ≤ 0 then return none
      let holds : Bool := decide value.toNat.isPowerOfTwo
      return some (mkConst (if holds then ``True else ``False))
    | "int.log2", 1 => do
      let some value ← getIntValue? as[0]! | return none
      if value ≤ 0 then return none
      return some (Lean.toExpr (Int.ofNat value.toNat.log2))
    | "xor", _ => xor? as
    | "distinct", _ => distinct? as
    | "ite", 3 => ite? as[0]! as[1]! as[2]!
    | "str.++", _ => stringAppend? as
    | "str.len", 1 => do
      let some length ← mkAppChecked? ``String.length as | return none
      return some (mkApp (mkConst ``Int.ofNat) length)
    | "str.prefixof", 2 => mkAppChecked? ``String.isPrefixOf as
    | "str.suffixof", 2 => mkAppChecked? ``String.endsWith #[as[1]!, as[0]!]
    | "str.contains", 2 => stringContains? as[0]! as[1]!
    | "str.substr", 3 => mkAppChecked? ``stringSubstr as
    | _, 2 =>
      match binOp? head with
      | some c => return some (← mkAppM c #[as[0]!, as[1]!])
      | none =>
        match ← bitVecApp? head as with
        | some result => return some result
        | none => extensionOrUninterp head #[] as
    | _, _ =>
      match ← bitVecApp? head as with
      | some result => return some result
      | none => extensionOrUninterp head #[] as
where
  /-- Translate indexed bit-vector operators used in cvc5 certificates. -/
  indexedApp (ident args : Array Sexp) : MetaM (Option Expr) := do
    unless ident[0]? == some (.atom "_") do return none
    let some (Sexp.atom head) := ident[1]? | return none
    let mut values := #[]
    for arg in args do
      let some value ← toExpr? ctx fuel arg | return none
      values := values.push value
    let builtin ← match head, ident.size, values.size with
    | "is", 3, 1 =>
      let some (Sexp.atom ctorSym) := ident[2]? | return none
      let some ctorValue := ctx.symbols.get? ctorSym | return none
      testerProp? ctorValue values[0]!
    | "@bit_of", 3, 1 =>
      let some (Sexp.atom index) := ident[2]? | return none
      let some index := index.toNat? | return none
      bitOf? values[0]! index
    | "rotate_left", 3, 1 | "rotate_right", 3, 1 =>
      let some (Sexp.atom amount) := ident[2]? | return none
      let some amount := amount.toNat? | return none
      let operation :=
        if head == "rotate_left" then ``BitVec.rotateLeft else ``BitVec.rotateRight
      mkAppChecked? operation #[values[0]!, mkNatLit amount]
    | "extract", 4, 1 =>
      let some (Sexp.atom high) := ident[2]? | return none
      let some (Sexp.atom low) := ident[3]? | return none
      let some high := high.toNat? | return none
      let some low := low.toNat? | return none
      mkAppChecked? ``BitVec.extractLsb #[mkNatLit high, mkNatLit low, values[0]!]
    | "zero_extend", 3, 1 | "sign_extend", 3, 1 =>
      let some (Sexp.atom amount) := ident[2]? | return none
      let some amount := amount.toNat? | return none
      let some width ← bitVecWidth? values[0]! | return none
      let operation :=
        if head == "zero_extend" then ``BitVec.zeroExtend else ``BitVec.signExtend
      mkAppChecked? operation #[mkNatLit (width + amount), values[0]!]
    | "int2bv", 3, 1 | "int_to_bv", 3, 1 =>
      let some (Sexp.atom width) := ident[2]? | return none
      let some width := width.toNat? | return none
      mkAppChecked? ``BitVec.ofInt #[mkNatLit width, values[0]!]
    | _, _, _ => pure none
    if let some result := builtin then return some result
    runReplayTermHandlers ctx.decoders head (ident.extract 2 ident.size) values ctx.nonempty

  /-- Recover a bit-vector expression from cvc5's little-endian `@bbterm`. -/
  bitBlastTerm (args : Array Sexp) : MetaM (Option Expr) := do
    if args.isEmpty then return some (mkBitVecLit 0 0)
    let mut literal := 0
    let mut allLiteral := true
    for i in [:args.size] do
      match args[i]! with
      | .atom "true" => literal := literal + 2 ^ i
      | .atom "false" => pure ()
      | _ => allLiteral := false
    if allLiteral then return some (mkBitVecLit args.size literal)
    -- Each bit is decoded once, for both the whole-vector reading and bit-by-bit assembly.
    let mut bits := #[]
    if let some operand := sameBitOperand? args then
      -- The bits of one operand decode it once.
      let some vector ← toExpr? ctx fuel operand | return none
      if (← bitVecWidth? vector) == some args.size then return some vector
      for i in [:args.size] do
        let some bit ← decodedBitOf? vector i | return none
        bits := bits.push bit
    else
      for arg in args do
        let some bit ← toExpr? ctx fuel arg | return none
        bits := bits.push bit
    if let some vector ← wholeVector? bits then return some vector
    let mut values := #[]
    for bit in bits do
      let some value ← boolArgument? bit | return none
      values := values.push value
    let list ← mkListLit (mkConst ``Bool) values.toList
    mkAppChecked? ``BitVec.ofBoolListLE #[list]

  /-- Bit `index` of the decoded `vector`, as `indexedApp` decodes `((_ @bit_of index) v)`:
  the built-in projection, else a registered `@bit_of` decoder. -/
  decodedBitOf? (vector : Expr) (index : Nat) : MetaM (Option Expr) := do
    if let some bit ← bitOf? vector index then return some bit
    runReplayTermHandlers ctx.decoders "@bit_of" #[.atom (toString index)] #[vector]

  /-- An uninterpreted symbol applied to translated arguments: rebuild `head args…`.
  A mis-rebuilt (ill-typed) application is rejected rather than returned. -/
  uninterp (as : Array Expr) : MetaM (Option Expr) := do
    let .list xs := s | return none
    let some (Sexp.atom head) := xs[0]? | return none
    let some fn := ctx.symbols.get? head | return none
    -- The solver's datatype holds any value of a field's sort, an `Int` where Lean has a
    -- `Nat`. A selector or a validity predicate on a constructor term reads those values.
    if let some value ← constructorField? fn xs then return some value
    if let some guard ← constructorValidity? fn xs then return some guard
    try
      let some args ← alignFunctionArgs fn as | return none
      -- A recorded projection is a lambda; reduce its application to the projection.
      let e := (← mkAppM' fn args).headBeta
      let _ ← inferType e
      return some (← symbolValue e)
    catch _ => return none

  /-- The constructor `term` applies, as recorded, with its field terms. -/
  constructorApp? (term : Sexp) : MetaM (Option (Expr × Array Sexp)) := do
    let .list inner := term | return none
    let some (Sexp.atom symbol) := inner[0]? | return none
    let some value := ctx.symbols.get? symbol | return none
    let .const name _ := value.getAppFn | return none
    let some (.ctorInfo info) := (← getEnv).find? name | return none
    unless inner.size == info.numFields + 1 do return none
    return some (value, inner.extract 1 inner.size)

  /-- A `Nat` selector on its own constructor is the field as written: `ref (mk b)` is `b`
  for a negative `b` too, where the Lean value `mk b.toNat` would read `↑b.toNat`. -/
  constructorField? (fn : Expr) (xs : Array Sexp) : MetaM (Option Expr) := do
    let .lam _ _ (.proj typeName index (.bvar 0)) _ := fn | return none
    unless xs.size == 2 do return none
    let some (ctor, fields) ← constructorApp? xs[1]! | return none
    let .const ctorName _ := ctor.getAppFn | return none
    unless ctorName.getPrefix == typeName do return none
    let some field := fields[index]? | return none
    let .forallE _ _ range _ ← whnf (← inferType fn) | return none
    unless (← whnf range).isConstOf ``Nat do return none
    let some value ← toExpr? ctx fuel field | return none
    unless (← whnf (← inferType value)).isConstOf ``Int do return none
    return some value

  /-- Validity of a constructor term. Every Lean value is valid, so validity decodes to
  `True`; but a `Nat` field written as an integer term is one only when nonnegative. -/
  constructorValidity? (fn : Expr) (xs : Array Sexp) : MetaM (Option Expr) := do
    let .lam _ _ (.const ``True _) _ := fn | return none
    unless xs.size == 2 do return none
    let some guards ← constructorGuards? xs[1]! | return none
    if guards.isEmpty then return some (mkConst ``True)
    return some (guards.pop.foldr (fun guard rest => mkAnd guard rest) guards.back!)

  /-- The conditions under which a constructor term denotes its Lean value. -/
  constructorGuards? (term : Sexp) : MetaM (Option (Array Expr)) := do
    let some (ctor, fields) ← constructorApp? term | return none
    let mut guards := #[]
    let mut type ← inferType ctor
    for field in fields do
      let .forallE _ domain body _ ← whnf type | return none
      if body.hasLooseBVars then return none
      type := body
      if (← whnf domain).isConstOf ``Nat then
        let some value ← toExpr? ctx fuel field | return none
        -- A cast `Nat` is nonnegative as it stands.
        unless value.isAppOfArity ``Int.ofNat 1 do
          let some guard ← toExpr? ctx fuel (Sexp.list #[Sexp.atom ">=", field, Sexp.atom "0"])
            | return none
          guards := guards.push guard
      else if let some nested ← constructorGuards? field then
        guards := guards ++ nested
    return some guards

  /-- Give user decoders first refusal over an otherwise unsupported operator,
  then try the emitted-symbol map used for ordinary uninterpreted functions. -/
  extensionOrUninterp (head : String) (indices : Array Sexp) (as : Array Expr) :
      MetaM (Option Expr) := do
    if let some result ← runReplayTermHandlers ctx.decoders head indices as ctx.nonempty then
      return some result
    uninterp as

end

/-- Decode the top-level literals of an Alethe clause without flattening Boolean `or`
terms that occur inside a literal. -/
def clauseLiteralsToExprs? (ctx : TermCtx) (fuel : Nat)
    (lits : Array Sexp) : MetaM (Option (Array Expr)) := do
  let mut out := #[]
  for l in lits do
    let some e ← toExpr? ctx fuel l | return none
    -- Lift Bool literals to Prop before using them as disjuncts.
    out := out.push (← instantiateMVars (← toProp e))
  return some out

/-- A clause `(cl t₁ … tₙ)` as the Lean proposition it asserts: the disjunction of its
literals, and `False` for the empty clause. -/
def clauseToExpr? (ctx : TermCtx) (fuel : Nat) (lits : Array Sexp) : MetaM (Option Expr) := do
  let some out ← clauseLiteralsToExprs? ctx fuel lits | return none
  if out.isEmpty then return some (mkConst ``False)
  let mut e := out.back!
  for i in [1:out.size] do
    e ← mkAppM ``Or #[out[out.size - 1 - i]!, e]
  return some e

end Crush.Replay

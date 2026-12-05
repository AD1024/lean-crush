import Lean
import Crush.SMT.Syntax
import Crush.Frontend.Config
import Crush.Util.Budget

/-!
# The translation monad `TranslateM`

Shared translation state for structural translation and user handlers. Track
structural symbol identities, emitted commands, source provenance, binder mappings,
encoding caches, and evidence used to justify representation choices.
Retain the original local context so translation-only binders cannot justify
unconditional inhabitation or escape into trusted proof dependencies.
-/

open Lean

namespace Crush

open SMT

/-- A high-level construct we assign a stable SMT symbol to. Kept abstract from
the printer; only the name map cares about identity. -/
inductive Atom where
  /-- A Lean type mapped to an SMT sort. Keyed by a canonical `Expr`. -/
  | sort  : Expr → Atom
  /-- A Lean constant/fvar mapped to an SMT function symbol. -/
  | fn    : Expr → Atom
  /-- A fresh existential/Skolem symbol introduced by encoding. -/
  | fresh : Nat → Atom
  deriving Inhabited

/-- A collision-free identity for generated SMT symbols whose meaning depends on
Lean expressions. Structural `Expr` equality includes universe levels and never
elides deep terms, unlike pretty-printing. `tag` separates distinct symbol roles
that happen to use the same expressions.

Types need stronger normalization than terms: aliases (`abbrev` or `def`) and
projections can give definitionally equal types different syntax, but they must
still map to one SMT sort. Put those expressions in `typeExprs`; ordinary term
identity stays in `exprs` and is not unfolded. -/
structure StructuralKey where
  tag       : String
  name      : Name := .anonymous
  exprs     : Array Expr := #[]
  typeExprs : Array Expr := #[]
  deriving BEq, Hashable

/-- Semantic identity for a symbol derived from an already allocated SMT symbol. -/
structure DerivedSymbolKey where
  tag    : String
  parent : String
  member : Name := .anonymous
  index  : Option Nat := none
  deriving BEq, Hashable

/-- Provenance for an emitted assertion, used for unsat-core reporting. -/
structure FactSource where
  /-- Stable id embedded in the `:named` attribute (`crush_fact_<id>`). -/
  id       : Nat
  /-- The Lean proof term whose type this assertion encodes (if any). -/
  proof    : Option Expr := none
  /-- The source proposition translated into the named assertion. Retained so an
      internal SMT sort error can report the exact Lean expression. -/
  prop     : Option Expr := none
  /-- For a normalized negated goal, converts the original `¬goal` hypothesis
      introduced during Alethe replay into the translated proposition. -/
  negationTransform : Option Expr := none
  /-- Specialized equality from the original negated goal to its normalized
      assertion, always supplied to core-directed reconstruction. -/
  reconstructionProof : Option Expr := none
  /-- Quantified parent proof retained as provenance for a generated instance. -/
  instanceOf : Option Expr := none
  /-- Human-readable origin for diagnostics. -/
  descr    : String
  deriving Inhabited

/-- Handler-registry lookups resolved once per `TranslateM.run`.

The persistent extensions store declaration names, but `emitSort` and `emitTerm` consult
them on every node. The environment cannot change during one translation, so evaluated
handler closures are stored here as type-tagged `Dynamic` values and reused. -/
structure RegistryCache where
  translation     : Option (Array Dynamic) := none
  sort            : Option (Array Dynamic) := none
  lowerings       : Std.HashMap Name (Array Dynamic) := {}
  resultLowerings : Std.HashMap Name (Array Dynamic) := {}
  hasTranslation  : Option Bool := none
  hasSort         : Option Bool := none
  hasResult       : Option Bool := none
  deriving Inhabited

/-- The encoding a sort handler chooses for a Lean type. -/
inductive SortEncoding where
  /-- Encode the type exactly as `ty`: the same sort and the same validity predicate. -/
  | sameAs (ty : Expr)
  /-- Encode the type as `sort`, every value of which must stand for a value of the type. -/
  | full (sort : SMT.SSort)
  /-- Encode a type whose values `m` correspond one-to-one to the functions `lookup m` as
      `(Array key value)`, where `select a k` reads `lookup m k`. Crush adds the guard. -/
  | totalMap (key value lookup : Expr)
  deriving Inhabited

/-- Whose encoding the values of a type use. -/
inductive EncodingOwner where
  /-- Crush's built-in encoding of the normal form `nf`. -/
  | builtin (nf : Expr)
  /-- A sort handler's `.full` encoding of `ty`. -/
  | handler (ty : Expr)
  /-- A `.totalMap` encoding: its lookup and the owners of its key and value encodings. -/
  | totalMap (lookup : Expr) (key value : EncodingOwner)
  deriving BEq, Inhabited

/-- The array encoding of total maps from one key encoding to one value encoding. -/
structure TotalMapEncoding where
  keySort : SMT.SSort
  valueSort : SMT.SSort
  /-- The validity predicate, when some arrays stand for no map. -/
  wf? : Option String := none
  /-- The value every valid array holds at keys that stand for no Lean key. -/
  pad? : Option String := none
  deriving Inhabited

/-- Declarations shared by the total maps encoded as one array sort. -/
structure TotalMapSort where
  /-- Bound names of the guard's key and array, the same in every guard of the sort so that
      equal guards print equally. -/
  key : String
  array : String
  /-- The padding value, never guarded: any value of the sort serves every map. -/
  pad? : Option String := none
  /-- `wf_map` predicates by printed body. -/
  guards : Std.HashMap String String := {}
  deriving Inhabited

/-- A sort handler's encoding of a type, resolved. -/
structure SortClaim where
  sort : SMT.SSort
  encoding : SortEncoding
  owner : EncodingOwner
  /-- The key, value and lookup of a `.totalMap` encoding, directly or through `.sameAs`. -/
  totalMap? : Option (Expr × Expr × Expr) := none
  deriving Inhabited

/-- The value of an SMT `let` variable in scope. -/
structure LetValue where
  /-- The value as written; it may mention enclosing `let` variables. -/
  value : Expr
  /-- `value` with the enclosing `let` variables substituted, except captured ones. -/
  expanded : Expr
  /-- The variable is a parameter of the closure being defined, whose defining axiom does
      not bind it to `value`. -/
  captured : Bool := false
  deriving Inhabited

/-- Mutable translation state. -/
structure TranslateState where
  cfg        : Config
  /-- The real query context, before translation introduces hypothetical constructor
      fields, lambda parameters, or quantifier binders. Only this context may justify
      representing a Lean type by a nonempty, unguarded SMT carrier. -/
  inputLCtx : LocalContext := {}
  inputLocalInstances : LocalInstances := #[]
  /-- Inhabitation evidence is stable because it is checked only in `inputLCtx`. -/
  nonemptyCarriers : Std.HashMap Expr Bool := {}
  /-- Proofs used to justify encoding choices, ascribed to their expected propositions.
      These are retained by trusted discharge just like asserted fact proofs. -/
  encodingEvidence : Array Expr := #[]
  /-- Bijection between high-level atoms and emitted SMT symbols. -/
  atomToName : Std.HashMap String String := {}
  /-- Structural identities for expression-derived symbols. Kept separate from
      `atomToName`, whose string keys are part of the user extension API. -/
  structuralToName : Std.HashMap StructuralKey String := {}
  nameToAtom : Std.HashMap String String := {}
  /-- Emitted SMT symbol → the Lean term it stands for.

      `nameToAtom` records only a diagnostic label, which cannot be turned back
      into an `Expr`. Proof replay
      (`Crush/Solver/Alethe/Replay.lean`) needs the real term: an Alethe proof mentions
      the emitted symbols, and each step has to be restated as a Lean proposition. This
      map is the inverse direction, populated where a symbol is allocated for a Lean
      head (`defaultApp`), specialized at its erased type and instance arguments.
      Datatype sorts retain their instantiated Lean types. Absence is not an error — a symbol with no recorded term
      simply makes replay decline that step. -/
  nameToExpr : Std.HashMap String Expr := {}
  /-- Lean constants left uninterpreted: applied as SMT functions without a lowering,
  handler, or datatype encoding. Their equations are what the solver lacks. -/
  uninterpretedHeads : Std.HashSet Name := {}
  /-- Name-collision counter: how many times each sanitized base name is taken. -/
  usedNames  : Std.HashMap String Nat := {}
  /-- Requested derived symbol → collision-free allocated symbol. -/
  derivedNames : Std.HashMap String String := {}
  /-- Semantic derived-symbol identity → collision-free allocated symbol. -/
  derivedSymbols : Std.HashMap DerivedSymbolKey String := {}
  /-- Emitted commands, in order. -/
  commands   : Array SMT.Command := #[]
  /-- Provenance table indexed by fact id. -/
  facts      : Array FactSource := #[]
  /-- Counter for fresh Skolem/e-vars. -/
  nextFresh  : Nat := 0
  /-- Lean fvars currently bound by an SMT quantifier, mapped to their SMT
      variable name. Consulted by the translator before treating an fvar as an
      uninterpreted symbol, so quantified variables render as references rather
      than fresh `declare-fun`s. -/
  boundVars  : Std.HashMap FVarId String := {}
  /-- Higher-order encoding bookkeeping (`Translation/HOEncoding.lean`).

      A function-typed *bound* variable cannot be a `declare-fun` — it is a value
      of an `Fn` sort, applied via that sort's `app` symbol. This records, for each
      such variable, the `app` symbol to route its applications through, keyed the
      same way as `boundVars`. -/
  funVars    : Std.HashMap FVarId String := {}
  /-- Registry lookups already resolved during this run. -/
  registries : RegistryCache := {}
  /-- Universe parameters of the declaration being proved, when the caller knows them
      (`runCrush`). A trusted dependency mentioning any other `Level.param` has picked
      up a library declaration's own universe parameter through an uninstantiated type,
      so it is rejected with an internal error. `none` (direct API use) skips the check. -/
  levelParams : Option (List Name) := none
  /-- Datatype (and finite-array) instantiations whose declaration was refused in
      this query because a field sort cannot be translated. They are opaque sorts
      everywhere in the query. Keys are normalized like `structuralToName`. -/
  opaqueDatatypes : Std.HashSet StructuralKey := {}
  /-- Normalized forms of structural-key type components, which every symbol lookup
      would otherwise recompute with `reduceAll`. -/
  normalizedTypes : Std.HashMap Expr Expr := {}
  /-- Whether each constant met at the head of a structural-key type component is a type
      alias (`isTypeAliasConst`). -/
  typeAliasConsts : Std.HashMap Name Bool := {}
  /-- Number of datatype, finite-array and arrow sort declarations in progress, one inside
      another (`withSortNesting`). -/
  sortNesting : Nat := 0
  /-- SMT `let` variables in scope, with their values. -/
  letValues : Std.HashMap FVarId LetValue := {}
  /-- Captured `let` variables opened (`openLet`) by the handler running now. -/
  openedCaptured : Array FVarId := #[]
  /-- Each type offered to the sort handlers, with the resolved claim, or `none` when every
      handler declined. -/
  sortClaims : Std.HashMap Expr (Option SortClaim) := {}
  /-- Types whose sort handlers are running. -/
  claimsInProgress : Array Expr := #[]
  /-- For each synonym-expanded sort (printed), the types encoded as it and their owners.
      Lean passes values between definitionally equal types, so their owners must agree. -/
  encodingsBySort : Std.HashMap String (Array (Expr × EncodingOwner)) := {}
  /-- Datatype sorts whose declaration is in progress: reserved, but not yet emitted. -/
  datatypesInProgress : Std.HashSet String := {}
  /-- For each datatype or finite-array sort: the instance that declared it, and the sorts
      and owners of its fields or element (`none` for proof fields). -/
  sharedComponents : Std.HashMap String (Expr × Array (SMT.SSort × Option EncodingOwner)) := {}
  /-- Instances (after `whnf`) checked to encode their components like the declaring instance
      of their datatype or finite-array sort, and that sort. -/
  sharedInstances : Std.HashMap Expr String := {}
  /-- Types whose encodings `resolveEncoding` has resolved. -/
  resolvedEncodings : Std.HashSet Expr := {}
  /-- Total-map encodings declared so far, one per key and value sorts and agreeing owners. -/
  totalMapSorts : Std.HashMap String TotalMapSort := {}
  /-- The `define-sort` synonyms emitted so far: arity and body. -/
  sortSynonyms : Std.HashMap String (Nat × SMT.SSort) := {}
  /-- Sort symbols in claimed sorts, which a later synonym would reinterpret. -/
  claimedSortSymbols : Std.HashSet String := {}
  deriving Inhabited

/-- The translation monad. `MetaM` at the bottom gives us `whnf`, unification,
instance synthesis, and access to the environment — everything a user handler
needs to inspect the term it is translating. -/
abbrev TranslateM := StateRefT TranslateState MetaM

/-- Test definitional equality without retaining metavariable assignments. -/
def isDefEqReadOnly (left right : Expr) : MetaM Bool :=
  withoutModifyingState do
    Meta.isDefEqGuarded left right

/-- Test equality without even temporarily specializing caller metavariables.
Semantic encoding eligibility needs this stronger check; pattern matching may
instead use `isDefEqReadOnly` to test whether an instantiation is possible. -/
def isDefEqRigid (left right : Expr) : MetaM Bool :=
  withoutModifyingState <| Meta.withNewMCtxDepth do
    Meta.isDefEqGuarded left right

namespace TranslateM

def run {α : Type} (cfg : Config) (x : TranslateM α)
    (levelParams : Option (List Name) := none) : MetaM (α × TranslateState) := do
  StateRefT'.run x {
    cfg
    inputLCtx := ← getLCtx
    inputLocalInstances := ← Meta.getLocalInstances
    levelParams }

@[inline] def getConfig : TranslateM Config := return (← get).cfg

end TranslateM

/-- Tag of the error `emitSort` raises when it refuses a type it cannot translate
soundly (a dependent type). A datatype or finite-array declaration that meets it in
a field rolls back and leaves its type opaque; other errors propagate. -/
def sortRefusalTag : Name := `crush.sortRefusal

/-- Whether `e` is a sort refusal (see `sortRefusalTag`). -/
def isSortRefusal : Exception → Bool
  | .error _ msg => msg.hasTag (· == sortRefusalTag)
  | _ => false

/-- How many datatype, finite-array and arrow sorts may be declared one inside another,
and how many arguments an arrow sort may take.

Written types are small, but a type computed by recursion, such as `Tup (fib 22)` for
`Tup (n+1) = Nat × Tup n`, unfolds to a new type at every level. Declaring one SMT sort
per level made translation time and script size grow without bound. -/
def maxSortNesting : Nat := 64

/-- Declare a sort that may contain further sort declarations. Past `maxSortNesting`
nested declarations this is a sort refusal: the enclosing `declareDatatype?` or
`declareFiniteArray?` rolls back and keeps that type opaque for the rest of the query,
like a type with an untranslatable field. -/
def withSortNesting {α : Type} (ty : Expr) (k : TranslateM α) : TranslateM α := do
  let depth := (← get).sortNesting
  if depth ≥ maxSortNesting then
    throwError (MessageData.tagged sortRefusalTag
      m!"crush: the type{indentExpr ty}\nnests more than {maxSortNesting} datatype, array \
        or function sorts. crush keeps it opaque.")
  modify fun st => { st with sortNesting := depth + 1 }
  try k finally modify fun st => { st with sortNesting := depth }

/-- Reject a universe parameter outside `allowed` in a trusted dependency. Such a
parameter can only come from a library declaration's own universe parameters (for
example a constructor type read without instantiating its levels), and the
dependency would either fail to be added or silently denote the wrong universe. -/
def checkDependencyLevelParams (allowed : Option (List Name)) (what : String)
    (e : Expr) : MetaM Unit := do
  let some allowed := allowed | return
  for param in (collectLevelParams {} e).params do
    unless allowed.contains param do
      throwError "crush: internal — {what} mentions the universe parameter `{param}`, \
                  which is not a universe of the current declaration"

namespace TranslateM

/-- Retain evidence only when it is valid in the original query context.
Hypotheses introduced while translating a binder cannot justify unconditional
encoding decisions or escape into the final proof. -/
def recordEncodingEvidence (expected proof : Expr) : TranslateM Bool := do
  let proof ← instantiateMVars (Meta.mkExpectedPropHint proof expected)
  if proof.hasMVar then return false
  let st ← get
  checkDependencyLevelParams st.levelParams "encoding evidence" proof
  for id in (Lean.collectFVars {} proof).fvarIds do
    let some decl := st.inputLCtx.find? id | return false
    if decl.isImplementationDetail then return false
  unless st.encodingEvidence.contains proof do
    modify fun s => { s with encodingEvidence := s.encodingEvidence.push proof }
  return true

/-- Emit a command into the running script. -/
def emitCommand (c : SMT.Command) : TranslateM Unit := do
  if let .defSort name params body := c then
    if (← get).claimedSortSymbols.contains name then
      throwError "crush: a sort handler used the SMT sort `{name}` before its `define-sort`."
    modify fun s => { s with sortSynonyms := s.sortSynonyms.insert name (params.size, body) }
  modify fun s => { s with commands := s.commands.push c }

/-- `s` with the `define-sort` synonyms emitted so far expanded, or `none` if the expansion
does not finish within a fixed depth. -/
partial def resolveSort (s : SSort) : TranslateM (Option SSort) := do
  let synonyms := (← get).sortSynonyms
  let rec go (fuel : Nat) : SSort → Option SSort
    | .app id args => do
      let args ← args.mapM (go fuel)
      let .symb name := id | return .app id args
      let some (arity, body) := synonyms[name]? | return .app id args
      unless args.size == arity do return .app id args
      let fuel + 1 := fuel | none
      go fuel (instantiate body args)
    | s => some s
  return go 32 s
where
  instantiate (body : SSort) (args : Array SSort) : SSort :=
    match body with
    | .bvar i => args[i]?.getD body
    | .app id nested => .app id (nested.map (instantiate · args))

private def sanitizeSymbol (s : String) : String :=
  -- The same alphabet the printer accepts unquoted (`Print.simpleSymbolSpecials`).
  let ok (c : Char) := c.isAlphanum || "~!@%^&*_-+=<>.?/".contains c
  let s := String.ofList (s.toList.map (fun c => if ok c then c else '_'))
  if s.isEmpty || s.front.isDigit then "cr_" ++ s else s

/-- Turn an arbitrary hint into a legal, collision-free SMT symbol. -/
private def reserveSymbol (hint : String) : TranslateM String := do
  let base := sanitizeSymbol hint
  let used := (← get).usedNames
  if !used.contains base then
    modify fun s => { s with usedNames := s.usedNames.insert base 0 }
    return base
  else
    let rec findUnused : Nat → Nat → String × Nat
      | 0, k => (s!"{base}_{k}", k + 1)
      | fuel + 1, k =>
        let candidate := s!"{base}_{k}"
        if used.contains candidate then
          findUnused fuel (k + 1)
        else
          (candidate, k + 1)
    let (name, next) := findUnused (used.size + 1) (used.getD base 0)
    modify fun s => { s with usedNames :=
      (s.usedNames.insert base next).insert name 0 }
    return name

/-- Allocate a fresh internal symbol not tied to any Lean atom. -/
def freshSymbol (hint : String := "x") : TranslateM String := do
  let n := (← get).nextFresh
  modify fun s => { s with nextFresh := n + 1 }
  reserveSymbol s!"{hint}_{n}"

/-- Allocate a stable symbol for a semantic derived-symbol identity. -/
def reserveDerivedFor (key : DerivedSymbolKey) (hint : String) : TranslateM String := do
  if let some allocated := (← get).derivedSymbols.get? key then
    return allocated
  let allocated ← reserveSymbol hint
  modify fun s => { s with derivedSymbols := s.derivedSymbols.insert key allocated }
  return allocated

/-- Allocate a stable symbol identified by its requested name. -/
def reserveDerived (name : String) : TranslateM String := do
  if let some allocated := (← get).derivedNames.get? name then
    return allocated
  let allocated ← reserveSymbol name
  modify fun s => { s with derivedNames := s.derivedNames.insert name allocated }
  return allocated

/-- Look up or allocate an SMT symbol for a user-provided or internal string key.
Expression-derived identities must use `symbolForStructural`. -/
def symbolFor (key : String) (hint : String) : TranslateM String := do
  match (← get).atomToName.get? key with
  | some name => return name
  | none =>
    let name ← freshSymbol hint
    modify fun s => { s with
      atomToName := s.atomToName.insert key name
      nameToAtom := s.nameToAtom.insert name key }
    return name

/-- Whether the constant `c` is a type alias: a definition producing a type (or type
former) whose value only names other types. It may not recurse, match, or use a recursor,
so unfolding it never computes. `@[irreducible]` definitions are not aliases: `whnf`,
which `emitSort` uses, does not unfold them either. -/
def isTypeAliasConst (c : Name) : TranslateM Bool := do
  if let some known := (← get).typeAliasConsts[c]? then return known
  let result ← compute
  modify fun s => { s with typeAliasConsts := s.typeAliasConsts.insert c result }
  return result
where
  compute : TranslateM Bool := do
    let env ← getEnv
    let some (.defnInfo info) := env.find? c | return false
    if (← getReducibilityStatus c) == .irreducible then return false
    unless ← Meta.isTypeFormerType info.type do return false
    let computes := info.value.find? fun
      | .const n _ =>
        n == c || Meta.isMatcherCore env n || isRecCore env n || isAuxRecursor env n
          || isNoConfusion env n || n == ``WellFounded.fix
      | _ => false
    return computes.isNone

/-- Unfold type aliases (`isTypeAliasConst`) at the head of `e`. -/
private partial def unfoldTypeAliases (e : Expr) : TranslateM Expr := do
  let e := e.consumeMData.headBeta
  let .const c levels := e.getAppFn | return e
  unless ← isTypeAliasConst c do return e
  let some (.defnInfo info) := (← getEnv).find? c | return e
  unless info.levelParams.length == levels.length do return e
  unfoldTypeAliases ((info.value.instantiateLevelParams info.levelParams levels).beta
    e.getAppArgs)

/-- Unfold type aliases in `e` and in its type components: arguments that are types, and
both sides of a non-dependent arrow. Value arguments are left alone, so nothing is
evaluated. `whnf` unfolds the same aliases at the head of a type, so without this
`Option MyNat` and `Option Nat` (with `def MyNat := Nat`) got two SMT sorts for one type.

A type that names no alias is returned unchanged without being walked. Otherwise each
shared subterm is visited once, so a type built as a DAG, such as `Prod T T` nested
many times, costs time linear in its size. -/
private partial def unfoldTypeAliasComponents (e : Expr) : TranslateM Expr := do
  -- `getUsedConstants` visits each shared subterm once.
  unless ← e.getUsedConstants.anyM isTypeAliasConst do return e
  let (result, _) ← (go e).run {}
  return result
where
  go (e : Expr) : StateRefT (Std.HashMap Expr Expr) TranslateM Expr := do
    if let some done := (← get)[e]? then return done
    let result ← visit e
    modify fun cache => cache.insert e result
    return result
  visit (e : Expr) : StateRefT (Std.HashMap Expr Expr) TranslateM Expr := do
    Core.checkSystem "crush"
    let e ← unfoldTypeAliases e
    match e with
    | .forallE _ d b _ =>
      if b.hasLooseBVars then return e
      return e.updateForallE! (← go d) (← go b)
    | .app .. =>
      let args ← e.getAppArgs.mapM fun a => do
        if a.hasLooseBVars then return a
        let isType ← try pure (← Meta.whnfR (← Meta.inferType a)).isSort catch _ => pure false
        if isType then go a else return a
      return mkAppN e.getAppFn args
    | _ => return e

/-- Reduce the closed value arguments of the type applications in `e`, so that
`Fin N` (with `def N := 5`) and `Fin 5` name one sort: Lean accepts `x = y` between
them, and two SMT sorts would make that equation ill-sorted. Each argument is reduced
under a local budget and kept as it is when the budget runs out. Shared subterms are
visited once. -/
private partial def reduceClosedValueArgs (e : Expr) : TranslateM Expr := do
  let (result, _) ← (go e).run {}
  return result
where
  go (e : Expr) : StateRefT (Std.HashMap Expr Expr) TranslateM Expr := do
    if let some done := (← get)[e]? then return done
    let result ← visit e
    modify fun cache => cache.insert e result
    return result
  visit (e : Expr) : StateRefT (Std.HashMap Expr Expr) TranslateM Expr := do
    Core.checkSystem "crush"
    match e with
    | .forallE _ d b _ =>
      if b.hasLooseBVars then return e
      return e.updateForallE! (← go d) (← go b)
    | .app .. =>
      let args ← e.getAppArgs.mapM fun a => do
        if a.hasLooseBVars then return a
        let type? ← try pure (some (← Meta.whnfR (← Meta.inferType a))) catch _ => pure none
        let some type := type? | return a
        if type.isSort then return ← go a
        if a.hasFVar || a.hasMVar || a.isRawNatLit || (← Meta.isProp type) then return a
        return (← withLocalBudget (Meta.reduce a)).getD a
      return mkAppN e.getAppFn args
    | _ => return e

/-- Normalize expression-derived identities before lookup.

All expressions have metavariables instantiated and universe levels normalized.
Type components additionally undergo recursive reducible reduction, which
canonicalizes abbreviations and record projections below an outer type
constructor, and unfolding of type aliases (`unfoldTypeAliasComponents`). This is
deliberately not applied to `exprs`: unfolding a function head or closure body would
erase the term identity those keys represent. -/
private def normalizeStructuralKey (key : StructuralKey) : TranslateM StructuralKey := do
  let exprs ← key.exprs.mapM fun e => do
    Meta.Sym.normalizeLevels (← instantiateMVars e)
  let typeExprs ← key.typeExprs.mapM fun e => do
    let e ← instantiateMVars e
    if let some normalized := (← get).normalizedTypes[e]? then return normalized
    let mut reduced ← Meta.withReducible <| Meta.reduceAll e
    -- An alias may name an `abbrev` that names another alias; alternate to a fixed point.
    for _ in [0:8] do
      let unfolded ← unfoldTypeAliasComponents reduced
      if unfolded == reduced then break
      reduced ← Meta.withReducible <| Meta.reduceAll unfolded
    reduced ← reduceClosedValueArgs reduced
    let normalized ← Meta.Sym.normalizeLevels reduced
    modify fun s => { s with normalizedTypes := s.normalizedTypes.insert e normalized }
    return normalized
  return { key with exprs, typeExprs }

/-- Look up or allocate an expression-derived symbol using structural identity. -/
def symbolForStructural (key : StructuralKey) (hint : String) : TranslateM String := do
  let key ← normalizeStructuralKey key
  match (← get).structuralToName.get? key with
  | some name => return name
  | none =>
    let name ← freshSymbol hint
    modify fun s => { s with
      structuralToName := s.structuralToName.insert key name
      nameToAtom := s.nameToAtom.insert name key.tag }
    return name

/-- Existing symbol for a structural identity, if one has been allocated. -/
def structuralSymbol? (key : StructuralKey) : TranslateM (Option String) := do
  let key ← normalizeStructuralKey key
  return (← get).structuralToName.get? key

/-- Record that a structural datatype identity is opaque for the rest of the query. -/
def markOpaqueStructural (key : StructuralKey) : TranslateM Unit := do
  let key ← normalizeStructuralKey key
  modify fun s => { s with opaqueDatatypes := s.opaqueDatatypes.insert key }

/-- Whether a structural datatype identity was made opaque earlier in the query. -/
def isOpaqueStructural (key : StructuralKey) : TranslateM Bool := do
  let key ← normalizeStructuralKey key
  return (← get).opaqueDatatypes.contains key

/-- Record that SMT symbol `name` stands for the Lean term `e`, for proof replay.
Idempotent; the first recording wins, so a symbol reused across occurrences keeps its
original term. A term over a local that translation opened (a binder, or the proof of a
`dite` branch) is not a term of the query's context, so it is not recorded. -/
def recordSymbolExpr (name : String) (e : Expr) : TranslateM Unit := do
  let st ← get
  if st.nameToExpr.contains name then return
  if e.hasFVar then
    let e ← instantiateMVars e
    unless (Lean.collectFVars {} e).fvarIds.all st.inputLCtx.contains do return
  modify fun s => { s with nameToExpr := s.nameToExpr.insert name e }

/-- Register an emitted assertion's provenance, returning the fact id to embed in
its `:named` attribute. -/
def recordFact (descr : String) (proof : Option Expr := none) (prop : Option Expr := none)
    (negationTransform : Option Expr := none) (reconstructionProof : Option Expr := none)
    (instanceOf : Option Expr := none) :
    TranslateM Nat := do
  let id := (← get).facts.size
  modify fun s => { s with facts := s.facts.push {
    id, proof, prop, negationTransform, reconstructionProof, instanceOf, descr } }
  return id

/-- Bind `fvar` to SMT variable name `name` for the duration of `k` (a quantifier
body), restoring the previous binding afterwards. -/
def withBoundVar {α : Type} (fvar : FVarId) (name : String) (k : TranslateM α) : TranslateM α := do
  let prev := (← get).boundVars
  modify fun s => { s with boundVars := s.boundVars.insert fvar name }
  try k finally modify fun s => { s with boundVars := prev }

/-- Record `fvar`, an SMT `let` variable, as standing for `value` during `k`. -/
def withLetValue {α : Type} (fvar : FVarId) (value : LetValue) (k : TranslateM α) :
    TranslateM α := do
  let prev := (← get).letValues
  modify fun s => { s with letValues := s.letValues.insert fvar value }
  try k finally modify fun s => { s with letValues := prev }

/-- Run `k`, which translates the body of a closure's defining axiom: every `let`
variable in scope is then a parameter of the closure, not its value. -/
def withCapturedLets {α : Type} (k : TranslateM α) : TranslateM α := do
  let prev := (← get).letValues
  if prev.isEmpty then return ← k
  let captured := prev.fold (fun m id v => m.insert id { v with captured := true }) {}
  modify fun s => { s with letValues := captured }
  try k finally modify fun s => { s with letValues := prev }

/-- `e` with the SMT `let` variables in scope replaced by their values. A captured variable
stays: its value does not hold in a closure's defining axiom. -/
def expandLets (e : Expr) : TranslateM Expr := do
  let lets := (← get).letValues
  if lets.isEmpty || !e.hasFVar then return e
  return e.replace fun
    | .fvar id => (lets.get? id).bind fun v => if v.captured then none else some v.expanded
    | _ => none

/-- `e` without metadata, and, while it is a `let` variable, its value. Subterms keep
their `let` variables. Opening a captured variable is recorded, so the translator can
refuse a handler result that needed its value. -/
partial def openLet (e : Expr) : TranslateM Expr := do
  let e := e.consumeMData
  let .fvar id := e | return e
  let some v := (← get).letValues.get? id | return e
  if v.captured then
    modify fun s => { s with openedCaptured := s.openedCaptured.push id }
  openLet v.value

/-- Run `k` and return the captured `let` variables it opened directly. -/
def trackingOpenedLets {α : Type} (k : TranslateM α) : TranslateM (α × Array FVarId) := do
  let outer := (← get).openedCaptured
  modify fun s => { s with openedCaptured := #[] }
  try
    let result ← k
    return (result, (← get).openedCaptured)
  finally modify fun s => { s with openedCaptured := outer }

/-- `args` with the values of the `let` variables that satisfy `pick` substituted, or `none`
if none occurs. The substitution repeats, since a captured value may mention variables
captured by an enclosing closure. -/
def substituteLets? (args : Array Expr) (pick : FVarId → LetValue → Bool) :
    TranslateM (Option (Array Expr)) := do
  let lets := (← get).letValues
  if lets.isEmpty then return none
  let picked : Expr → Option Expr
    | .fvar id => (lets.get? id).bind fun v => if pick id v then some v.expanded else none
    | _ => none
  -- `find?` visits a shared subterm once; `hasAnyFVar` does not.
  let mentions (arg : Expr) : Bool := (arg.find? (picked · |>.isSome)).isSome
  unless args.any mentions do return none
  let mut args := args
  while args.any mentions do
    args := args.map (·.replace picked)
  return some args

/-- The captured `let` variables `args` mention. -/
def capturedLetsIn (args : Array Expr) : TranslateM (Array FVarId) := do
  let lets := (← get).letValues
  if lets.isEmpty then return #[]
  let fvars := args.foldl (fun acc arg => Lean.collectFVars acc arg) {}
  return fvars.fvarIds.filter fun id => (lets.get? id).any (·.captured)

/-- The `let` variables in scope keyed by their expanded values: the uncaptured ones, and
the captured ones too if `captured`. -/
def letVarsByValue (captured := false) : TranslateM (Std.HashMap Expr FVarId) := do
  let mut vars := {}
  for (id, v) in (← get).letValues do
    if captured || !v.captured then vars := vars.insert v.expanded id
  return vars

/-- `e` with each subterm that is a value in `vars` replaced by its `let` variable, which
translates as the variable's SMT name. -/
def collapseLets (vars : Std.HashMap Expr FVarId) (e : Expr) : Expr :=
  if vars.isEmpty then e else e.replace fun sub => (vars.get? sub).map mkFVar

/-- The SMT variable name for `fvar` if it is a bound quantifier variable. -/
def boundVar? (fvar : FVarId) : TranslateM (Option String) := do
  return (← get).boundVars.get? fvar

/-- Bind `fvar` as a *function-typed* quantifier variable whose applications route
through the `app` symbol `appSym`, for the duration of `k`. Used by the
higher-order encoding: such a variable is a value of an `Fn` sort, so
`f x` becomes `(app f x)` rather than a direct application. -/
def withFunVar {α : Type} (fvar : FVarId) (appSym : String) (k : TranslateM α) :
    TranslateM α := do
  let prev := (← get).funVars
  modify fun s => { s with funVars := s.funVars.insert fvar appSym }
  try k finally modify fun s => { s with funVars := prev }

/-- The `app` symbol for `fvar` if it is a function-typed bound variable. -/
def funVar? (fvar : FVarId) : TranslateM (Option String) := do
  return (← get).funVars.get? fvar

end TranslateM

end Crush

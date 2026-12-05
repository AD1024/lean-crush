import Crush.Translation.FiniteArrayView
import Lean
import Crush.SMT.Syntax
import Crush.SMT.Quote
import Crush.Translation.Monad
import Crush.Translation.Attr
import Crush.Translation.Theories
import Crush.Translation.HOEncoding
import Crush.Util.Budget

/-!
# The translation driver: `Expr → SMT.Term`

Translate Lean expressions through general handlers, targeted lowerings, and the
structural logical, theory, datatype, and higher-order encodings. Unsupported
operations remain uninterpreted only when their signatures can be represented safely.

Potentially empty carriers use padding and validity guards. Built-in sort keys cannot
capture translated binders, erased arguments cannot hide value dependencies, and
encoding decisions retain their evidence. Higher-order application stays connected
to function values; native lambdas agree on a canonical extension outside valid inputs.

The mutually recursive metaprograms are partial because type inference and definitional
reduction can expose syntax larger than their input. Under trusting discharge,
translation and solver semantics are trusted; reconstruction requires a checked Lean
proof. Local comments describe the guards needed at each encoding boundary.
-/

open Lean Meta

namespace Crush

open SMT

/-- A legal, non-panicking symbol hint from a Lean name (last component, or a
fallback for anonymous/numeric names). `Name.getString!` panics on those. -/
def nameHint : Name → String
  | .str _ s => s
  | .num p _ => nameHint p
  | .anonymous => "f"

/-- The natural-number value of an `@OfNat.ofNat _ (n : Nat lit) _`, if literal.
The numeral argument is a raw `Expr.lit (.natVal _)`, so we read it directly. -/
def getNatLit? (e : Expr) : TranslateM (Option Nat) := do
  match_expr e with
  | OfNat.ofNat _ n _ =>
    unless ← hasExpectedOfNatInstance e do return none
    match (← whnf n) with
    | .lit (.natVal k) => return some k
    | _ => return none
  | _ => return none

/-- Whether `a ∘ b` is nonlinear (no literal operand) and the configuration asks for
nonlinear arithmetic to be left uninterpreted. -/
def abstractsNonlinear (a b : Expr) : TranslateM Bool := do
  unless (← TranslateM.getConfig).abstractNonlinear do return false
  let literal (e : Expr) : TranslateM Bool := do
    return (← instantiateMVars e).consumeMData.nat?.isSome ||
      (← instantiateMVars e).consumeMData.int?.isSome || e.isAppOfArity ``OfNat.ofNat 3
  return !(← literal a) && !(← literal b)

/-- Tag of the error raised when a sort or erased argument depends on an SMT-bound
variable. -/
def boundRefusalTag : Name := `crush.boundRefusal

/-- Refuse a translation that needed the values of the captured `let` variables `ids`,
which do not hold in a closure's defining axiom. `emitLetBinding?` then substitutes them,
and the rebuilt closure captures what the values mention. -/
private def refuseCapturedLets {α : Type} (ids : Array FVarId) : TranslateM α := do
  let tagged := ids.foldl (fun m id => .tagged (boundRefusalTag ++ id.name) m)
    m!"crush: a translation inside a closure needs the value of a captured `let` variable"
  throwError (MessageData.tagged boundRefusalTag tagged)

/-- `natValue?` that sees through SMT `let` variables. A literal that needs the value of a
captured variable refuses (`refuseCapturedLets`), so that its binding is substituted. -/
def natOperand? (e : Expr) : TranslateM (Option Nat) := do
  let e ← TranslateM.expandLets e
  if let some n ← natValue? e then return some n
  let captured ← TranslateM.capturedLetsIn #[e]
  if captured.isEmpty then return none
  let some #[value] ← TranslateM.substituteLets? #[e] (fun _ v => v.captured) | return none
  if (← natValue? value).isSome then refuseCapturedLets captured
  return none

/-- Track which sorts have had their `declare-sort` emitted, reusing the name map
with a sentinel key so we don't re-declare. -/
def declaredSort (name : String) : TranslateM Bool := do
  return (← get).atomToName.contains s!"__sortdecl__{name}"

def markSortDeclared (name : String) : TranslateM Unit :=
  modify fun s => { s with atomToName := s.atomToName.insert s!"__sortdecl__{name}" name }

/-- Whether a function symbol has been declared. -/
def declaredFun (name : String) : TranslateM Bool := do
  return (← get).atomToName.contains s!"__fundecl__{name}"

def markFunDeclared (name : String) : TranslateM Unit :=
  modify fun s => { s with atomToName := s.atomToName.insert s!"__fundecl__{name}" name }

/-- Head-and-args view that treats a bare constant/fvar as a nullary application. -/
def getAppFnArgs' (e : Expr) : Expr × Array Expr :=
  (e.getAppFn, e.getAppArgs)

/-- Whether `e`'s Lean type is `Nat` (so it is encoded as a non-negative `Int`). -/
def isNatTyped (e : Expr) : TranslateM Bool := do
  return (← whnf (← inferType e)).isConstOf ``Nat

/-- Compare a structural operator with the fixed library dictionary it models.
Global and local overrides must both remain uninterpreted. -/
def hasCanonicalInstance (e : Expr) (i : Nat) : TranslateM Bool :=
  hasExpectedOverloadInstance e i

/-- Whether `inst` is accompanied by a `LawfulBEq` proof for `carrier`.

Unlike arithmetic dictionaries, a nonstandard `BEq` can still be translated as
SMT equality when the local context proves that it coincides with propositional
equality. Without this check, `⟨fun _ _ => false⟩ : BEq α` would make `a == a`
translate to the true SMT equation `a = a`. -/
def hasLawfulBEq (carrier inst : Expr) : TranslateM Bool := do
  let carrier ← instantiateMVars carrier
  let some level := (← getLevel carrier).dec | return false
  try
    let expected := mkApp2 (mkConst ``LawfulBEq [level]) carrier inst
    let proof ← (show MetaM Expr from withoutModifyingState <| withNewMCtxDepth do
      instantiateMVars (← synthInstance expected))
    TranslateM.recordEncodingEvidence expected proof
  catch _ =>
    return false

/-- Constructor type at the datatype's universe levels and parameters.

A constructor's declared type mentions the inductive's own universe *parameters*.
Instantiating only the type parameters would leave a field such as `Sort v` at
the parameter `v`, conflating `T.{0}` and `T.{1}` (or capturing a same-named
universe of the caller). Every field inspection therefore goes through here. -/
def instantiateCtorType (ctor : Name) (levels : List Level) (typeArgs : Array Expr) :
    MetaM Expr := do
  let info ← getConstInfo ctor
  unless info.levelParams.length == levels.length do
    throwError "crush: internal — `{ctor}` expects {info.levelParams.length} universe level(s)"
  instantiateForall (info.instantiateTypeLevelParams levels) typeArgs

/-- A total Lean function for field `i` of `ctorName`, so replay can decode the SMT
selector. A structure-like type uses the projection. Otherwise the other constructors
map to an arbitrary value, which needs a `Nonempty` field type; SMT leaves a selector
applied to the wrong constructor unspecified, so any fixed value is a model of it. -/
def selectorFunction? (indName ctorName : Name) (levels : List Level) (typeArgs : Array Expr)
    (i : Nat) : MetaM (Option Expr) := do
  -- Comparing types computed by recursion can unfold them until a runtime limit; the
  -- local budget turns that into no selector rather than an aborted translation.
  return (← withLocalBudget <| selector).join
where
  selector : MetaM (Option Expr) := do
    try
      let indVal ← getConstInfoInduct indName
      unless indVal.numIndices == 0 do return none
      let ty := mkAppN (mkConst indName levels) typeArgs
      withLocalDeclD `x ty fun x => do
        if indVal.ctors.length == 1 then
          let proj := Expr.proj indName i x
          discard <| inferType proj
          return some (← mkLambdaFVars #[x] proj)
        let fieldTy? ← forallTelescopeReducing (← instantiateCtorType ctorName levels typeArgs)
          fun fields _ => do
            let some field := fields[i]? | return none
            let fieldTy ← inferType field
            if fieldTy.hasAnyFVar (fun v => fields.any (·.fvarId! == v)) then return none
            return some fieldTy
        let some fieldTy := fieldTy? | return none
        let u ← getLevel fieldTy
        let arbitrary ←
          try
            let inst ← synthInstance (mkApp (mkConst ``Nonempty [u]) fieldTy)
            pure (mkApp2 (mkConst ``Classical.ofNonempty [u]) fieldTy inst)
          catch error =>
            -- A recursive field may have no instance, but the value in hand has its type.
            if ← isDefEq fieldTy ty then pure x else throw error
        let motive ← withLocalDeclD `y ty fun y => mkLambdaFVars #[y] fieldTy
        let mut minors := #[]
        for c in indVal.ctors do
          let minor ← forallTelescopeReducing (← instantiateCtorType c levels typeArgs)
            fun fields _ =>
              mkLambdaFVars fields (if c == ctorName then fields[i]! else arbitrary)
          minors := minors.push minor
        let body := mkAppN (mkConst (mkCasesOnName indName) (u :: levels))
          (typeArgs ++ #[motive, x] ++ minors)
        discard <| inferType body
        return some (← mkLambdaFVars #[x] body)
    catch _ => return none

/-- SMT datatypes require a finite constructor tree for every mutually declared sort.
A Lean inductive may have only recursive constructors and therefore be empty. Keep
such a block opaque and guarded instead of emitting an invalid SMT datatype.

This check inspects constructor types at the inductive's own universe parameters.
That is deliberate and sound: it compares field *head names* with the block's
member names only, and neither depends on the universe levels the block is used at. -/
private def hasProductiveDatatypeBlock (iv : InductiveVal) : MetaM Bool := do
  let block := iv.all.toArray
  let mut productive : Std.HashSet Name := {}
  for _ in [:block.size] do
    for name in block do
      if productive.contains name then continue
      let info ← getConstInfoInduct name
      for ctor in info.ctors do
        let ctorInfo ← getConstInfoCtor ctor
        -- Inspect fields before parameter substitution: a nested product parameter is
        -- an external padded sort, whose Lean validity is checked by datatype guards.
        let ready ← forallTelescopeReducing ctorInfo.type fun binders _ =>
          (binders.extract ctorInfo.numParams binders.size).allM fun field => do
            let ty ← whnf (← inferType field)
            let .const head _ := ty.getAppFn | return true
            return !block.contains head || productive.contains head
        if ready then
          productive := productive.insert name
          break
  return block.all productive.contains

/-- A supported inductive we can emit as an SMT datatype: enumerations, simple
structures, self-recursive `List`- or tree-shaped types, and — via monomorphization —
*fully-applied parametric* types such as `Option Int`, `Int × Int`, `List Bool`.

`levels` are the universe levels of the head constant and `typeArgs` the concrete
parameter values the head is applied to (empty for a non-parametric type). The
type must be **ground** — no remaining type variables — so the constructor field
sorts are determined; a bare `List` with an un-instantiated element type stays an
opaque sort.

We require at least one constructor: SMT-LIB datatypes must be inhabited
(z3 rejects `(declare-datatypes ((E 0)) (()))`), and more fundamentally every SMT
sort is non-empty while `Empty` is not, so an empty Lean inductive cannot be
modelled faithfully and must stay an opaque sort (see `isEmptyType`). -/
def isSupportedDatatypeApp (n : Name) (levels : List Level) (typeArgs : Array Expr) :
    MetaM Bool := do
  let env ← getEnv
  let some (.inductInfo iv) := env.find? n | return false
  -- Indices (true dependent families) are unsupported; parameters are fine once
  -- instantiated. The applied prefix must supply exactly the parameters.
  if iv.numIndices != 0 then return false
  if typeArgs.size != iv.numParams then return false
  if levels.length != iv.levelParams.length then return false
  if n == ``Nat || n == ``Int || n == ``Bool || n == ``String then return false
  if iv.ctors.isEmpty then return false
  unless ← hasProductiveDatatypeBlock iv do return false
  -- Keep classes opaque so custom instance dictionaries are never assigned
  -- SMT datatype semantics.
  if isClass env n then return false
  -- Datatype parameters must be ground types: List Int can be structural,
  -- while List α with an unresolved or free parameter remains opaque.
  for a in typeArgs do
    let aty ← whnf (← inferType a)
    unless aty.isSort do return false
    if (← instantiateMVars a).hasExprMVar then return false
  -- Exclude Prop while permitting universe-polymorphic sorts such as PUnit.
  unless (match iv.type.getForallBody with
          | .sort l => !l.isZero
          | _ => false) do
    return false
  -- Instantiated fields must be data with non-function SMT sorts. Direct
  -- positive recursion is supported; proof and function fields remain opaque.
  -- A field whose type mentions an earlier field (`x : α` after `α : Type`) has no
  -- single SMT selector sort, so its type stays opaque as well.
  let fieldsOk ← iv.ctors.allM fun ctorName => do
    let ctorTy ← instantiateCtorType ctorName levels typeArgs
    forallTelescopeReducing ctorTy fun args _ => do
      for i in [:args.size] do
        let ty ← whnf (← inferType args[i]!)
        if ty.isForall then return false
        if ← isProp ty then return false
        let ty ← Core.betaReduce (← instantiateMVars ty)
        if (args.extract 0 i).any (fun earlier => ty.containsFVar earlier.fvarId!) then
          return false
      return true
  unless fieldsOk do return false
  -- Emit only Lean's own mutual block. Recursion through an external datatype
  -- would require a larger SMT declaration block and otherwise forward-reference
  -- an undeclared sort; keep such types opaque.
  return !(← escapesBlock n iv.all.toArray levels typeArgs)
where
  /-- Whether some constructor field reaches back into `block` through a datatype *outside*
  `block`. `block` is `n`'s Lean mutual block, which is emitted as a unit. -/
  escapesBlock (n : Name) (block : Array Name) (levels : List Level) (typeArgs : Array Expr) :
      MetaM Bool := do
    let inBlock : Std.HashSet Name := block.foldl (·.insert ·) {}
    let some (.inductInfo iv) := (← getEnv).find? n | return false
    iv.ctors.anyM fun ctorName => do
      let ctorTy ← instantiateCtorType ctorName levels typeArgs
      forallTelescopeReducing ctorTy fun args _ =>
        args.anyM fun a => do
          let fty ← whnf (← inferType a)
          -- Members of this mutual block are emitted together; do not follow that recursion.
          match fty.getAppFn with
          | .const m _ => if inBlock.contains m then return false
          | _ => pure ()
          reaches inBlock fty 8 inBlock

  /-- Whether `ty`'s constructor-field closure mentions any member of `targets`. -/
  reaches (targets : Std.HashSet Name) (ty : Expr) (fuel : Nat)
      (visiting : Std.HashSet Name) : MetaM Bool := do
    match fuel with
    | 0 => return false
    | fuel + 1 =>
      let ty ← whnf ty
      let .const m mlevels := ty.getAppFn | return false
      if targets.contains m then return true
      if visiting.contains m then return false
      let some (.inductInfo miv) := (← getEnv).find? m | return false
      if miv.numIndices != 0 then return false
      let margs := ty.getAppArgs
      if margs.size != miv.numParams then return false
      let visiting := visiting.insert m
      miv.ctors.anyM fun c => do
        let some cty ← (try pure (some (← instantiateCtorType c mlevels margs))
                        catch _ => pure none) | pure false
        forallTelescopeReducing cty fun args _ =>
          args.anyM fun a => do reaches targets (← inferType a) fuel visiting

/-- `isSupportedDatatypeApp` for a fully-applied type expression. Returns the head,
its universe levels, and its parameters. -/
def supportedDatatypeType? (e : Expr) : MetaM (Option (Name × List Level × Array Expr)) := do
  let e ← whnf e
  let .const n levels := e.getAppFn | return none
  let args := e.getAppArgs
  if ← isSupportedDatatypeApp n levels args then return some (n, levels, args)
  else return none


/-- Whether `ty` is an *uninhabited* Lean type, which SMT cannot model: every SMT
sort is non-empty, so `∀ x : Empty, P` (vacuously true) would translate to the
much stronger `(forall ((x S)) P)`.

Detected structurally: a `Type`-valued inductive with no constructors. `Prop`s are
not affected (they map to `Bool`). -/
def isEmptyType (ty : Expr) : MetaM Bool := do
  let ty ← whnf ty
  let .const n _ := ty.getAppFn | return false
  let some (.inductInfo iv) := (← getEnv).find? n | return false
  return iv.ctors.isEmpty && iv.numIndices == 0

/-- Check that an opaque carrier is inhabited in the original query context.

SMT sorts are nonempty even when used only in generated closure equations or
datatype fields. Checking source quantifiers alone is therefore insufficient.
An actual local value or a `Nonempty` instance justifies an unguarded carrier;
otherwise its SMT sort needs a predicate restricting it to Lean inhabitants.

Do not consult translation's extended local context: a hypothetical field
`x : Empty` introduced while inspecting `Option Empty` is not a witness.

The search runs under a local budget. Comparing types computed by recursion, such as
`Tup 17711` with `Nat × Tup 17646`, can unfold them level by level until a runtime
limit; then there is no evidence, and the carrier keeps its guard. The result is cached,
so every use in the query agrees. -/
private def knownNonemptyCarrier (ty : Expr) : TranslateM Bool := do
  let ty ← instantiateMVars ty
  let st ← get
  if let some result := st.nonemptyCarriers[ty]? then return result
  let expected ← mkAppM ``Nonempty #[ty]
  let evidence? ← (show MetaM (Option Expr) from withLCtx st.inputLCtx st.inputLocalInstances do
    withoutModifyingState <| withNewMCtxDepth do
      let search : MetaM (Option Expr) := do
        for decl in st.inputLCtx do
          if decl.isImplementationDetail then continue
          if ← isDefEqGuarded decl.type ty then
            return some (← instantiateMVars (← mkAppM ``Nonempty.intro #[decl.toExpr]))
          let prop ← whnf decl.type
          if prop.isAppOfArity ``Nonempty 1 then
            if ← isDefEqGuarded prop.appArg! ty then return some decl.toExpr
        try
          return some (← instantiateMVars (← synthInstance expected))
        catch _ => return none
      return (← withLocalBudget search).join)
  let nonempty ← match evidence? with
    | some evidence => TranslateM.recordEncodingEvidence expected evidence
    | none => pure false
  modify fun s => { s with nonemptyCarriers := s.nonemptyCarriers.insert ty nonempty }
  return nonempty

/-- An inhabited defunctionalized arrow needs no padding functions: its
uninterpreted `Fn` sort can consist entirely of Lean functions. Besides ordinary
inhabitation evidence, a nonempty result supplies a constant function, and a
result matching an argument supplies a projection (including `α → α`, even when
`α` may be empty).

Native SMT function sorts contain all functions on the padded SMT carriers, so
they must retain their validity predicates even when the Lean arrow is inhabited. -/
private def knownNonemptyDefunctionalizedArrow (ty : Expr) (shape : ArrowShape) :
    TranslateM Bool := do
  if (← TranslateM.getConfig).hoMode == .native then return false
  if ← shape.args.anyM (isDefEqRigid · shape.res) then return true
  if ← knownNonemptyCarrier shape.res then return true
  return ← knownNonemptyCarrier ty

/-- Whether `e` is a *value* that a type could depend on: something crush turns
into an SMT term, such as a number, a Boolean, a proposition or a predicate.
Types and type constructors (`Int`, `List`) are not values. Neither are proofs,
which crush erases, nor type-class instances, which Lean fills in automatically. -/
def isValueForDependency (e : Expr) : MetaM Bool := do
  let ty ← inferType e
  if ← isProp ty then return false
  forallTelescopeReducing ty fun _ result => do
    match ← whnf result with
    | .sort level => return level.isZero
    | result => return (← isClass? result).isNone

/-- Whether `ty` is a dependent type, which crush has no sound way to translate.
Two shapes count:

* a function type whose result type depends on its argument, such as
  `(n : Nat) → β n`;
* a type that takes or mentions a value, such as `Fin n`, `BitVec k`, `β 0` or
  `Vector α n`.

Types built only from other types, such as `List α` or `Int → Bool`, do not
count, and neither do propositions. -/
def isDependentType (ty : Expr) : MetaM Bool := do
  if ← isProp ty then return false
  let ty ← whnf ty
  if ty.isForall then return !ty.isArrow
  if ← ty.getAppArgs.anyM isValueForDependency then return true
  (Lean.collectFVars {} ty).fvarIds.anyM fun id => isValueForDependency (.fvar id)

/-- Names of the SMT constructor / selector for a Lean constructor.

These must be **globally unique across datatypes**, not just within one: two
distinct Lean structures both named `mk` (the default anonymous-constructor name)
would otherwise emit two `mk`s and two `mk_sel0`s into one script, silently
conflating the two types' constructors and selectors. We therefore key on the
datatype's *allocated SMT sort symbol*, which `symbolFor` already guarantees to be
unique, rather than on the bare Lean name. -/
def ctorSymbol (sortName : String) (ctorName : Name) : String :=
  s!"{sortName}_{nameHint ctorName}"

def selSymbol (sortName : String) (ctorName : Name) (i : Nat) : String :=
  s!"{sortName}_{nameHint ctorName}_{i}"

/-- Allocate the constructor symbol identified by its datatype and Lean declaration. -/
def reserveCtorSymbol (sortName : String) (ctorName : Name) : TranslateM String :=
  TranslateM.reserveDerivedFor {
    tag := "datatype-constructor"
    parent := sortName
    member := ctorName
  } (ctorSymbol sortName ctorName)

/-- Allocate the selector symbol identified by its datatype, constructor, and field. -/
def reserveSelSymbol (sortName : String) (ctorName : Name) (i : Nat) : TranslateM String :=
  TranslateM.reserveDerivedFor {
    tag := "datatype-selector"
    parent := sortName
    member := ctorName
    index := some i
  } (selSymbol sortName ctorName i)

/-- The SMT tester `((_ is C) x)`. -/
def testerApp (ctorSym : String) (x : SMT.Term) : SMT.Term :=
  .app (.indexed "is" #[.inl ctorSym]) #[x]

/-- The well-formedness predicate symbol for a datatype sort. -/
def wfSymbol (sortName : String) : String := s!"wf_{sortName}"

/-- Allocate the well-formedness predicate associated with a datatype sort. -/
def reserveWfSymbol (sortName : String) : TranslateM String :=
  TranslateM.reserveDerivedFor {
    tag := "datatype-well-formedness"
    parent := sortName
  } (wfSymbol sortName)

/-- Symbols allocated for Crush's finite representation of `Array elem`. The
total SMT array is paired with a logical length; selectors and the out-of-range
sentinel are qualified by the structurally allocated sort name. Exposed to
lowering handlers through `withFiniteArray`. -/
structure FiniteArrayEncoding where
  sortName : String
  ctor     : String
  lenSel   : String
  dataSel  : String
  sentinel : String

private def finiteArrayEncodingNames (sortName sentinel : String) :
    TranslateM FiniteArrayEncoding := do
  return {
    sortName
    ctor := ← TranslateM.reserveDerivedFor {
      tag := "finite-array-constructor"
      parent := sortName
    } s!"{sortName}_mk"
    lenSel := ← TranslateM.reserveDerivedFor {
      tag := "finite-array-length-selector"
      parent := sortName
    } s!"{sortName}_len"
    dataSel := ← TranslateM.reserveDerivedFor {
      tag := "finite-array-data-selector"
      parent := sortName
    } s!"{sortName}_data"
    sentinel
  }

/-- Whether a declaration's result is intrinsically logical, before substituting
its polymorphic parameters. This distinction keeps a data projection such as
`GetElem.getElem` out of the logical reduction path even when instantiated at
`Bool`. -/
private partial def hasDeclaredLogicalCodomain : Expr → Bool
  | .forallE _ _ body _ => hasDeclaredLogicalCodomain body
  | .sort .zero => true
  | body => body.isConstOf ``Bool

/-- Whether `fn` is a class field whose declared result is `Prop` or `Bool`. -/
private def isLogicalClassProjection (fn : Expr) : MetaM Bool := do
  let .const head _ := fn | return false
  let some info ← getProjectionFnInfo? head | return false
  unless info.fromClass do return false
  let some decl := (← getEnv).find? head | return false
  return hasDeclaredLogicalCodomain decl.type

/-- Dispatch head for a result-indexed lowering. An immediate type head wins;
otherwise dependent function binders are opened to expose a codomain such as
`Decidable (x = y)`. Named aliases therefore remain distinct dispatch keys. -/
private def resultHead? (ty : Expr) : MetaM (Option Name) := do
  let direct := ty.getAppFn
  if let .const head _ := direct then
    return some head
  forallTelescopeReducing ty fun _ body => do
    let body ← whnf body
    let .const head _ := body.getAppFn | return none
    return some head

private def finiteArraySentinelKey (elem : Expr) : StructuralKey := {
  tag := "finite-array-sentinel", name := ``Array, typeExprs := #[elem]
}

/-- Element type of a fully applied Lean `Array`, after reducible aliases. -/
def finiteArrayElem? (ty : Expr) : MetaM (Option Expr) := do
  let ty ← whnf ty
  let .const n _ := ty.getAppFn | return none
  if n != ``Array then return none
  let #[elem] := ty.getAppArgs | return none
  return some elem

/-- `Array elem`, as `whnf` leaves it in an encoding owner. -/
def finiteArrayInstance (elem : Expr) : MetaM Expr :=
  return mkApp (mkConst ``Array [← getDecLevel elem]) elem

/-- Whether `e` is an application of an overloaded arithmetic/comparison operator
whose instance argument is **not** the canonical global instance.

The recognizers for `+`, `*`, `≤`, `max`, … match on the head symbol, which commits
them to the standard interpretation of that symbol. A non-standard instance means the
operator denotes a different function, so the term must fall through to the
uninterpreted path rather than being translated as SMT arithmetic.

The instance is argument 3 for the heterogeneous classes (`HAdd`/`HMul`/`HSub`/…,
whose signature is `{α β γ} [inst] a b`), argument 1 for the homogeneous ones
(`LE`/`LT`/`Neg`/`Max`/`Min`, `{α} [inst] a b`). -/
def isNonCanonicalOverload (e : Expr) : TranslateM Bool := do
  let .const fname _ := e.getAppFn | return false
  let instIdx : Option Nat :=
    if fname == ``HAdd.hAdd || fname == ``HMul.hMul || fname == ``HSub.hSub
       || fname == ``HDiv.hDiv || fname == ``HMod.hMod || fname == ``HAnd.hAnd
       || fname == ``HOr.hOr || fname == ``HXor.hXor || fname == ``HAppend.hAppend
       || fname == ``HShiftLeft.hShiftLeft || fname == ``HShiftRight.hShiftRight then
      some 3
    else if fname == ``LE.le || fname == ``LT.lt || fname == ``GE.ge || fname == ``GT.gt
            || fname == ``Neg.neg || fname == ``Complement.complement
            || fname == ``Max.max || fname == ``Min.min then
      some 1
    else
      none
  let some i := instIdx | return false
  return !(← hasCanonicalInstance e i)

/-- The carrier type parameters of an overloaded operation that the structural
translator maps to the SMT integer theory.

Keeping this list in one place is deliberate: recognizing an operator head and a
canonical instance is not enough to select a theory. A canonical `LT α` for an
opaque `α`, for example, is still an uninterpreted relation rather than SMT's
integer `<`. -/
def integerOverloadCarriers? (e : Expr) : Option (Array Expr) :=
  match e.getAppFn with
  | .const fname _ =>
    let args := e.getAppArgs
    if fname == ``HAdd.hAdd || fname == ``HMul.hMul || fname == ``HSub.hSub
        || fname == ``HDiv.hDiv || fname == ``HMod.hMod then
      if args.size >= 3 then some (args.extract 0 3) else none
    else if fname == ``LE.le || fname == ``LT.lt || fname == ``GE.ge
        || fname == ``GT.gt || fname == ``Neg.neg || fname == ``Max.max
        || fname == ``Min.min then
      match args[0]? with
      | some carrier => some #[carrier]
      | none => none
    else
      none
  | _ => none

/-- Whether every carrier in an overloaded operation is the same supported SMT
integer carrier (`Nat` or `Int`).

Heterogeneous classes expose three carrier parameters. Requiring all three to
agree prevents a canonical mixed-carrier instance from being silently encoded as
ordinary integer arithmetic without an explicit coercion semantics. -/
def isHomogeneousIntegerCarrier (carriers : Array Expr) : TranslateM Bool := do
  let some first := carriers[0]? | return false
  let first ← whnf first
  unless first.isConstOf ``Nat || first.isConstOf ``Int do return false
  let firstIsNat := first.isConstOf ``Nat
  for carrier in carriers.extract 1 carriers.size do
    let carrier ← whnf carrier
    unless (if firstIsNat then carrier.isConstOf ``Nat else carrier.isConstOf ``Int) do
      return false
  return true

/-- The `declare` callback exposed to handlers: emit commands from a thunk once
per key, returning a stable symbol. -/
partial def declareViaThunk (key hint : String)
    (gen : String → TranslateM (Array SMT.Command)) : TranslateM String := do
  let name ← TranslateM.symbolFor key hint
  if !(← declaredFun name) then
    let cmds ← gen name
    for c in cmds do TranslateM.emitCommand c
    markFunDeclared name
  return name

/-- A translated finite Array operand. `value` is a let-bound reference, so a
lowering may use `length` and `data` repeatedly without duplicating a nested
Array expression in the emitted SMT term. -/
structure FiniteArrayView where
  encoding : FiniteArrayEncoding
  value    : SMT.Term
  length   : SMT.Term
  data     : SMT.Term

/-- Construct a finite Array value from a logical length and SMT theory array. -/
def FiniteArrayView.mkValue (view : FiniteArrayView)
    (length data : SMT.Term) : SMT.Term :=
  .app (.symb view.encoding.ctor) #[length, data]

/-- Run a lowering over Crush's built-in finite representation of `arrayTy`.

Unlike `withFiniteArray`, this helper does not require an existing Array value.
It is intended for constructors such as `Array.replicate`. Returns `none` when
a user sort handler selected a different representation for the Array type.
-/
def withFiniteArrayType (ctx : TranslationCtx) (arrayTy elem : Expr)
    (k : FiniteArrayEncoding → TranslateM SMT.Term) :
    TranslateM (Option SMT.Term) := do
  let actualSort ← ctx.emitSort arrayTy
  let key : StructuralKey := {
    tag := "finite-array", name := ``Array, typeExprs := #[elem]
  }
  let some sortName ← TranslateM.structuralSymbol? key | return none
  unless actualSort == SSort.app (.symb sortName) #[] do return none
  let some sentinel ← TranslateM.structuralSymbol? (finiteArraySentinelKey elem)
    | throwError "internal error: finite Array sort `{sortName}` has no sentinel"
  let encoding ← finiteArrayEncodingNames sortName sentinel
  return some (← k encoding)

/-- Run a lowering over Crush's built-in finite representation of `arr`.

Returns `none` when a user `@[crush_translate_sort]` handler selected a different
representation, allowing the caller to defer to another lowering or the ordinary
uninterpreted fallback. The callback result is wrapped in an SMT `let`, so nested
updates remain linear in the source expression size.
-/
def withFiniteArray (ctx : TranslationCtx) (elem arr : Expr)
    (k : FiniteArrayView → TranslateM SMT.Term) :
    TranslateM (Option SMT.Term) := do
  let arrayTy ← inferType arr
  withFiniteArrayType ctx arrayTy elem fun encoding => do
    let arrayValue ← ctx.emitTerm arr
    let arrayName ← TranslateM.freshSymbol "array"
    let value := SMT.Term.const arrayName
    let view : FiniteArrayView := {
      encoding
      value
      length := SMT.Term.app (.symb encoding.lenSel) #[value]
      data := SMT.Term.app (.symb encoding.dataSel) #[value]
    }
    return .letE #[(arrayName, arrayValue)] (← k view)

private structure DefaultAppArgs where
  values    : Array Expr := #[]
  valuePositions : Array Nat := #[]
  types     : Array Expr := #[]
  instances : Array Expr := #[]

/-- Types and type constructors are erased signature parameters. Predicates
and proposition-valued functions remain values, represented with SMT Bool. -/
private def isTypeArgument (type : Expr) : MetaM Bool :=
  forallTelescopeReducing type fun _ result => do
    let result ← whnf result
    return result.isSort && !result.isProp

/-- Partition application arguments by their Lean binder role.

Type and proof arguments are erased. Instance-implicit arguments affect the selected
Lean function but are encoded in its structural symbol rather than as opaque SMT values.
Explicit class-valued arguments remain ordinary values. -/
private def partitionDefaultAppArgs (fn : Expr) (args : Array Expr) :
    TranslateM DefaultAppArgs := do
  let mut applied := fn
  let mut fnType ← inferType fn
  let mut out : DefaultAppArgs := {}
  let boundVars := (← get).boundVars
  for index in [:args.size] do
    let arg := args[index]!
    let fnTypeWhnf ← whnf fnType
    let binderInfo? :=
      match fnTypeWhnf with
      | .forallE _ _ _ binderInfo => some binderInfo
      | _ => none
    let argType ← inferType arg
    if ← isProp argType then
      pure ()
    else if ← isTypeArgument argType then
      out := { out with types := out.types.push arg }
    else if binderInfo? == some .instImplicit then
      let dependsOnBound :=
        (Lean.collectFVars {} arg).fvarIds.any boundVars.contains
      if dependsOnBound then
        out := { out with values := out.values.push arg
                          valuePositions := out.valuePositions.push index }
      else
        out := { out with instances := out.instances.push arg }
    else
      out := { out with values := out.values.push arg
                        valuePositions := out.valuePositions.push index }
    applied := mkApp applied arg
    fnType ←
      match fnTypeWhnf with
      | .forallE _ _ body _ => pure (body.instantiate1 arg)
      | _ => inferType applied
  return out

/-- Replay takes only SMT value arguments. Keep the erased types, instances, and
proofs in the recorded function instead of asking the decoder to infer them again. -/
private def defaultReplayHead (fn : Expr) (args : Array Expr)
    (positions : Array Nat) : MetaM Expr := do
  if positions.size == args.size then return ← explicit (← inferType fn) args.size #[]
  go positions.toList args #[]
where
  /-- `fn` with its first `arity` binders explicit: the decoder passes values to explicit
  binders only, and a value can sit in an implicit position (a structure of types). -/
  explicit (type : Expr) (arity : Nat) (locals : Array Expr) : MetaM Expr := do
    match arity with
    | 0 =>
      if ← locals.allM fun x => return (← x.fvarId!.getBinderInfo) == .default then return fn
      return setDefaultBinders locals.size (← mkLambdaFVars locals (mkAppN fn locals))
    | arity + 1 =>
      let .forallE name domain body info ← whnf type | return fn
      withLocalDecl name info domain fun x =>
        explicit (body.instantiate1 x) arity (locals.push x)
  setDefaultBinders : Nat → Expr → Expr
    | n + 1, .lam name domain body _ => .lam name domain (setDefaultBinders n body) .default
    | _, e => e
  go (positions : List Nat) (args : Array Expr) (locals : Array Expr) : MetaM Expr := do
    match positions with
    | [] => mkLambdaFVars locals (mkAppN fn args)
    | position :: rest =>
      withLocalDeclD `arg (← inferType args[position]!) fun arg =>
        go rest (args.set! position arg) (locals.push arg)

/-- The body of `lam` under at most `n` `.lam` binders, skipping `mdata` between
them, and the number of binders peeled. The body has loose bound variables for the
peeled binders only. -/
def peelLambdas (lam : Expr) (n : Nat) : Expr × Nat :=
  go lam n 0
where
  go (e : Expr) (remaining peeled : Nat) : Expr × Nat :=
    match remaining, e with
    | 0, _ => (e, peeled)
    | remaining + 1, .lam _ _ body _ => go body remaining (peeled + 1)
    | remaining + 1, .mdata _ inner =>
      if inner.consumeMData.isLambda then go inner (remaining + 1) peeled else (e, peeled)
    | _ + 1, _ => (e, peeled)

/-- Numerals and atoms, which a `let` gains nothing by naming. -/
def isLiteralValue (e : Expr) : Bool :=
  match e.consumeMData with
  | .lit _ | .const .. | .fvar _ => true
  | e =>
    isNumeral e
      || (e.isAppOfArity ``Neg.neg 3 && isNumeral e.appArg!.consumeMData)
      || (e.isAppOfArity ``BitVec.ofNat 2
          && isNumeral e.appFn!.appArg!.consumeMData && isNumeral e.appArg!.consumeMData)
where
  isNumeral (e : Expr) : Bool :=
    e.isRawNatLit
      || (e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appArg!.consumeMData.isRawNatLit)

/-- Whether loose bound variable `0` of `body`, a `let` variable, occurs where its value
may matter: a binder type, a non-explicit argument, an argument that the result type or
a later parameter depends on, or an argument of a head with no known signature.
Decidability instances are exempt (`ite` and `decide` ignore them). -/
partial def letVarAtTypeLevel (body : Expr) : MetaM Bool := do
  let visited ← IO.mkRef ({} : Std.HashSet (Expr × Nat))
  -- At depth `d` the variable is `bvar d`, the only loose bound variable ≥ `d`.
  let rec visit (e : Expr) (d : Nat) : MetaM Bool := do
    if e.looseBVarRange ≤ d || (← visited.get).contains (e, d) then return false
    visited.modify (·.insert (e, d))
    match e with
    | .bvar _ => return false
    | .lam _ t b _ | .forallE _ t b _ => return t.looseBVarRange > d || (← visit b (d + 1))
    | .letE _ t v b _ =>
      return t.looseBVarRange > d || (← visit v d) || (← visit b (d + 1))
    | .mdata _ b => visit b d
    | .app .. =>
      let fn := e.getAppFn
      let args := e.getAppArgs
      unless fn.isConst || fn.isFVar do return true
      let info ← try getFunInfoNArgs fn args.size catch _ => return true
      for h : i in [:args.size] do
        let arg := args[i]
        if arg.looseBVarRange ≤ d then continue
        let some param := info.paramInfo[i]? | return true
        if param.isDecInst then continue
        unless param.binderInfo.isExplicit && !info.resultDeps.contains i do return true
        for later in info.paramInfo[i+1:] do
          if later.backDeps.contains i && !later.isDecInst then return true
        if ← visit arg d then return true
      return false
    | _ => return true
  visit body 0

/-- The number of occurrences of loose bound variable 0 in `e`, counting up to `limit`.
Counts are memoized per subterm and depth, so a shared subterm is visited once. -/
partial def countLooseBVar0 (e : Expr) (limit : Nat) : Nat :=
  (go e 0).run' {}
where
  go (e : Expr) (depth : Nat) : StateM (Std.HashMap (Expr × Nat) Nat) Nat := do
    -- At `depth` the variable is `bvar depth`.
    if e.looseBVarRange ≤ depth then return 0
    if let some n := (← get)[(e, depth)]? then return n
    let (own, parts) : Nat × Array (Expr × Nat) := match e with
      | .bvar i => (if i == depth then 1 else 0, #[])
      | .app f a => (0, #[(f, depth), (a, depth)])
      | .lam _ t b _ | .forallE _ t b _ => (0, #[(t, depth), (b, depth + 1)])
      | .letE _ t v b _ => (0, #[(t, depth), (v, depth), (b, depth + 1)])
      | .mdata _ b | .proj _ _ b => (0, #[(b, depth)])
      | _ => (0, #[])
    let mut n := own
    for (part, d) in parts do
      if n ≥ limit then break
      n := n + (← go part d)
    n := min n limit
    modify (·.insert (e, depth) n)
    return n

/-- Tag nested inside `sortRefusalTag` when two encodings of types Lean passes values between
conflict. -/
def encodingConflictTag : Name := `crush.encodingConflict

/-- An encoding-conflict refusal: `msg` tagged with both tags. -/
def encodingConflict (msg : MessageData) : MessageData :=
  .tagged sortRefusalTag (.tagged encodingConflictTag msg)

/-- Whether `e` is an encoding conflict (see `encodingConflictTag`). -/
def isEncodingConflict : Exception → Bool
  | .error _ msg => msg.hasTag (· == encodingConflictTag)
  | _ => false

/-- Structural identity of a datatype instantiation: its head, universe levels, and
parameters. -/
def datatypeKey (n : Name) (levels : List Level) (typeArgs : Array Expr) : StructuralKey :=
  { tag := "datatype", name := n, exprs := #[mkConst n levels], typeExprs := typeArgs }

/-- Run a declaration that may be refused because a component sort cannot be
translated. A refusal restores the translation and metavariable state and returns
`none`; any other error propagates. -/
def withRefusalRollback {α : Type} (k : TranslateM α) : TranslateM (Option α) := do
  let saved ← Meta.saveState
  let previous ← get
  try
    return some (← k)
  catch e =>
    unless isSortRefusal e do throw e
    saved.restore
    set previous
    return none

/-- Whether `e` is a bound-dependency refusal naming `fvar`. -/
def isBoundRefusalOf (e : Exception) (fvar : FVarId) : Bool :=
  match e with
  | .error _ msg => msg.hasTag (· == boundRefusalTag ++ fvar.name)
  | _ => false

/-- Run handler `h` on `ctx`, refusing a result that needed the value of a captured `let`
variable it opened. -/
private def claimWith (h : TranslationHandler) (ctx : TranslationCtx) :
    TranslateM (Option SMT.Term) := do
  let (result, opened) ← TranslateM.trackingOpenedLets (h ctx)
  let some t := result | return none
  unless opened.isEmpty do refuseCapturedLets opened
  return some t

/-- How to retry a handler that declined arguments mentioning SMT `let` variables. -/
private structure LetRetry where
  /-- The arguments with the uncaptured values substituted, if one occurs. -/
  uncaptured? : Option (Array Expr)
  /-- The uncaptured variables, keyed by their values (`collapseLets`). -/
  vars : Std.HashMap Expr FVarId
  /-- The captured variables that the arguments still mention. -/
  captured : Array FVarId

/-- Refuse `term` if it mentions an SMT-bound variable. The error is tagged with the
variables, so they survive state rollbacks. -/
private def refuseBoundDependency (term : Expr) (msg : MessageData) : TranslateM Unit := do
  let st ← get
  let bound := (Lean.collectFVars {} term).fvarIds.filter
    (fun id => st.boundVars.contains id || st.funVars.contains id)
  unless bound.isEmpty do
    let tagged := bound.foldl (fun m id => .tagged (boundRefusalTag ++ id.name) m)
      m!"{msg}{indentExpr term}"
    throwError (MessageData.tagged boundRefusalTag tagged)

/-- Built-in SMT sorts are fixed across quantifier and lambda instantiations.
Even a type binder must not occur in a sort key: type equality can distinguish
empty and inhabited instantiations of the same quantified type variable. -/
private def checkSortClosed (ty : Expr) : TranslateM Unit :=
  refuseBoundDependency ty "crush: cannot translate a sort depending on a bound variable:"

/-- Add the sort symbols of `s` to `acc`. -/
private def sortSymbols : SSort → Std.HashSet String → Std.HashSet String
  | .app id args, acc =>
    let acc := if let .symb name := id then acc.insert name else acc
    args.attach.foldl (fun acc ⟨arg, _⟩ => sortSymbols arg acc) acc
  | .bvar _, acc => acc

/-- Whether two encodings of one sort read values the same way. Built-in encodings of
different types agree when both types are checked instances of one datatype or finite-array
declaration (`checkSharedInstance`). Total-map encodings agree when their lookups are
definitionally equal and their keys and values agree. -/
def ownersAgree (o₁ o₂ : EncodingOwner) : TranslateM Bool := do
  if o₁ == o₂ then return true
  match o₁, o₂ with
  | .builtin t₁, .builtin t₂ =>
    let shared := (← get).sharedInstances
    return match shared[t₁]?, shared[t₂]? with
      | some s₁, some s₂ => s₁ == s₂
      | _, _ => false
  | .totalMap l₁ k₁ v₁, .totalMap l₂ k₂ v₂ =>
    return (← ownersAgree k₁ k₂) && (← ownersAgree v₁ v₂) &&
      (← withNewMCtxDepth (withTransparency .all (isDefEq l₁ l₂)))
  | _, _ => return false

/-- The condition on the entry `read` of an SMT array that encodes a function defined on the
indices satisfying `inside`: a valid value there and `pad` elsewhere, so each function has
exactly one array. Finite arrays and total maps both use it. -/
def paddedEntry (read inside pad : SMT.Term) (valueWF? : Option SMT.Term) : SMT.Term :=
  let outside := (smt| (= $read $pad))
  match inside, valueWF? with
  | .lit (.bool false), _ => outside
  | _, none => (smt| (or $inside $outside))
  | _, some (.lit (.bool false)) => (smt| (and (not $inside) $outside))
  | _, some wf => (smt| (and (=> $inside $wf) (=> (not $inside) $outside)))

/-- Declare the guard of the total maps encoded as `(Array keySort valueSort)`. `keyWF` and
`valueWF` build the guards of a key and of a value; `none` means unguarded, and an empty
type's guard is `false`. Maps of one array sort share `pad`, and equal guards share one
`wf_map`, so translating the components again never reuses a guard they do not have. -/
def declareTotalMapGuard (keySort valueSort : SSort)
    (keyWF valueWF : SMT.Term → TranslateM (Option SMT.Term)) :
    TranslateM TotalMapEncoding := do
  let arraySort := SSort.app (.symb "Array") #[keySort, valueSort]
  let sortKey := toString arraySort
  let names ← match (← get).totalMapSorts[sortKey]? with
    | some info => pure info
    | none =>
      let info : TotalMapSort :=
        { key := ← TranslateM.freshSymbol "k", array := ← TranslateM.freshSymbol "a" }
      modify fun st => { st with totalMapSorts := st.totalMapSorts.insert sortKey info }
      pure info
  let k := SMT.Term.const names.key
  let read := (smt| (select $(SMT.Term.const names.array) $k))
  let keyWF? ← keyWF k
  let valueWF? ← valueWF read
  let mut info := (← get).totalMapSorts[sortKey]?.getD names
  let pad? ← match keyWF?, info.pad? with
    | none, _ => pure none
    | some _, some pad => pure (some pad)
    | some _, none =>
      let pad ← TranslateM.freshSymbol "pad"
      TranslateM.emitCommand (.declFun pad #[] valueSort)
      markFunDeclared pad
      pure (some pad)
  if pad?.isSome then info := { info with pad? }
  let body? := match keyWF?, pad? with
    | some inside, some pad => some (paddedEntry read inside (.const pad) valueWF?)
    | _, _ => valueWF?
  let wf? ← match body? with
    | none => pure none
    | some body =>
      let body := SMT.Term.forallE #[(info.key, keySort)] body
      let printed := toString body
      match info.guards[printed]? with
      | some wf => pure (some wf)
      | none =>
        let wf ← TranslateM.freshSymbol "wf_map"
        TranslateM.emitCommand (.defFun false wf #[(info.array, arraySort)]
          (.app (.symb "Bool") #[]) body)
        markFunDeclared wf
        info := { info with guards := info.guards.insert printed wf }
        pure (some wf)
  modify fun st => { st with totalMapSorts := st.totalMapSorts.insert sortKey info }
  return { keySort, valueSort, wf?, pad? }

mutual
  /-- Sort translation. Interpreted Lean types map to SMT theory sorts; supported
  inductives are declared as SMT datatypes; everything else becomes a declared
  nullary uninterpreted sort keyed by the type's canonical form.

  User `@[crush_translate_sort]` handlers get first refusal (like term handlers in
  `emitTerm`), so a user can retarget a Lean type to a theory sort — e.g. a finite map
  to SMT's `(Array K V)`. Skipped wholesale when none are registered.

  Handlers see the type *before* weak-head normalization, so one registered for a type
  introduced by `def`/`abbrev` still fires; they are offered the normalized form
  afterwards, for a handler registered against that instead. -/
  partial def emitSort (e : Expr) : TranslateM SSort := do
    let e ← instantiateMVars e
    if let some claim ← claimedSort? e then return claim.sort
    let e ← whnf e
    checkSortClosed e
    match e with
    | .const ``Bool _ => return .app (.symb "Bool") #[]
    | .const ``Nat _  => return .app (.symb "Int") #[]
    | .const ``Int _  => return .app (.symb "Int") #[]
    | .const ``String _ => return .app (.symb "String") #[]
    -- Only Prop maps to Bool. Collapsing higher universes to two values would
    -- identify distinct Lean types; represent those universes by opaque sorts.
    | .sort l => if l.isZero then return .app (.symb "Bool") #[]
                 else declareUninterpretedSort e
    | _ =>
    -- Encode finite arrays by a length and a theory array for native read/write semantics.
    -- An element sort that cannot be translated leaves the array opaque (arrays are
    -- inhabited, so no validity guard is lost).
    if let some elem ← finiteArrayElem? e then
      match ← declareFiniteArray? elem with
      | some enc => return .app (.symb enc.sortName) #[]
      | none => return ← declareUninterpretedSort e
    -- Literal widths use indexed SMT bit-vector sorts; symbolic widths are refused below.
    match ← bvWidthOfType? e with
    | some w => return bvSort w
    | none =>
    -- Function values need an arrow encoding that keeps applications linked to the value.
    if (← whnf e).isArrow then
      if (← TranslateM.getConfig).hoMode == .native then
        let some shape ← arrowShape? e
          | throwError "crush: internal — non-arrow in arrow branch: {e}"
        return nativeArrowSort (← shape.args.mapM emitSort) (← emitSort shape.res)
      let (sort, _) ← declareArrowSort e
      return sort
    -- Supported inductives receive distinct SMT datatypes for each type instantiation,
    -- unless a field sort is refused, in which case the type is opaque in this query.
    match ← datatypeSort? e with
    | some (_, _, _, name) => return .app (.symb name) #[]
    | none =>
      -- An opaque sort cannot vary with a value binder, and dependent function
      -- applications cannot use a fixed arrow signature. A closed instance such as
      -- `Fin 5` or `Multiset ℤ` cannot vary, so it gets its own opaque sort (guarded
      -- like any other carrier that may be empty); every other dependent type is refused.
      let closedInstance := !e.hasFVar && !e.hasMVar && !e.hasLooseBVars &&
        !(← whnf e).isForall
      if ← pure !closedInstance <&&> isDependentType e then
        throwError (MessageData.tagged sortRefusalTag
          m!"crush: cannot translate the dependent type{indentExpr e}\n\
            A dependent type is a type that depends on a value, such as \
            `Fin n`, or a function type whose result type depends on its \
            argument, such as `(n : Nat) → β n`. crush cannot translate \
            these types to SMT without risking false proofs. Restate the \
            goal without this type, or prove it another way.")
      declareUninterpretedSort e

  /-- Declare the `Fn` sort and `app` symbol for an arrow type `σ₁ → … → τ`, once.
  Returns the sort and its `app` symbol name.

  The `app` symbol is *n*-ary over the flattened argument list rather than a chain
  of unary applies: `Int → Int → Bool` gets `app (Fn Int Int) Int → Bool` in one
  step. This keeps the encoding small for the common fully-applied case. Partial
  application is handled separately (`partialApp?`) by materializing the
  intermediate closure.

  The `app` result carries the codomain's well-formedness constraint at well-formed
  arguments — the arrow-sort counterpart of `emitResultWF`, confining `app f n` for a
  `Nat`-codomain arrow to the nonnegative `Int`s. -/
  partial def declareArrowSort (ty : Expr) : TranslateM (SSort × String) := do
    let ty ← instantiateMVars ty
    checkSortClosed ty
    let some shape ← arrowShape? ty
      | throwError "crush: internal — `declareArrowSort` on a non-arrow {ty}"
    let key := arrowKey ty
    let sortName ← TranslateM.symbolForStructural key "Fn"
    let sort := SSort.app (.symb sortName) #[]
    let aKey := appKey ty
    let appName ← TranslateM.symbolForStructural aKey s!"app_{sortName}"
    TranslateM.recordSymbolExpr sortName ty
    let appHead ← withLocalDeclD `fn ty fun fn => mkLambdaFVars #[fn] fn
    TranslateM.recordSymbolExpr appName appHead
    if !(← declaredSort sortName) then withSortNesting ty do
      markSortDeclared sortName
      TranslateM.emitCommand (.declSort sortName 0)
      let argSorts ← shape.args.mapM emitSort
      let resSort ← emitSort shape.res
      TranslateM.emitCommand (.declFun appName (#[sort] ++ argSorts) resSort)
      markFunDeclared appName
      let fName ← TranslateM.freshSymbol "wf_f"
      let mut names : Array String := #[]
      for _ in shape.args do
        names := names.push (← TranslateM.freshSymbol "wf_x")
      let appTerm := SMT.Term.app (.symb appName)
        (#[SMT.Term.const fName] ++ names.map (SMT.Term.const ·))
      if let some res ← wfCondition shape.res appTerm then
        let guarded ←
          match ← binderGuard names shape.args with
          | none => pure res
          | some g => pure (smt| (=> $g $res))
        if ← knownNonemptyDefunctionalizedArrow ty shape then
          -- This sort can contain only actual functions. Constrain application
          -- globally, retaining argument guards when the domain itself is padded.
          TranslateM.emitCommand (.assert
            (.forallE (#[(fName, sort)] ++ names.zip argSorts) guarded))
        else
          let wf ← reserveWfSymbol sortName
          markFunDeclared wf
          TranslateM.emitCommand (.defFun false wf #[(fName, sort)]
            (.app (.symb "Bool") #[]) (.forallE (names.zip argSorts) guarded))
          recordValidityPredicate wf ty
    return (sort, appName)

  /-- Offer a Lean type to `handlers`, in the priority order they were resolved in. -/
  partial def trySortHandlers (handlers : Array SortHandler) (e : Expr) :
      TranslateM (Option SortEncoding) := do
    if handlers.isEmpty then return none
    let (fn, args) := getAppFnArgs' e
    let ctx : TranslationCtx := {
      fn, args
      emitTerm := emitTerm
      emitSort := emitSort
      declare  := declareViaThunk }
    for h in handlers do
      if let some enc ← h ctx then return some enc
    return none

  /-- The encoding a registered handler gives `e`, offered as written and then normalized.
  Resolved once per type. Only an unclaimed type gets the built-in encoding of its normal
  form: `≥ 0`, selectors, constructors and `wf_T`. -/
  partial def claimedSort? (e : Expr) : TranslateM (Option SortClaim) := do
    let e ← instantiateMVars e
    if let some claim := (← get).sortClaims[e]? then return claim
    if !(← hasSortHandlers) then return none
    if (← get).claimsInProgress.contains e then
      throwError (MessageData.tagged sortRefusalTag
        m!"crush: the sort handler for{indentExpr e}\nneeds the encoding of that type itself.")
    -- Handlers may name ever larger types (`Tower n` encoded like `Tower (n + 1)`).
    let limit := maxRecDepth.get (← getOptions)
    if let some outer := (← get).claimsInProgress[0]? then
      if (← get).claimsInProgress.size ≥ limit then
        throwError (MessageData.tagged sortRefusalTag
          m!"crush: sort handlers nest more than {limit} encodings to encode{indentExpr outer}")
    let offered : TranslateM (Option SortClaim) := do
      match ← trySortHandlers (← getSortHandlers) e with
      | some enc => some <$> resolveClaim e enc
      | none =>
        let normalized ← whnf e
        if normalized != e then claimedSort? normalized else pure none
    modify fun st => { st with claimsInProgress := st.claimsInProgress.push e }
    let claim ← tryFinally offered
      (modify fun st => { st with claimsInProgress := st.claimsInProgress.pop })
    modify fun st => { st with sortClaims := st.sortClaims.insert e claim }
    return claim

  /-- Whose encoding the values of `ty` use. -/
  partial def encodingOwner (ty : Expr) : TranslateM EncodingOwner := do
    if let some claim ← claimedSort? ty then return claim.owner
    return .builtin (← whnf (← instantiateMVars ty))

  /-- Resolve handler encoding `enc` of `e`. Lean passes values between definitionally equal
  types, and operations read them in the encoding of the type they expect. So all of these
  types must give a sort they share the same owner. -/
  partial def resolveClaim (e : Expr) (enc : SortEncoding) : TranslateM SortClaim := do
    let (sort, owner, totalMap?) ← match enc with
      | .sameAs ty =>
        let ty ← instantiateMVars ty
        unless !ty.hasLooseBVars && (← isType ty) do
          throwError (MessageData.tagged sortRefusalTag
            m!"crush: a sort handler encodes{indentExpr e}\nlike{indentExpr ty}\nwhich is \
              not a type.")
        pure (← emitSort ty, ← encodingOwner ty, (← claimedSort? ty).bind (·.totalMap?))
      | .full s => pure (s, .handler e, none)
      | .totalMap key value lookup =>
        let key ← instantiateMVars key
        let value ← instantiateMVars value
        let lookup ← instantiateMVars lookup
        for ty in #[key, value] do
          unless !ty.hasLooseBVars && (← isType ty) do
            throwError (MessageData.tagged sortRefusalTag
              m!"crush: a sort handler encodes{indentExpr e}\nas a total map over{indentExpr ty}\n\
                which is not a type.")
        if (← whnf e).isForall then
          throwError (MessageData.tagged sortRefusalTag
            m!"crush: a sort handler encodes the function type{indentExpr e}\nas a total map. \
              Built-in operations apply its values as functions.")
        let expected ← mkArrow e (← mkArrow key value)
        unless ← withNewMCtxDepth (isDefEq (← inferType lookup) expected) do
          throwError (MessageData.tagged sortRefusalTag
            m!"crush: the lookup{indentExpr lookup}\nof a total-map encoding does not have \
              type{indentExpr expected}")
        let enc ← declareTotalMap key value
        pure (.app (.symb "Array") #[enc.keySort, enc.valueSort],
          .totalMap lookup (← encodingOwner key) (← encodingOwner value),
          some (key, value, lookup))
    let nf ← whnf e
    -- Register the normal form's own handler encoding first, even if `nf` is not mentioned.
    if nf != e then discard <| claimedSort? nf
    let some resolved ← TranslateM.resolveSort sort
      | refuseEncoding e sort m!"Its `define-sort` synonyms do not expand within the depth \
          crush allows."
    if let some builtin ← builtinSortFor? nf resolved then
      if let some builtin ← TranslateM.resolveSort builtin then
        registerEncoding e nf builtin (.builtin nf)
    registerEncoding e nf resolved owner
    modify fun st => { st with claimedSortSymbols := sortSymbols resolved st.claimedSortSymbols }
    return { sort, encoding := enc, owner, totalMap? }

  /-- The sort of `nf`'s built-in encoding if it may be `target`: a theory sort, or a sort
  crush has already generated. A sort generated later has a fresh name, so it differs. -/
  partial def builtinSortFor? (nf : Expr) (target : SSort) : TranslateM (Option SSort) := do
    let theory (name : String) := some (SSort.app (.symb name) #[])
    match nf with
    | .const ``Nat _ | .const ``Int _ => return theory "Int"
    | .const ``Bool _ => return theory "Bool"
    | .const ``String _ => return theory "String"
    | .sort l => return if l.isZero then theory "Bool" else none
    | _ =>
    if let some w ← bvWidthOfType? nf then return some (bvSort w)
    let generated (key : StructuralKey) : TranslateM (Option SSort) := do
      return (← TranslateM.structuralSymbol? key).map fun name => SSort.app (.symb name) #[]
    if let some elem ← finiteArrayElem? nf then
      return ← generated { tag := "finite-array", name := ``Array, typeExprs := #[elem] }
    if let some shape ← arrowShape? nf then
      unless (← TranslateM.getConfig).hoMode == .native do
        return ← generated (arrowKey nf)
      -- Native arrows are theory sorts built from their parts' sorts.
      let .app (.symb "->") parts := target | return none
      unless parts.size == shape.args.size + 1 do return none
      return ← withRefusalRollback do
        return nativeArrowSort (← shape.args.mapM emitSort) (← emitSort shape.res)
    if let some (n, levels, typeArgs) ← supportedDatatypeType? nf then
      if let some s ← generated (datatypeKey n levels typeArgs) then return some s
    generated { tag := "opaque-sort", typeExprs := #[nf] }

  /-- Record that `owner`'s encoding gives `nf` the sort `sort`, refusing `e`'s claim if a
  definitionally equal type already uses that sort with another owner. -/
  partial def registerEncoding (e nf : Expr) (sort : SSort) (owner : EncodingOwner) :
      TranslateM Unit := do
    let key := toString sort
    let entries := (← get).encodingsBySort.getD key #[]
    if entries.any fun (ty, o) => o == owner && ty == nf then return
    for (ty, other) in entries do
      if other == owner then continue
      unless ← withNewMCtxDepth (withTransparency .all (isDefEq ty nf)) do continue
      if ← ownersAgree other owner then continue
      let why := match other with
        | .builtin ty =>
          if ty == e then m!"Built-in operations on the type read that sort in its built-in \
            encoding."
          else m!"Built-in operations read that sort as the encoding of{indentExpr ty}\nand \
            Lean passes values between the two types."
        | .handler ty => m!"A sort handler also encodes{indentExpr ty}\nas that sort, and Lean \
            passes values between the two types."
        | .totalMap lookup .. => m!"A total-map encoding with the lookup{indentExpr lookup}\n\
            also uses that sort, and Lean passes values between the two types."
      refuseEncoding e sort m!"{why} Return `.sameAs` a type to share its encoding, or use \
        a different sort."
    modify fun st => { st with encodingsBySort :=
      st.encodingsBySort.insert key (entries.push (nf, owner)) }

  /-- Refuse a handler's encoding of `e` as `sort`. -/
  partial def refuseEncoding {α : Type} (e : Expr) (sort : SSort) (why : MessageData) :
      TranslateM α :=
    throwError (encodingConflict
      m!"crush: a sort handler encodes{indentExpr e}\nas the SMT sort `{toString sort}`. {why}")

  /-- The conjoined well-formedness conditions on SMT binders `names` of Lean types
  `tys`, or `none` when none of them constrains its sort. -/
  partial def binderGuard (names : Array String) (tys : Array Expr) :
      TranslateM (Option SMT.Term) := do
    let mut conds : Array SMT.Term := #[]
    for (n, ty) in names.zip tys do
      if let some c ← wfCondition ty (.const n) then
        conds := conds.push c
    if conds.isEmpty then return none
    if conds.size == 1 then return some conds[0]!
    return some (SMT.Term.symbApp "and" conds)

  /-- Emit the extensionality axiom for an arrow sort, on demand and once:

  ```
  (assert (forall ((a Fn) (b Fn))
    (=> (forall (x̄) (= (app a x̄) (app b x̄))) (= a b))))
  ```

  Only needed when an equation between function-typed terms appears. Verified
  load-bearing: `∀ x, f x = g x ⊢ f = g` is `sat` without it, `unsat` with it. It
  is a costly axiom (a quantifier alternation), hence emitted lazily rather than
  for every arrow sort that happens to occur. -/
  partial def emitExtensionality (ty : Expr) : TranslateM Unit := do
    let (sort, appName) ← declareArrowSort ty
    let .app (.symb sortName) _ := sort
      | return ()
    if ← declaredFun (extKey sortName) then return
    markFunDeclared (extKey sortName)
    let some shape ← arrowShape? ty | return ()
    let a ← TranslateM.freshSymbol "ext_a"
    let b ← TranslateM.freshSymbol "ext_b"
    let mut binders : Array (String × SSort) := #[]
    let mut argRefs : Array SMT.Term := #[]
    for argTy in shape.args do
      let v ← TranslateM.freshSymbol "ext_x"
      binders := binders.push (v, ← emitSort argTy)
      argRefs := argRefs.push (.const v)
    let appA := SMT.Term.app (.symb appName) (#[SMT.Term.const a] ++ argRefs)
    let appB := SMT.Term.app (.symb appName) (#[SMT.Term.const b] ++ argRefs)
    -- Extensionality compares only valid inputs: Nat functions need not agree
    -- on negative values in the surrounding SMT Int sort.
    let pointwise := (smt| (= $appA $appB))
    let pointwise ←
      match ← binderGuard (binders.map (·.1)) shape.args with
      | none => pure pointwise
      | some g => pure (smt| (=> $g $pointwise))
    let premise := SMT.Term.forallE binders pointwise
    let aRef := SMT.Term.const a
    let bRef := SMT.Term.const b
    let premise ←
      match ← binderGuard #[a, b] #[ty, ty] with
      | none => pure premise
      | some valid => pure (smt| (and $valid $premise))
    TranslateM.emitCommand (.assert
      (.forallE #[(a, sort), (b, sort)]
        (smt| (=> $premise (= $aRef $bRef)))))

  /-- Translate a λ-abstraction into a *closure*.

  `fun x => body[x, ȳ]` with captured free variables `ȳ` becomes a closure
  constructor `clo_k : (sorts of ȳ) → Fn` plus the defining axiom

  ```
  (assert (forall (ȳ x̄) (= (app (clo_k ȳ) x̄) body[x̄, ȳ])))
  ```

  Captures are the λ's free fvars that are themselves SMT-bound (quantifier
  variables); free fvars from the local context are already global symbols and need
  no parameterization. A λ that uses a hypothesis opened during translation gets its
  axiom under that hypothesis's proposition. Keyed on the λ term, so
  repeated/α-equivalent λs share one closure. -/
  partial def emitClosure (lam : Expr) : TranslateM SMT.Term := do
    let lamTy ← whnf (← inferType lam)
    let (_, appName) ← declareArrowSort lamTy
    let some shape ← arrowShape? lamTy
      | throwError "crush: internal — closure for non-arrow type {lamTy}"
    let key := closureKey lam
    let st ← get
    let (captures, hypotheses) ← openedLocals lam
    let recordReplayHead (name : String) : TranslateM Unit := do
      TranslateM.recordSymbolExpr name (← mkLambdaFVars (captures.map mkFVar) lam)
    if let some existing ← TranslateM.structuralSymbol? key then
      recordReplayHead existing
      let capArgs ← captures.mapM fun fid => emitTerm (.fvar fid)
      return if capArgs.isEmpty then .const existing
             else .app (.symb existing) capArgs
    let cloName ← TranslateM.symbolForStructural key "clo"
    recordReplayHead cloName
    let capSorts ← captures.mapM fun fid => do emitSort (← fid.getType)
    let (arrowSort, _) ← declareArrowSort lamTy
    TranslateM.emitCommand (.declFun cloName capSorts arrowSort)
    markFunDeclared cloName
    -- Quantify captures as well as lambda parameters in the defining equation.
    let mut binders : Array (String × SSort) := #[]
    let mut capRefs : Array SMT.Term := #[]
    for fid in captures do
      let nm := (st.boundVars.get? fid).getD ((st.funVars.get? fid).getD "c")
      let fty ← fid.getType
      binders := binders.push (nm, ← emitSort fty)
      capRefs := capRefs.push (.const nm)
    let cloApp := if capRefs.isEmpty then SMT.Term.const cloName
                  else SMT.Term.app (.symb cloName) capRefs
    let (paramBinders, bodyTerm, assumed) ← TranslateM.withCapturedLets do
      let (paramBinders, bodyTerm) ← emitLambdaBody lam shape
      return (paramBinders, bodyTerm, ← hypothesisTerms hypotheses)
    let lhs := SMT.Term.app (.symb appName)
      (#[cloApp] ++ paramBinders.map (fun (n, _) => SMT.Term.const n))
    -- The λ is a Lean function only at well-formed arguments and captures, and only where
    -- the hypotheses it uses (a `dite` branch's proof) hold. Its defining equation and
    -- its validity are asserted there and nowhere else: the body has no meaning at a
    -- padding value, nor under a hypothesis that fails.
    let captureTys ← captures.mapM fun fid => fid.getType
    let guarded (names : Array String) (tys : Array Expr) (fact : SMT.Term) :
        TranslateM SMT.Term := do
      let conds := (← binderGuard names tys).toArray ++ assumed
      if conds.isEmpty then return fact
      let guard := if conds.size == 1 then conds[0]! else SMT.Term.symbApp "and" conds
      return (smt| (=> $guard $fact))
    let allBinders := binders ++ paramBinders
    let axiomBody ← guarded (allBinders.map (·.1)) (captureTys ++ shape.args)
      (smt| (= $lhs $bodyTerm))
    TranslateM.emitCommand (.assert
      (if allBinders.isEmpty then axiomBody else .forallE allBinders axiomBody))
    if let some valid ← wfCondition lamTy cloApp then
      let valid ← guarded (binders.map (·.1)) captureTys valid
      TranslateM.emitCommand (.assert
        (if binders.isEmpty then valid else .forallE binders valid))
    let capArgs ← captures.mapM fun fid => emitTerm (.fvar fid)
    return if capArgs.isEmpty then .const cloName
           else .app (.symb cloName) capArgs

  /-- Introduce fresh SMT-named binders for a λ's parameters and translate its body
  under them. Returns the binders and the translated body. -/
  partial def emitLambdaBody (lam : Expr) (shape : ArrowShape) :
      TranslateM (Array (String × SSort) × SMT.Term) := do
    let mut names : Array String := #[]
    for _ in shape.args do
      names := names.push (← TranslateM.freshSymbol "lx")
    let mut binders : Array (String × SSort) := #[]
    for (n, argTy) in names.zip shape.args do
      binders := binders.push (n, ← emitSort argTy)
    let body ← withLambdaFVars lam names shape.args
    return (binders, body)

  /-- Enter a λ's binders with fresh fvars mapped to the given SMT names, and
  translate the resulting body. A function-typed parameter is registered as a
  `funVar` so its applications route through the appropriate `app` symbol.

  `lam` may have fewer syntactic binders than its arrow arity (an eta-reduced
  `fun x => g (x + 1)` at `Int → Int → Int`). The peeled binders take the first
  fresh variables, and the body is applied to the rest. -/
  partial def withLambdaFVars (lam : Expr) (names : Array String)
      (argTys : Array Expr) : TranslateM SMT.Term := do
    let (body, peeled) := peelLambdas lam names.size
    let rec go (i : Nat) (e : Expr) (acc : Array Expr) : TranslateM SMT.Term := do
      if i ≥ names.size then
        let opened := e.instantiateRev (acc.extract 0 peeled)
        emitTerm (mkAppN opened (acc.extract peeled acc.size)).headBeta
      else
        let nm := names[i]!
        let ty := argTys[i]!
        withLocalDeclD (Name.mkSimple nm) ty fun x => do
          let bind (k : TranslateM SMT.Term) : TranslateM SMT.Term :=
            TranslateM.withBoundVar x.fvarId! nm k
          -- Defunctionalized parameters use app; native parameters apply directly
          -- without allocating an unused Fn sort.
          if (← whnf ty).isArrow && (← TranslateM.getConfig).hoMode != .native then
            let (_, appSym) ← declareArrowSort ty
            bind (TranslateM.withFunVar x.fvarId! appSym (go (i + 1) e (acc.push x)))
          else if (← whnf ty).isArrow then
            bind (TranslateM.withFunVar x.fvarId! nm (go (i + 1) e (acc.push x)))
          else
            bind (go (i + 1) e (acc.push x))
    go 0 body #[]

  /-- The locals of `e` that translation introduced. `bound` are those of an SMT binder,
  in first-occurrence order. `hypotheses` are the rest: the proof of a `dite` branch or
  of a proof binder. A hypothesis adds the locals of its proposition. -/
  partial def openedLocals (e : Expr) : TranslateM (Array FVarId × Array FVarId) := do
    let st ← get
    let mut bound := #[]
    let mut hypotheses := #[]
    -- Lean's collector visits each shared subterm once and skips closed ones.
    let mut found := Lean.collectFVars {} e
    let mut seen : FVarIdSet := {}
    let mut i := 0
    while i < found.fvarIds.size do
      let id := found.fvarIds[i]!
      i := i + 1
      if seen.contains id then continue
      seen := seen.insert id
      if st.boundVars.contains id || st.funVars.contains id then
        bound := bound.push id
      else unless st.inputLCtx.contains id do
        hypotheses := hypotheses.push id
        found := Lean.collectFVars found (← instantiateMVars (← id.getType))
    return (bound, hypotheses)

  /-- The propositions of the opened `hypotheses`, as SMT terms. -/
  partial def hypothesisTerms (hypotheses : Array FVarId) : TranslateM (Array SMT.Term) :=
    hypotheses.mapM fun id => do
      let prop ← id.getType
      unless ← isProp prop do
        throwError "crush: cannot translate a function over the local {mkFVar id}, \
          which is not bound in the SMT query"
      emitTerm prop

  /-- Allocate an opaque carrier, without asserting that its values represent Lean
  inhabitants. Callers must either prove nonemptiness or exclude padding values
  with a guard (the finite `Array Empty` representation uses only its sentinel). -/
  partial def declareOpaqueCarrier (e : Expr) : TranslateM SSort := do
    let e ← instantiateMVars e
    checkSortClosed e
    let key : StructuralKey := { tag := "opaque-sort", typeExprs := #[e] }
    let hint := match e with | .const n _ => nameHint n | _ => "s"
    let name ← TranslateM.symbolForStructural key hint
    -- Retain the Lean type so Alethe replay can decode binders over this sort.
    TranslateM.recordSymbolExpr name e
    if !(← declaredSort name) then
      TranslateM.emitCommand (.declSort name 0)
      markSortDeclared name
    return .app (.symb name) #[]

  /-- Every actual Lean value is valid. Replay can therefore decode a validity
  predicate as `True` over the source type, even when that type is empty. -/
  partial def recordValidityPredicate (name : String) (ty : Expr) : TranslateM Unit := do
    let head ← withLocalDeclD `value ty fun value =>
      mkLambdaFVars #[value] (mkConst ``True)
    TranslateM.recordSymbolExpr name head

  /-- Pad a possibly empty carrier and restrict its Lean image with a predicate.
  Only actual terms are constrained to satisfy it; the SMT sort itself remains
  nonempty even when the predicate has no satisfying values. -/
  partial def declareUninterpretedSort (e : Expr) : TranslateM SSort := do
    let sort ← declareOpaqueCarrier e
    unless ← knownNonemptyCarrier e do
      let .app (.symb name) _ := sort | return sort
      let wf ← reserveWfSymbol name
      unless ← declaredFun wf do
        markFunDeclared wf
        if ← isEmptyType e then
          let x ← TranslateM.freshSymbol "empty"
          TranslateM.emitCommand (.defFun false wf #[(x, sort)]
            (.app (.symb "Bool") #[]) (smt| false))
        else
          TranslateM.emitCommand (.declFun wf #[sort] (.app (.symb "Bool") #[]))
        recordValidityPredicate wf e
    return sort

  /-- Whether sort translation actually selected Crush's finite representation
  for this Lean Array type. A user sort handler may replace it, in which case
  built-in operations and well-formedness predicates must both defer. -/
  partial def finiteArraySortSelected (arrayTy elem : Expr) : TranslateM Bool := do
    let actual ← emitSort arrayTy
    let key : StructuralKey := {
      tag := "finite-array", name := ``Array, typeExprs := #[elem]
    }
    let some sortName ← TranslateM.structuralSymbol? key | return false
    return actual == SSort.app (.symb sortName) #[]

  /-- `declareFiniteArray`, or `none` when the element sort is refused. The refusal
  is remembered, so the array type is opaque everywhere in the query. -/
  partial def declareFiniteArray? (elem : Expr) : TranslateM (Option FiniteArrayEncoding) := do
    let elem ← instantiateMVars elem
    let key : StructuralKey := {
      tag := "finite-array", name := ``Array, typeExprs := #[elem]
    }
    if (← TranslateM.structuralSymbol? key).isSome then
      return some (← declareFiniteArray elem)
    if ← TranslateM.isOpaqueStructural key then return none
    let arrayTy ← finiteArrayInstance elem
    if let some enc ←
        withRefusalRollback (withSortNesting arrayTy (declareFiniteArray elem)) then
      return some enc
    TranslateM.markOpaqueStructural key
    return none

  /-- Declare the finite representation of `Array elem`.

  Every well-formed value has a nonnegative length, well-formed elements at
  in-bounds indices, and one canonical sentinel at every out-of-bounds index.
  Canonicalizing the total-array tail is required for sound equality and
  congruence: without it, two SMT values could represent the same Lean array but
  remain distinguishable by equality or an uninterpreted function. -/
  partial def declareFiniteArray (elem : Expr) : TranslateM FiniteArrayEncoding := do
    let elem ← instantiateMVars elem
    checkSortClosed elem
    let key : StructuralKey := {
      tag := "finite-array", name := ``Array, typeExprs := #[elem]
    }
    if let some sortName ← TranslateM.structuralSymbol? key then
      checkSharedInstance sortName (← finiteArrayInstance elem) do
        return #[(← emitSort elem, ← componentOwner elem)]
      let some sentinel ← TranslateM.structuralSymbol? (finiteArraySentinelKey elem)
        | throwError "internal error: finite Array sort `{sortName}` has no sentinel"
      return ← finiteArrayEncodingNames sortName sentinel
    let sortName ← TranslateM.symbolForStructural key "Array"
    let sentinel ←
      TranslateM.symbolForStructural (finiteArraySentinelKey elem) s!"{sortName}_outside"
    let enc ← finiteArrayEncodingNames sortName sentinel
    markSortDeclared sortName
    let elemSort ← emitSort elem
    recordSharedDeclaration sortName (← finiteArrayInstance elem)
      #[(elemSort, ← componentOwner elem)]
    let intSort := SSort.app (.symb "Int") #[]
    let dataSort := SSort.app (.symb "Array") #[intSort, elemSort]
    TranslateM.emitCommand (.declDatatypes #[(sortName, 0, {
      ctors := #[{
        name := enc.ctor
        selDecls := #[(enc.lenSel, intSort), (enc.dataSel, dataSort)]
      }]
    })])
    if !(← declaredFun sentinel) then
      markFunDeclared sentinel
      TranslateM.emitCommand (.declFun sentinel #[] elemSort)
    -- Replay decodes the record through `FinArrayView`, with `outside` as the padding.
    if let some u := (← getLevel elem).dec then
      try
        let inst ← synthInstance (mkApp (mkConst ``Nonempty [.succ u]) elem)
        let view (n : Name) := mkApp (mkConst n [u]) elem
        TranslateM.recordSymbolExpr sortName (view ``FinArrayView)
        TranslateM.recordSymbolExpr enc.ctor (view ``FinArrayView.mk)
        TranslateM.recordSymbolExpr enc.lenSel (view ``FinArrayView.len)
        TranslateM.recordSymbolExpr enc.dataSel (view ``FinArrayView.data)
        TranslateM.recordSymbolExpr enc.sentinel (mkApp (view ``FinArrayView.outside) inst)
      catch _ => pure ()
    if ← declDatatypeWF sortName then
      let xName ← TranslateM.freshSymbol "a"
      let iName ← TranslateM.freshSymbol "i"
      let sort := SSort.app (.symb sortName) #[]
      let x := SMT.Term.const xName
      let i := SMT.Term.const iName
      let len := SMT.Term.app (.symb enc.lenSel) #[x]
      let data := SMT.Term.app (.symb enc.dataSel) #[x]
      let value := (smt| (select $data $i))
      let inside := (smt| (and (>= $i 0) (< $i $len)))
      let sentinel := SMT.Term.const enc.sentinel
      -- An empty element type forces length 0, so every index is outside.
      let pointwise ←
        if ← isEmptyType elem then
          pure (paddedEntry value (.lit (.bool false)) sentinel none)
        else
          pure (paddedEntry value inside sentinel (← wfCondition elem value))
      let lengthWF :=
        if ← isEmptyType elem then (smt| (= $len 0)) else (smt| (>= $len 0))
      let body := (smt| (and $lengthWF
        $(SMT.Term.forallE #[(iName, intSort)] pointwise)))
      let wf ← reserveWfSymbol sortName
      TranslateM.emitCommand (.defFun false wf #[(xName, sort)]
        (.app (.symb "Bool") #[]) body)
    return enc

  /-- The array encoding of total maps from `key` to `value` (`declareTotalMapGuard`), with
  the guards of these component types. -/
  partial def declareTotalMap (key value : Expr) : TranslateM TotalMapEncoding := do
    let keySort ← emitSort key
    let valueSort ← emitSort value
    -- A guard over a datatype still being declared would reference its undefined `wf`.
    -- The refusal makes `declareDatatype?` roll that datatype back to an opaque sort.
    let inProgress := (← get).datatypesInProgress
    if (sortSymbols keySort (sortSymbols valueSort {})).toList.any inProgress.contains then
      throwError (MessageData.tagged sortRefusalTag
        m!"crush: a total map from{indentExpr key}\nto{indentExpr value}\nis part of the \
          definition of its own component type.")
    declareTotalMapGuard keySort valueSort (totalMapComponentGuard key)
      (totalMapComponentGuard value)

  /-- The condition that an SMT key or value of a total map stands for a Lean one. -/
  partial def totalMapComponentGuard (ty : Expr) (t : SMT.Term) :
      TranslateM (Option SMT.Term) := do
    if ← isEmptyType ty then return some (.lit (.bool false))
    wfCondition ty t

  /-- The owner of a datatype field or array element of type `ty`; `none` for a proof. -/
  partial def componentOwner (ty : Expr) : TranslateM (Option EncodingOwner) := do
    if ← isProp ty then return none
    return some (← encodingOwner ty)

  /-- Record that `inst` declared the datatype or finite-array sort `name`, whose fields or
  element have the sorts and owners `components`. -/
  partial def recordSharedDeclaration (name : String) (inst : Expr)
      (components : Array (SSort × Option EncodingOwner)) : TranslateM Unit :=
    modify fun st => { st with
      sharedComponents := st.sharedComponents.insert name (inst, components)
      sharedInstances := st.sharedInstances.insert inst name }

  /-- Structural keys unfold reducible definitions, so instances written differently, such as
  `Box AsNat` and `Box AsInt` with `abbrev AsNat := Wrap` and `abbrev AsInt := Wrap`, can share
  one datatype or finite-array sort. Its selectors and guard read the components in the
  declaring instance's encoding, so refuse `inst` unless its components agree with it. -/
  partial def checkSharedInstance (name : String) (inst : Expr)
      (components : TranslateM (Array (SSort × Option EncodingOwner))) : TranslateM Unit := do
    -- Not recorded while still being declared; recursive uses repeat the same parameters.
    let some (declaring, expected) := (← get).sharedComponents[name]? | return
    let saved := (← get).sharedInstances
    if saved.contains inst then return
    -- Recursive fields mention `inst` again.
    modify fun st => { st with sharedInstances := st.sharedInstances.insert inst name }
    let restore := modify fun st => { st with sharedInstances := saved }
    let actual ← tryCatchRuntimeEx components fun e => do restore; throw e
    let agree ← if actual.size != expected.size then pure false else
      (actual.zip expected).allM fun ((s₁, o₁), (s₂, o₂)) => do
        if s₁ != s₂ then return false
        match o₁, o₂ with
        | some o₁, some o₂ => ownersAgree o₁ o₂
        | none, none => return true
        | _, _ => return false
    unless agree do
      restore
      throwError (encodingConflict
        m!"crush: the types{indentExpr inst}\nand{indentExpr declaring}\nshare the SMT sort \
          `{name}`, but encode their components differently.")

  /-- `checkSharedInstance` for the datatype `n` at `levels` and `typeArgs`, sort `name`. -/
  partial def checkSharedDatatype (name : String) (n : Name) (levels : List Level)
      (typeArgs : Array Expr) : TranslateM Unit :=
    checkSharedInstance name (mkAppN (mkConst n levels) typeArgs) do
      let mut components := #[]
      for ctorName in (← getConstInfoInduct n).ctors do
        let ctorTy ← instantiateCtorType ctorName levels typeArgs
        components := components ++ (← forallTelescopeReducing ctorTy fun args _ =>
          args.mapM fun a => do
            let ty ← inferType a
            return (← emitSort ty, ← componentOwner ty))
      return components

  /-- Declare a supported inductive as an SMT datatype (idempotent); return its
  sort symbol. One SMT constructor per Lean constructor, positional selectors.

  Two subtleties, both soundness-relevant:

  * Constructor and selector symbols are qualified by the datatype's SMT sort name
    (`ctorSymbol`/`selSymbol`) so distinct Lean types with same-named constructors
    (`mk`, `mk`) cannot collide in one script.

  * SMT datatypes are **freely generated over their field sorts**. A `Nat` field is
    encoded as `Int`, so the SMT type contains values with *negative* fields that
    have no Lean counterpart. Left unguarded this is unsound in the dangerous
    direction: the true hypothesis `∀ p : PN, p.x ≥ 0` becomes unsatisfiable, from
    which the solver derives `False`. We therefore emit a well-formedness predicate
    `wf_T` characterizing the image of the Lean type, and *guard every quantifier
    over `T`* with it (see `quantifier`/`guardSort`).

  * Datatype identity includes the head's **universe levels**. `T.{0}` and `T.{1}`
    are distinct Lean types, possibly of different cardinalities, so they get
    distinct SMT sorts, and constructor fields are read at those levels
    (`instantiateCtorType`). -/
  partial def declareDatatype (n : Name) (levels : List Level) (typeArgs : Array Expr := #[]) :
      TranslateM String := do
    let typeArgs ← typeArgs.mapM instantiateMVars
    typeArgs.forM checkSortClosed
    let levels ← levels.mapM instantiateLevelMVars
    -- Universe levels and type instantiations must distinguish sorts, constructors,
    -- and selectors. `exprs` normalizes the levels of the head constant.
    let memberKey (m : Name) : StructuralKey := datatypeKey m levels typeArgs
    if let some name ← TranslateM.structuralSymbol? (memberKey n) then
      checkSharedDatatype name n levels typeArgs
      return name
    -- Emit the complete Lean mutual block together: selectors and validity
    -- predicates can reference sibling sorts. Shared levels and parameters key each member.
    let iv ← getConstInfoInduct n
    -- Reserve sibling sorts before visiting fields so recursion reuses their names.
    let mut memberSorts : Array (Name × String) := #[]
    for m in iv.all do
      let mSort ← TranslateM.symbolForStructural (memberKey m) (nameHint m)
      -- Record the concrete type for replay and validity predicates.
      TranslateM.recordSymbolExpr mSort (mkAppN (mkConst m levels) typeArgs)
      markSortDeclared mSort
      memberSorts := memberSorts.push (m, mSort)
    for (_, mSort) in memberSorts do
      modify fun st => { st with datatypesInProgress := st.datatypesInProgress.insert mSort }
    let mut dtInfos : Array (String × Nat × DatatypeDecl) := #[]
    let mut memberWF : Array (String × Array (String × Array (String × Expr))) := #[]
    let mut memberComponents : Array (Name × String × Array (SSort × Option EncodingOwner)) := #[]
    for (m, mSort) in memberSorts do
      let miv ← getConstInfoInduct m
      let mut ctorDecls : Array CtorDecl := #[]
      -- Field descriptors for the wf axiom: per ctor, the selectors needing a guard.
      let mut wfParts : Array (String × Array (String × Expr)) := #[]
      let mut components : Array (SSort × Option EncodingOwner) := #[]
      for ctorName in miv.ctors do
        let ctorSym ← reserveCtorSymbol mSort ctorName
        -- Specialize fields at the datatype's levels and parameters before
        -- translating their sorts.
        let ctorTy ← instantiateCtorType ctorName levels typeArgs
        let (selDecls, guards, comps) ← forallTelescopeReducing ctorTy fun args _ => do
          let mut sels : Array (String × SSort) := #[]
          let mut gs : Array (String × Expr) := #[]
          let mut comps : Array (SSort × Option EncodingOwner) := #[]
          for i in [0:args.size] do
            let fieldTy ← inferType args[i]!
            let s ← emitSort fieldTy
            let selName ← reserveSelSymbol mSort ctorName i
            sels := sels.push (selName, s)
            comps := comps.push (s, ← componentOwner fieldTy)
            if (← needsWFGuard fieldTy) then
              gs := gs.push (selName, fieldTy)
          return (sels, gs, comps)
        ctorDecls := ctorDecls.push { name := ctorSym, selDecls }
        -- Replay decodes constructor and selector applications through the symbol table.
        TranslateM.recordSymbolExpr ctorSym (mkAppN (mkConst ctorName levels) typeArgs)
        for h : i in [0:selDecls.size] do
          if let some selector ← selectorFunction? m ctorName levels typeArgs i then
            TranslateM.recordSymbolExpr selDecls[i].1 selector
        wfParts := wfParts.push (ctorSym, guards)
        components := components ++ comps
      dtInfos := dtInfos.push (mSort, 0, { ctors := ctorDecls })
      memberWF := memberWF.push (mSort, wfParts)
      memberComponents := memberComponents.push (m, mSort, components)
    for (m, mSort, components) in memberComponents do
      recordSharedDeclaration mSort (mkAppN (mkConst m levels) typeArgs) components
    TranslateM.emitCommand (.declDatatypes dtInfos)
    -- Reserve predicates before defining the mutual block with define-funs-rec.
    -- Quantified recursive equations can make even unrelated ground queries unknown.
    let mut needDef : Array (String × Array (String × Array (String × Expr))) := #[]
    for (mSort, wfParts) in memberWF do
      if ← declDatatypeWF mSort then
        needDef := needDef.push (mSort, wfParts)
    let mut wfDefs : Array FunDef := #[]
    for (mSort, wfParts) in needDef do
      wfDefs := wfDefs.push (← datatypeWFDef mSort wfParts)
    unless wfDefs.isEmpty do
      TranslateM.emitCommand (.defFunsRec wfDefs)
    for (_, mSort) in memberSorts do
      modify fun st => { st with datatypesInProgress := st.datatypesInProgress.erase mSort }
    let some (_, nSort) := memberSorts.find? (·.1 == n)
      | throwError "crush: internal — `{n}` missing from its own mutual block"
    return nSort

  /-- `declareDatatype` under rollback. When a field sort is refused (a dependent
  field such as `Fin 5`), the state is restored, every member of the block is
  recorded as opaque for the rest of the query, and the result is `none`; the caller
  then uses an opaque sort, which carries a validity guard unless the type is known
  to be inhabited. A type already declared skips the check. The fallback is local: a
  structure with such a datatype as a field remains a datatype over the opaque sort. -/
  partial def declareDatatype? (n : Name) (levels : List Level) (typeArgs : Array Expr) :
      TranslateM (Option String) := do
    let typeArgs ← typeArgs.mapM instantiateMVars
    let levels ← levels.mapM instantiateLevelMVars
    let key := datatypeKey n levels typeArgs
    if let some name ← TranslateM.structuralSymbol? key then
      checkSharedDatatype name n levels typeArgs
      return some name
    if ← TranslateM.isOpaqueStructural key then return none
    let ty := mkAppN (mkConst n levels) typeArgs
    if let some name ←
        withRefusalRollback (withSortNesting ty (declareDatatype n levels typeArgs)) then
      return some name
    for m in (← getConstInfoInduct n).all do
      TranslateM.markOpaqueStructural (datatypeKey m levels typeArgs)
    return none

  /-- The SMT datatype for the type `ty`: its head, levels, parameters, and sort
  symbol, declared on first use. `none` when `ty` is not a supported datatype or its
  declaration was refused in this query. Every site that treats a type as a datatype
  goes through here, so within one query a type is either a datatype everywhere or
  opaque everywhere. -/
  partial def datatypeSort? (ty : Expr) :
      TranslateM (Option (Name × List Level × Array Expr × String)) := do
    let some (n, levels, typeArgs) ← supportedDatatypeType? ty | return none
    let some sortName ← declareDatatype? n levels typeArgs | return none
    return some (n, levels, typeArgs, sortName)

  /-- `datatypeSort?` for values of type `ty`, when their sort is that datatype, so its
  selectors and constructors apply. A handler may give `ty` another sort; then this is
  `none`, and no unused datatype is declared. -/
  partial def valueDatatypeSort? (ty : Expr) :
      TranslateM (Option (Name × List Level × Array Expr × String)) := do
    let ty ← instantiateMVars ty
    if (← finiteArrayElem? (← whnf ty)).isSome then return none
    let some claim ← claimedSort? ty | datatypeSort? ty
    -- Only a type sharing the built-in encoding of its own normal form uses its selectors.
    unless claim.owner == .builtin (← whnf ty) do return none
    let some (n, levels, typeArgs) ← supportedDatatypeType? ty | return none
    let some name ← TranslateM.structuralSymbol? (datatypeKey n levels typeArgs) | return none
    return if claim.sort == .app (.symb name) #[] then some (n, levels, typeArgs, name) else none

  /-- Whether values of `ty` occupy a *proper subset* of their SMT sort, so a
  quantifier over them needs a guard. True for `Nat` (encoded as `Int`) and for any
  datatype that transitively contains such a field.

  `visiting` holds the instantiated types already on the stack. Re-entering the
  same recursive type contributes nothing new. Distinct applications of the same
  constructor must still be traversed: `Int × (Nat × Nat)` needs the guards of its
  inner product even though the outer product has already been visited. -/
  partial def needsWFGuard (ty : Expr) (visiting : Std.HashSet Expr := {}) :
      TranslateM Bool := do
    let written ← instantiateMVars ty
    if let some claim ← claimedSort? written then
      match claim.encoding with
      | .full _ => return false
      | .sameAs other => return ← needsWFGuard other visiting
      | .totalMap key value _ => return (← declareTotalMap key value).wf?.isSome
    let ty ← whnf written
    if ty.isConstOf ``Nat then return true
    if let some elem ← finiteArrayElem? ty then
      return ← finiteArraySortSelected ty elem
    if let some shape ← arrowShape? ty then
      if (← TranslateM.getConfig).hoMode == .native then
        if ← shape.args.anyM (needsWFGuard · visiting) then return true
      else if ← knownNonemptyDefunctionalizedArrow ty shape then
        return false
      return ← needsWFGuard shape.res visiting
    let some (n, levels, typeArgs, _) ← datatypeSort? ty | do
      discard <| emitSort ty
      let key : StructuralKey := { tag := "opaque-sort", typeExprs := #[ty] }
      if (← TranslateM.structuralSymbol? key).isSome then
        return !(← knownNonemptyCarrier ty)
      return false
    if visiting.contains ty then return false
    let visiting := visiting.insert ty
    -- Inspect instantiated fields so Option Nat receives guards while Option Int does not.
    let iv ← getConstInfoInduct n
    iv.ctors.anyM fun ctorName => do
      let ctorTy ← instantiateCtorType ctorName levels typeArgs
      forallTelescopeReducing ctorTy fun args _ =>
        args.anyM fun a => do
          needsWFGuard (← inferType a) visiting

  /-- Reserve `wf_T` (returns whether it was newly reserved, i.e. still needs its
  definition). The `wf` predicate carves the Lean type's image out of its freely-generated
  SMT sort; its definition (`datatypeWFDef`) is stated in *selector* form,

  ```
  (define-fun-rec wf_T ((x T)) Bool
    (and (=> ((_ is C₁) x) ⟨guards on C₁'s fields of x⟩) …))
  ```

  which z3 handles far better than the constructor-applied form. When no field needs a
  guard the predicate is constantly `true`, so the quantifier guard costs nothing.

  Reservation and body construction are split so a mutual block can place all members in
  one `define-funs-rec` command — a member's body may reference a sibling's `wf`.
  `declareDatatype` drives the two in that order across the whole block. -/
  partial def declDatatypeWF (sortName : String) : TranslateM Bool := do
    let wf ← reserveWfSymbol sortName
    if let some sourceType := (← get).nameToExpr[sortName]? then
      recordValidityPredicate wf sourceType
    if ← declaredFun wf then return false
    markFunDeclared wf
    return true

  /-- Build one member of a mutually recursive well-formedness definition. -/
  partial def datatypeWFDef (sortName : String)
      (parts : Array (String × Array (String × Expr))) : TranslateM FunDef := do
    let wf ← reserveWfSymbol sortName
    let sort := SSort.app (.symb sortName) #[]
    let v ← TranslateM.freshSymbol "d"
    let x := SMT.Term.const v
    let mut conjuncts : Array SMT.Term := #[]
    for (ctorSym, guards) in parts do
      if guards.isEmpty then continue
      let mut fieldConds : Array SMT.Term := #[]
      for (selName, fieldTy) in guards do
        let selApp := SMT.Term.app (.symb selName) #[x]
        if let some c ← wfCondition fieldTy selApp then
          fieldConds := fieldConds.push c
      if fieldConds.isEmpty then continue
      let body := if fieldConds.size == 1 then fieldConds[0]!
                  else SMT.Term.symbApp "and" fieldConds
      let tester := testerApp ctorSym x
      conjuncts := conjuncts.push (smt| (=> $tester $body))
    let rhs :=
      if conjuncts.isEmpty then (smt| true)
      else if conjuncts.size == 1 then conjuncts[0]!
      else SMT.Term.symbApp "and" conjuncts
    return {
      name := wf
      args := #[(v, sort)]
      resSort := .app (.symb "Bool") #[]
      body := rhs
    }

  /-- The well-formedness condition on an SMT term of Lean type `ty`: `≥ 0` for
  `Nat`, `wf_T` for a guarded datatype, `none` when nothing is needed. A type a handler
  claims follows its `SortEncoding`, before any built-in encoding. -/
  partial def wfCondition (ty : Expr) (t : SMT.Term) : TranslateM (Option SMT.Term) := do
    let written ← instantiateMVars ty
    if let some claim ← claimedSort? written then
      match claim.encoding with
      | .full _ => return none
      | .sameAs other => return ← wfCondition other t
      | .totalMap key value _ =>
        return (← declareTotalMap key value).wf?.map fun wf => .app (.symb wf) #[t]
    let ty ← whnf written
    if ty.isConstOf ``Nat then
      return some (smt| (>= $t 0))
    if let some elem ← finiteArrayElem? ty then
      unless ← finiteArraySortSelected ty elem do return none
      let enc ← declareFiniteArray elem
      let wf ← reserveWfSymbol enc.sortName
      return some (.app (.symb wf) #[t])
    if let some shape ← arrowShape? ty then
      if (← TranslateM.getConfig).hoMode == .native then
        return ← nativeFunctionWF shape t
      if !(← needsWFGuard shape.res) then return none
      let (sort, _) ← declareArrowSort ty
      if ← knownNonemptyDefunctionalizedArrow ty shape then return none
      let .app (.symb sortName) _ := sort | return none
      let wf ← reserveWfSymbol sortName
      return some (.app (.symb wf) #[t])
    let some (_, _, _, sortName) ← datatypeSort? ty | do
      discard <| emitSort ty
      let key : StructuralKey := { tag := "opaque-sort", typeExprs := #[ty] }
      let some sortName ← TranslateM.structuralSymbol? key | return none
      if ← knownNonemptyCarrier ty then return none
      let wf ← reserveWfSymbol sortName
      return some (.app (.symb wf) #[t])
    if !(← needsWFGuard ty) then return none
    let wf ← reserveWfSymbol sortName
    return some (.app (.symb wf) #[t])

  /-- Translate a term, trying user handlers first.

  Dispatch order, and why: a quantifier-bound variable resolves to its SMT name
  first (it is never a declaration); then **user `@[crush_translate]` handlers**,
  so a user can override *any* built-in mapping for their own constant. The
  extensibility contract is that user handlers override built-ins for the same
  constant — there is no privileged built-in path — so the handlers must get first
  refusal. Only if no handler claims the term do the built-in higher-order and
  first-order structural paths run. The handler loop is skipped wholesale when none
  are registered (`hasTranslationHandlers`), so the common case pays a single
  array-empty check. -/
  partial def emitTerm (e : Expr) : TranslateM SMT.Term := do
    let e := (← instantiateMVars e).consumeMData
    -- Proofs are erased, never inhabitants of an SMT carrier. In particular a
    -- hypothetical proof of False must not generate an unconditional witness.
    if ← isProof e then
      throwError "crush: cannot translate a proof-valued term as an SMT value"
    -- A data-valued let used more than once becomes an SMT `let`, so nested lets stay
    -- linear instead of being zeta-expanded exponentially. Otherwise zeta-reduce (also
    -- in application-head position) before the let can become an opaque symbol and
    -- lose dependencies on enclosing binders.
    if let .letE name type value body _ := e.getAppFn.consumeMData then
      if e.getAppArgs.isEmpty then
        if let some t ← emitLetBinding? name type value body then
          return t
      return ← emitTerm (mkAppN (body.instantiate1 value) e.getAppArgs)
    -- A quantifier-bound variable renders as its SMT name, never a declaration.
    if let .fvar fid := e then
      if let some vname ← TranslateM.boundVar? fid then
        return .const vname
    let (fn, args) := getAppFnArgs' e
    if let some t ← registeredHandlers? e fn args then
      return t
    let logicalClassProjection ← isLogicalClassProjection fn
    -- Expose the selected instance for partial logical projections before HO
    -- encoding turns the remaining predicate into a function value.
    if logicalClassProjection && (← whnf (← inferType e)).isArrow then
      let reduced ← withTransparency .instances <| whnf e
      if reduced != e then
        return ← emitTerm reduced
    -- Proof irrelevance also covers proofs of function-shaped propositions.
    -- Handle their equality before the higher-order function encoder sees it.
    match_expr e with
    | Eq ty _ _ => if ← isProp ty then return (smt| true)
    | _ => pure ()
    if let some t ← hoTerm? e then
      return t
    match ← structural? e with
    | some t =>
      registerArgEncodings fn args
      return t
    | none =>
      if let some t ← ctorApp? fn args then
        registerArgEncodings fn args
        return t
      if let some t ← projApp? fn args then
        registerArgEncodings fn args
        return t
      -- Only intrinsically logical fields expose instance semantics; data
      -- projections merely instantiated at Bool do not qualify.
      if logicalClassProjection then
        let reduced ← withTransparency .instances <| whnf e
        if reduced != e then
          return ← emitTerm reduced
      if let .const head _ := fn then
        -- Unfold nullary value aliases only; definitions with arguments may be
        -- recursive or have dedicated lowerings.
        if args.isEmpty then
          if ← Lean.isReducible head then
            let reduced ← withReducible <| whnf e
            if reduced != e then
              return ← emitTerm reduced
          else if ← Lean.isImplicitReducible head then
            let reduced ← withTransparency .instances <| whnf e
            if reduced != e then
              return ← emitTerm reduced
      -- A primitive projection is the projection function applied to its structure,
      -- so both forms must reach the same selector or symbol.
      if let .proj structName idx structArg := fn then
        if let some t ← primitiveProjection? structName idx structArg args then
          return t
      defaultApp fn args

  /-- Registered handlers for `e = fn args`: general handlers retain first refusal over
  all built-in mappings, then lowerings for `fn`'s head, then result lowerings. -/
  partial def registeredHandlers? (e fn : Expr) (args : Array Expr) :
      TranslateM (Option SMT.Term) := do
    if ← hasTranslationHandlers then
      if let some t ← runHandlers (← getTranslationHandlers) fn args then
        registerHandledEncodings e fn args
        return some t
    if let .const head _ := fn then
      if ← hasLoweringsFor head then
        if let some t ← runHandlers (← getLoweringsFor head) fn args then
          registerHandledEncodings e fn args
          return some t
    -- Use immediate result heads or syntactic dependent codomains; aliases remain distinct.
    if ← hasResultLowerings then
      let ty ← inferType e
      if let some resultHead ← resultHead? ty then
        if ← hasResultLoweringsFor resultHead then
          if let some t ← runHandlers (← getResultLoweringsFor resultHead) fn args then
            registerHandledEncodings e fn args
            return some t
    return none

  /-- A handler's result is in the encoding of `e`'s own type, which consumers may read as a
  definitionally equal type: resolve it, and the encodings of its arguments. -/
  partial def registerHandledEncodings (e fn : Expr) (args : Array Expr) : TranslateM Unit := do
    registerArgEncodings fn args
    resolveEncoding (← inferType e)

  /-- An operation reads each argument in the encoding of the parameter type it expects.
  Where that type differs from the argument's own, resolve both, so conflicting encodings of
  types Lean passes values between are refused. -/
  partial def registerArgEncodings (fn : Expr) (args : Array Expr) : TranslateM Unit := do
    unless ← hasSortHandlers do return
    let mut fnTy ← inferType fn
    for arg in args do
      unless fnTy.isForall do fnTy ← whnf fnTy
      let .forallE _ dom body bi := fnTy | return
      fnTy := body.instantiate1 arg
      if bi.isInstImplicit then continue
      let dom ← instantiateMVars dom
      let argTy ← instantiateMVars (← inferType arg)
      if argTy == dom then continue
      resolveEncoding dom
      resolveEncoding argTy

  /-- Resolve the encoding of the type `ty` of a value: its handler claim, and the check of
  shared datatype and finite-array declarations. Only an encoding conflict propagates; a
  type crush cannot translate is left to the value's consumers, as before. -/
  partial def resolveEncoding (ty : Expr) : TranslateM Unit := do
    let ty ← instantiateMVars ty
    if (← get).resolvedEncodings.contains ty then return
    if ty.isSort || ty.hasLooseBVars || (← isProp ty) then return
    let saved ← Meta.saveState
    let previous ← get
    try
      discard <| emitSort ty
      modify fun st => { st with resolvedEncodings := st.resolvedEncodings.insert ty }
    catch e =>
      saved.restore
      set previous
      if isEncodingConflict e then throw e

  /-- The first of `handlers` to claim `fn args`. A handler that declines an argument
  mentioning an SMT `let` variable is retried with the values substituted, which is the
  term it would see under zeta-reduction; a subterm it translates that is still a `let`
  value translates as that variable. A result that needs a captured value is refused. -/
  partial def runHandlers (handlers : Array TranslationHandler) (fn : Expr)
      (args : Array Expr) : TranslateM (Option SMT.Term) := do
    -- Computed when a handler first declines.
    let mut retry? : Option LetRetry := none
    for h in handlers do
      if let some t ← claimWith h { fn, args, emitTerm, emitSort, declare := declareViaThunk }
      then return some t
      if retry?.isNone then
        let uncaptured? ← TranslateM.substituteLets? args fun _ v => !v.captured
        retry? := some {
          uncaptured?, vars := ← TranslateM.letVarsByValue
          captured := ← TranslateM.capturedLetsIn (uncaptured?.getD args) }
      let some retry := retry? | continue
      if let some expanded := retry.uncaptured? then
        let emitTerm (e : Expr) := emitTerm (TranslateM.collapseLets retry.vars e)
        let ctx := { fn, args := expanded, emitTerm, emitSort, declare := declareViaThunk }
        if let some t ← claimWith h ctx then return some t
      unless retry.captured.isEmpty do
        let needed? ← capturedNeeds h fn (retry.uncaptured?.getD args) retry.captured
        if let some needed := needed? then refuseCapturedLets needed
    return none

  /-- The captured `let` variables whose values `h` needs to claim `fn args`, if it claims
  it with all of `captured` substituted: one of them if it suffices alone, else all. A probe
  result is refused, so its subterms may translate as captured variables. -/
  partial def capturedNeeds (h : TranslationHandler) (fn : Expr) (args : Array Expr)
      (captured : Array FVarId) : TranslateM (Option (Array FVarId)) := do
    let vars ← TranslateM.letVarsByValue (captured := true)
    let emitTerm (e : Expr) := emitTerm (TranslateM.collapseLets vars e)
    let probe (pick : FVarId → LetValue → Bool) : TranslateM (Option (Array FVarId)) := do
      let some expanded ← TranslateM.substituteLets? args pick | return none
      let ctx := { fn, args := expanded, emitTerm, emitSort, declare := declareViaThunk }
      let (result, opened) ← TranslateM.trackingOpenedLets (h ctx)
      return result.map fun _ => opened
    let some opened ← probe fun _ v => v.captured | return none
    for id in captured do
      if let some alone ← probe fun other _ => other == id then return some (alone.push id)
    return some (captured ++ opened)

  /-- Translate `let x := value; body` as `(let ((x value)) body)` when `value` is data
  and `body` uses `x` more than once. The body is translated with `x` as an SMT-bound
  name, which is exactly substitution where `x` is used as a value; bit-vector
  lowerings read literal operands through `expandLets`. Where the value itself matters
  (`letVarAtTypeLevel`, or a handler in the body of a closure capturing `x` needs it),
  `none` makes the caller zeta-reduce. -/
  partial def emitLetBinding? (name : Name) (type value body : Expr) :
      TranslateM (Option SMT.Term) := do
    unless countLooseBVar0 body 2 ≥ 2 do return none
    if value.hasLooseBVars || type.hasLooseBVars then return none
    -- Substituting a literal is free.
    if isLiteralValue value then return none
    if ← isProp type then return none
    if ← isTypeArgument type then return none
    let typeWhnf ← whnf type
    if typeWhnf.isForall then return none
    if (← isClass? typeWhnf).isSome then return none
    if ← letVarAtTypeLevel body then return none
    let saved ← Meta.saveState
    let previous ← get
    let rollback : TranslateM Unit := do saved.restore; set previous
    let smtName ← TranslateM.freshSymbol "let"
    let expanded ← TranslateM.expandLets value
    let outerLets := (← get).letValues
    let attempt : Except (Exception × Bool) SMT.Term ← withLocalDeclD name type fun x => do
      try
        return .ok (← TranslateM.withLetValue x.fvarId! { value, expanded } <|
          TranslateM.withBoundVar x.fvarId! smtName (emitTerm (body.instantiate1 x)))
      catch ex =>
        -- A dependency the check missed: substitute `x`, unless the refusal also names an
        -- outer let, which then substitutes first.
        let retry := isBoundRefusalOf ex x.fvarId! &&
          !outerLets.keys.any (isBoundRefusalOf ex ·)
        return .error (ex, retry)
    match attempt with
    | .ok smtBody =>
      -- The value is translated only if a use survives lowering, so an erased value
      -- declares no symbols and asserts no facts.
      unless smtBody.mentions smtName do return some smtBody
      let smtValue? ← try some <$> emitTerm value catch _ => pure none
      let some smtValue := smtValue? | rollback; return none
      return some (.letE #[(smtName, smtValue)] smtBody)
    | .error (ex, retry) =>
      rollback
      if retry then return none
      throw ex

  /-- Higher-order forms: λ-abstractions, partial applications, applications whose
  head is a function *value*, and equations between function-typed terms. Returns
  `none` for fully-applied first-order constants and free function symbols, which
  the ordinary declaration path handles directly.

  This is the entry point for the encoding described in `HOEncoding.lean`, and the
  fix for the false-`unsat` that arose when a function-typed bound variable was
  declared as an unrelated `declare-fun`. -/
  partial def hoTerm? (e : Expr) : TranslateM (Option SMT.Term) := do
    let mode := (← TranslateM.getConfig).hoMode
    if e.isLambda then
      -- Dependent function values lack a fixed ArrowShape. Defer them instead
      -- of allocating a nondependent function sort.
      if (← arrowShape? (← inferType e)).isSome then
        if mode == .native then
          return some (← emitNativeLambda e)
        return some (← emitClosure e)
      return none
    -- Materialize residual function values before later applications can
    -- become unrelated first-order symbols.
    if (← whnf (← inferType e)).isArrow then
      return some (← emitFunValue e)
    -- Apply quantified function values through their recorded app symbol,
    -- never through a fresh declaration detached from the binder.
    let fn := e.getAppFn
    let args := e.getAppArgs
    if let .fvar fid := fn then
      if let some appSym ← TranslateM.funVar? fid then
        if args.isEmpty then
          if let some vname ← TranslateM.boundVar? fid then
            return some (.const vname)
          return none
        let some vname ← TranslateM.boundVar? fid | return none
        -- Defunctionalized app consumes the full flattened telescope. Represent
        -- partial applications as closures of the residual arrow type; native
        -- application can remain partial.
        if mode != .native then
          if let some shape ← arrowShape? (← whnf (← fid.getType)) then
            if args.size < shape.args.size then
              return some (← emitFunValue e)
        let sargs ← args.mapM emitTerm
        if mode == .native then
          return some (.app (.symb vname) sargs)
        return some (.app (.symb appSym) (#[.const vname] ++ sargs))
    -- Apply computed function heads as values, preserving their identity
    -- instead of declaring a first-order symbol for the head syntax.
    unless args.isEmpty do
      unless fn.isConst || fn.isFVar do
        if let some shape ← arrowShape? (← inferType fn) then
          if args.size == shape.args.size then
            let sfn ← emitFunValue fn
            let sargs ← args.mapM emitTerm
            if mode == .native then
              -- SMT-LIB application syntax requires an identifier in head position.
              -- A local `let` gives an arbitrary function value such a name.
              let name ← TranslateM.freshSymbol "hof"
              return some (.letE #[(name, sfn)] (.app (.symb name) sargs))
            let (_, appSym) ← declareArrowSort (← inferType fn)
            return some (.app (.symb appSym) (#[sfn] ++ sargs))
    -- Function equality compares encoded values and requires extensionality.
    match_expr e with
    | Eq ty a b =>
      if (← whnf ty).isArrow then
        -- Native equality supplies extensionality; defunctionalization must assert it.
        if mode != .native then
          emitExtensionality ty
        return some (smt| (= $(← emitFunValue a) $(← emitFunValue b)))
      return none
    | _ => return none

  /-- One shared padding value per native codomain, used only outside the
  corresponding Lean argument domain. It need not be a Lean inhabitant. -/
  partial def nativeOutsideValue (ty : Expr) : TranslateM SMT.Term := do
    let key : StructuralKey := { tag := "native-outside", typeExprs := #[ty] }
    let name ← TranslateM.symbolForStructural key "outside"
    unless ← declaredFun name do
      let sort ← emitSort ty
      markFunDeclared name
      TranslateM.emitCommand (.declFun name #[] sort)
    return .const name

  /-- A native function must produce valid results at valid arguments and agree
  with the canonical extension outside its Lean domain. This predicate restricts
  quantified functions as well as function-valued results and datatype fields. -/
  partial def nativeFunctionWF (shape : ArrowShape) (t : SMT.Term) :
      TranslateM (Option SMT.Term) := do
    let f ← TranslateM.freshSymbol "wf_fn"
    let mut binders : Array (String × SSort) := #[]
    for ty in shape.args do
      binders := binders.push (← TranslateM.freshSymbol "wf_arg", ← emitSort ty)
    let value := SMT.Term.app (.symb f) (binders.map fun b => SMT.Term.const b.1)
    let result ← wfCondition shape.res value
    let domain ← binderGuard (binders.map (·.1)) shape.args
    let condition ← match domain, result with
      | none, none => return none
      | none, some valid => pure valid
      | some domain, result =>
        let outside ← nativeOutsideValue shape.res
        let canonical := (smt| (=> (not $domain) (= $value $outside)))
        match result with
        | none => pure canonical
        | some valid => pure (smt| (and (=> $domain $valid) $canonical))
    return some (.letE #[(f, t)] (.forallE binders condition))

  /-- A native higher-order `lambda` term, for HO-capable backends. -/
  partial def emitNativeLambda (lam : Expr) : TranslateM SMT.Term := do
    let lamTy ← whnf (← inferType lam)
    let some shape ← arrowShape? lamTy
      | throwError "crush: internal — native lambda of non-arrow type {lamTy}"
    let (binders, body) ← emitLambdaBody lam shape
    -- Native equality compares the entire SMT domain. Equal Lean functions
    -- therefore need the same extension at negative Nats and other padding.
    let body ← match ← binderGuard (binders.map (·.1)) shape.args with
      | none => pure body
      | some valid =>
        let outside ← nativeOutsideValue shape.res
        pure (smt| (ite $valid $body $outside))
    return .lam binders body

  /-- Translate a term of function type as an `Fn`-sorted *value* (not as a symbol
  applied to arguments). A λ becomes its closure; a first-order function constant
  becomes a closure wrapping it, so that `f = g` compares `Fn` values. -/
  partial def emitFunValue (e : Expr) : TranslateM SMT.Term := do
    let e ← instantiateMVars e
    let mode := (← TranslateM.getConfig).hoMode
    if e.isLambda then
      return ← if mode == .native then emitNativeLambda e else emitClosure e
    if let .fvar fid := e then
      if let some vname ← TranslateM.boundVar? fid then
        return .const vname
    -- Translate function-valued conditionals directly to avoid repeatedly
    -- eta-expanding the same head while constructing its closure equation.
    match_expr e with
    | ite _ c _ a b =>
      return (smt| (ite $(← emitTerm c) $(← emitFunValue a) $(← emitFunValue b)))
    | cond _ c a b =>
      return (smt| (ite $(← emitTerm c) $(← emitFunValue a) $(← emitFunValue b)))
    | _ => pure ()
    -- Reduce syntactic lets without unfolding arbitrary function definitions.
    if e.isLet then
      let reduced ← whnf e
      if reduced != e then return ← emitFunValue reduced
    -- Keep projections as arrow-sort values so later app calls preserve their identity.
    if e.isProj then
      return ← defaultApp e #[]
    -- Eta-expand named functions into closures or native lambdas.
    let ty ← whnf (← inferType e)
    let some shape ← arrowShape? ty | return ← emitTerm e
    let etaLam ← mkLambdaFVars' shape.args e
    if mode == .native then emitNativeLambda etaLam else emitClosure etaLam

  /-- η-expand `f` to `fun x₁ … xₙ => f x₁ … xₙ` over the given argument types. -/
  partial def mkLambdaFVars' (argTys : Array Expr) (f : Expr) : TranslateM Expr := do
    let rec go (i : Nat) (acc : Array Expr) : TranslateM Expr := do
      if i ≥ argTys.size then
        Meta.mkLambdaFVars acc (mkAppN f acc)
      else
        withLocalDeclD (Name.mkSimple s!"eta{i}") argTys[i]! fun x =>
          go (i + 1) (acc.push x)
    go 0 #[]

  /-- If `fn` is a projection of a supported (possibly parametric) datatype,
  translate `fn s` to the SMT selector `<ctor>_sel<i> s`. The datatype instantiation
  is read off the structure argument's type, so `(p : Int × Int).1` selects from the
  monomorphized `Prod Int Int` sort. -/
  partial def projApp? (fn : Expr) (args : Array Expr) : TranslateM (Option SMT.Term) := do
    let .const pn _ := fn | return none
    let some info ← getProjectionFnInfo? pn | return none
    let some structArg := args[info.numParams]? | return none
    let some (n, _, _, sortName) ← valueDatatypeSort? (← inferType structArg) | return none
    unless n == (← getConstInfoCtor info.ctorName).induct do return none
    let sel ← reserveSelSymbol sortName info.ctorName info.i
    let extraArgs := args.extract (info.numParams + 1) args.size
    let sarg ← emitTerm structArg
    let sextra ← extraArgs.mapM emitTerm
    return some (.app (.symb sel) (#[sarg] ++ sextra))

  /-- Translate `.proj S i s` (applied to `args`) as the projection function of field
  `i`: through its registered handlers, `projApp?`, or `defaultApp`. It does not
  re-enter `emitTerm`, which could fold the application back into a primitive
  projection. -/
  partial def primitiveProjection? (structName : Name) (idx : Nat) (structArg : Expr)
      (args : Array Expr) : TranslateM (Option SMT.Term) := do
    let env ← getEnv
    unless isStructure env structName do return none
    let some field := (getStructureFields env structName)[idx]? | return none
    let some _ := getProjFnForField? env structName field | return none
    let projected := mkAppN (← mkProjection structArg field) args
    let fn := projected.getAppFn
    let args := projected.getAppArgs
    if let some t ← registeredHandlers? projected fn args then return some t
    if let some t ← projApp? fn args then return some t
    return some (← defaultApp fn args)

  /-- If `fn` is a constructor of a supported (possibly parametric) datatype,
  translate the application to the corresponding SMT constructor symbol applied to
  the *value* args (type parameters are dropped — they select the instantiation, not
  a field). The datatype is declared at that instantiation first. -/
  partial def ctorApp? (fn : Expr) (args : Array Expr) : TranslateM (Option SMT.Term) := do
    let .const cn _ := fn | return none
    let env ← getEnv
    let some (.ctorInfo ci) := env.find? cn | return none
    let some (n, _, _, sortName) ← valueDatatypeSort? (← inferType (mkAppN fn args))
      | return none
    unless n == ci.induct do return none
    let valueArgs := args.extract ci.numParams args.size
    let sargs ← valueArgs.mapM emitTerm
    let ctor ← reserveCtorSymbol sortName cn
    return some (.app (.symb ctor) sargs)

  /-- Recognize the built-in logical/arithmetic structure. Returns `none` to let
  handlers / the default path take over. -/
  partial def structural? (e : Expr) : TranslateM (Option SMT.Term) := do
    match e with
    | .const ``True _  => return some (smt| true)
    | .const ``False _ => return some (smt| false)
    | .const ``Bool.true _  => return some (smt| true)
    | .const ``Bool.false _ => return some (smt| false)
    | .lit (.strVal s) => return some (.lit (.str s))
    | _ =>
    -- Built-in operator semantics require the fixed canonical dictionary.
    -- Custom instances fall through to uninterpreted translation.
    if ← isNonCanonicalOverload e then return none
    match e with
    | _ =>
    -- Bit-vectors dispatch by type; String operations use DefaultLowerings.
    match ← bitvecTerm? e with
    | some t => return some t
    | none =>
    -- Only Nat and Int use SMT integer operators. Other carriers must remain
    -- uninterpreted even when their overloaded dictionaries are canonical.
    if let some carriers := integerOverloadCarriers? e then
      unless ← isHomogeneousIntegerCarrier carriers do return none
    match_expr e with
    | OfNat.ofNat _ _ _ =>
      -- Only Nat and Int use integer literals. Other OfNat values may reduce
      -- to datatype constructors; reduce those without unfolding theory numerals.
      let ty ← whnf (← inferType e)
      if ty.isConstOf ``Nat || ty.isConstOf ``Int then
        return (← getNatLit? e).map (.lit <| .num ·)
      else
        let e' ← whnf e
        if e' == e then return none else return some (← emitTerm e')
    | Neg.neg _ _ a =>
      return some (smt| (- $(← emitTerm a)))
    | HDiv.hDiv _ _ _ _ a b =>
      if ← abstractsNonlinear a b then return none
      -- Match Lean's zero-divisor value rather than leaving SMT division underspecified.
      return some (intDivGuard "div" (← emitTerm a) (← emitTerm b))
    | HMod.hMod _ _ _ _ a b =>
      if ← abstractsNonlinear a b then return none
      return some (intDivGuard "mod" (← emitTerm a) (← emitTerm b))
    | _ =>
    match_expr e with
    | And a b => return some (smt| (and $(← emitTerm a) $(← emitTerm b)))
    | Or a b  => return some (smt| (or $(← emitTerm a) $(← emitTerm b)))
    | Not a   => return some (smt| (not $(← emitTerm a)))
    -- Bool functions share SMT operators with Prop connectives but have distinct Lean heads.
    | not a   => return some (smt| (not $(← emitTerm a)))
    | and a b => return some (smt| (and $(← emitTerm a) $(← emitTerm b)))
    | or a b  => return some (smt| (or $(← emitTerm a) $(← emitTerm b)))
    | xor a b => return some (smt| (xor $(← emitTerm a) $(← emitTerm b)))
    | bne carrier inst a b =>
      unless ← hasLawfulBEq carrier inst do return none
      return some (smt| (not (= $(← emitTerm a) $(← emitTerm b))))
    | BEq.beq carrier inst a b =>
      unless ← hasLawfulBEq carrier inst do return none
      return some (smt| (= $(← emitTerm a) $(← emitTerm b)))
    | Iff a b => return some (smt| (= $(← emitTerm a) $(← emitTerm b)))
    | Eq _ a b => return some (smt| (= $(← emitTerm a) $(← emitTerm b)))
    | Ne _ a b => return some (smt| (not (= $(← emitTerm a) $(← emitTerm b))))
    | HAdd.hAdd _ _ _ _ a b => return some (smt| (+ $(← emitTerm a) $(← emitTerm b)))
    | HMul.hMul _ _ _ _ a b =>
      if ← abstractsNonlinear a b then return none
      return some (smt| (* $(← emitTerm a) $(← emitTerm b)))
    | HSub.hSub _ _ _ _ a b =>
      -- Nat subtraction truncates at zero; plain SMT subtraction would admit negatives.
      let sa ← emitTerm a
      let sb ← emitTerm b
      if (← isNatTyped e) then
        return some (smt| (ite (>= $sa $sb) (- $sa $sb) 0))
      else
        return some (smt| (- $sa $sb))
    -- Expand min/max after validating the carrier and overloaded dictionary.
    | max _ _ a b =>
      let sa ← emitTerm a; let sb ← emitTerm b
      return some (smt| (ite (>= $sa $sb) $sa $sb))
    | min _ _ a b =>
      let sa ← emitTerm a; let sb ← emitTerm b
      return some (smt| (ite (<= $sa $sb) $sa $sb))
    | Nat.succ a => return some (smt| (+ $(← emitTerm a) 1))
    -- Only canonical casts into Nat or Int are identities in this encoding.
    -- Other dictionaries remain uninterpreted, without any injectivity assumption.
    | Nat.cast target inst a =>
      let target ← whnf target
      let expected ←
        if target.isConstOf ``Int then pure (mkConst ``instNatCastInt)
        else if target.isConstOf ``Nat then pure (mkConst ``instNatCastNat)
        else return none
      unless ← isDefEqRigid inst expected do return none
      return some (← emitTerm a)
    | LE.le _ _ a b => return some (smt| (<= $(← emitTerm a) $(← emitTerm b)))
    | LT.lt _ _ a b => return some (smt| (< $(← emitTerm a) $(← emitTerm b)))
    | GE.ge _ _ a b => return some (smt| (>= $(← emitTerm a) $(← emitTerm b)))
    | GT.gt _ _ a b => return some (smt| (> $(← emitTerm a) $(← emitTerm b)))
    | ite _ c _ a b =>
      return some (smt| (ite $(← emitTerm c) $(← emitTerm a) $(← emitTerm b)))
    | dite _ c _ a b =>
      -- Proof binders are not runtime inputs. Translate each branch under its
      -- hypothesis and use the actual proposition to select the branch.
      let yes ← withLocalDeclD `hp c fun hp => emitTerm ((mkApp a hp).headBeta)
      let no ← withLocalDeclD `hnp (mkNot c) fun hnp => emitTerm ((mkApp b hnp).headBeta)
      return some (smt| (ite $(← emitTerm c) $yes $no))
    | cond _ b t e =>
      return some (smt| (ite $(← emitTerm b) $(← emitTerm t) $(← emitTerm e)))
    | _ =>
      -- An arrow from a type that is not a proposition is a quantifier whose variable is
      -- not used: it goes on to the quantifier case below.
      if e.isArrow then
        if let some t ← tryImplication e then return some t
      match e with
      | .forallE _ ty body _ =>
        if (← isProp ty) then
          -- A proof binder denotes implication. Open it with a real local so dependent
          -- uses remain closed; defaultApp erases proof arguments with its result guard.
          let a ← emitTerm ty
          if body.hasLooseBVar 0 then
            let b ← withLocalDeclD `hp ty fun hp => emitTerm (body.instantiate1 hp)
            return some (smt| (=> $a $b))
          let b ← emitTerm body
          return some (smt| (=> $a $b))
        else
          quantifier true ty body
      | .app (.app (.const ``Exists us) ty) pred =>
        let pred := pred.consumeMData
        let .lam _ ty body _ := pred
          | -- An eta-reduced predicate `Exists p` quantifies like `∃ x, p x`.
            return some (← emitTerm (mkApp2 (mkConst ``Exists us) ty
              (.lam `x ty (mkApp pred (.bvar 0)) .default)))
        if ← isProp ty then
          -- A proof exists exactly when its proposition holds. Proof irrelevance
          -- permits a fresh proof local when the predicate mentions its witness.
          let a ← emitTerm ty
          let b ← withLocalDeclD `hp ty fun hp => emitTerm (body.instantiate1 hp)
          return some (smt| (and $a $b))
        quantifier false ty body
      | .lit (.natVal n) => return some (.lit (.num n))
      | _ => return none

  /-- Bit-vector operations, dispatched on the *type* of the operands (the
  overloaded `HAdd`/`HDiv`/… classes are shared with `Int`, so the arithmetic
  recognizers must run after this one).

  Only statically-known widths are translated; a symbolic `BitVec w` has no SMT
  sort. Every case below was checked against both Lean and z3; the guarded
  divisions are the ones where the two genuinely disagree. -/
  partial def bitvecTerm? (e : Expr) : TranslateM (Option SMT.Term) := do
    -- Conversions and numerals carry their own width; other operators use operand types.
    match_expr e with
    | BitVec.ofNat w n =>
      let some wv ← natOperand? w | return none
      match ← natOperand? n with
      | some nv => return some (bvLit wv nv)
      | none =>
        -- int2bv preserves symbolic dependence and wraps modulo 2^w like BitVec.ofNat.
        return some (.app (.indexed "int2bv" #[.inr wv]) #[← emitTerm n])
    | OfNat.ofNat ty n _ =>
      unless ← hasExpectedOfNatInstance e do return none
      -- OfNat is shared with integer types, so inspect its carrier before emitting a literal.
      let some wv ← bvWidthOfType? ty | return none
      let some nv ← natOperand? n | return none
      return some (bvLit wv nv)
    | _ =>
    -- Width of the result type, or (for predicates) of the first explicit operand.
    let args := e.getAppArgs
    let some w ← (do
      match ← bvWidthOfType? (← inferType e) with
      | some w => return some w
      | none =>
        for a in args do
          if let some w ← bvWidthOf? a then return some w
        return none) | return none
    let bin (op : String) (a b : Expr) : TranslateM (Option SMT.Term) := do
      return some (.symbApp op #[← emitTerm a, ← emitTerm b])
    match_expr e with
    | HAdd.hAdd _ _ _ _ a b => bin "bvadd" a b
    | HSub.hSub _ _ _ _ a b => bin "bvsub" a b
    | HMul.hMul _ _ _ _ a b => bin "bvmul" a b
    | HAnd.hAnd _ _ _ _ a b => bin "bvand" a b
    | HOr.hOr _ _ _ _ a b   => bin "bvor" a b
    | HXor.hXor _ _ _ _ a b => bin "bvxor" a b
    | Complement.complement _ _ a => return some (smt| (bvnot $(← emitTerm a)))
    | Neg.neg _ _ a => return some (smt| (bvneg $(← emitTerm a)))
    -- Unsigned division needs a zero-divisor guard: Lean returns zero while
    -- bvudiv returns all ones. Unsigned remainder already agrees at zero.
    | HDiv.hDiv _ _ _ _ a b => return some (bvDivGuard "bvudiv" w (← emitTerm a) (← emitTerm b))
    | HMod.hMod _ _ _ _ a b => bin "bvurem" a b
    -- Recognize named BitVec operations as well as their overloaded forms.
    | BitVec.add _ a b => bin "bvadd" a b
    | BitVec.sub _ a b => bin "bvsub" a b
    | BitVec.mul _ a b => bin "bvmul" a b
    | BitVec.neg _ a => return some (smt| (bvneg $(← emitTerm a)))
    | BitVec.not _ a => return some (smt| (bvnot $(← emitTerm a)))
    | BitVec.and _ a b => bin "bvand" a b
    | BitVec.or _ a b  => bin "bvor" a b
    | BitVec.xor _ a b => bin "bvxor" a b
    | BitVec.udiv _ a b => return some (bvDivGuard "bvudiv" w (← emitTerm a) (← emitTerm b))
    | BitVec.umod _ a b => bin "bvurem" a b
    | BitVec.sdiv _ a b => return some (bvDivGuard "bvsdiv" w (← emitTerm a) (← emitTerm b))
    | BitVec.srem _ a b => bin "bvsrem" a b
    | BitVec.smod _ a b => bin "bvsmod" a b
    -- BitVec order is unsigned, matching bvult and bvule.
    | LT.lt _ _ a b => bin "bvult" a b
    | LE.le _ _ a b => bin "bvule" a b
    | GT.gt _ _ a b => bin "bvugt" a b
    | GE.ge _ _ a b => bin "bvuge" a b
    | BitVec.ult _ a b => bin "bvult" a b
    | BitVec.ule _ a b => bin "bvule" a b
    | BitVec.slt _ a b => bin "bvslt" a b
    | BitVec.sle _ a b => bin "bvsle" a b
    -- SMT requires equal operand widths; shiftOp preserves and saturates the full amount.
    | HShiftLeft.hShiftLeft _ _ _ _ a b => shiftOp "bvshl" w a b
    | HShiftRight.hShiftRight _ _ _ _ a b => shiftOp "bvlshr" w a b
    | BitVec.sshiftRight _ a b => shiftOp "bvashr" w a b
    | BitVec.sshiftRight' _ _ a b => shiftOp "bvashr" w a b
    | BitVec.shiftLeft _ a b => shiftOp "bvshl" w a b
    | BitVec.ushiftRight _ a b => shiftOp "bvlshr" w a b
    -- SMT rotation amounts are literal indices; both semantics reduce them modulo width.
    | BitVec.rotateLeft _ a b => rotateOp "rotate_left" a b
    | BitVec.rotateRight _ a b => rotateOp "rotate_right" a b
    | BitVec.setWidth _ target x =>
      let some tv ← natOperand? target | return none
      let some xw ← bvWidthOf? x | return none
      return some (bvResize false xw tv (← emitTerm x))
    | BitVec.zeroExtend _ target x =>
      -- zeroExtend is a distinct declaration with the same unsigned resize as setWidth.
      let some tv ← natOperand? target | return none
      let some xw ← bvWidthOf? x | return none
      return some (bvResize false xw tv (← emitTerm x))
    | BitVec.signExtend _ target x =>
      let some tv ← natOperand? target | return none
      let some xw ← bvWidthOf? x | return none
      return some (bvResize true xw tv (← emitTerm x))
    | BitVec.extractLsb _ hi lo x =>
      -- Convert inclusive bounds to a slice length. Empty slices have no SMT
      -- extract representation and remain uninterpreted.
      let some hv ← natOperand? hi | return none
      let some lv ← natOperand? lo | return none
      let some xw ← bvWidthOf? x | return none
      if hv < lv then return none
      let len := hv + 1 - lv
      let sx ← emitTerm x
      if lv ≥ xw then return some (bvLit len 0)
      let avail := xw - lv
      let sliced := bvExtract (min (lv + len) xw - 1) lv sx
      return some (if len ≤ avail then sliced else bvExtend false (len - avail) sliced)
    | BitVec.extractLsb' _ start len x =>
      let some sv ← natOperand? start | return none
      let some lv ← natOperand? len | return none
      let some xw ← bvWidthOf? x | return none
      if lv == 0 then return none
      let sx ← emitTerm x
      -- Lean's `extractLsb'` zero-pads when `start + len` exceeds the width.
      if sv ≥ xw then return some (bvLit lv 0)
      let avail := xw - sv
      let sliced := bvExtract (min (sv + lv) xw - 1) sv sx
      return some (if lv ≤ avail then sliced else bvExtend false (lv - avail) sliced)
    | HAppend.hAppend _ _ _ _ a b =>
      -- Both append and SMT concat put the first operand in the high bits.
      return some (smt| (concat $(← emitTerm a) $(← emitTerm b)))
    -- toNat is unsigned, toInt is signed two's-complement, and ofInt wraps.
    | BitVec.toNat _ a => return some (smt| (bv2nat $(← emitTerm a)))
    | BitVec.toInt _ a => return some (smt| (sbv_to_int $(← emitTerm a)))
    | BitVec.ofInt width i =>
      let some wv ← natOperand? width | return none
      return some (.app (.indexed "int2bv" #[.inr wv]) #[← emitTerm i])
    | _ => return none

  /-- A rotation. SMT-LIB encodes the amount as an identifier *index*
  (`((_ rotate_left k) x)`), so a symbolic amount cannot be expressed and is
  refused rather than mistranslated. -/
  partial def rotateOp (op : String) (a b : Expr) : TranslateM (Option SMT.Term) := do
    let some amt ← natOperand? b | return none
    return some (.app (.indexed op #[.inr amt]) #[← emitTerm a])

  /-- A shift, coercing a `Nat` shift amount to a same-width bit-vector literal as
  SMT-LIB requires. A symbolic `Nat` amount cannot be coerced and is refused. -/
  partial def shiftOp (op : String) (w : Nat) (a b : Expr) : TranslateM (Option SMT.Term) := do
    let sa ← emitTerm a
    if let some bw ← bvWidthOf? b then
      let sb ← emitTerm b
      let shifted := SMT.Term.symbApp op #[sa, bvResize false bw w sb]
      if bw > w then
        -- Truncating a wide amount would wrap, e.g. 256#16 to 0#8. Compare
        -- the full amount first; shifting by the width gives zero or sign-fill.
        let saturated := SMT.Term.symbApp op #[sa, bvLit w w]
        return some (smt| (ite (bvuge $sb $(bvLit bw w)) $saturated $shifted))
      return some shifted
    if (← whnf (← inferType b)).isConstOf ``Nat then
      let some bv ← natOperand? b | return none
      -- Saturate at the width: both Lean and SMT yield 0 (or sign-fill) there, and
      -- the literal must fit in `w` bits to be representable.
      return some (.symbApp op #[sa, bvLit w (min bv w)])
    return none

  /-- `p → q` where `p : Prop`.

  The domain must itself be a *proposition*. A non-dependent arrow whose domain is a
  `Type` — `Empty → False`, say — is a function type, not an implication: its SMT
  image is a function sort, and treating the domain as an antecedent emits a
  non-`Bool` argument to `=>`. Falls through to the quantifier path, which handles
  the uninhabited domain (there, correctly, by refusing). -/
  partial def tryImplication (e : Expr) : TranslateM (Option SMT.Term) := do
    match e with
    | .forallE _ ty body _ =>
      if body.hasLooseBVar 0 then return none
      unless (← isProp ty) do return none
      return some (smt| (=> $(← emitTerm ty) $(← emitTerm body)))
    | _ => return none

  /-- Translate `∀ (x : ty), body` / `∃ (x : ty), body` over a non-Prop sort.
  A fresh SMT-bound variable is introduced; a `Nat` domain gets a `≥ 0` guard.
  The SMT quantifier uses the *named* binder form (not de Bruijn), so we register
  the introduced fvar → name mapping and reference it directly. -/
  partial def quantifier (isForall : Bool) (ty body : Expr) : TranslateM (Option SMT.Term) := do
    let sort ← emitSort ty
    let vname ← TranslateM.freshSymbol "q"
    -- Open the binder with a real local tied to its SMT name. Function locals
    -- also need a funVar mapping so applications cannot detach from the quantifier.
    let inner ← withLocalDeclD (Name.mkSimple vname) ty fun x => do
      let k := emitTerm (body.instantiate1 x)
      if (← whnf ty).isArrow then
        -- Native function locals need no app symbol, but still need the funVar marker.
        let appSym ←
          if (← TranslateM.getConfig).hoMode == .native then pure vname
          else pure (← declareArrowSort ty).2
        TranslateM.withBoundVar x.fvarId! vname
          (TranslateM.withFunVar x.fvarId! appSym k)
      else
        TranslateM.withBoundVar x.fvarId! vname k
    let guarded ← guardSort isForall ty vname inner
    if isForall then
      return some (.forallE #[(vname, sort)] guarded)
    else
      return some (.existsE #[(vname, sort)] guarded)

  /-- Restrict a quantifier to the well-formed subset of its SMT sort.

  Needed whenever the Lean type embeds into a strictly larger SMT sort: `Nat` into
  `Int`, and any datatype with a `Nat` field into its freely-generated SMT datatype.
  `∀` becomes `wf x ⇒ body`, `∃` becomes `wf x ∧ body`. Without this the solver may
  reason about phantom values (negative `Nat`s) and derive `False` from true
  hypotheses. -/
  partial def guardSort (isForall : Bool) (ty : Expr) (vname : String) (body : SMT.Term) :
      TranslateM SMT.Term := do
    match ← wfCondition ty (.const vname) with
    | none => return body
    | some cond =>
      if isForall then return (smt| (=> $cond $body))
      else return (smt| (and $cond $body))

  /-- Uninterpreted-function fallback: declare the head, translate the args.

  If the head's result type is `Nat`, we additionally emit its non-negativity
  well-formedness constraint (`emitNatWF`) so the `Int` encoding cannot assign it
  a negative value — closing the soundness hole for `Nat`-valued atoms/functions
  (a bare `n : Nat` free variable, `f : α → Nat`, etc.). -/
  partial def defaultApp (fn : Expr) (args : Array Expr) : TranslateM SMT.Term := do
    -- Partition signature parameters from SMT value arguments before declaring the symbol.
    let partition ← partitionDefaultAppArgs fn args
    -- Every SMT binder dependency must be an explicit argument of this symbol.
    -- A dependency hidden in the head or an erased type/instance would
    -- collapse distinct binder instantiations into a single SMT constant.
    let checkClosed (term : Expr) : TranslateM Unit :=
      refuseBoundDependency term
        "crush: cannot erase a bound-variable dependency in an uninterpreted application:"
    checkClosed fn
    for i in [:args.size] do
      unless partition.valuePositions.contains i || (← isProof args[i]!) do
        checkClosed args[i]!
    let valueArgs := partition.values
    let appExpr := mkAppN fn args
    -- Preserve aliases for `emitSort`: a user sort handler may intentionally target a
    -- `def`-defined type. Structural keys normalize type components separately.
    let resTy ← instantiateMVars (← inferType appExpr)
    -- Key the full instantiated signature, including erased instances: polymorphic
    -- projections may otherwise reuse a declaration with incompatible function sorts.
    let instanceKeys ← partition.instances.mapM fun instanceArg => do
      let instanceArg ← instantiateMVars instanceArg
      Meta.withTransparency .instances <| Meta.reduceAll instanceArg
    let argTypes ← valueArgs.mapM fun a => do instantiateMVars (← inferType a)
    -- Structural keys reduce abbreviations, but a handler may encode an abbreviation
    -- differently, so the SMT signature is part of the identity.
    let argSorts ← argTypes.mapM emitSort
    let resSort ← emitSort resTy
    let key : StructuralKey := {
      tag := s!"function-signature:{partition.types.size}:{instanceKeys.size}:{argTypes.size}:\
        {argSorts.map toString}:{resSort}"
      exprs := #[fn] ++ instanceKeys
      typeExprs := partition.types ++ argTypes ++ #[resTy] }
    let hint ← headHint fn
    let name ← TranslateM.symbolForStructural key hint
    if let some head := fn.constName? then
      modify fun s => { s with uninterpretedHeads := s.uninterpretedHeads.insert head }
      -- The instance says which operation a class method is (`List.instAppend` for `++`).
      for instanceArg in partition.instances do
        for c in (← instantiateMVars instanceArg).getUsedConstants do
          modify fun s => { s with uninterpretedHeads := s.uninterpretedHeads.insert c }
    unless (← get).nameToExpr.contains name do
      TranslateM.recordSymbolExpr name
        (← defaultReplayHead fn args partition.valuePositions)
    if !(← declaredFun name) then
      TranslateM.emitCommand (.declFun name argSorts resSort)
      markFunDeclared name
      -- Erasing a proof argument can enlarge the domain of a partial Lean
      -- function, and a head or erased argument over an opened hypothesis exists only
      -- where that hypothesis holds. Extending either to a possibly empty result
      -- carrier is not sound. Until its preconditions are carried by the function
      -- signature, refuse this case instead of asserting an unconditional result
      -- inhabitant.
      unless ← knownNonemptyCarrier resTy do
        let erased := #[fn] ++ partition.types ++ partition.instances
        if (← args.anyM fun a => isProof a) ||
            (← erased.anyM fun e => return !(← openedLocals e).2.isEmpty) then
          throwError "crush: cannot translate a possibly empty result type after erasing proof arguments: {resTy}"
      emitResultWF name argSorts argTypes resTy
    -- Function arguments must inhabit their arrow sort; eta-expand named functions
    -- instead of passing first-order symbols where function values are expected.
    let sargs ← valueArgs.mapM fun a => do
      if ← isFunctionType (← inferType a) then emitFunValue a else emitTerm a
    return .app (.symb name) sargs

  /-- Constrain an uninterpreted symbol's *result* to the well-formed subset of its
  sort — the `Nat`-valued case (`f : α → Nat` is never negative) generalized to any
  guarded type. Nullary symbols get a bare assertion; higher arity a quantified one
  over fresh variables. Emitted once, at declaration time. -/
  partial def emitResultWF (name : String) (argSorts : Array SSort)
      (argTypes : Array Expr) (resTy : Expr) :
      TranslateM Unit := do
    if argSorts.isEmpty then
      if let some c ← wfCondition resTy (.const name) then
        TranslateM.emitCommand (.assert c)
      return
    let mut binders : Array (String × SSort) := #[]
    let mut appArgs : Array SMT.Term := #[]
    for s in argSorts do
      let v ← TranslateM.freshSymbol "w"
      binders := binders.push (v, s)
      appArgs := appArgs.push (.const v)
    if let some c ← wfCondition resTy (.app (.symb name) appArgs) then
      let c ←
        match ← binderGuard (binders.map (·.1)) argTypes with
        | none => pure c
        | some guard => pure (smt| (=> $guard $c))
      TranslateM.emitCommand (.assert (.forallE binders c))

  partial def headHint (fn : Expr) : TranslateM String := do
    match fn with
    | .const n _ => return nameHint n
    | .fvar fid => return nameHint (← fid.getUserName)
    | _ => return "f"
end

/-- What a lowering for `lookup` needs to read a map of type `ty` as an SMT array: the key
and value sorts, the key guard and the padding. `none` unless `ty` uses a total-map
encoding whose lookup is definitionally equal to `lookup`. A lowering must keep every map
it builds valid: a valid value at each Lean key and the padding at every other key. -/
structure TotalMapView where
  keySort : SSort
  valueSort : SSort
  /-- The condition that an SMT key stands for a Lean key, when some do not. -/
  keyGuard : SMT.Term → TranslateM (Option SMT.Term)
  pad? : Option SMT.Term

/-- The `TotalMapView` of `ty` for `lookup`, if any. -/
def totalMapEncoding? (ty lookup : Expr) : TranslateM (Option TotalMapView) := do
  let some claim ← claimedSort? ty | return none
  let some (key, value, claimed) := claim.totalMap? | return none
  unless ← withNewMCtxDepth (withTransparency .all (isDefEq claimed lookup)) do
    return none
  let enc ← declareTotalMap key value
  return some {
    keySort := enc.keySort, valueSort := enc.valueSort
    keyGuard := totalMapComponentGuard key
    pad? := enc.pad?.map .const }

end Crush

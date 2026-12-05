import Lean
import Crush.Solver.KernelCheck
import Crush.Translation.FiniteArrayView

/-!
# Structural assumption bridge

A certificate assumption decodes to the source fact's own structure, binder for binder and
connective for connective. The two differ only where the encoding shows: a `Nat` binder is
an `Int` binder with a guard, a validity predicate leaves `True →`, a Boolean atom reads
`a ↔ True`, and leaves carry casts. `bridgeStructurally?` proves `source ↔ target` by
walking both at once, so the cost follows the structure and a tactic only ever sees a leaf.
-/

namespace Crush.Replay
open Lean Meta Elab Tactic

initialize registerTraceClass `crush.replay.bridge

private theorem iffTrueRight {a b : Prop} (h : a ↔ b) : a ↔ (b ↔ True) :=
  ⟨fun ha => ⟨fun _ => trivial, fun _ => h.mp ha⟩, fun hb => h.mpr (hb.mpr trivial)⟩

private theorem trueImpRight {a b : Prop} (h : a ↔ b) : a ↔ (True → b) :=
  ⟨fun ha _ => h.mp ha, fun hb => h.mpr (hb trivial)⟩

/-- A hypothesis its conclusion mentions, as the bound proof of `a[i]'h`, against an
implication that does not: the conclusions are related under the hypothesis. -/
private theorem impCongrDep {a a' : Prop} {b : a → Prop} {b' : Prop}
    (ha : a ↔ a') (hb : ∀ h : a, b h ↔ b') : (∀ h : a, b h) ↔ (a' → b') :=
  ⟨fun f h' => (hb (ha.mpr h')).mp (f (ha.mpr h')), fun g h => (hb h).mpr (g (ha.mp h))⟩

private theorem natForall {p : Nat → Prop} {q : Int → Prop}
    (h : ∀ n : Nat, p n ↔ q (Int.ofNat n)) : (∀ n, p n) ↔ ∀ x : Int, x ≥ 0 → q x :=
  ⟨fun hp x hx => by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx
      exact (h n).mp (hp n),
    fun hq n => (h n).mpr (hq (Int.ofNat n) (Int.natCast_nonneg n))⟩

private theorem natExists {p : Nat → Prop} {q : Int → Prop}
    (h : ∀ n : Nat, p n ↔ q (Int.ofNat n)) : (∃ n, p n) ↔ ∃ x : Int, x ≥ 0 ∧ q x :=
  ⟨fun ⟨n, hn⟩ => ⟨Int.ofNat n, Int.natCast_nonneg n, (h n).mp hn⟩,
    fun ⟨x, hx, hq⟩ => by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hx
      exact ⟨n, (h n).mpr hq⟩⟩

/-- Heartbeats for one leaf. -/
private def leafBeats : Nat := 2000000

/-- `e` with `(Int.ofNat n).toNat` read as `n`, which it is by definition. -/
private def readCasts (e : Expr) : Expr :=
  e.replace fun sub =>
    if sub.isAppOfArity ``Int.toNat 1 && sub.appArg!.isAppOfArity ``Int.ofNat 1 then
      some sub.appArg!.appArg!
    else none

/-- `x = y` against `Int.ofNat x = Int.ofNat y`, by injectivity of the cast. -/
private def castLeaf? (source target : Expr) : MetaM (Option Expr) := do
  let some (_, x, y) := source.eq? | return none
  let some (_, castX, castY) := target.eq? | return none
  unless castX.isAppOfArity ``Int.ofNat 1 && castY.isAppOfArity ``Int.ofNat 1 do return none
  let same ← withReducible do
    return (← isDefEq x castX.appArg!) && (← isDefEq y castY.appArg!)
  unless same do return none
  let injective := mkApp2 (mkConst ``Int.ofNat.injEq) castX.appArg! castY.appArg!
  let proof ← mkAppM ``Iff.symm #[← mkAppM ``iff_of_eq #[injective]]
  mkExpectedTypeHint proof (mkApp2 (mkConst ``Iff) source target)

/-- Operators a leaf is read through: arithmetic, casts, relations and connectives. An
application of anything else is an atom to `omega`. -/
private def isOperator (fn : Expr) : Bool :=
  match fn.constName? with
  | some name =>
    [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``Neg.neg, ``Int.ofNat,
     ``Int.toNat, ``Nat.cast, ``OfNat.ofNat, ``ite, ``Eq, ``Ne, ``LE.le, ``LT.lt, ``GE.ge,
     ``GT.gt, ``Not, ``And, ``Or, ``Iff, ``Dvd.dvd].contains name
  | none => false

/-- The atoms of `e`, outermost first; terms under binders are not looked at. -/
private partial def atoms (e : Expr) (found : Array Expr := #[]) : Array Expr :=
  match e with
  | .mdata _ inner => atoms inner found
  | .app .. =>
    let fn := e.getAppFn
    if isOperator fn then e.getAppArgs.foldl (fun found arg => atoms arg found) found
    else if (fn.isConst || fn.isFVar) && !e.hasLooseBVars && !found.contains e then found.push e
    else found
  | _ => found

private theorem subGuard (a b : Int) : (if a ≥ b then a - b else 0) = ((a - b).toNat : Int) := by
  split <;> omega

private theorem divGuard (a b : Int) : (if b = 0 then 0 else a / b) = a / b := by
  split <;> simp_all

private theorem modGuard (a b : Int) : (if b = 0 then a else a % b) = a % b := by
  split <;> simp_all

/-- The encoding's arithmetic read back as the `Nat` arithmetic it encodes: the guards of
truncated subtraction and of division come off, and casts move out, so `↑a / ↑b` is
`↑(a / b)` and `(↑a).toNat` is `a`. One pass settles a comparison of a `Nat` term with its
integer reading, where `omega` reasons about every division and guard on both sides. The
guards go first: the second step writes their `0` as a cast. -/
private def pullCasts : CoreM (TSyntax `tactic) :=
  `(tactic|
    ((first | simp only [subGuard, divGuard, modGuard] | skip);
     simp only [← Nat.ToInt.natCast_ofNat, Int.toNat_sub, ← Int.natCast_add,
      ← Int.natCast_mul, ← Int.natCast_ediv, ← Int.natCast_emod, Int.toNat_natCast,
      Int.ofNat_lt, Int.ofNat_le, Int.ofNat_inj, Nat.zero_le, true_implies]))

/-- Whether two terms read the same once casts between `Nat` and `Int` are dropped: the
same arithmetic over the same atoms. -/
private partial def sameReading (left right : Expr) : Bool :=
  let left := uncast left
  let right := uncast right
  if left == right then true
  else if left.isAppOfArity ``OfNat.ofNat 3 && right.isAppOfArity ``OfNat.ofNat 3 then
    left.getArg! 1 == right.getArg! 1
  else
    let args := left.getAppArgs
    let rightArgs := right.getAppArgs
    -- A binary operator's operands are its last two arguments.
    isOperator left.getAppFn && left.getAppFn.constName? == right.getAppFn.constName? &&
      args.size == 6 && rightArgs.size == 6 &&
      sameReading args[4]! rightArgs[4]! && sameReading args[5]! rightArgs[5]!
where
  uncast (e : Expr) : Expr :=
    if e.isAppOfArity ``Int.ofNat 1 || e.isAppOfArity ``Int.toNat 1 ||
        e.isAppOfArity ``Nat.cast 3 then uncast e.appArg!
    else if e.isAppOfArity ``ite 5 then
      -- A guarded operation reads as the operation: `if a ≥ b then a - b else 0`, and
      -- `if b = 0 then 0 else a / b`.
      let positive := e.getArg! 3
      let negative := e.getArg! 4
      if positive.isAppOf ``HSub.hSub then uncast positive
      else if negative.isAppOf ``HDiv.hDiv || negative.isAppOf ``HMod.hMod then uncast negative
      else e
    else e

/-- `left = right` for `Nat` or `Int` terms, by linear arithmetic over the variables of the
two terms alone. -/
private def arithmeticEquation? (left right : Expr) : TacticM (Option Expr) := do
  let closed ← closeTarget (← mkEq left right)
  let goal ← withLCtx {} {} do mkFreshExprMVar closed.type
  let pull ← pullCasts
  let remaining ← observing? <| Tactic.run (← goal.mvarId!.intros).2 <| evalTactic (← `(tactic|
    ((try simp only [Int.ofNat_eq_natCast]); first | (($pull:tactic); done) | omega)))
  unless remaining == some [] do return none
  return some (mkAppN (← instantiateMVars goal) closed.args)

/-- `left = right` for two applications of one function whose arguments are equal: the same
term, equal in turn, or equal by arithmetic. The encoding writes `n - 1` as
`(if ↑n ≥ 1 then ↑n - 1 else 0).toNat`, so a function applied to it reads differently on
the two sides. -/
private partial def sameTerm? (left right : Expr) (fuel : Nat := 4) : TacticM (Option Expr) := do
  if left == right then return some (← mkEqRefl left)
  let type ← whnfR (← inferType left)
  unless ← withReducible (isDefEq type (← inferType right)) do return none
  let fn := left.getAppFn
  let leftArgs := left.getAppArgs
  let rightArgs := right.getAppArgs
  if fuel > 0 && !leftArgs.isEmpty && !isOperator fn && fn == right.getAppFn &&
      leftArgs.size == rightArgs.size then
    let mut proof ← mkEqRefl left
    for i in [:leftArgs.size] do
      if leftArgs[i]! == rightArgs[i]! then continue
      let some argument ← sameTerm? leftArgs[i]! rightArgs[i]! (fuel - 1) | return none
      -- One argument at a time, under the application with the arguments before it replaced.
      let replaced ← observing? <| withLocalDeclD `x (← inferType leftArgs[i]!) fun x => do
        mkCongrArg (← mkLambdaFVars #[x] <| mkAppN fn <|
          rightArgs.extract 0 i ++ #[x] ++ leftArgs.extract (i + 1) leftArgs.size) argument
      let some replaced := replaced | return none
      proof ← mkEqTrans proof replaced
    return some proof
  if type.isConstOf ``Nat || type.isConstOf ``Int then return ← arithmeticEquation? left right
  return none

/-- `target` with each atom the source does not have replaced by a source atom equal to it,
and a proof that the result equals `target`. -/
private def alignAtoms? (source target : Expr) : TacticM (Option (Expr × Expr)) := do
  let sourceAtoms := atoms source
  let mut aligned := target
  let mut equation ← mkEqRefl target
  let mut changed := false
  for atom in atoms target do
    if sourceAtoms.contains atom then continue
    let candidates := sourceAtoms.filter fun candidate =>
      candidate.getAppFn == atom.getAppFn && candidate.getAppNumArgs == atom.getAppNumArgs
    let reads (candidate : Expr) : Bool :=
      (candidate.getAppArgs.zip atom.getAppArgs).all fun (left, right) => sameReading left right
    -- The candidate that reads the same without its casts is tried first.
    for candidate in candidates.filter reads ++ candidates.filter (!reads ·) do
      let some proof ← sameTerm? candidate atom | continue
      -- `motive candidate` is the new reading and `motive atom` the one before it.
      let motive ← withLocalDeclD `x (← inferType atom) fun x => do
        mkLambdaFVars #[x] (aligned.replace fun sub => if sub == atom then some x else none)
      let some step ← observing? (mkCongrArg motive proof) | continue
      aligned := aligned.replace fun sub => if sub == atom then some candidate else none
      equation ← mkEqTrans step equation
      changed := true
      break
  return if changed then some (aligned, equation) else none

/-- A leaf: the two sides agree by definition, or a decision procedure relates them. The
procedure first sees the leaf's own variables only, since in the goal's context it reads
every hypothesis; a leaf that needs one of them, such as an index bound, is retried there.
Reading the encoding back is tried before anything searches. -/
private def leaf (source target : Expr) : TacticM (Option Expr) := do
  let saved ← saveState
  -- Each stage runs on its own `leafBeats`, so one that fails leaves the next its budget.
  let within (attempt : TacticM (Option Expr)) : TacticM (Option Expr) := do
    let ctx ← readThe Core.Context
    let now ← IO.getNumHeartbeats
    let budget :=
      if ctx.maxHeartbeats == 0 then leafBeats
      else min leafBeats (ctx.maxHeartbeats - (now - ctx.initHeartbeats))
    tryCatchRuntimeEx
      (withTheReader Core.Context ({ · with maxHeartbeats := max 1 budget, initHeartbeats := now }) do
        let result ← attempt
        if result.isNone then saved.restore
        return result)
      fun error => do
        saved.restore
        trace[crush.replay.bridge] "stopped ({error.toMessageData}): {source} ↔ {target}"
        return none
  let pull ← pullCasts
  -- A decoded array is a view: its length and reads are folded back into the array's own
  -- before the two sides are compared, on the leaf alone, so no hypothesis rewrites a read
  -- halfway through.
  let foldViews ← `(tactic|
    ((first | ($pull:tactic) | skip);
     (try simp only [← FinArrayView.getElem!_eq, ← FinArrayView.getElem!_eq_nat,
        ← FinArrayView.getElem!_eq_natCast, ← FinArrayView.set!_eq_nat,
        ← FinArrayView.push_eq_nat, ← FinArrayView.replicate_eq, FinArrayView.ofArray_len,
        Int.ofNat_lt, Int.ofNat_le, Int.ofNat_inj, Int.toNat_natCast, ite_true, ite_false,
        FinArrayView.ite_getElem!, FinArrayView.ite_getElem!_natCast,
        FinArrayView.mk_store_eq_set!, FinArrayView.ite_set!, FinArrayView.toArray_ofArray,
        ← Int.natCast_add]);
     -- A read with a bound proof, `a[i]'h`, is the plain read; so is the view's, by `h`.
     (try simp only [FinArrayView.data_eq_getElem!, FinArrayView.store_push_eq_getElem!,
        ← getElem!_pos, gt_iff_lt, ge_iff_le, *])))
  -- `search := false` only reads the encoding back; `true` also decides and searches.
  let relate (goal : MVarId) (search : Bool) : TacticM Bool := do
    let views := (← goal.getType).find? (·.isAppOf ``FinArrayView.ofArray) |>.isSome
    let fold ← if views then pure foldViews else `(tactic| skip)
    let finish ←
      if search then `(tactic| first
        | done
        | (($pull:tactic); done)
        | (constructor <;> intro h <;> omega)
        | (simp only [Int.natCast_inj, Int.natCast_lt, Int.natCast_le, Int.natCast_add,
            Int.natCast_mul, Int.toNat_natCast, iff_true, eq_iff_iff]; done)
        | grind)
      else `(tactic| first | done | (($pull:tactic); done) | fail)
    let closedBy ← observing? <| Tactic.run goal <| evalTactic (← `(tactic|
      ((try simp only [Int.ofNat_eq_natCast]); $fold; $finish)))
    return closedBy == some []
  let alone (target : Expr) (search : Bool) : TacticM (Option Expr) := do
    let closed ← closeTarget (mkApp2 (mkConst ``Iff) source target)
    let goal ← withLCtx {} {} do mkFreshExprMVar closed.type
    if ← relate (← goal.mvarId!.intros).2 search then
      return some (mkAppN (← instantiateMVars goal) closed.args)
    return none
  -- `source ↔ target` by definition, by the cast, or read back.
  let read (target : Expr) : TacticM (Option Expr) := do
    let statement := mkApp2 (mkConst ``Iff) source target
    if ← withReducible (isDefEq source target) then
      return some (← mkExpectedTypeHint (mkApp (mkConst ``Iff.refl) source) statement)
    if let some proof ← castLeaf? source target then return some proof
    alone target (search := false)
  let decide (target : Expr) : TacticM (Option Expr) := do
    let statement := mkApp2 (mkConst ``Iff) source target
    -- Unfolding definitions to compare the two sides gets a tenth of the budget: on
    -- recursive functions applied to different arguments it does not end.
    let now ← IO.getNumHeartbeats
    let unfolded ← tryCatchRuntimeEx
      (withTheReader Core.Context
          ({ · with maxHeartbeats := leafBeats / 10, initHeartbeats := now }) do
        isDefEq source target)
      fun _ => do saved.restore; pure false
    if unfolded then
      return some (← mkExpectedTypeHint (mkApp (mkConst ``Iff.refl) source) statement)
    if let some proof ← alone target (search := true) then return some proof
    let inContext ← mkFreshExprMVar statement
    if ← relate inContext.mvarId! (search := true) then return some (← instantiateMVars inContext)
    return none
  if let some proof ← within (read target) then return some proof
  let aligned ← within do
    let some (aligned, equation) ← alignAtoms? source target | return none
    let some proof ← decide aligned | return none
    return some (← mkAppM ``Iff.trans #[proof, ← mkAppM ``Iff.of_eq #[equation]])
  if aligned.isSome then return aligned
  if let some proof ← within (decide target) then return some proof
  trace[crush.replay.bridge] "unrelated: {source} ↔ {target}"
  return none

/-- A proof of `source ↔ target`. -/
private partial def equivalent (source target : Expr) : TacticM (Option Expr) := do
  let source := source.consumeMData.headBeta
  let target := target.consumeMData.headBeta
  if source == target then return some (mkApp (mkConst ``Iff.refl) source)
  -- What only the encoding adds: `b ↔ True` for a Boolean atom, `True → b` for validity.
  if let some (inner, right) := target.iff? then
    if right.isConstOf ``True && source.iff?.isNone then
      let some proof ← equivalent source inner | return none
      return some (mkApp3 (mkConst ``iffTrueRight) source inner proof)
  if let .forallE _ domain body _ := target then
    let sourceGuarded := match source with
      | .forallE _ sourceDomain _ _ => sourceDomain.isConstOf ``True
      | _ => false
    if domain.isConstOf ``True && !body.hasLooseBVars && !sourceGuarded then
      let some proof ← equivalent source body | return none
      return some (mkApp3 (mkConst ``trueImpRight) source body proof)
  match source, target with
  | .forallE name domain body info, .forallE _ targetDomain targetBody _ =>
    if !body.hasLooseBVars && !targetBody.hasLooseBVars && (← isProp domain) then
      let some left ← equivalent domain targetDomain | return none
      let some right ← equivalent body targetBody | return none
      return ← observing? (mkAppM ``imp_congr #[left, right])
    if !targetBody.hasLooseBVars && (← isProp domain) && (← isProp targetDomain) then
      let some left ← equivalent domain targetDomain | return none
      return ← withLocalDecl name info domain fun hypothesis => do
        let some right ← equivalent (body.instantiate1 hypothesis) targetBody | return none
        observing? (mkAppM ``impCongrDep #[left, ← mkLambdaFVars #[hypothesis] right])
    if (← isProp domain) || (← isProp targetDomain) then return ← leaf source target
    if (← whnfR domain).isConstOf ``Nat && (← whnfR targetDomain).isConstOf ``Int then
      return ← underNat name info body targetBody ``natForall fun guarded =>
        match guarded with
        -- The guard's own binder is not referred to.
        | .forallE _ _ inner _ => some (inner.lowerLooseBVars 1 1)
        | _ => none
    unless ← isDefEq domain targetDomain do return ← leaf source target
    withLocalDecl name info domain fun x => do
      let some proof ← equivalent (body.instantiate1 x) (targetBody.instantiate1 x)
        | return none
      observing? (mkAppM ``forall_congr' #[← mkLambdaFVars #[x] proof])
  | _, _ =>
    match source.getAppFnArgs, target.getAppFnArgs with
    | (``Not, #[a]), (``Not, #[b]) =>
      let some proof ← equivalent a b | return none
      observing? (mkAppM ``not_congr #[proof])
    | (``And, #[a, b]), (``And, #[c, d]) => binary ``and_congr a b c d
    | (``Or, #[a, b]), (``Or, #[c, d]) => binary ``or_congr a b c d
    | (``Iff, #[a, b]), (``Iff, #[c, d]) => binary ``iff_congr a b c d
    | (``Exists, #[domain, .lam name _ body info]), (``Exists, #[targetDomain, .lam _ _ targetBody _]) =>
      if (← whnfR domain).isConstOf ``Nat && (← whnfR targetDomain).isConstOf ``Int then
        return ← underNat name info body targetBody ``natExists fun guarded =>
          match guarded.getAppFnArgs with
          | (``And, #[_, inner]) => some inner
          | _ => none
      unless ← isDefEq domain targetDomain do return ← leaf source target
      withLocalDecl name info domain fun x => do
        let some proof ← equivalent (body.instantiate1 x) (targetBody.instantiate1 x)
          | return none
        observing? (mkAppM ``exists_congr #[← mkLambdaFVars #[x] proof])
    | _, _ => leaf source target
where
  binary (congruence : Name) (a b c d : Expr) : TacticM (Option Expr) := do
    let some left ← equivalent a c | return none
    let some right ← equivalent b d | return none
    observing? (mkAppM congruence #[left, right])
  /-- A `Nat` binder against an `Int` binder whose body is guarded by `x ≥ 0`; `unguard`
  takes the guard off the target's body. -/
  underNat (name : Name) (info : BinderInfo) (body targetBody : Expr) (lemma : Name)
      (unguard : Expr → Option Expr) : TacticM (Option Expr) := do
    let some inner := unguard targetBody
      | trace[crush.replay.bridge] "no guard on the integer binder: {targetBody}"
        return none
    let predicate := Expr.lam name (mkConst ``Int) inner info
    withLocalDecl name info (mkConst ``Nat) fun n => do
      let cast := mkApp (mkConst ``Int.ofNat) n
      let some proof ← equivalent (body.instantiate1 n) (readCasts (inner.instantiate1 cast))
        | return none
      let sourcePredicate ← mkLambdaFVars #[n] (body.instantiate1 n)
      let hypothesis ← mkLambdaFVars #[n] proof
      observing? (mkAppOptM lemma #[some sourcePredicate, some predicate, some hypothesis])

/-- A proof of `source ↔ target`, when the two share their logical structure. -/
def equivalentStructurally? (source target : Expr) : TacticM (Option Expr) := do
  let some equivalence ← equivalent source target | return none
  -- The equivalences are assembled by hand: check the whole before it is used.
  try
    Meta.check equivalence
    return some equivalence
  catch error =>
    trace[crush.replay.bridge] "ill-typed equivalence: {error.toMessageData}"
    return none

/-- A proof of `target` from `proof : source`, when the two share their logical structure. -/
def bridgeStructurally? (proof source target : Expr) : TacticM (Option Expr) := do
  let some equivalence ← equivalentStructurally? source target | return none
  return some (mkApp4 (mkConst ``Iff.mp) source target equivalence proof)

end Crush.Replay

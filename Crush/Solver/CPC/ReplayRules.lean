import Crush.Solver.Replay.ReplayRules
import Crush.Solver.CPC.Term
import Crush.Solver.Replay.Bridge
import Crush.Translation.FiniteArrayView

/-! CPC inference handlers. Shared theory handlers explicitly register for both
formats; these rules use CPC's native inference names. -/

namespace Crush.CPC
universe u
open Lean Meta Elab Tactic Crush

-- table4:begin cpc quantifiers lemma skolemization-lemmas
/-- The number of leading quantified variables of `type`: binders that are not hypotheses. -/
private partial def quantifierCount (type : Expr) (count : Nat := 0) : MetaM Nat := do
  let .forallE _ domain body _ ← whnfR type | return count
  -- Typing a domain that mentions an earlier variable would throw; it ends the count.
  if domain.hasLooseBVars then return count
  if ← isProp domain then return count
  quantifierCount body (count + 1)

private theorem notForallAtCounterexample {α : Sort u} (inst : Nonempty α)
    (predicate : α → Prop) (h : ¬∀ x, predicate x) :
    ¬predicate (@Classical.epsilon α inst fun x => ¬predicate x) := by
  classical
  exact Classical.epsilon_spec (Classical.not_forall.mp h)
-- table4:end skolemization-lemmas

-- table4:begin cpc quantifiers handler skolemize
/-- `skolemize`: from `¬∀ x₁ … xₙ, F`, the body at cvc5's witnesses. The witnesses are
read off the conclusion, so the two large statements are compared once and the choice
terms are the decoder's own; each must then be the choice below the ones before it. -/
@[crush_replay_rule CPC "skolemize"]
private def replaySkolemization : ReplayRuleHandler := fun ctx => do
  let #[premise] := ctx.premises | return none
  let some source := premise.clause.not? | return none
  let some target := ctx.target.not? | return none
  let count := (← quantifierCount source) - (← quantifierCount target)
  let mut body := source
  let mut witnesses := #[]
  for _ in [:count] do
    let .forallE _ type inner _ := body | return none
    let witness ← mkFreshExprMVar type
    witnesses := witnesses.push witness
    body := inner.instantiate1 witness
  unless count > 0 && (← isDefEqGuarded body target) do return none
  let mut proof := premise.proof
  let mut quantified := source
  for witness in witnesses do
    let .forallE name type inner info := quantified | return none
    let level ← getLevel type
    let inhabited ← mkFreshExprMVar (mkApp (mkConst ``Nonempty [level]) type)
    let choice := mkApp3 (mkConst ``Classical.epsilon [level]) type inhabited
      (Expr.lam name type (mkNot inner) info)
    unless ← isDefEqGuarded witness choice do return none
    -- A variable the body does not mention leaves the choice of proof open.
    if (← instantiateMVars inhabited).isMVar then
      let some evidence ←
          observing? (mkAppM ``Crush.Replay.nonempty_of_not_forall #[proof])
        | return none
      unless ← isDefEqGuarded inhabited evidence do return none
    proof := mkApp4 (mkConst ``notForallAtCounterexample [level]) type
      (← instantiateMVars inhabited) (Expr.lam name type inner info) proof
    quantified := inner.instantiate1 (← instantiateMVars witness)
  return some (← instantiateMVars proof)
-- table4:end skolemize

-- table4:begin cpc logic handler transport-and-scope
/-- `eq_resolve`: `Q` from `P` and `P = Q` (or `P ↔ Q`), by transport. -/
@[crush_replay_rule CPC "eq_resolve"]
private def replayEqResolve : ReplayRuleHandler := fun ctx => do
  let #[source, equation] := ctx.premises | return none
  let relation ← whnfR equation.clause
  let transport :=
    if relation.isAppOfArity ``Iff 2 then some ``Iff.mp
    else if relation.isAppOfArity ``Eq 3 then some ``Eq.mp
    else none
  let some transport := transport | return none
  let some proof ← observing? (mkAppM transport #[equation.proof, source.proof]) | return none
  unless ← isDefEqGuarded (← inferType proof) ctx.target do return none
  return some proof

/-- `modus_ponens`: `Q` from `P` and `P → Q`. -/
@[crush_replay_rule CPC "modus_ponens"]
private def replayModusPonens : ReplayRuleHandler := fun ctx => do
  let #[source, implication] := ctx.premises | return none
  let .forallE _ domain body _ ← whnfR implication.clause | return none
  if body.hasLooseBVars then return none
  unless ← isDefEqGuarded domain source.clause do return none
  unless ← isDefEqGuarded body ctx.target do return none
  return some (mkApp implication.proof source.proof)

/-- `process_scope`: `¬(A₁ ∧ … ∧ Aₙ) ∨ C` (or `¬(A₁ ∧ … ∧ Aₙ)` when `C` is `False`) from
`A₁ → … → Aₙ → C`, by applying the premise to the conjunction's projections. -/
@[crush_replay_rule CPC "process_scope"]
private def replayProcessScope : ReplayRuleHandler := fun ctx => do
  let #[premise] := ctx.premises | return none
  let (negated, conclusion?) := match ctx.target.getAppFnArgs with
    | (``Or, #[left, right]) => (left, some right)
    | _ => (ctx.target, none)
  let some conjunction := negated.not? | return none
  let proof? ← withLocalDeclD `h conjunction fun h => do
    let mut proof := premise.proof
    let mut rest := h
    let mut restType := conjunction
    let mut consumed := false
    while !consumed do
      let .forallE _ domain body _ ← whnfR (← inferType proof) | break
      if body.hasLooseBVars then break
      if ← isDefEqGuarded restType domain then
        proof := mkApp proof rest
        consumed := true
      else
        let some (left, right) := restType.and? | return none
        unless ← isDefEqGuarded left domain do return none
        proof := mkApp proof (mkApp3 (mkConst ``And.left) left right rest)
        rest := mkApp3 (mkConst ``And.right) left right rest
        restType := right
    unless consumed do return none
    match conclusion? with
    | none => return some (← mkLambdaFVars #[h] proof)
    | some conclusion =>
      let positive ← mkLambdaFVars #[h]
        (mkApp3 (mkConst ``Or.inr) negated conclusion proof)
      let negative := mkApp2 (mkConst ``Or.inl) negated conclusion
      return some (← mkAppOptM ``Classical.byCases
        #[some conjunction, some ctx.target, some positive, some negative])
  let some proof := proof? | return none
  unless ← isDefEqGuarded (← inferType proof) ctx.target do return none
  return some proof
-- table4:end transport-and-scope

-- table4:begin cpc quantifiers handler instantiate
@[crush_replay_rule CPC "instantiate"]
private def replayInstantiation : ReplayRuleHandler := fun ctx => do
  let #[premise] := ctx.premises | return none
  let #[SMT.Sexp.list arguments] := ctx.args | return none
  unless arguments[0]? == some (.atom "@list") do return none
  let mut proof := premise.proof
  for argument in arguments.extract 1 arguments.size do
    let .forallE _ type _ _ ← whnf (← inferType proof) | return none
    let some argument ← ctx.decodeTerm argument | return none
    unless ← isDefEqGuarded (← inferType argument) type do return none
    proof := mkApp proof argument
  let instantiation ← instantiateMVars (← inferType proof)
  if ← isDefEqGuarded instantiation ctx.target then return some proof
  -- An argument substituted under a decoding cast leaves a round trip, such as
  -- `(ofArray o a).toArray` where the conclusion has `a`.
  let instantiated : ReplayClause :=
    { proof, clause := instantiation, literals := #[instantiation] }
  { ctx with premises := #[instantiated] }.runTactic (← `(tactic| (
    simp (failIfUnchanged := false) only
      [FinArrayView.toArray_ofArray, Int.toNat_natCast, Int.ofNat_eq_coe] at *
    first | assumption | grind (ematch := 0) only)))
-- table4:end instantiate

-- table4:begin cpc logic handler scope-by-search
-- Propositional rules (`and_elim`, `cnf_*`, `equiv_elim1`, …) have no handler: the step
-- prover's propositional skeleton proves them, whatever their atoms.
register_replay_rule CPC low <<
  (scope ..) | (scope_body ..) | (process_scope ..) | (nary_cong ..) => by grind
>>
-- table4:end scope-by-search

-- table4:begin cpc arithmetic handler linear-arithmetic
register_replay_rule CPC low <<
  (arith_sum_ub ..) | (arith_trichotomy ..) | (int_tight_ub ..) |
  (int_tight_lb ..) | (arith_poly_norm ..) | (arith_poly_norm_rel ..) => by omega
>>
-- table4:end linear-arithmetic

-- table4:begin cpc quantifiers handler instantiate-by-search
register_replay_rule CPC low <<
  (instantiate ..) => by first | grind | (simp_all; omega)
>>
-- table4:end instantiate-by-search

-- table4:begin cpc arithmetic handler arithmetic-reduction
register_replay_rule CPC low <<
  (arith_reduction ..) => by repeat' constructor <;> omega
>>
-- table4:end arithmetic-reduction

/-! ## Array rules

SMT arrays decode as the total functions of `FinArrayView`, and `store` as an update on
indices, so read-over-write follows from the definition of `store`. -/

-- table4:begin cpc arrays handler read-over-write
register_replay_rule CPC low <<
  (arrays_read_over_write ..) | (arrays_read_over_write_1 ..) |
  (arrays_read_over_write_contra ..) => by
    first
      | exact FinArrayView.store_ne _ _ ‹_›
      | exact FinArrayView.store_self _ _ _
      | exact FinArrayView.store_eq_or _ _ _ _
      -- An element read as another sort (`Nat` as `Int`, an array as its view) wraps
      -- both sides in the same cast.
      | (apply congrArg; exact FinArrayView.store_ne _ _ ‹_›)
      -- A `Nat` element is written through `Int.toNat`, the identity on what was stored.
      | (simp only [FinArrayView.store_self, Int.ofNat_eq_coe]; omega)
      | (simp only [FinArrayView.store]; simp_all)
      | (simp only [FinArrayView.store]; simp_all [eq_comm])
      | (simp only [FinArrayView.store]; split <;> simp_all)
      | (simp only [FinArrayView.store, Int.ofNat_eq_coe]; split <;> first | omega | simp_all)
>>
-- table4:end read-over-write

/-! ## Datatype rules

cvc5's datatype inferences (`dt_split`, `dt-inst`, `dt-cons-eq`, …) state facts about
constructors, testers, and selectors. Testers decode as `x.ctorIdx = i` and selectors as
projections, so a case split on the datatype value reduces every such conclusion to
constructor equalities that `simp` decides. -/

-- table4:begin cpc datatypes lemma datatype-case-analysis
/-- Close `goal` by evaluation: reflexivity, `decide`, or `simp` with decision. -/
private def closeByEvaluation (goal : MVarId) : TacticM Bool := do
  -- A tester of a value built by a definition, such as an array view, holds by unfolding.
  let tactic ← `(tactic| first
    | rfl
    | exact iff_true_intro rfl
    | decide
    | (simp (config := { decide := true }); done)
    | (simp (config := { decide := true }); rfl)
    | (simp_all (config := { decide := true }); done))
  let saved ← saveState
  try
    let goals ← Tactic.run goal (Tactic.withoutRecover (evalTactic tactic))
    -- A failing `done` admits what is left and reports no goals.
    if goals.isEmpty && !(← instantiateMVars (mkMVar goal)).hasSorry then return true
  catch _ => pure ()
  saved.restore
  return false

/-- Whether `type` is an inductive datatype with a `ctorIdx` function. -/
private def isCaseableType (type : Expr) : MetaM Bool := do
  let type ← whnf type
  let some name := type.getAppFn.constName? | return false
  let some (.inductInfo info) := (← getEnv).find? name | return false
  if info.numIndices != 0 || info.ctors.length > 16 then return false
  return (← getEnv).contains (name ++ `ctorIdx)

/-- A value worth splitting on: the argument of a `ctorIdx`, else a datatype variable. -/
private def caseTarget? (target : Expr) : MetaM (Option Expr) := do
  let ctorIdxArg := target.find? fun e =>
    match e.getAppFn.constName? with
    | some name => name.getString! == "ctorIdx" && e.getAppNumArgs > 0
    | none => false
  if let some app := ctorIdxArg then
    return some app.appArg!
  for fvarId in (collectFVars {} target).fvarIds do
    if ← isCaseableType (← fvarId.getType) then
      return some (.fvar fvarId)
  return none

/-- Split on datatype values until evaluation closes every case. -/
private partial def datatypeCases (goal : MVarId) (fuel : Nat := 3) : TacticM Bool :=
  goal.withContext do
    if ← closeByEvaluation goal then return true
    if fuel == 0 then return false
    let target ← instantiateMVars (← goal.getType)
    let some value ← caseTarget? target | return false
    let (fvarId, goal) ←
      if let .fvar fvarId := value then pure (fvarId, goal)
      else
        let (fvars, goal) ← goal.generalize #[{ expr := value }]
        pure (fvars[0]!, goal)
    let subgoals ← goal.cases fvarId
    for subgoal in subgoals do
      unless ← datatypeCases subgoal.mvarId (fuel - 1) do return false
    return true
-- table4:end datatype-case-analysis

-- table4:begin cpc datatypes handler datatype-rules
/-- `dt-cons-eq`: `C a₁ … aₙ = C b₁ … bₙ` against the conjunction of its field equations.
Injectivity gives the conjunction over the fields as Lean types them; the solver's
compares a `Nat` field through its cast. -/
@[crush_replay_rule CPC "dt-cons-eq"]
private def replayConstructorEquality : ReplayRuleHandler := fun ctx => do
  forallTelescope ctx.target fun variables body => do
    let some (equation, fields) := body.iff? | return none
    let some (_, left, right) := equation.eq? | return none
    let some name := left.getAppFn.constName? | return none
    let some (.ctorInfo info) := (← getEnv).find? name | return none
    unless right.getAppFn.isConstOf name && (← getEnv).contains (name ++ `injEq) do return none
    let arguments := left.getAppArgs.extract info.numParams left.getAppNumArgs ++
      right.getAppArgs.extract info.numParams right.getAppNumArgs
    let some injective ← observing? (mkAppM (name ++ `injEq) arguments) | return none
    let some (_, _, conjunction) := (← inferType injective).eq? | return none
    let some related ← Crush.Replay.equivalentStructurally? conjunction fields | return none
    let proof ← mkAppM ``Iff.trans #[← mkAppM ``iff_of_eq #[injective], related]
    return some (← mkLambdaFVars variables proof)

@[crush_replay_rule CPC low]
private def replayDatatypeRule : ReplayRuleHandler := fun ctx => do
  unless ctx.rule.startsWith "dt" do return none
  ctx.runMetaWithScopeFallback fun goal => datatypeCases goal
-- table4:end datatype-rules

-- table4:begin cpc logic lemma ite-eq-lemma
private theorem iteEqSelf {α : Sort u} (c : Prop) [Decidable c] (a b : α) :
    if c then (if c then a else b) = a else (if c then a else b) = b := by
  by_cases h : c <;> simp [h]
-- table4:end ite-eq-lemma

-- table4:begin cpc logic handler ite-eq
register_replay_rule CPC <<
  (ite_eq ..) => by first | exact iteEqSelf _ _ _ | (split <;> simp_all)
>>
-- table4:end ite-eq

-- table4:begin cpc arithmetic handler arithmetic-rewrites
/-- cvc5's `arith-*` rewrites are linear identities; `omega` treats the large operands
(purified `ite`s, array reads) as atoms. Specific handlers run first. -/
@[crush_replay_rule CPC low]
private def replayArithmeticRewrite : ReplayRuleHandler := fun ctx => do
  unless ctx.rule.startsWith "arith-" do return none
  ctx.runTactic (← `(tactic| first
    | omega
    | (apply propext; constructor <;> intro <;> omega)
    | (constructor <;> intro <;> omega)))
-- table4:end arithmetic-rewrites

-- table4:begin cpc logic lemma ite-not-lemma
/-- `ite-not-cond` between propositions, for any decision procedure of the two conditions. -/
private theorem iteNotIff (c : Prop) [Decidable c] [Decidable (¬c)] (p q : Prop) :
    (if ¬c then p else q) ↔ (if c then q else p) := by
  by_cases h : c <;> simp only [h, not_true_eq_false, not_false_eq_true, if_true, if_false]
-- table4:end ite-not-lemma

-- table4:begin cpc logic handler ite-rewrites
/-- cvc5's `ite-*` rewrites: core `ite` lemmas, else a case split on the top-level
conditions only, so `ite`s inside large operands are never split. -/
@[crush_replay_rule CPC low]
private def replayIteRewrite : ReplayRuleHandler := fun ctx => do
  unless ctx.rule.startsWith "ite-" do return none
  ctx.runTactic (← `(tactic| first
    | rfl
    | exact ite_not _ _ _
    | exact iteNotIff _ _ _
    | exact ite_self _
    | exact if_pos trivial
    | exact if_neg not_false
    | (split <;> first | rfl | contradiction | (split <;> first | rfl | contradiction | simp_all))))
-- table4:end ite-rewrites

/-! ## Quantifier rewrites

cvc5 miniscopes, merges, and eliminates quantifiers; each rewrite is a classical
equivalence that `simp` closes from these lemmas. -/

-- table4:begin cpc quantifiers lemma quantifier-rewrite-support
private theorem forallOrLeft {α : Sort u} {q : Prop} {p : α → Prop} :
    (∀ x, q ∨ p x) ↔ q ∨ ∀ x, p x := by
  refine ⟨fun h => (Classical.em q).imp id fun hq x => (h x).resolve_left hq, ?_⟩
  rintro (hq | hp) x
  · exact .inl hq
  · exact .inr (hp x)

private theorem forallOrRight {α : Sort u} {q : Prop} {p : α → Prop} :
    (∀ x, p x ∨ q) ↔ (∀ x, p x) ∨ q := by
  simpa only [Or.comm] using (forallOrLeft (q := q) (p := p))

private theorem forallIte {α : Sort u} {c : Prop} [Decidable c] {p q : α → Prop} :
    (∀ x, if c then p x else q x) ↔ if c then ∀ x, p x else ∀ x, q x := by
  by_cases h : c <;> simp only [h, if_true, if_false]

private theorem existsElim {α : Sort u} {p : α → Prop} : (∃ x, p x) ↔ ¬∀ x, ¬p x :=
  ⟨fun ⟨x, h⟩ hn => hn x h, fun h => Classical.byContradiction fun hn => h fun x hx => hn ⟨x, hx⟩⟩

private theorem forallNeOr {α : Sort u} {t : α} {p : α → Prop} :
    (∀ x, ¬x = t ∨ p x) ↔ p t :=
  ⟨fun h => (h t).resolve_left (· rfl), fun h x => (Classical.em (x = t)).symm.imp id
    fun (hx : x = t) => hx ▸ h⟩

private theorem forallNeOr' {α : Sort u} {t : α} {p : α → Prop} :
    (∀ x, ¬t = x ∨ p x) ↔ p t := by
  simpa only [eq_comm] using (forallNeOr (t := t) (p := p))

private theorem forallNe {α : Sort u} {t : α} : (∀ x, ¬x = t) ↔ False :=
  ⟨fun h => h t rfl, False.elim⟩

/-- A value moved between a datatype field and the variable the solver quantifies in its
place: a `Nat` field is an `Int` variable read through `Int.toNat`. -/
private def fieldCast (value target : Expr) : MetaM Expr := do
  let source ← whnfR (← inferType value)
  let target ← whnfR target
  if source.isConstOf ``Int && target.isConstOf ``Nat then mkAppM ``Int.toNat #[value]
  else if source.isConstOf ``Nat && target.isConstOf ``Int then mkAppM ``Int.ofNat #[value]
  else return value

/-- The single constructor of the datatype `type` applied to `fields`, each cast to its
field's type. -/
private def constructorOf (type : Expr) (fields : Array Expr) : MetaM Expr := do
  let type ← whnfR type
  let .const typeName levels := type.getAppFn | throwError "crush_dt_split: not a datatype"
  let some (.inductInfo info) := (← getEnv).find? typeName
    | throwError "crush_dt_split: not a datatype"
  let [ctorName] := info.ctors | throwError "crush_dt_split: several constructors"
  let mut value := mkAppN (mkConst ctorName levels) type.getAppArgs
  for field in fields do
    let .forallE _ fieldType _ _ ← whnf (← inferType value)
      | throwError "crush_dt_split: constructor arity"
    value := mkApp value (← fieldCast field fieldType)
  if (← whnf (← inferType value)).isForall then throwError "crush_dt_split: constructor arity"
  return value

private theorem intAsNat (b : Int) (h : 0 ≤ b) : Int.ofNat b.toNat = b := Int.toNat_of_nonneg h
private theorem natAsIntToNat (n : Nat) : (Int.ofNat n).toNat = n := rfl
private theorem natAsIntNonneg (n : Nat) : Int.ofNat n ≥ 0 := by
  first | exact Int.natCast_nonneg n | omega

/-- Close `goal` with `proof`, an instance of the other side. The two agree outright, or up
to the guard of a `Nat` field written as an integer: then `grind` closes the goal from the
instance and what the cast of each such field satisfies. -/
private def closeFromInstance (goal : MVarId) (proof : Expr) (fields : Array Expr) :
    TacticM Unit := goal.withContext do
  if ← isDefEq (← inferType proof) (← goal.getType) then
    goal.assign proof
    return
  let mut facts := #[proof]
  for field in fields do
    let type ← whnf (← inferType field)
    if type.isConstOf ``Int then
      facts := facts.push (mkApp (mkConst ``intAsNat) field)
    else if type.isConstOf ``Nat then
      facts := facts.push (mkApp (mkConst ``natAsIntToNat) field)
      facts := facts.push (mkApp (mkConst ``natAsIntNonneg) field)
  let mut goal := goal
  for fact in facts do
    goal := (← (← goal.assert `fact (← inferType fact) fact).intro1P).2
  let remaining ← Tactic.run goal (evalTactic (← `(tactic| grind)))
  unless remaining.isEmpty do throwError "crush_dt_split: the split side is not the instance"

/-- Prove both directions of a split of variable `index` out of `leftCount`; the split
side quantifies the other variables first and then the fields. -/
private def splitQuantifierAt (forward backward : MVarId) (index leftCount rightCount : Nat) :
    TacticM Unit := do
  let (h, forward) ← forward.intro `h
  let (vars, forward) ← forward.introN rightCount
  forward.withContext do
    let fields := (vars.extract (leftCount - 1) rightCount).map mkFVar
    let mut proof := mkFVar h
    let mut next := 0
    for position in [:leftCount] do
      let .forallE _ domain _ _ ← whnf (← inferType proof)
        | throwError "crush_dt_split: fewer variables than expected"
      if position == index then
        proof := mkApp proof (← constructorOf domain fields)
      else
        proof := mkApp proof (mkFVar vars[next]!)
        next := next + 1
    closeFromInstance forward proof fields
  let (h, backward) ← backward.intro `h
  let (vars, backward) ← backward.introN leftCount
  let #[alternative] ← backward.cases vars[index]!
    | throwError "crush_dt_split: several constructors"
  alternative.mvarId.withContext do
    let mut proof := alternative.subst.apply (mkFVar h)
    for position in [:leftCount] do
      if position != index then
        proof := mkApp proof (alternative.subst.apply (mkFVar vars[position]!))
    for field in alternative.fields do
      let .forallE _ binderType _ _ ← whnf (← inferType proof)
        | throwError "crush_dt_split: fewer variables than fields"
      proof := mkApp proof (← fieldCast field binderType)
    closeFromInstance alternative.mvarId proof alternative.fields

/-- `quant-dt-split`: `(∀ … q …, A q) = ∀ … fields, A (C fields)` for a variable `q` of a
datatype with the single constructor `C`. Each direction instantiates the other side's
quantifier; the split variable is found by trying each. -/
elab "crush_dt_split" : tactic => do
  evalTactic (← `(tactic| first | apply propext | skip))
  evalTactic (← `(tactic| constructor))
  let [forward, backward] ← getGoals | throwError "crush_dt_split: not an equivalence"
  let .forallE _ left right _ ← whnfR (← forward.getType)
    | throwError "crush_dt_split: not an equivalence"
  let leftCount ← quantifierCount left
  let rightCount ← quantifierCount right
  for index in [:leftCount] do
    let saved ← saveState
    try
      splitQuantifierAt forward backward index leftCount rightCount
      setGoals []
      return
    catch error =>
      saved.restore
      trace[crush.replay] "crush_dt_split, variable {index}: {error.toMessageData}"
  throwError "crush_dt_split: no variable splits into the other side's variables"
-- table4:end quantifier-rewrite-support

-- table4:begin cpc quantifiers handler quantifier-rewrites
-- `(∀ x y, F) = (∀ y x, F)`: each side is an instance of the other.
register_replay_rule CPC <<
  (quant_var_reordering ..) => by
    intros
    first
      | rfl
      | ((first | apply propext | skip)
         constructor <;> (intro h; intros; apply h <;> assumption))
>>

@[crush_replay_rule CPC "quant-dt-split"]
private def replayDatatypeSplit : ReplayRuleHandler := fun ctx => do
  ctx.runTactic (← `(tactic| crush_dt_split))

-- `(∀ x, x ≠ t ∨ F x) = F t`. A variable of a `Nat`-encoded sort is read through
-- `Int.toNat` and guarded by `x ≥ 0`; the decoder has already removed both from the
-- substituted side.
register_replay_rule CPC <<
  ("quant-var-elim-eq" ..) => by
    intros
    simp only [forallNeOr, forallNeOr', forallNe, eq_iff_iff, Int.ofNat_eq_natCast,
      Int.toNat_natCast, ge_iff_le, Int.natCast_nonneg]
    done
>>

register_replay_rule CPC low <<
  ("quant-miniscope-or" ..) | ("quant-miniscope-and" ..) | ("quant-miniscope-ite" ..) |
  ("quant-merge-prenex" ..) | ("quant-unused-vars" ..) | ("quant-var-elim-eq" ..) |
  ("quant-alpha-equiv" ..) | ("exists-elim" ..) => by
    intros
    first
      | rfl
      | (simp only [forallOrLeft, forallOrRight, forall_and, forallIte, existsElim,
          forallNeOr, forallNeOr', forallNe, forall_const, eq_iff_iff]; done)
      | grind
>>
-- table4:end quantifier-rewrites

end Crush.CPC

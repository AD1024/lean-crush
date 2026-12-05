import Crush

/-! Each CPC rule handler on a small instance of its rule, with the named hypotheses as
premises. Certificates in the benchmark suites reach these rules over terms too large to
keep as tests. -/

open Lean Meta Elab Tactic Crush

namespace CPCHandlerTests

/-- Close the goal with the CPC handlers registered for `rule`. -/
elab "cpc_rule " rule:str premises:(ppSpace colGt ident)* : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let registry ← getReplayRuleHandlers .cpc
    let premises ← premises.mapM fun name => do
      let proof ← elabTerm name none
      let clause ← instantiateMVars (← inferType proof)
      pure ({ proof, clause, literals := #[clause] } : ReplayClause)
    let some proof ← runReplayRuleHandlers registry {
        format := .cpc, stepId := "test", rule := rule.getString
        target, targetLiterals := #[target], premises, args := #[]
        decodeTerm := fun _ => return none
        decodeSort := fun _ => return none
        toProp := pure }
      | throwError "no CPC handler replayed `{rule.getString}`"
    goal.assign proof

/-- Close the goal with the structural congruence step from the named premises. -/
elab "cpc_cong " premises:(ppSpace colGt ident)* : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let premises ← premises.mapM fun name => do
      let proof ← elabTerm name none
      let clause ← instantiateMVars (← inferType proof)
      pure ({ proof, clause, literals := #[clause] } : ReplayClause)
    let some proof ← Crush.Replay.congruenceStep? (← instantiateMVars (← goal.getType)) premises
      | throwError "the congruence step was not replayed"
    goal.assign proof

/-! Congruence under a binder. CPC closes a premise over its variables in an order of its
own: the variable bound inside the conclusion may come first. -/

example (p : Int → Int → Prop) (q : Int → Prop) (h : ∀ x y : Int, (p x y ∨ q y) ↔ (q y ∨ p x y)) :
    ∀ x : Int, (∀ y : Int, p x y ∨ q y) ↔ (∀ y : Int, q y ∨ p x y) := by cpc_cong h
example (p : Int → Int → Prop) (q : Int → Prop) (h : ∀ y x : Int, (p x y ∨ q y) ↔ (q y ∨ p x y)) :
    ∀ x : Int, (∀ y : Int, p x y ∨ q y) ↔ (∀ y : Int, q y ∨ p x y) := by cpc_cong h
example (p : Int → Int → Int → Prop) (q : Int → Prop)
    (h : ∀ y z x : Int, (p x y z ∨ q y) ↔ (q y ∨ p x y z)) :
    ∀ x z : Int, (∀ y : Int, p x y z ∨ q y) ↔ (∀ y : Int, q y ∨ p x y z) := by cpc_cong h

/-! Transport and implication. -/

example (P Q : Prop) (h : P) (e : P = Q) : Q := by cpc_rule "eq_resolve" h e
example (P Q : Prop) (h : P) (e : P ↔ Q) : Q := by cpc_rule "eq_resolve" h e
example (P Q : Prop) (h : P) (i : P → Q) : Q := by cpc_rule "modus_ponens" h i

/-! Scopes: one, several, and a non-`False` conclusion. -/

example (A : Prop) (h : A → False) : ¬A := by cpc_rule "process_scope" h
example (A B C : Prop) (h : A → B → C → False) : ¬(A ∧ B ∧ C) := by cpc_rule "process_scope" h
example (A B C : Prop) (h : A → B → C) : ¬(A ∧ B) ∨ C := by cpc_rule "process_scope" h

/-! Multiplication by a signed factor, for every relation. -/

example (x y : Int) : (-1 < 0 ∧ x = y) → -1 * x = -1 * y := by cpc_rule "arith_mult_neg"
example (x y : Int) : (-2 < 0 ∧ x < y) → -2 * x > -2 * y := by cpc_rule "arith_mult_neg"
example (x y : Int) : (-2 < 0 ∧ x ≤ y) → -2 * x ≥ -2 * y := by cpc_rule "arith_mult_neg"
example (x y : Int) : (-2 < 0 ∧ x > y) → -2 * x < -2 * y := by cpc_rule "arith_mult_neg"
example (x y : Int) : (-2 < 0 ∧ x ≥ y) → -2 * x ≤ -2 * y := by cpc_rule "arith_mult_neg"
example (x y : Int) : ((3 : Int) > 0 ∧ x < y) → 3 * x < 3 * y := by cpc_rule "arith_mult_pos"
example (x y : Int) : ((3 : Int) > 0 ∧ x ≥ y) → 3 * x ≥ 3 * y := by cpc_rule "arith_mult_pos"

/-! Signs and absolute values of products. -/

example (x : Int) : ¬x = 0 → x * x > 0 := by cpc_rule "arith_mult_sign"
example (x y : Int) : (x > 0 ∧ y < 0) → x * y < 0 := by cpc_rule "arith_mult_sign"
example (x y z : Int) : (x < 0 ∧ y < 0 ∧ z > 0) → x * y * z > 0 := by
  cpc_rule "arith_mult_sign"
example (x y : Int) : (¬x = 0 ∧ y > 0) → x * x * y > 0 := by cpc_rule "arith_mult_sign"

open Crush.Replay in
example (a b c d : Int) (h₁ : intAbs a > intAbs b) (h₂ : intAbs c > intAbs d) :
    intAbs (a * c) > intAbs (b * d) := by cpc_rule "arith_mult_abs_comparison" h₁ h₂

open Crush.Replay in
example (c d e f : Int) (h₂ : intAbs c = intAbs d) (h₃ : intAbs e = intAbs f) :
    intAbs (c * e) = intAbs (d * f) := by
  cpc_rule "arith_mult_abs_comparison" h₂ h₃

-- A strict factor with factors of equal absolute value that are not zero.
open Crush.Replay in
example (x : Int) (h₁ : intAbs x > intAbs 1) (h₂ : intAbs x > intAbs 1)
    (h₃ : intAbs x = intAbs x ∧ ¬x = 0) : intAbs (x * x * x) > intAbs (1 * 1 * x) := by
  cpc_rule "arith_mult_abs_comparison" h₁ h₂ h₃

/-! `ite` and arithmetic rewrites. -/

example (c : Prop) [Decidable c] (a b : Int) :
    (if ¬c then a else b) = (if c then b else a) := by cpc_rule "ite-not-cond"
example (c : Prop) [Decidable c] (f : Int → Int) (x y : Int) :
    (if ¬c then f x = y else f y = x) ↔ (if c then f y = x else f x = y) := by
  cpc_rule "ite-not-cond"
example (c : Prop) [Decidable c] (a b : Int) :
    if c then (if c then a else b) = a else (if c then a else b) = b := by cpc_rule "ite_eq"
example (x y : Int) : (¬(x + -1 * y ≥ 0)) = (0 ≥ (x + -1 * y) + 1) := by
  cpc_rule "arith-geq-tighten"

/-! Datatype rules: a tester on a value built by a definition. -/

example (s : Array Char) :
    (FinArrayView.ofArray (FinArrayView.outside Char) s).ctorIdx = 0 ↔ True := by
  cpc_rule "dt-collapse-tester-singleton"

/-! Quantifier rewrites. -/

example (p : Prop) (q : Int → Prop) : (∀ x, p ∨ q x) = (p ∨ ∀ x, q x) := by
  cpc_rule "quant-miniscope-or"
example (p : Prop) (q : Int → Prop) : (∀ x, q x ∨ p) = ((∀ x, q x) ∨ p) := by
  cpc_rule "quant-miniscope-or"
example (p q : Int → Prop) : (∀ x, p x ∧ q x) = ((∀ x, p x) ∧ ∀ x, q x) := by
  cpc_rule "quant-miniscope-and"
example (t : Int) (p : Int → Prop) : (∀ x, ¬x = t ∨ p x) = p t := by
  cpc_rule "quant-var-elim-eq"
example (p : Int → Prop) : (∃ x, p x) = ¬∀ x, ¬p x := by cpc_rule "exists-elim"

example (p : Int → Bool → Prop) : (∀ (x : Int) (b : Bool), p x b) = ∀ (b : Bool) (x : Int), p x b := by
  cpc_rule "quant_var_reordering"

/-! A variable of a `Nat`-encoded sort: read through `Int.toNat` under the quantifier, and
with the cast already removed where a term replaced it. -/

example (f : Nat → Int) (t : Nat) (q : Prop) (c : Int) :
    (∀ x : Int, ¬x = Int.ofNat t ∨ f x.toNat = 0 ∨ ¬x = Int.ofNat t ∨ c + -1 * f x.toNat ≥ 0 ∨ q) ↔
      (f t = 0 ∨ ¬Int.ofNat t = Int.ofNat t ∨ c + -1 * f t ≥ 0 ∨ q) := by
  cpc_rule "quant-var-elim-eq"

example (f : Nat → Int) (t : Nat) (q : Prop) :
    (∀ x : Int, ¬x = Int.ofNat t ∨ ¬x ≥ 0 ∨ f x.toNat = 0 ∨ q) ↔ (¬True ∨ f t = 0 ∨ q) := by
  cpc_rule "quant-var-elim-eq"

/-! A quantifier over a one-constructor datatype, split into its fields. -/

structure Ref where
  ref : Nat

structure Pair where
  ref : Nat
  flag : Bool

example (p : Nat → Prop) (r : Ref) :
    (∀ q : Ref, p q.ref ∨ r = q) = (∀ b : Int, p (Ref.mk b.toNat).ref ∨ r = Ref.mk b.toNat) := by
  cpc_rule "quant-dt-split"
example (p : Nat → Bool → Prop) :
    (∀ q : Pair, p q.ref q.flag) ↔
      ∀ (b : Int) (c : Bool), p (Pair.mk b.toNat c).ref (Pair.mk b.toNat c).flag := by
  cpc_rule "quant-dt-split"

-- One of several variables is split; its fields follow the others.
example (p : Nat → Bool → Int → Prop) :
    (∀ (q : Pair) (x : Int), p q.ref q.flag x) =
      ∀ (x b : Int) (c : Bool), p (Pair.mk b.toNat c).ref (Pair.mk b.toNat c).flag x := by
  cpc_rule "quant-dt-split"

-- The split side guards a `Nat` field written as an integer.
example (f : Nat → Int) (r : Ref) :
    (∀ q : Ref, ¬True ∨ f q.ref = 0 ∨ r = q) ↔
      ∀ b : Int, ¬b ≥ 0 ∨ f b.toNat = 0 ∨ r = Ref.mk b.toNat := by
  cpc_rule "quant-dt-split"

/-! Constructor equality: the solver compares a `Nat` field through its cast. -/

example (a b : Nat) : Ref.mk a = Ref.mk b ↔ Int.ofNat a = Int.ofNat b := by
  cpc_rule "dt-cons-eq"
example (a b : Nat) (c d : Bool) :
    Pair.mk a c = Pair.mk b d ↔ Int.ofNat a = Int.ofNat b ∧ c = d := by
  cpc_rule "dt-cons-eq"
example (x y : Int) (c d : Bool) : (x, c) = (y, d) ↔ x = y ∧ c = d := by cpc_rule "dt-cons-eq"

/-! Skolemization of a quantifier with several variables: one witness per variable, each
chosen below the witnesses before it. -/

example (p : Nat → Int → Prop) (h : ¬∀ (x : Nat) (y : Int), p x y) :
    ¬p (Classical.epsilon fun x => ¬∀ y, p x y)
      (Classical.epsilon fun y => ¬p (Classical.epsilon fun x => ¬∀ y, p x y) y) := by
  cpc_rule "skolemize" h

-- A handler declines an instance that is not its rule.
set_option linter.unusedVariables false in
example (P Q : Prop) (h : P) (e : Q = Q) : P := by
  first | (cpc_rule "eq_resolve" h e; fail "not an instance") | (clear e; exact h)

end CPCHandlerTests

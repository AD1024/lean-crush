import Crush

/-!
Tests for Alethe proof replay (`Crush/Solver/Alethe/Replay.lean`), whose module comment has
the design; these tests pin its two observable properties.

1. **Payoff.** The goals below were measured (2026-08-06) to be exactly the class replay is
   for: cvc5 returns a hole-free proof and the finisher ladder *fails*, so before replay
   they errored under the default policy.
2. **Declining rather than trusting.** Soundness is independent of rule coverage: a step
   replay cannot handle makes it decline, and the ladder runs instead. The negative tests
   pin that every path to a closed goal runs through the kernel.
-/

open Crush

section Payoff
set_option crush.backend "cvc5"
set_option crush.timeout 20
-- Replay only runs under a reconstructing policy, and the shipped default is `trust`
-- (which closes on the solver's word without consulting a certificate). Every section
-- below therefore asks for `reconstruct` explicitly.
set_option crush.trust "reconstruct"

/-! ## Goals the finisher ladder cannot reconstruct, but replay can

Both are kernel-checked: `#print axioms` shows the standard-library trio and no
`crushSorry`, so the solver is outside the trusted base. -/

/-- Boolean pigeonhole: four `Bool`s, so two must agree. cvc5's proof is ~62 steps across
`cong`/`resolution`/`trans`/`rare_rewrite`/…; the single-shot ladder cannot find it. -/
theorem bool_pigeonhole (p q r s : Bool) :
    p = q ∨ p = r ∨ p = s ∨ q = r ∨ q = s ∨ r = s := by crush

/-- info: 'bool_pigeonhole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bool_pigeonhole

/- EUF conflict: `a = b` forces `f a = f b`, contradicting `f a = 1` and `f b = 2`. Needs a
congruence step plus a literal evaluation — a 22-step chain. -/
/--
[crush.replay] alethe replay telemetry: success=true, commands=
-/
#guard_msgs(trace, whitespace := lax, substring := true) in
set_option trace.crush.replay true in
theorem euf_conflict (f : Int → Int) (a b c : Int)
    (h1 : f a = 1) (h2 : f b = 2) (h3 : f c = 3) (hab : a = b) : False := by crush

/-- info: 'euf_conflict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms euf_conflict

end Payoff

/-! ## Harder cases, with the ladder switched off

Everything below runs under `crush.reconstruct "alethe"`, which removes the finisher-ladder
fallback. That matters for a test: under the default `auto` a goal can pass because the
ladder quietly rescued it, so these would not actually be exercising replay. Here a passing
theorem *is* a replayed certificate, and each is kernel-checked.

Scaled up along the two axes that make a certificate long — chain depth and boolean
branching — since replay's whole claim is that step count is not the obstacle. -/

section Harder
set_option crush.backend "cvc5"
set_option crush.timeout 30
set_option crush.trust "reconstruct"
set_option crush.reconstruct "alethe"

/-- A five-variable pigeonhole: ten disjuncts, so the case analysis is substantially wider
than `bool_pigeonhole`'s six. -/
theorem bool_pigeonhole5 (p q r s t : Bool) :
    p = q ∨ p = r ∨ p = s ∨ p = t ∨ q = r ∨ q = s ∨ q = t ∨ r = s ∨ r = t ∨ s = t := by crush

/-- info: 'bool_pigeonhole5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bool_pigeonhole5

/-- A four-step equality chain before the congruence: `a = b = c = d = e`, so `f a` and `f e`
must agree, contradicting the two literals. Deeper than `euf_conflict`'s single step. -/
theorem euf_chain4 (f : Int → Int) (a b c d e : Int)
    (h1 : a = b) (h2 : b = c) (h3 : c = d) (h4 : d = e)
    (h5 : f a = 1) (h6 : f e = 2) : False := by crush

/-- info: 'euf_chain4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms euf_chain4

/-- Congruence on a *binary* function, with both arguments rewritten at once. -/
theorem euf_binary (f : Int → Int → Int) (a b c d : Int) (h1 : a = b) (h2 : c = d) :
    f a c = f b d := by crush

/-- Disequality-driven: the conflict is `f a ≠ f c` against a transitive chain, so the
refutation has to derive the congruence and then resolve it against a negated literal. -/
theorem euf_diseq (f : Int → Int) (a b c : Int)
    (h1 : a = b) (h2 : b = c) (h3 : f a ≠ f c) : False := by crush

/-- Boolean implication chaining through a conjunction — propositional structure rather than
equality reasoning, exercising `resolution`/`and`/`implies` rules. -/
theorem bool_chain (p q r s : Bool) (h1 : p = true) (h2 : q = true)
    (h3 : (p && q) = true → r = true) (h4 : r = true → s = true) : s = true := by crush

/-- info: 'bool_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bool_chain

/-- A `Bool` disequality forced into its two concrete cases. -/
theorem bool_diseq (p q : Bool) (h : p ≠ q) :
    (p = true ∧ q = false) ∨ (p = false ∧ q = true) := by crush

/-- info: 'bool_diseq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bool_diseq

-- Three-way transitivity between uninterpreted functions exercises congruence and
-- transitivity steps over applications rather than arithmetic terms.
theorem euf_function_chain (f g h : Int → Int) (a : Int)
    (h1 : f a = g a) (h2 : g a = h a) (h3 : h a = 7) : f a = 7 := by crush

end Harder

/-! ## String theory

cvc5 introduces variadic concatenation, signed arithmetic, and `str.substr` terms while
proving facts about Crush's string lowering. These tests run without the core fallback, so
each one checks both Alethe term conversion and the corresponding concrete rewrite steps. -/

section StringTheory
set_option crush.backend "cvc5"
set_option crush.timeout 30
set_option crush.trust "reconstruct"
set_option crush.reconstruct "alethe"

theorem string_append_fresh (x : String) : x ++ "'" ++ "'" ≠ x := by crush

theorem string_append_length (a b : String) :
    (a ++ b).length = a.length + b.length := by crush

theorem string_append_prefix (a b : String) :
    (a ++ b).startsWith a = true := by crush

theorem string_append_suffix (a b : String) :
    (a ++ b).endsWith b = true := by crush

theorem string_append_contains (a b : String) :
    (a ++ b).contains a = true := by crush

-- cvc5's proof contains a two-assumption block with another two-assumption block nested
-- inside it. Replay must discharge both scopes before the closing proof can escape.
theorem string_append_isEmpty (a b : String) :
    (a ++ b).isEmpty = (a.isEmpty && b.isEmpty) := by crush

end StringTheory

/-! ## Arithmetic, datatypes, and conditionals -/

section TheoryReplay
set_option crush.backend "cvc5"
set_option crush.timeout 30
set_option crush.trust "reconstruct"
set_option crush.reconstruct "alethe"
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem alethe_linear_arithmetic (f : Int → Int) (a b c : Int)
    (hab : a ≤ b) (hbc : b < c) (hf : f a = 0) :
    a < c ∧ f a ≤ 1 := by
  crush

theorem alethe_nonlinear_arithmetic (x : Int)
    (h : x * x = 4) (h2 : x > 0) : x = 2 := by
  crush

theorem alethe_nat_arithmetic (x y : Nat) (h : x + 3 ≤ y) : x < y := by
  crush

theorem alethe_ite (p q r s : Bool) (x y : Int) :
    (if p then x else y) = x ∨
    (if q then x else y) = x ∨
    (if r then x else y) = x ∨
    (if s then x else y) = x ∨
    (if p then x else y) = y := by
  crush

theorem alethe_int_mod (x : Int) :
    x % 2 = 0 ∨ x % 2 = 1 := by
  crush

theorem alethe_int_div_mod (x : Int) :
    x = 2 * (x / 2) + x % 2 := by
  crush

theorem alethe_datatype_injective (x y : Int) (xs ys : List Int)
    (h : x :: xs = y :: ys) :
    x = y ∧ xs = ys := by
  crush

end TheoryReplay

/-! ## Bit-vectors -/

section BitVectorReplay
set_option crush.backend "cvc5"
set_option crush.timeout 30
set_option crush.trust "reconstruct"
set_option crush.reconstruct "alethe"
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

namespace ComparisonCoverage

def UnsignedGreater {width : Nat} (x y : BitVec width) : Prop :=
  x > y

def UnsignedGreaterEqual {width : Nat} (x y : BitVec width) : Prop :=
  x ≥ y

@[crush_lower UnsignedGreater]
def lowerUnsignedGreater : LoweringHandler := fun ctx => do
  let #[_, x, y] := ctx.args | return none
  return some (smt| (bvugt $(← ctx.emitTerm x) $(← ctx.emitTerm y)))

@[crush_lower UnsignedGreaterEqual]
def lowerUnsignedGreaterEqual : LoweringHandler := fun ctx => do
  let #[_, x, y] := ctx.args | return none
  return some (smt| (bvuge $(← ctx.emitTerm x) $(← ctx.emitTerm y)))

def SignedGreater {width : Nat} (x y : BitVec width) : Prop :=
  BitVec.slt y x

def SignedGreaterEqual {width : Nat} (x y : BitVec width) : Prop :=
  BitVec.sle y x

@[crush_lower SignedGreater]
def lowerSignedGreater : LoweringHandler := fun ctx => do
  let #[_, x, y] := ctx.args | return none
  return some (smt| (bvsgt $(← ctx.emitTerm x) $(← ctx.emitTerm y)))

@[crush_lower SignedGreaterEqual]
def lowerSignedGreaterEqual : LoweringHandler := fun ctx => do
  let #[_, x, y] := ctx.args | return none
  return some (smt| (bvsge $(← ctx.emitTerm x) $(← ctx.emitTerm y)))

def TripleDistinct (x y z : Int) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z

@[crush_lower TripleDistinct]
def lowerTripleDistinct : LoweringHandler := fun ctx => do
  let #[x, y, z] := ctx.args | return none
  return some
    (smt| (distinct $(← ctx.emitTerm x) $(← ctx.emitTerm y) $(← ctx.emitTerm z)))

end ComparisonCoverage

theorem alethe_bitvec_xor (x y : BitVec 8) :
    (x ^^^ y) ^^^ y = x := by
  crush

theorem alethe_bitvec_negation (x : BitVec 4) :
    -(-x) = x := by
  crush

theorem alethe_bitvec_bitwise (x y : BitVec 4) :
    ~~~(x ||| y) = (~~~x &&& ~~~y) := by
  crush

theorem alethe_bitvec_order (x : BitVec 8) :
    x ≤ 255 := by
  crush

theorem alethe_bitvec_shift_left (x : BitVec 8) :
    (x <<< 1) &&& 1 = 0 := by
  crush

theorem alethe_bitvec_logical_shift (x : BitVec 8) :
    (x >>> 1) <<< 1 = x &&& 0xfe := by
  crush

/-- info: 'alethe_bitvec_logical_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms alethe_bitvec_logical_shift

theorem alethe_bitvec_arithmetic_shift (x : BitVec 8) :
    BitVec.sshiftRight x 0 = x := by
  crush

theorem alethe_bitvec_rotate (x : BitVec 8) :
    BitVec.rotateRight (BitVec.rotateLeft x 3) 3 = x := by
  crush

theorem alethe_bitvec_extract (x : BitVec 8) :
    BitVec.extractLsb' 0 8 x = x := by
  crush

theorem alethe_bitvec_zero_extend (x : BitVec 8) :
    BitVec.extractLsb' 0 8 (BitVec.setWidth 12 x) = x := by
  crush

theorem alethe_bitvec_sign_extend (x : BitVec 8) :
    BitVec.setWidth 8 (BitVec.signExtend 12 x) = x := by
  crush

theorem alethe_bitvec_concat (x : BitVec 8) (y : BitVec 4) :
    BitVec.extractLsb' 0 4 (x ++ y) = y := by
  crush

theorem alethe_bitvec_unsigned_conversion (x : BitVec 8) :
    BitVec.ofNat 8 x.toNat = x := by
  crush

theorem alethe_bitvec_unsigned_division (x : BitVec 4) :
    x / 1 = x := by
  crush

theorem alethe_bitvec_unsigned_remainder (x : BitVec 4) :
    x % 1 = 0 := by
  crush

theorem alethe_bitvec_signed_division (x : BitVec 3) :
    BitVec.sdiv x 1 = x := by
  crush

theorem alethe_bitvec_signed_remainder (x : BitVec 4) :
    BitVec.srem x 1 = 0 := by
  crush

theorem alethe_bitvec_unsigned_order (x y : BitVec 8) (h : x < y) :
    x ≤ y := by
  crush

theorem alethe_bitvec_signed_order (x y : BitVec 3)
    (h : BitVec.slt x y = true) :
    BitVec.sle x y = true := by
  crush

theorem alethe_bitvec_power_multiplication (x : BitVec 8) :
    (x * 3) - x = x + x := by
  crush

theorem alethe_bitvec_signed_modulo (x : BitVec 8) :
    BitVec.smod x 1 = 0 := by
  crush

/--
[crush.result] alethe certificate features: operators=[bvult
-/
#guard_msgs(trace, whitespace := lax, substring := true) in
set_option trace.crush.result true in
theorem alethe_bitvec_unsigned_strict_order (x y : BitVec 3) (h : x < y) :
    x ≠ y := by
  crush

/--
[crush.result] alethe certificate features: operators=[bvugt, not, bvuge
-/
#guard_msgs(trace, whitespace := lax, substring := true) in
set_option trace.crush.result true in
theorem alethe_bitvec_unsigned_order_aliases (x y : BitVec 3)
    (hgt : ComparisonCoverage.UnsignedGreater x y) :
    ComparisonCoverage.UnsignedGreaterEqual x y := by
  crush

/--
[crush.result] alethe certificate features: operators=[bvsgt, not, bvsge
-/
#guard_msgs(trace, whitespace := lax, substring := true) in
set_option trace.crush.result true in
theorem alethe_bitvec_signed_order_aliases (x y : BitVec 3)
    (hgt : ComparisonCoverage.SignedGreater x y) :
    ComparisonCoverage.SignedGreaterEqual x y := by
  crush

/--
[crush.result] alethe certificate features: operators=[distinct
-/
#guard_msgs(trace, whitespace := lax, substring := true) in
set_option trace.crush.result true in
theorem alethe_distinct (x y z : Int)
    (h : ComparisonCoverage.TripleDistinct x y z) :
    x ≠ z := by
  crush

-- Bit-blasted `extract` and `concat` steps over nested product bits.
theorem alethe_bitvec_masked_product (x y : BitVec 3) :
    (x * y) &&& 1 = (x &&& 1) * (y &&& 1) := by
  crush

-- A `trans` step whose premises state the carrier `BitVec 3` in different forms.
theorem alethe_bitvec_xor_and_sum (x y : BitVec 3) :
    (x ^^^ y) + 2#3 * (x &&& y) = x + y := by
  crush

-- A carry chain: `Prop`-level xor steps and wide clauses. (The 64-bit version also
-- replays, in minutes.)
theorem alethe_bitvec_sum_16 (x y : BitVec 16) (h : x + y = 0#16) : y + x = 0#16 := by
  crush


#eval show Lean.CoreM Unit from do
  for theoremName in [``alethe_bitvec_negation, ``alethe_bitvec_bitwise,
      ``alethe_bitvec_masked_product, ``alethe_bitvec_xor_and_sum, ``alethe_bitvec_sum_16,
      ``alethe_bitvec_unsigned_division, ``alethe_bitvec_unsigned_remainder,
      ``alethe_bitvec_signed_division, ``alethe_bitvec_signed_remainder,
      ``alethe_bitvec_unsigned_order, ``alethe_bitvec_signed_order,
      ``alethe_bitvec_power_multiplication,
      ``alethe_bitvec_signed_modulo, ``alethe_bitvec_unsigned_strict_order,
      ``alethe_bitvec_unsigned_order_aliases, ``alethe_bitvec_signed_order_aliases,
      ``alethe_distinct] do
    let axioms ← Lean.collectAxioms theoremName
    if axioms.contains ``Crush.crushSorry ||
        axioms.any (·.toString.contains "._native.bv_decide.ax") then
      throwError "`{theoremName}` escaped kernel-only Alethe reconstruction"

end BitVectorReplay

/-! ## Quantifiers and higher-order encoding -/

section QuantifiedReplay
set_option crush.backend "cvc5"
set_option crush.timeout 30
set_option crush.trust "reconstruct"
set_option crush.reconstruct "alethe"
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem alethe_quantified (f : Int → Int)
    (h : ∀ x, f (x + 1) = f x + 1) :
    f 3 = f 0 + 3 := by
  crush

theorem alethe_nat_quantified (f : Nat → Nat)
    (h : ∀ x, f (x + 1) = f x + 1) :
    f 3 = f 0 + 3 := by
  crush

theorem alethe_bool_function (f : Bool → Bool)
    (h : ∀ x, f x = x) :
    f true = true := by
  crush

theorem alethe_exists (f : Int → Int)
    (h : ∃ x, f x = 0) :
    ∃ x, f x ≤ 0 := by
  crush

theorem alethe_higher_order_defun (f g : Int → Int)
    (h : ∀ x, f x = g x) :
    f = g := by
  crush

end QuantifiedReplay

/-! ## Replay declines rather than trusting

These cases distinguish a replay decline followed by checked core reconstruction from a
false goal. A declined certificate is never taken on faith. -/

section Declines
set_option crush.backend "cvc5"
set_option crush.timeout 20
set_option crush.trust "reconstruct"

inductive Three where | a | b | c

-- cvc5 cannot express this datatype exhaustiveness argument in Alethe, but bounded
-- finite-enum splitting reconstructs it after replay declines.
theorem enum_falls_back (w x y z : Three) :
    w = x ∨ w = y ∨ w = z ∨ x = y ∨ x = z ∨ y = z := by
  crush

-- A goal that is simply false: the solver returns `sat`, so replay never runs. Pins that the
-- machinery cannot manufacture a proof of a non-theorem.
/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
example (p q : Bool) : p = q := by crush

/-! ### A direct quantified instance closes before SMT

The checked pre-SMT pass applies this local invariant directly in automatic mode. The
`alethe_quantified` test above exercises certificate-level quantifier instantiation. -/
theorem forall_inst_falls_back (f : Int → Int) (h : ∀ x, f x = 0) : f 5 = 0 := by crush

/-- info: 'forall_inst_falls_back' does not depend on any axioms -/
#guard_msgs in
#print axioms forall_inst_falls_back

-- Replaying this 32-bit sum's certificate is slow. Replay gets half of the heartbeats, so
-- the finisher ladder still proves the goal with the rest.
theorem bitvec_sum_budget_falls_back (x y : BitVec 32) (h : x + y = 0#32) :
    y + x = 0#32 := by
  crush

/-- info: 'bitvec_sum_budget_falls_back' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bitvec_sum_budget_falls_back

-- At 16 bits replay finishes, but the kernel check of its proof exhausts replay's half of
-- the heartbeats. Heartbeat counts are deterministic, but a change to replay or to Lean can
-- move them. The whole replay now fits in the default budget; with this file's context,
-- 160000 to 185000 heartbeats decline at final validation, 150000 declines at a replay
-- step, and 195000 succeeds.
/-- [crush.result] alethe replay: declined (replay-exception: final validation: -/
#guard_msgs(trace, substring := true) in
set_option maxHeartbeats 175000 in
set_option trace.crush.result true in
theorem bitvec_sum_validation_falls_back (x y : BitVec 16) (h : x + y = 0#16) :
    y + x = 0#16 := by
  crush

end Declines

/-! ## Cases where cvc5 emits no Alethe certificate

cvc5 1.3.4 proves each goal unsatisfiable, but its `(get-proof)` response is an error:
finite datatype and array proofs contain `DUMMY_SKOLEM`, while native higher-order proofs
contain higher-order elements and signed bit-vector conversion contains `sbv_to_int`.
These are solver certificate-generation limitations, not replay-rule gaps, and Alethe-only
mode must fail rather than trust the verdict. -/

section NoCertificate
set_option crush.backend "cvc5"
set_option crush.timeout 30
set_option crush.trust "reconstruct"
set_option crush.reconstruct "alethe"

/-- error: crush: cvc5 did not emit an Alethe certificate -/
#guard_msgs(error, substring := true) in
example (w x y z : Three) :
    w = x ∨ w = y ∨ w = z ∨ x = y ∨ x = z ∨ y = z := by
  crush

/-- error: crush: cvc5 did not emit an Alethe certificate -/
#guard_msgs(error, substring := true) in
example (a : Array Int) (i : Nat) (v : Int) (h : i < a.size) :
    (a.set! i v)[i]! = v := by
  crush

/-- error: crush: cvc5 did not emit an Alethe certificate -/
#guard_msgs(error, substring := true) in
example (x : BitVec 8) :
    BitVec.ofInt 8 x.toInt = x := by
  crush

set_option crush.ho.mode "native" in
/-- error: crush: cvc5 did not emit an Alethe certificate -/
#guard_msgs(error, substring := true) in
example (g : (Int → Int) → Int)
    (h : ∀ f, g f = f 0) (k : Int → Int) (hk : k 0 = 7) :
    g k = 7 := by
  crush

end NoCertificate

/-! ## Choosing a path with `crush.reconstruct`

z3 emits no Alethe proof, so the ladder does the work there and the same goals close either
way. `crush.reconstruct core` selects the ladder explicitly, and `alethe` selects
certificate replay with no fallback — so a goal only the ladder can close *fails* under it,
which is what makes the two paths independently testable. -/

section Toggle
set_option crush.timeout 20
set_option crush.trust "reconstruct"

/-- error: crush: `crush.reconstruct alethe` requires the cvc5 backend -/
#guard_msgs(error, substring := true) in
set_option crush.reconstruct "alethe" in
example (x : Int) : x = x := by
  crush

-- z3 (default backend): no certificate, ladder reconstructs as before.
theorem z3_unaffected (x y : Int) (h1 : x = y) (h2 : y = 3) : x = 3 := by crush
/-- info: 'z3_unaffected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms z3_unaffected

-- `core`: the ladder only, certificate ignored.
set_option crush.backend "cvc5" in
set_option crush.reconstruct "core" in
theorem core_only (x y : Int) (h1 : x = y) (h2 : y = 3) : x = 3 := by crush
/-- info: 'core_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms core_only

-- `alethe`: certificate only. The pigeonhole needs replay, so it still closes here — and
-- being kernel-checked under `alethe` proves replay itself did the work, with no ladder to
-- fall back on.
set_option crush.backend "cvc5" in
set_option crush.reconstruct "alethe" in
theorem alethe_only (p q r s : Bool) :
    p = q ∨ p = r ∨ p = s ∨ q = r ∨ q = s ∨ r = s := by crush
/-- info: 'alethe_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms alethe_only

-- A strict hint list with unselected ambient hypotheses in scope. Each step is proved as a
-- closed implication of its explicit premises, so the surrounding propositions — including
-- a contradictory one — cannot contribute, and replay still produces a checked proof.
set_option crush.backend "cvc5" in
set_option crush.reconstruct "alethe" in
theorem alethe_restricted_hints (p q r s : Bool) (n : Int)
    (unrelated1 : n = 0) (unrelated2 : n = 1) (unrelated3 : n > 5) :
    p = q ∨ p = r ∨ p = s ∨ q = r ∨ q = s ∨ r = s := by crush []
/-- info: 'alethe_restricted_hints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms alethe_restricted_hints

-- This application chain is also replayable with the ladder disabled.
set_option crush.backend "cvc5" in
set_option crush.reconstruct "alethe" in
theorem alethe_only_function_chain (f g h : Int → Int) (a : Int)
    (h1 : f a = g a) (h2 : g a = h a) (h3 : h a = 7) : f a = 7 := by
  crush

end Toggle

/-! ## Optional native bit-vector reconstruction

This option deliberately widens the reconstruction trust boundary to Lean's native code
generator. The same goal fails under the default kernel-only policy and succeeds only when
the option is enabled. -/

section TrustedBvDecide
set_option crush.backend "cvc5"
set_option crush.timeout 30
set_option crush.trust "reconstruct"
set_option crush.reconstruct "core"

/-- error: crush: solver reported `unsat`, but reconstruction failed -/
#guard_msgs(error, substring := true) in
example (a b : BitVec 64) :
    (a &&& b) + (a ^^^ b) = a ||| b := by
  crush

set_option crush.reconstruct.trustBvDecide true in
theorem trusted_bv_decide (a b : BitVec 64) :
    (a &&& b) + (a ^^^ b) = a ||| b := by
  crush

#eval show Lean.CoreM Unit from do
  let axioms ← Lean.collectAxioms ``trusted_bv_decide
  unless axioms.any (·.toString.contains "._native.bv_decide.ax_") do
    throwError "trusted bit-vector reconstruction did not record its native axiom"
  if axioms.contains ``Crush.crushSorry then
    throwError "trusted bit-vector reconstruction used the SMT trust axiom"

end TrustedBvDecide

/-! ## Optional general native reconstruction

`native_decide` can execute arbitrary decision procedures, so this option has a broader
trusted base than the bit-vector-specific fallback above. -/

section TrustedNativeDecide
set_option crush.backend "cvc5"
set_option crush.timeout 30
set_option crush.trust "reconstruct"
set_option crush.reconstruct "core"

set_option crush.reconstruct.trustNativeDecide true in
theorem trusted_native_decide (a b : BitVec 8) :
    (a &&& b) + (a ^^^ b) = a ||| b := by
  crush

#eval show Lean.CoreM Unit from do
  let axioms ← Lean.collectAxioms ``trusted_native_decide
  unless axioms.any (·.toString.contains "._native.native_decide.ax_") do
    throwError "trusted native reconstruction did not record its native axiom"
  if axioms.contains ``Crush.crushSorry ||
      axioms.any (·.toString.contains "._native.bv_decide.ax_") then
    throwError "trusted native reconstruction used an unintended trust path"

end TrustedNativeDecide


/-! ## Valid steps that replay used to decline

Each theorem below declined before; the check after the section confirms that none uses
the trust axiom. -/

section DeclinedSteps
set_option crush.backend "cvc5"
set_option crush.trust "reconstruct"
set_option crush.reconstruct "alethe"
set_option crush.timeout 20

-- `subproof`, `bind` and `sko_*` are discharged structurally.
theorem alethe_subproof_bind_sko (r : Int → Int → Prop) (h : ∀ x, ∃ y, r x y)
    (h2 : ∀ x y, r x y → r y x) : ∃ a, r a 0 := by crush

-- Decoding fuel is charged only for `:named` expansion, not term nesting.
theorem alethe_deep70 (f : Int → Int) (a : Int) (h : f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (a)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 0) :
    f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (a)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) + 1 = 1 := by crush
theorem alethe_deep200 (f : Int → Int) (a : Int) (h : f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (a)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) = 0) :
    f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (f (a)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) + 1 = 1 := by crush

-- String literals are unescaped in one pass.
theorem alethe_string_accent (x y : String) (h : x = "é") (h2 : y = x ++ "b") :
    y = "éb" := by crush
theorem alethe_string_backslash (x y : String) (h : x = "\\") (h2 : y = x ++ "b") :
    y = "\\b" := by crush
theorem alethe_string_escape_text (x y : String) (h : x = "\\u{41}") (h2 : y = x ++ "b") :
    y = "\\u{41}b" := by crush

-- `choice` over a type without a `Nonempty` instance uses inhabitation evidence
-- from the facts (here `¬ ∀ x, q x`).
theorem alethe_choice_evidence (α : Type) (p q : α → Prop) (h : ∀ x, p x → q x)
    (h2 : ¬ ∀ x, q x) : ¬ ∀ x, p x := by crush
theorem alethe_choice_instance (α : Type) [Inhabited α] (p q : α → Prop)
    (h : ∀ x, p x → q x) (h2 : ¬ ∀ x, q x) : ¬ ∀ x, p x := by crush

end DeclinedSteps

open Lean Meta Crush Crush.Alethe in
run_meta do
  for name in [``alethe_subproof_bind_sko, ``alethe_deep70, ``alethe_deep200,
      ``alethe_string_accent, ``alethe_string_backslash, ``alethe_string_escape_text,
      ``alethe_choice_evidence, ``alethe_choice_instance] do
    if (← collectAxioms name).contains ``Crush.crushSorry then
      throwError "`{name}` was closed with the trust axiom"

-- The string decoder handles both escape forms and leaves other backslashes alone.
open Crush.Alethe in
#eval show IO Unit from do
  for (raw, expected) in [("\\u{e9}", "é"), ("\\u{5c}u{41}", "\\u{41}"), ("\\u0041", "A"),
      ("\\u{1F600}", "😀"), ("a\\b", "a\\b"), ("\\u{}", "\\u{}"), ("\\u{123456}", "\\u{123456}"),
      ("\\u12", "\\u12")] do
    unless decodeSmtString raw == expected do
      throw <| IO.userError s!"decodeSmtString {raw} = {decodeSmtString raw}, expected {expected}"

-- Anchor arguments lose their annotations; `collectNamed` still sees the names.
open Crush Crush.Alethe in
#eval show IO Unit from do
  let certificate := "unsat\n(\n(anchor :step t1 :args ((:= (x Int) (! (+ y 1) :named @sk))))\n\
    (step t1.t0 (cl (= x x)) :rule refl)\n(step t1 (cl (= x x)) :rule bind)\n)"
  let some parsed := parseProof certificate
    | throw <| IO.userError "could not parse the anchor certificate"
  let some (Command.anchor _ args) := parsed.commands[0]?
    | throw <| IO.userError "the first command is not an anchor"
  if toString (SMT.Sexp.list args) |>.contains "!" then
    throw <| IO.userError s!"anchor arguments kept an annotation: {SMT.Sexp.list args}"
  let named := (SMT.parseSexps certificate).foldl (fun acc s => collectNamed s acc) {}
  unless named.contains "@sk" do
    throw <| IO.userError "the anchor's `:named` binding was lost"

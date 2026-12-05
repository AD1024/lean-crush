import Crush

/-!
Nonlinear arithmetic first runs uninterpreted: a sound weakening that matches terms where
the nonlinear engine diverges. A genuinely nonlinear goal still uses the full query.
-/

namespace NonlinearAbstractionTests

set_option crush.backend "cvc5"
set_option crush.timeout 5
set_option crush.trust "reconstruct"

theorem mod_invariant (n i : Nat) (ret : Bool)
    (h1 : ret = false ↔ ∀ d, 2 ≤ d → d < i → n % d ≠ 0) (h2 : ¬ n % i = 0) (h3 : 2 ≤ i) :
    ret = false ↔ ∀ d : Nat, 2 ≤ d → d < i + 1 → n % d ≠ 0 := by crush

theorem cube_invariant (i x : Nat) (h1 : ∀ j < i, j * j * j ≤ x) (h2 : i * i * i ≤ x) :
    ∀ j < i + 1, j * j * j ≤ x := by crush

theorem genuinely_nonlinear (x : Int) (h : x * x = 4) (hp : x > 0) : x = 2 := by crush

/-- info: 'NonlinearAbstractionTests.mod_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mod_invariant

end NonlinearAbstractionTests

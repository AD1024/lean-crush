import Crush

/-!
Equations for constants a translation would leave uninterpreted: local definitions and
core library operations (`libraryTheory`). They join a deferred last query.
-/

namespace AutoEquationsTests

set_option crush.backend "cvc5"
set_option crush.timeout 5
set_option crush.trust "reconstruct"

def countDivisors (n : Nat) : Nat :=
  (List.range (n + 1)).filter (fun d => d > 0 ∧ n % d = 0) |>.length

def isPrime (n : Nat) : Prop := n > 1 ∧ countDivisors n = 2

-- A local definition, unmarked, is interpreted.
theorem not_prime_small (n : Nat) (h : n ≤ 1) : True ↔ ¬isPrime n := by crush

-- Library structure: `List.length` at a polymorphic and a concrete element type.
theorem length_nil_poly {α β : Type} (n i : β) (l : List α) (h : l = []) (h2 : n = i) :
    0 = l.length := by crush

theorem length_nil (l : List Nat) (h : l = []) : 0 = l.length := by crush

-- `Array.extract`, `Array.filter` and `Array.sum` on an empty range.
theorem filter_sum_empty (arr : Array Nat) :
    0 = (Array.filter (fun x => decide (x % 2 = 0)) (arr.extract 0 0)).sum := by crush

-- `++` is keyed by its instance: `List.cons_append` and `List.length_append` are added.
theorem length_of_append (xs ys : List Int) (h : xs.length = 2) (h2 : ys.length = 3) :
    (xs ++ ys).length = 5 := by crush

-- Interpreting a definition does not make a false goal provable.
/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
example (n : Nat) (h : n ≥ 2) : ¬isPrime n := by crush

end AutoEquationsTests

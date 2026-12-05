import Crush

/-! CPC replay of quantifier rewrites, closed rewrite conclusions, array views, and wide
resolution chains, with no fallback to core reconstruction. -/

set_option maxHeartbeats 4000000
set_option crush.backend "cvc5"
set_option crush.trust "reconstruct"
set_option crush.reconstruct "CPC"
set_option crush.reconstruct.fallback false
set_option crush.timeout 30

/-! Propositional skeletons: large atoms cost only their structure. -/

example (f : Int → Bool) (a : Array Int) (q : Int) :
    ((q ≥ 0 → (∀ x : Int, f (x + q) = true) ∨ (if q ≥ 1 then f a[q.toNat]! = true else False)) =
     (¬q ≥ 0 ∨ (∀ x : Int, f (x + q) = true) ∨ (if q ≥ 1 then f a[q.toNat]! = true else False))) := by
  crush_prop_skeleton

example (c : Prop) [Decidable c] (a b : Prop) : (if c then a else b) = ((c → a) ∧ (¬c → b)) := by
  crush_prop_skeleton

example (P : Int → Int → Prop) (B : Prop) :
    ((∀ x y : Int, P x y) → B) → (¬(∀ x y : Int, P x y) ∨ B) := by
  intro h; revert h; crush_prop_skeleton

/-- A skeleton that is not a tautology is declined. -/
example (x : Int) (h : x > 0) : x ≥ 0 := by
  first | (crush_prop_skeleton; fail "not a tautology") | omega

/-! End-to-end CPC replay. -/

-- Miniscoping: `∀ x, p ∨ q x` splits into `p ∨ ∀ x, q x`.
example (p : Prop) (q : Int → Prop) (h : ∀ x : Int, p ∨ q x) (hp : ¬p) : q 3 := by crush

-- A Nat-indexed invariant over array reads, bridged from its Int encoding.
example (a : Array Int) (n : Nat) (h : ∀ i : Nat, i < n → a[i]! > 0) (k : Nat) (hk : k < n) :
    a[k]! > 0 := by crush

-- Bool atoms chained with Prop equivalences.
example (f : Int → Bool) (h : ∀ x, f x = true) (y : Int) : f (y + 1) = true := by crush

-- Nested quantifiers whose bodies are rewritten under binders.
example (p : Int → Int → Prop) (h : ∀ x y : Int, x ≥ 0 → y ≥ 0 → p x y) : p 1 2 := by crush

-- A conditional whose condition is rewritten: congruence follows the new condition.
example (f : Int → Int) (a b x y : Int) (h : a = b)
    (hne : (if a > 0 then f x else f y) ≠ (if b > 0 then f x else f y)) : False := by crush

-- Congruence at an argument the function's type mentions: `Array.filter`'s default stop
-- index is its array's size.
example (arr : Array Nat) (i j : Nat) (h : i = j)
    (hne : (arr.extract 0 i).filter (fun x => x % 2 = 0) ≠
      (arr.extract 0 j).filter (fun x => x % 2 = 0)) : False := by crush

-- Congruence at a `Nat` argument from an equation the solver states over the integers:
-- against a cast, a sum, and a numeral.
example (g : Nat → Int) (n m : Nat) (h : n = m + 1) (hne : g n ≠ g (m + 1)) : False := by crush
example (g : Nat → Nat → Int) (n : Nat) (h : n = 0) (hne : g n n ≠ g 0 0) : False := by crush

/-! Assumptions whose encoding reads differently under a function or an array. -/

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

-- A truncated subtraction under a recursive function, at the harness's recursion limit.
set_option maxRecDepth 1000000 in
example (n x : Nat) (h : factorial (n - 1) = x)
    (step : 1 < n → factorial (n - 1) = (n - 1) * factorial (n - 1 - 1)) (hn : 1 < n) :
    x = (n - 1) * factorial (n - 1 - 1) := by crush

-- Division by a numeral under a function.
set_option maxRecDepth 1000000 in
example (f : Nat → Nat) (n : Nat) (h : 10 ≤ n → f (n / 10) = n / 10 % 10 + f (n / 10 / 10))
    (hn : 10 ≤ n) : f (n / 10) = n / 10 % 10 + f (n / 10 / 10) := by crush

-- An equation between reads of arrays of `Nat`, and a nested read.
example (a b : Array Nat) (i j : Nat) (h : a[i]! = b[j]!) : b[j]! = a[i]! := by crush
example (ind : Array Nat) (val : Array Int) (i : Nat) (x : Int) (h : val[ind[i]!]! = x) :
    x = val[ind[i]!]! := by crush

structure Run where
  cnt : Nat
  c : Char
  deriving Inhabited

-- A read with a bound proof under a quantifier, over a pushed array.
example (a : Array Run) (x : Run)
    (h : ∀ (i : Nat) (hi : i < (a.push x).size), (a.push x)[i].cnt > 0)
    (k : Nat) (hk : k < (a.push x).size) : (a.push x)[k]!.cnt > 0 := by crush

-- `Array.replicate` of `Nat`: its axiom speaks of nonnegative values.
example (n i : Nat) (h : i < n) : (Array.replicate n (0 : Nat))[i]! = 0 := by crush
example (n i k : Nat) (h : i < n) : (Array.replicate n k)[i]! = k := by crush

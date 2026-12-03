import Crush

/-! A quantifier whose variable is not used is syntactically an arrow. Over a proposition
it is an implication; over any other type it is still a quantifier, and is translated as
one. An empty domain makes such a hypothesis vacuous, and it must not prove anything. -/

set_option maxHeartbeats 4000000
set_option crush.backend "cvc5"
set_option crush.trust "reconstruct"
set_option crush.reconstruct "CPC"
set_option crush.reconstruct.fallback false
set_option crush.timeout 30

namespace UnusedBinderTests

structure Containers where
  votes : Nat × Nat → Prop
  deriving Inhabited

-- Under a quantified function, where the formula cannot stand as an opaque atom.
example (p : (Nat → Bool) → Nat → Prop)
    (h : ∀ (q : Nat → Bool), ∀ (_ : Containers) (n : Nat), q n = true → p q n)
    (q : Nat → Bool) (hq : q 3 = true) : p q 3 := by crush

example (p : Nat → Prop) (h : ∀ (_ : Unit) (n : Nat), p n) : p 3 := by crush
example (p : Nat → Prop) (h : ∀ n : Nat, Int → p n) : p 3 := by crush

-- Empty or possibly empty domains: `False` must not follow.
example (h : Empty → False) : True := by
  fail_if_success (have : False := by crush)
  trivial
example (α : Type) (h : α → False) : True := by
  fail_if_success (have : False := by crush)
  trivial
example (p : Prop) (h : ∀ _ : Nat, Empty → p) : True := by
  fail_if_success (have : p := by crush)
  trivial

end UnusedBinderTests

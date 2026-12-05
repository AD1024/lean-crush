import Crush

/-! # Shared certificate terms

The CPC parser substitutes each `define` by reference, so a certificate term is a graph
whose tree can be exponentially larger. Equality, hashing, rendering and the walks of
replay must cost time in the graph's size, not the tree's. -/

namespace SharedTermsTests
open Crush.SMT

/-- `x`, then `(f s s)` over the previous term, `n` times: a graph of `n + 1` nodes whose
tree has `2 ^ (n + 1) - 1`. -/
def shared : Nat → Sexp
  | 0 => .atom "x"
  | n + 1 => let s := shared n; .list #[.atom "f", s, s]

#guard
  let s := shared 80
  ((∅ : Std.HashSet Sexp).insert s).contains s && s == s &&
    s.toStringBounded.length < 3000 && hash s == hash s

-- A 16-bit multiplication's bit-blasted certificate. Replay used to walk its terms as
-- trees and never finished; now it declines and core reconstruction is tried.
/-- error: crush: solver reported `unsat`, but reconstruction failed -/
#guard_msgs(error, substring := true) in
set_option crush.backend "cvc5" in
set_option crush.trust "reconstruct" in
example (x y : BitVec 16) (h : x * y = 2#16) (hx : x.extractLsb 0 0 = 0#1)
    (hy : y.extractLsb 0 0 = 0#1) : False := by
  crush

end SharedTermsTests

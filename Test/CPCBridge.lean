import Crush

/-! The structural assumption bridge on the shapes a decoded assumption takes against its
Lean source fact, each proved by the bridge alone. Under the benchmark harness's
recursion limit a search that would stop at the default depth runs on, so the bridge has
to read these back without one. -/

open Lean Meta Elab Tactic Crush

namespace CPCBridgeTests

/-- Close `source ↔ target` with the structural bridge. -/
elab "cpc_bridge" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    let some (source, target) := (← instantiateMVars (← goal.getType)).iff?
      | throwError "not an equivalence"
    let some proof ← Crush.Replay.equivalentStructurally? source target
      | throwError "the bridge did not relate the two sides"
    goal.assign proof

set_option maxRecDepth 1000000

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-! Arithmetic the encoding guards, under a function: truncated subtraction, division. -/

example (n x : Nat) :
    fact (n - 1) = x ↔
      Int.ofNat (fact (if Int.ofNat n ≥ 1 then Int.ofNat n - 1 else 0).toNat) = Int.ofNat x := by
  cpc_bridge

example (n : Nat) :
    fact (n - 1) = (n - 1) * fact (n - 1 - 1) ↔
      Int.ofNat (fact (if Int.ofNat n ≥ 1 then Int.ofNat n - 1 else 0).toNat) =
        Int.ofNat ((if Int.ofNat n ≥ 1 then Int.ofNat n - 1 else 0).toNat *
          fact (if (if Int.ofNat n ≥ 1 then Int.ofNat n - 1 else 0) ≥ 1 then
            (if Int.ofNat n ≥ 1 then Int.ofNat n - 1 else 0) - 1 else 0).toNat) := by
  cpc_bridge

example (f : Nat → Nat) (n : Nat) :
    (10 ≤ n → f (n / 10) = n / 10 % 10 + f (n / 10 / 10)) ↔
      (10 ≤ Int.ofNat n → Int.ofNat (f (Int.ofNat n / 10).toNat) =
        Int.ofNat n / 10 % 10 + Int.ofNat (f (Int.ofNat n / 10 / 10).toNat)) := by
  cpc_bridge

/-- Arguments only `omega` relates: the atoms are aligned first. -/
example (f : Nat → Nat) (n x : Nat) :
    f (n + 1) = x ↔ Int.ofNat (f (Int.ofNat n + 2 - 1).toNat) = Int.ofNat x := by
  cpc_bridge

/-! Array views: a size, a read, a read of `Nat`s with the cast inside the conditional, and
a nested read. -/

example (out : Array Int) :
    out.size = 1 ↔ (FinArrayView.ofArray (FinArrayView.outside Int) out).len = 1 := by
  cpc_bridge

example (a b : Array Nat) (i j : Nat) :
    a[i]! = b[j]! ↔
      (if Int.ofNat i < (FinArrayView.ofArray (FinArrayView.outside Nat) a).len then
          Int.ofNat ((FinArrayView.ofArray (FinArrayView.outside Nat) a).data (Int.ofNat i))
        else Int.ofNat default) =
      (if Int.ofNat j < (FinArrayView.ofArray (FinArrayView.outside Nat) b).len then
          Int.ofNat ((FinArrayView.ofArray (FinArrayView.outside Nat) b).data (Int.ofNat j))
        else Int.ofNat default) := by
  cpc_bridge

example (ind : Array Nat) (val : Array Int) (i : Nat) (x : Int) :
    val[ind[i]!]! = x ↔
      (if (if Int.ofNat i < (FinArrayView.ofArray (FinArrayView.outside Nat) ind).len then
            Int.ofNat ((FinArrayView.ofArray (FinArrayView.outside Nat) ind).data (Int.ofNat i))
          else Int.ofNat default) < (FinArrayView.ofArray (FinArrayView.outside Int) val).len then
        (FinArrayView.ofArray (FinArrayView.outside Int) val).data
          (if Int.ofNat i < (FinArrayView.ofArray (FinArrayView.outside Nat) ind).len then
            Int.ofNat ((FinArrayView.ofArray (FinArrayView.outside Nat) ind).data (Int.ofNat i))
          else Int.ofNat default)
       else default) = x := by
  cpc_bridge

/-! A read with a bound proof under its bound, over a pushed array. -/

structure Run where
  cnt : Nat
  c : Char
  deriving Inhabited

example (runs : Array Run) (str : Array Char) (i j : Nat) :
    (∀ (k : Nat) (h : k < (runs.push { cnt := j - i, c := str[i]! }).size),
        (runs.push { cnt := j - i, c := str[i]! })[k].cnt > 0) ↔
      ∀ q : Int, q ≥ 0 →
        q < (FinArrayView.mk
            ((FinArrayView.ofArray (FinArrayView.outside Run) runs).len + 1)
            (FinArrayView.store (FinArrayView.ofArray (FinArrayView.outside Run) runs).data
              (FinArrayView.ofArray (FinArrayView.outside Run) runs).len
              (Run.mk (if Int.ofNat j ≥ Int.ofNat i then Int.ofNat j - Int.ofNat i else 0).toNat
                (if Int.ofNat i < (FinArrayView.ofArray (FinArrayView.outside Char) str).len then
                  (FinArrayView.ofArray (FinArrayView.outside Char) str).data (Int.ofNat i)
                else default)))).len →
        Int.ofNat ((FinArrayView.mk
            ((FinArrayView.ofArray (FinArrayView.outside Run) runs).len + 1)
            (FinArrayView.store (FinArrayView.ofArray (FinArrayView.outside Run) runs).data
              (FinArrayView.ofArray (FinArrayView.outside Run) runs).len
              (Run.mk (if Int.ofNat j ≥ Int.ofNat i then Int.ofNat j - Int.ofNat i else 0).toNat
                (if Int.ofNat i < (FinArrayView.ofArray (FinArrayView.outside Char) str).len then
                  (FinArrayView.ofArray (FinArrayView.outside Char) str).data (Int.ofNat i)
                else default)))).data q).1 > 0 := by
  cpc_bridge

end CPCBridgeTests

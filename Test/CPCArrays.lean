import Crush

/-!
CPC certificates over Crush's finite-array encoding. The SMT record decodes as
`FinArrayView`, a Lean array as its view, and read-over-write follows from `store`.
Replay is required: fallback is off.
-/

namespace CPCArraysTests

set_option crush.backend "cvc5"
set_option crush.timeout 10
set_option crush.trust "reconstruct"
set_option crush.reconstruct "cpc"
set_option crush.reconstruct.fallback false

theorem read_over_write_other (a : Array Int) (i j : Nat) (v : Int) (hi : i < a.size)
    (hj : j < a.size) (h : i ≠ j) : (a.set! i v)[j]! = a[j]! := by crush

theorem read_over_write_same (a : Array Int) (i : Nat) (v : Int) (hi : i < a.size) :
    (a.set! i v)[i]! = v := by crush

theorem push_size (a : Array Int) (v : Int) : (a.push v).size = a.size + 1 := by crush

/-! Arrays of `Nat`: elements are SMT integers, so reads decode with a cast and writes
recover the `Nat`. -/

theorem nat_array_invariant (a : Array Nat) (n : Nat) (h : ∀ q : Nat, q < a.size → a[q]! ≤ n)
    (k : Nat) (hk : k < a.size) : a[k]! ≤ n := by crush

theorem nat_array_write (a : Array Nat) (i : Nat) (hi : i < a.size) :
    (a.set! i (a[i]! + 1))[i]! = a[i]! + 1 := by crush

theorem nat_array_write_other (a : Array Nat) (i j : Nat) (hi : i < a.size) (hj : j < a.size)
    (h : i ≠ j) : (a.set! i (a[i]! + 1))[j]! = a[j]! := by crush

/-! `Array.replicate`: the encoding's contents function decodes as `replicateData`, whose
defining axiom is a lemma. -/

theorem replicate_read (n i : Nat) (h : i < n) : (Array.replicate n (0 : Int))[i]! = 0 := by
  crush

theorem replicate_size (n : Nat) (out : Array Int) (h : out = Array.replicate n 0) :
    out.size = n := by crush

theorem replicate_invariant (n : Nat) (out : Array Int) (h : out = Array.replicate n 7)
    (k : Nat) (hk : k < n) : out[k]! = 7 := by crush

/-- A read under its own bound: the guard is simplified away before the read is folded. -/
theorem bounded_read (out spm : Array Int) (f : Int → Int)
    (h : ∀ i < spm.size, out[i]! + f spm[i]! = 0) (k : Nat) (hk : k < spm.size) :
    out[k]! + f spm[k]! = 0 := by crush

/-! Facts quantified over arrays decode as facts over valid views; the bridge turns the
bound view back into an array. -/

theorem array_quantified (f : Array Int → Nat → Int)
    (h : ∀ (a : Array Int) (k : Nat), k < a.size → f a k = a[k]! + 1)
    (b : Array Int) (hb : 0 < b.size) : f b 0 = b[0]! + 1 := by crush

theorem nat_array_quantified (f : Array Nat → Nat → Nat)
    (h : ∀ (a : Array Nat) (k : Nat), k < a.size → f a k = a[k]! + 1)
    (b : Array Nat) (hb : 0 < b.size) : f b 0 = b[0]! + 1 := by crush

/-- A hint quantified over an array and a predicate: cvc5 prints the function-typed binder
differently from the query, so the assumption is matched to its fact by content. -/
theorem predicate_quantified
    (snoc : ∀ (arr : Array Nat) (p : Nat → Bool), ∀ i, i < arr.size →
      (Array.filter p (Array.extract arr 0 i)).sum + (if p arr[i]! then arr[i]! else 0) =
        (Array.filter p (Array.extract arr 0 (i + 1))).sum)
    (a : Array Nat) (q : Nat → Bool) (k : Nat) (hk : k < a.size) (hq : q a[k]! = true)
    (s : Nat) (hs : s = (Array.filter q (a.extract 0 k)).sum) :
    s + a[k]! = (Array.filter q (a.extract 0 (k + 1))).sum := by crush

/-- A function of an array applied to a swap under known bounds. -/
theorem swap_under_bounds (f : Array Int → Int) (a : Array Int) (m : Nat) (h1 : m < a.size)
    (h2 : m - 1 < a.size)
    (h : m < a.size → m - 1 < a.size → f ((a.set! (m - 1) a[m]!).set! m a[m - 1]!) = f a) :
    f ((a.set! (m - 1) a[m]!).set! m a[m - 1]!) = f a := by crush

/-- Congruence through a function of an array, and of a `Nat`. -/
theorem array_congruence (f : Array Int → Int) (a b : Array Int) (h : a = b) (h2 : f a = 3) :
    f b = 3 := by crush

theorem nat_congruence (g : Nat → Int) (m n : Nat) (h : m = n) (h2 : g m > 0) : g n > 0 := by
  crush

/-- An array whose elements are an opaque structure, read under a quantifier. -/
structure Row where
  cells : Array Nat
  width : Nat
  width_eq : cells.size = width

instance : Inhabited Row := ⟨⟨#[], 0, rfl⟩⟩

theorem structure_array_invariant (rows : Array Row) (index : Array Nat)
    (h : ∀ q : Nat, q < index.size → index[q]! ≤ rows[q]!.width)
    (k : Nat) (hk : k < index.size) : index[k]! ≤ rows[k]!.width := by crush

/-- info: 'CPCArraysTests.read_over_write_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms read_over_write_other

end CPCArraysTests

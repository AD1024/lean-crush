/-!
# The finite-array view used by certificate replay

Crush encodes `Array α` as an SMT record of a logical length and a total index function,
with one fixed padding value past the length. Certificate replay decodes that record as
`FinArrayView`, and a Lean array `a` as `FinArrayView.ofArray (outside α) a`. The lemmas
relate Crush's lowerings of `size`, `a[i]!`, `set!` and `push` to the view, so replay can
bridge a decoded assumption back to the Lean fact it came from.
-/

namespace Crush
universe u

@[ext] structure FinArrayView (α : Type u) where
  len : Int
  data : Int → α

namespace FinArrayView
variable {α : Type u}

noncomputable def outside (α : Type u) [h : Nonempty α] : α := Classical.choice h

def store (f : Int → α) (i : Int) (v : α) : Int → α := fun j => if j = i then v else f j

def ofArray (o : α) (a : Array α) : FinArrayView α :=
  ⟨a.size, fun i => if 0 ≤ i ∧ i < a.size then a.getD i.toNat o else o⟩

def toArray (v : FinArrayView α) : Array α := Array.ofFn (n := v.len.toNat) fun k => v.data k

@[simp] theorem ofArray_len (o : α) (a : Array α) : (ofArray o a).len = a.size := rfl

theorem store_apply (f : Int → α) (i j : Int) (v : α) :
    store f i v j = if j = i then v else f j := rfl

/-- Read over write at another index (`arrays_read_over_write`). -/
theorem store_ne (f : Int → α) {i j : Int} (v : α) (h : ¬i = j) : store f i v j = f j := by
  simp only [store]; rw [ite_eq_right (fun e => h e.symm)]

/-- Read over write at the written index (`arrays_read_over_write_1`). -/
@[simp] theorem store_self (f : Int → α) (i : Int) (v : α) : store f i v i = v := by
  simp [store]

/-- The written index or the old value (`arrays_read_over_write_contra`). -/
theorem store_eq_or (f : Int → α) (i j : Int) (v : α) : i = j ∨ store f i v j = f j := by
  by_cases h : i = j
  · exact Or.inl h
  · exact Or.inr (store_ne f v h)

@[simp] theorem toArray_ofArray (o : α) (a : Array α) : toArray (ofArray o a) = a := by
  apply Array.ext
  · simp [toArray, ofArray]
  · intro k h1 h2
    simp [toArray, ofArray] at h1 ⊢

/-- The view determines the array. -/
theorem ofArray_inj {o : α} {a b : Array α} (h : ofArray o a = ofArray o b) : a = b := by
  have := congrArg toArray h
  simpa using this

theorem getElem!_eq [Inhabited α] (o : α) (a : Array α) (i : Nat) :
    a[i]! = if (i : Int) < (ofArray o a).len then (ofArray o a).data i else default := by
  by_cases h : i < a.size
  · have h' : (i : Int) < a.size := by omega
    simp [ofArray, h', h, Array.getD, getElem!_pos, Int.toNat_natCast]
  · have h' : ¬ (i : Int) < a.size := by omega
    simp [ofArray, h', getElem!_neg, h]

/-- `getElem!_eq` once the bound has been normalized to `Nat`. -/
theorem getElem!_eq_nat [Inhabited α] (o : α) (a : Array α) (i : Nat) :
    a[i]! = if i < a.size then (ofArray o a).data i else default := by
  rw [getElem!_eq o a i]
  simp only [ofArray_len, Int.ofNat_lt]

/-- An in-bounds read of the view is the array read. Under a bound such as
`∀ i, i < a.size → …`, `simp` reduces the read's own guard first and leaves this form. -/
theorem data_eq_getElem! [Inhabited α] (o : α) (a : Array α) (i : Nat) (h : i < a.size) :
    (ofArray o a).data i = a[i]! := by
  rw [getElem!_eq_nat o a i, ite_eq_left h]

/-- A guarded array read is the read itself: what remains of a decoded read once
`data_eq_getElem!` has folded its in-bounds branch. -/
theorem ite_getElem! [Inhabited α] (a : Array α) (i : Nat) :
    (if i < a.size then a[i]! else default) = a[i]! := by
  split
  · rfl
  · next h => simp [getElem!_neg, h]

theorem ite_getElem!_natCast (a : Array Nat) (i : Nat) :
    (if i < a.size then ((a[i]! : Nat) : Int) else ((default : Nat) : Int)) = ((a[i]! : Nat) : Int) := by
  rw [← apply_ite (Nat.cast : Nat → Int), ite_getElem!]

/-- `getElem!_eq_nat` for an array of `Nat`, whose elements the SMT encoding reads as `Int`. -/
theorem getElem!_eq_natCast (o : Nat) (a : Array Nat) (i : Nat) :
    ((a[i]! : Nat) : Int) =
      if i < a.size then (((ofArray o a).data i : Nat) : Int) else ((default : Nat) : Int) := by
  rw [getElem!_eq_nat o a i]
  split <;> rfl

theorem set!_eq (o : α) (a : Array α) (i : Nat) (v : α) :
    ofArray o (a.set! i v) = if (i : Int) < (ofArray o a).len
      then ⟨(ofArray o a).len, store (ofArray o a).data i v⟩ else ofArray o a := by
  by_cases h : i < a.size
  · have h' : (i : Int) < a.size := by omega
    simp only [ofArray_len, h', ite_true]
    ext j
    · show ((a.set! i v).size : Int) = a.size
      rw [Array.size_set!]
    · show (if 0 ≤ j ∧ j < ((a.set! i v).size : Int) then (a.set! i v).getD j.toNat o else o) =
        store (fun k => if 0 ≤ k ∧ k < (a.size : Int) then a.getD k.toNat o else o) i v j
      rw [Array.size_set!, store_apply]
      by_cases hj : j = (i : Int)
      · subst hj
        rw [ite_eq_left ⟨by omega, h'⟩, ite_eq_left rfl]
        simp [Array.getD, Array.set!, h]
      · rw [ite_eq_right hj]
        by_cases hr : 0 ≤ j ∧ j < (a.size : Int)
        · rw [ite_eq_left hr, ite_eq_left hr]
          have hk : j.toNat < a.size := by omega
          have hne : i ≠ j.toNat := by omega
          simp [Array.getD, Array.set!, hk, hne]
        · rw [ite_eq_right hr, ite_eq_right hr]
  · have h' : ¬ (i : Int) < a.size := by omega
    simp only [ofArray_len, h', ite_false]
    have : a.set! i v = a := by simp [Array.set!, Array.setIfInBounds, h]
    rw [this]

theorem push_eq (o : α) (a : Array α) (v : α) :
    ofArray o (a.push v) = ⟨(ofArray o a).len + 1, store (ofArray o a).data (ofArray o a).len v⟩ := by
  ext j
  · show ((a.push v).size : Int) = (a.size : Int) + 1
    simp
  · show (if 0 ≤ j ∧ j < ((a.push v).size : Int) then (a.push v).getD j.toNat o else o) =
      store (fun i => if 0 ≤ i ∧ i < (a.size : Int) then a.getD i.toNat o else o) a.size v j
    simp only [store_apply, Array.size_push]
    by_cases hj : j = (a.size : Int)
    · subst hj
      rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left rfl]
      simp [Array.getD]
    · rw [ite_eq_right hj]
      by_cases hr : 0 ≤ j ∧ j < (a.size : Int)
      · have hr' : 0 ≤ j ∧ j < ((a.size + 1 : Nat) : Int) := ⟨hr.1, by omega⟩
        rw [ite_eq_left hr', ite_eq_left hr]
        have hk : j.toNat < a.size := by omega
        simp [Array.getD, hk, Array.getElem_push, show j.toNat < a.size + 1 by omega]
      · have hr' : ¬ (0 ≤ j ∧ j < ((a.size + 1 : Nat) : Int)) := by omega
        rw [ite_eq_right hr', ite_eq_right hr]

/-- `set!_eq` once lengths and the bound have been normalized to `Nat`. -/
theorem set!_eq_nat (o : α) (a : Array α) (i : Nat) (v : α) :
    ofArray o (a.set! i v) = if i < a.size
      then ⟨(a.size : Int), store (ofArray o a).data i v⟩ else ofArray o a := by
  rw [set!_eq o a i v]
  simp only [ofArray_len, Int.ofNat_lt]

/-- An in-bounds write of the view is the array write: what remains of a decoded `set!`
once `simp` has reduced its guard under a known bound. -/
theorem mk_store_eq_set! (o : α) (a : Array α) (i : Nat) (v : α) (h : i < a.size) :
    (⟨(a.size : Int), store (ofArray o a).data i v⟩ : FinArrayView α) =
      ofArray o (a.set! i v) := by
  rw [set!_eq_nat o a i v, ite_eq_left h]

/-- A guarded array write is the write itself: what remains of a decoded `set!` once
`mk_store_eq_set!` has folded its in-bounds branch. -/
theorem ite_set! (o : α) (a : Array α) (i : Nat) (v : α) :
    (if i < a.size then ofArray o (a.set! i v) else ofArray o a) = ofArray o (a.set! i v) := by
  split
  · rfl
  · next h =>
    have : a.set! i v = a := by simp [Array.set!, Array.setIfInBounds, h]
    rw [this]

/-- `push_eq` once lengths have been normalized to `Nat`. -/
theorem push_eq_nat (o : α) (a : Array α) (v : α) :
    ofArray o (a.push v) = ⟨(a.size : Int) + 1, store (ofArray o a).data (a.size : Int) v⟩ := by
  rw [push_eq o a v]
  simp only [ofArray_len]

/-- An in-bounds read of a pushed view, as `simp` leaves it once the view's `data` field is
projected: the read of the pushed array. -/
theorem store_push_eq_getElem! [Inhabited α] (o : α) (a : Array α) (v : α) (i : Nat)
    (h : i < (a.push v).size) :
    store (ofArray o a).data (a.size : Int) v (i : Int) = (a.push v)[i]! := by
  have read := data_eq_getElem! o (a.push v) i h
  rw [push_eq_nat] at read
  exact read

/-- The validity condition for the view of an array of `Nat`: in-bounds elements are
nonnegative as SMT integers, and the rest are the padding. -/
theorem ofArray_valid_nat (o : Nat) (a : Array Nat) :
    (ofArray o a).len ≥ 0 ∧ ∀ i : Int,
      (i ≥ 0 ∧ i < (ofArray o a).len → Int.ofNat ((ofArray o a).data i) ≥ 0) ∧
      (¬(i ≥ 0 ∧ i < (ofArray o a).len) → Int.ofNat ((ofArray o a).data i) = Int.ofNat o) := by
  refine ⟨by simp, fun i => ⟨fun _ => Int.natCast_nonneg _, fun h => ?_⟩⟩
  have h' : ¬(0 ≤ i ∧ i < (a.size : Int)) := h
  simp [ofArray, h']

/-- A view with nonnegative length that is `o` outside its bounds is the view of an array.
A fact quantified over arrays decodes as one over views guarded by this validity
condition; this is what turns the bound view back into an array. -/
theorem exists_ofArray (o : α) (v : FinArrayView α)
    (h : v.len ≥ 0 ∧ ∀ i : Int, ¬(i ≥ 0 ∧ i < v.len) → v.data i = o) :
    ∃ a : Array α, v = ofArray o a := by
  refine ⟨toArray v, ?_⟩
  have size : ((toArray v).size : Int) = v.len := by
    simp only [toArray, Array.size_ofFn]
    omega
  ext i
  · exact size.symm
  · show v.data i =
      if 0 ≤ i ∧ i < ((toArray v).size : Int) then (toArray v).getD i.toNat o else o
    by_cases hi : 0 ≤ i ∧ i < v.len
    · have hk : i.toNat < v.len.toNat := by omega
      have index : ((i.toNat : Nat) : Int) = i := by omega
      rw [ite_eq_left (by rw [size]; exact hi)]
      simp [toArray, Array.getD, hk, index]
    · rw [ite_eq_right (by rw [size]; exact hi)]
      exact h.2 i hi

/-- `exists_ofArray` from the validity condition as Crush asserts it. -/
theorem exists_ofArray_of_valid {o : α} {v : FinArrayView α}
    (h : v.len ≥ 0 ∧ ∀ i : Int, (i ≥ 0 ∧ i < v.len) ∨ v.data i = o) :
    ∃ a : Array α, v = ofArray o a :=
  exists_ofArray o v ⟨h.1, fun i hi => (h.2 i).resolve_left hi⟩

/-- `exists_ofArray` from the validity condition asserted for an array of `Nat`. -/
theorem exists_ofArray_of_valid_nat {o : Nat} {v : FinArrayView Nat}
    (h : v.len ≥ 0 ∧ ∀ i : Int,
      (i ≥ 0 ∧ i < v.len → Int.ofNat (v.data i) ≥ 0) ∧
      (¬(i ≥ 0 ∧ i < v.len) → Int.ofNat (v.data i) = Int.ofNat o)) :
    ∃ a : Array Nat, v = ofArray o a :=
  exists_ofArray o v ⟨h.1, fun i hi => Int.ofNat.inj ((h.2 i).2 hi)⟩

/-- The contents of `Array.replicate n v`, with the length as the SMT integer it is
encoded by: what Crush's `array_replicate` function denotes. -/
def replicateData (o : α) (n : Int) (v : α) : Int → α :=
  (ofArray o (Array.replicate n.toNat v)).data

/-- The axiom Crush asserts for `array_replicate`. -/
theorem replicateData_apply (o : α) (n : Int) (v : α) (i : Int) :
    replicateData o n v i = if i ≥ 0 ∧ i < n then v else o := by
  have size : ((Array.replicate n.toNat v).size : Int) = max n 0 := by
    rw [Array.size_replicate]; omega
  show (if 0 ≤ i ∧ i < ((Array.replicate n.toNat v).size : Int)
      then (Array.replicate n.toNat v).getD i.toNat o else o) = _
  by_cases h : 0 ≤ i ∧ i < n
  · have hi : i.toNat < n.toNat := by omega
    rw [ite_eq_left (by rw [size]; omega), ite_eq_left (by omega)]
    simp [Array.getD, hi]
  · rw [ite_eq_right (by rw [size]; omega), ite_eq_right (by omega)]

/-- The axiom for an array of `Nat`, whose value the SMT encoding reads as a nonnegative
`Int`. -/
theorem replicateData_apply_nat (o : Nat) (n value i : Int) (h : value ≥ 0) :
    Int.ofNat (replicateData o n value.toNat i) =
      if i ≥ 0 ∧ i < n then value else Int.ofNat o := by
  rw [replicateData_apply]
  split
  · exact Int.toNat_of_nonneg h
  · rfl

theorem replicate_eq (o : α) (n : Nat) (v : α) :
    ofArray o (Array.replicate n v) = ⟨(n : Int), replicateData o n v⟩ := by
  ext i
  · simp [ofArray]
  · simp [replicateData]

/-- Crush's validity condition for the view of a Lean array, in the shape the SMT
well-formedness predicate decodes to. -/
theorem ofArray_valid (o : α) (a : Array α) :
    (ofArray o a).len ≥ 0 ∧ ∀ i : Int, (i ≥ 0 ∧ i < (ofArray o a).len) ∨ (ofArray o a).data i = o := by
  refine ⟨by simp, fun i => ?_⟩
  by_cases h : 0 ≤ i ∧ i < (a.size : Int)
  · exact Or.inl ⟨h.1, h.2⟩
  · exact Or.inr (by simp [ofArray, h])

end FinArrayView
end Crush

import Crush

/-!
Retargeting a user type to SMT's **Array theory** via the metaprogramming API.

This demonstrates the extension layer end-to-end: a `@[crush_translate_sort]` handler
maps a Lean type to the theory sort `(Array K V)`, and `@[crush_translate]` handlers
map its operations to `select`/`store`/`const`. No change to the core translator is
needed — the whole encoding is user code.

`AMap κ ν` is a *total* map (every key has a value), which is exactly SMT's array
model: `(Array K V)` is a total function `K → V`. `get`/`set` are `select`/`store`.
The `.totalMap` encoding adds a validity predicate when keys or values need a guard.
-/

open Crush Crush.SMT

/-- A total map — SMT's array model exactly: a total function from keys to values.
The Lean model is honest (a wrapped `κ → ν`), but translation replaces the type and
its operations wholesale with the Array theory, so only the operation *signatures*
drive the encoding. -/
structure AMap (κ : Type) (ν : Type) where
  fn : κ → ν

namespace AMap
def get {κ ν : Type} (m : AMap κ ν) (k : κ) : ν := m.fn k
def set {κ ν : Type} [DecidableEq κ] (m : AMap κ ν) (k : κ) (v : ν) : AMap κ ν :=
  ⟨fun k' => if k' = k then v else m.fn k'⟩
end AMap
-- Note: SMT's constant array `((as const (Array K V)) v)` is *not* demonstrated here.
-- It needs a sort-annotated (`as`) qualified identifier, which the current `SMT.Ident`
-- IR (`symb`/`indexed`) cannot express — a real IR gap, not a handler-API limitation.
-- `select`/`store` need no annotation and are fully reachable from user handlers.

/-! ## The encoding, as user metaprograms

The sort handler encodes `AMap K V` as a total map read by `AMap.get`, which crush turns
into `(Array ⟦K⟧ ⟦V⟧)`. The operation handlers turn `get`/`set` into `select`/`store`. -/

open Lean in
def amapLookup (k v : Expr) : Expr := mkApp2 (mkConst ``AMap.get) k v

@[crush_translate_sort]
def amapSort : SortHandler := fun ctx => do
  let .const ``AMap _ := ctx.fn | return none
  let #[k, v] := ctx.args | return none
  return some (.totalMap k v (amapLookup k v))

-- An operation applies only to maps encoded with `AMap.get` as their lookup.
open Lean in
def amapEncoded (k v : Expr) : TranslateM Bool :=
  return (← totalMapEncoding? (mkApp2 (mkConst ``AMap) k v) (amapLookup k v)).isSome

-- The view's key guard matches the map's validity predicate: no SMT key stands for a
-- key of an empty type.
open Lean in
run_meta do
  let key := mkConst ``Empty
  let (guard, _) ← TranslateM.run {} do
    let some view ← totalMapEncoding? (mkApp2 (mkConst ``AMap) key (mkConst ``Int))
        (amapLookup key (mkConst ``Int))
      | throwError "`AMap Empty Int` has no total-map view"
    view.keyGuard (.const "k")
  unless guard matches some (.lit (.bool false)) do
    throwError "the key guard of `AMap Empty Int` is not `false`"

@[crush_translate]
def amapGet : TranslationHandler := fun ctx => do
  let .const ``AMap.get _ := ctx.fn | return none
  -- `@AMap.get κ ν m k` — the two leading type args are dropped by the encoding.
  let #[kTy, vTy, m, k] := ctx.args | return none
  unless ← amapEncoded kTy vTy do return none
  return some (smt| (select $(← ctx.emitTerm m) $(← ctx.emitTerm k)))

@[crush_translate]
def amapSet : TranslationHandler := fun ctx => do
  let .const ``AMap.set _ := ctx.fn | return none
  -- `@AMap.set κ ν inst m k v` — drop the two type args and the `DecidableEq` instance.
  -- A Lean key and value keep the array valid.
  let #[kTy, vTy, _, m, k, v] := ctx.args | return none
  unless ← amapEncoded kTy vTy do return none
  return some (smt| (store $(← ctx.emitTerm m) $(← ctx.emitTerm k) $(← ctx.emitTerm v)))

set_option crush.trust "trust"

/-! ## The SMT Array axioms now hold for `AMap`, for free

These are the read-over-write axioms of the theory of arrays. `crush` proves them
because the encoding put the operations into that theory — none of this is asserted
in Lean. -/

-- Read-over-write, same key: `get (set m k v) k = v`.
theorem amap_row_same (m : AMap Int Int) (k v : Int) :
    AMap.get (AMap.set m k v) k = v := by crush

-- Read-over-write, different key: `k₁ ≠ k₂ → get (set m k₁ v) k₂ = get m k₂`.
theorem amap_row_diff (m : AMap Int Int) (k₁ k₂ v : Int) (h : k₁ ≠ k₂) :
    AMap.get (AMap.set m k₁ v) k₂ = AMap.get m k₂ := by crush

-- Extensionality-flavored: two stores at the same key/value agree.
theorem amap_store_congr (m : AMap Int Int) (k v w : Int) (h : v = w) :
    AMap.set m k v = AMap.set m k w := by crush

-- A mixed key/value instantiation `AMap Int Bool` uses `(Array Int Bool)`.
theorem amap_bool_row (m : AMap Int Bool) (k : Int) (b : Bool) :
    AMap.get (AMap.set m k b) k = b := by crush

-- Negative test: a *false* array fact must be refuted, not closed. `get (set m k v) k`
-- is `v`, not necessarily anything else, so `= w` for an unrelated `w` is false.
/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
theorem amap_row_false (m : AMap Int Int) (k v w : Int) :
    AMap.get (AMap.set m k v) k = w := by crush

/-! ## Guarded keys and values

A valid array holds a valid value at every Lean key and one padding value at every other
key, so each map has exactly one array. -/

theorem amap_nat_row_same (m : AMap Nat Int) (k : Nat) (v : Int) :
    AMap.get (AMap.set m k v) k = v := by crush

theorem amap_nat_row_diff (m : AMap Nat Int) (k₁ k₂ : Nat) (v : Int) (h : k₁ ≠ k₂) :
    AMap.get (AMap.set m k₁ v) k₂ = AMap.get m k₂ := by crush

-- Maps that agree on every Lean key are equal, since both pad the other keys.
theorem amap_nat_ext (m₁ m₂ : AMap Nat Int) (h : ∀ k, AMap.get m₁ k = AMap.get m₂ k) :
    m₁ = m₂ := by crush

theorem amap_nat_values (m : AMap Int Nat) (k : Int) : 0 ≤ ((AMap.get m k : Nat) : Int) := by crush

structure Account where
  id : Nat
  deriving DecidableEq

theorem amap_structure_key (m : AMap Account Int) (k : Account) (v : Int) :
    AMap.get (AMap.set m k v) k = v := by crush

-- Two written forms of one map type share an encoding.
def Score := Int

theorem amap_alias (m : AMap Score Int) (m' : AMap Int Int) (k : Int) (h : m' = m) :
    AMap.get m' k = AMap.get m k := by crush

-- A map with no keys is unique, so agreeing value encodings share one padding value.
theorem amap_alias_pad (m₁ : AMap Empty (AMap Score Int)) (m₂ : AMap Empty (AMap Int Int)) :
    m₁ = m₂ := by crush

structure Box (α : Type) where
  x : α

abbrev Count := Nat

theorem amap_builtin_alias_pad (m₁ : AMap Empty (Box Count)) (m₂ : AMap Empty (Box Nat)) :
    m₁ = m₂ := by crush

theorem amap_array_alias_pad (m₁ : AMap Empty (Array Count)) (m₂ : AMap Empty (Array Nat)) :
    m₁ = m₂ := by crush

-- A key type encoded differently from its abbreviation gets its own declarations.
abbrev Flag := Bool

@[crush_translate_sort]
def flagSort : SortHandler := fun ctx => do
  let .const ``Flag _ := ctx.fn | return none
  return some (.full (.app (.indexed "BitVec" #[.inr 1]) #[]))

opaque observe {κ : Type} : AMap κ Nat → Int

theorem amap_abbrev_identity (m₁ : AMap Flag Nat) (m₂ : AMap Bool Nat) :
    observe m₁ + observe m₂ = observe m₂ + observe m₁ := by crush

/-! A map inside its own value type makes that datatype opaque, from either direction. -/

inductive Tree where
  | leaf (n : Nat)
  | node (children : AMap Nat Tree)

theorem amap_cycle_tree_first (t : Tree) (c : AMap Nat Tree) (j : Nat) (h : AMap.get c 0 = t)
    (hj : j ≠ 0) : AMap.get (AMap.set c j t) 0 = t := by crush

theorem amap_cycle_map_first (c : AMap Nat Tree) (t : Tree) (j : Nat) (h : AMap.get c 0 = t)
    (hj : j ≠ 0) : AMap.get (AMap.set c j t) 0 = t := by crush

import Crush

/-!
A sort handler states its encoding: `.sameAs T` shares `T`'s sort and validity predicate,
and `.full s` claims every value of `s`. Lean passes values between a type and its normal
form, so an encoding that gives a sort they share a different owner is refused.
`ctx.emitSort` only looks a sort up.
-/

open Lean Meta Crush

namespace SoundnessSortHandlerValidity

set_option crush.timeout 5

/-! An alias that delegates to its definition keeps the datatype's `wf` predicate. -/

structure Packet where
  n : Nat

def Alias := Packet

@[crush_translate_sort]
def aliasSort : SortHandler := fun ctx => do
  let .const ``Alias _ := ctx.fn | return none
  return some (.sameAs (← whnf ctx.fn))

example : True := by
  have h : ∀ (b : Alias) (p : Bool), (0 : Int) ≤
      (((if p then b else ⟨0⟩ : Packet).n : Nat) : Int) :=
    fun _ _ => Int.natCast_nonneg _
  fail_if_success have : False := by crush
  set_option crush.backend "cvc5" in
  fail_if_success have : False := by crush
  trivial

-- Delegation still lets the alias use the datatype's selectors.
theorem alias_selector (b : Alias) (h : (b : Packet).n = 2) : (b : Packet).n + 1 = 3 := by
  crush

def MaybeEmpty := Option Empty

@[crush_translate_sort]
def maybeEmptySort : SortHandler := fun ctx => do
  let .const ``MaybeEmpty _ := ctx.fn | return none
  return some (.sameAs (← whnf ctx.fn))

example : True := by
  have h : ∀ a : MaybeEmpty, a = (none : Option Empty) := fun a =>
    Option.casesOn (motive := fun x : Option Empty => x = none) a rfl (fun e => e.elim)
  fail_if_success have : False := by crush
  trivial

-- Claiming every value of the generated datatype for an alias of it is refused.
def FullAlias := Packet

@[crush_translate_sort]
def fullAliasSort : SortHandler := fun ctx => do
  let .const ``FullAlias _ := ctx.fn | return none
  return some (.full (← ctx.emitSort (mkConst ``Packet)))

/-- error: crush: a sort handler encodes -/
#guard_msgs(error, substring := true) in
example : ∃ b : FullAlias, ((b : Packet).n : Int) < 0 := by crush

/-! `Int` for an alias of `Nat` is refused unless it shares `Nat`'s encoding, also through a
`define-sort` synonym. A refused premise is skipped; a refused goal is an error. -/

def SignedNat := Nat

def decodeNat (n : SignedNat) : Int :=
  let n : Nat := n
  if n % 2 == 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)

@[crush_translate_sort]
def signedNatSort : SortHandler := fun ctx => do
  let .const ``SignedNat _ := ctx.fn | return none
  return some (.full (.app (.symb "Int") #[]))

@[crush_lower decodeNat]
def decodedValue : LoweringHandler := fun ctx => do
  let #[n] := ctx.args | return none
  return some (← ctx.emitTerm n)

/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
example : False := by
  have witness : ∃ n : SignedNat, decodeNat n = -1 := ⟨(1 : Nat), by decide⟩
  crush

-- Both goals are false. With `n ≥ 0` the first would be proved; without it, the second.
/-- error: crush: a sort handler encodes -/
#guard_msgs(error, substring := true) in
example : ∀ n : SignedNat, decodeNat n ≠ -1 := by crush

/-- error: crush: a sort handler encodes -/
#guard_msgs(error, substring := true) in
example : ∃ n : SignedNat, (Nat.cast n : Int) < 0 := by crush

def Number := Nat

@[crush_translate_sort]
def numberSort : SortHandler := fun ctx => do
  let .const ``Number _ := ctx.fn | return none
  let s ← ctx.declare "test.number" "Number" fun name =>
    pure #[.defSort name #[] (.app (.symb "Int") #[])]
  return some (.full (.app (.symb s) #[]))

/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
example : False := by
  have h : ∀ n : Number, 0 ≤ (Nat.cast n : Int) := fun _ => Int.natCast_nonneg _
  crush

def SharedNat := Nat

@[crush_translate_sort]
def sharedNatSort : SortHandler := fun ctx => do
  let .const ``SharedNat _ := ctx.fn | return none
  return some (.sameAs (mkConst ``Nat))

theorem shared_nat_guarded (n : SharedNat) : (0 : Int) ≤ (Nat.cast n : Int) := by crush

/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
example : ∃ n : SharedNat, (Nat.cast n : Int) < 0 := by crush

/-! Lookups decide nothing: the handler's result does. -/

def Amount := Int

@[crush_translate_sort]
def amountSort : SortHandler := fun ctx => do
  let .const ``Amount _ := ctx.fn | return none
  let natural ← ctx.emitSort (mkConst ``Nat)
  let underlying ← ctx.emitSort (← whnf ctx.fn)
  unless natural == underlying do return none
  return some (.sameAs (← whnf ctx.fn))

example : True := by
  have witness : ∃ x : Amount, x = (-1 : Int) := ⟨(-1 : Int), rfl⟩
  fail_if_success have : False := by crush
  trivial

structure Box (α : Type) where
  val : α

@[crush_translate_sort]
def boxSort : SortHandler := fun ctx => do
  let .const ``Box _ := ctx.fn | return none
  let #[α] := ctx.args | return none
  let integer ← ctx.emitSort (mkConst ``Int)
  unless integer == (← ctx.emitSort α) do return none
  return some (.sameAs α)

@[crush_lower Box.val]
def boxVal : LoweringHandler := fun ctx => do
  let #[_, b] := ctx.args | return none
  return some (← ctx.emitTerm b)

/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
example : False := by
  have h : ∀ b : Box Nat, (0 : Int) ≤ (b.val : Int) := fun b => Int.natCast_nonneg _
  crush

-- A lookup of a guarded type does not make a sort built without it partial.
structure Mask (α : Type) where
  bits : BitVec 8

@[crush_translate_sort]
def maskSort : SortHandler := fun ctx => do
  let .const ``Mask _ := ctx.fn | return none
  let #[key] := ctx.args | return none
  unless (← ctx.emitSort key) == SMT.SSort.app (.symb "Int") #[] do return none
  return some (.full (.app (.indexed "BitVec" #[.inr 8]) #[]))

@[crush_lower Mask.bits]
def maskBits : LoweringHandler := fun ctx => do
  let #[_, m] := ctx.args | return none
  return some (← ctx.emitTerm m)

theorem mask_zero : ∀ m : Mask Nat, m.bits ^^^ m.bits = 0 := by crush

-- A guard carries through a chain of delegations.
structure Slot where
  n : Nat

def Count := Nat

@[crush_translate_sort]
def slotSort : SortHandler := fun ctx => do
  let .const ``Slot _ := ctx.fn | return none
  return some (.sameAs (mkConst ``Nat))

@[crush_translate_sort]
def countSort : SortHandler := fun ctx => do
  let .const ``Count _ := ctx.fn | return none
  return some (.sameAs (mkConst ``Slot))

theorem count_nonneg : ∀ x : Count, 0 ≤ (Nat.cast x : Int) := by crush

/-! Native functions: an alias may share only the encoding of its own function type, whose
validity predicate differs between `Int → Nat` and `Nat → Int`. -/

def Producer := Int → Nat

@[crush_translate_sort]
def producerSort : SortHandler := fun ctx => do
  let .const ``Producer _ := ctx.fn | return none
  return some (.sameAs (← mkArrow (mkConst ``Nat) (mkConst ``Int)))

/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
set_option crush.backend "cvc5" in
set_option crush.ho.mode "native" in
example : False := by
  have pair : ∃ f : Producer, f (-1) ≠ f (-2) :=
    ⟨fun i => if i = -1 then 1 else 0, by decide⟩
  crush

/-! Two encodings of types with the same normal form may not share a sort. -/

def Left := Nat
def Right := Nat

@[crush_translate_sort]
def sidesSort : SortHandler := fun ctx => do
  let .const n _ := ctx.fn | return none
  unless n == ``Left || n == ``Right do return none
  return some (.full (.app (.indexed "BitVec" #[.inr 8]) #[]))

/-- error: crush: a sort handler encodes -/
#guard_msgs(error, substring := true) in
example : ∃ (l : Left) (r : Right), (l : Nat) ≠ r := by crush

-- An alias's claim is checked against its definition's handler, even if only the alias appears.
structure Plain where
  v : Int

@[crush_translate_sort]
def plainSort : SortHandler := fun ctx => do
  let .const ``Plain _ := ctx.fn | return none
  return some (.full (.app (.symb "Int") #[]))

@[crush_lower Plain.v]
def plainV : LoweringHandler := fun ctx => do
  let #[p] := ctx.args | return none
  return some (← ctx.emitTerm p)

def PlainAlias := Plain

@[crush_translate_sort]
def plainAliasSort : SortHandler := fun ctx => do
  let .const ``PlainAlias _ := ctx.fn | return none
  return some (.sameAs (mkConst ``Nat))

/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
example : False := by
  have witness : ∃ p : PlainAlias, Plain.v p < 0 := ⟨(⟨-1⟩ : Plain), by decide⟩
  crush

-- A lowering reads its argument as its parameter type, so that type's encoding is checked.
def Up := Bool
def Down := Bool

@[crush_translate_sort]
def upDownSort : SortHandler := fun ctx => do
  let .const n _ := ctx.fn | return none
  unless n == ``Up || n == ``Down do return none
  return some (.full (.app (.indexed "BitVec" #[.inr 1]) #[]))

def upBit (u : Up) : Bool := (u : Bool)
def downBit (d : Down) : Bool := (d : Bool)

@[crush_lower upBit]
def upBitLower : LoweringHandler := fun ctx => do
  let #[u] := ctx.args | return none
  return some (smt| (= $(← ctx.emitTerm u) $(SMT.Term.lit (.bitvec 1 1))))

@[crush_lower downBit]
def downBitLower : LoweringHandler := fun ctx => do
  let #[d] := ctx.args | return none
  return some (smt| (= $(← ctx.emitTerm d) $(SMT.Term.lit (.bitvec 1 0))))

/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
example : False := by
  have h : ∀ u : Up, upBit u = downBit u := fun _ => rfl
  crush

-- Types that differ only in an argument are definitionally equal: `Pin LeftTag` and
-- `Pin RightTag` may not share a sort with opposite meanings.
structure Pin (tag : Type) where
  bit : Bool

def LeftTag := Unit
def RightTag := Unit

structure BoolMap (κ : Type) where
  fn : κ → Bool

def BoolMap.get {κ : Type} (m : BoolMap κ) (k : κ) : Bool := m.fn k

@[crush_translate_sort]
def pinSort : SortHandler := fun ctx => do
  let .const ``Pin _ := ctx.fn | return none
  return some (.full (.app (.symb "Bool") #[]))

@[crush_lower Pin.mk]
def pinMk : LoweringHandler := fun ctx => do
  let #[tag, b] := ctx.args | return none
  let sb ← ctx.emitTerm b
  if tag.isConstOf ``LeftTag then return some sb
  if tag.isConstOf ``RightTag then return some (smt| (not $sb))
  return none

@[crush_translate_sort]
def boolMapSort : SortHandler := fun ctx => do
  let .const ``BoolMap _ := ctx.fn | return none
  let #[k] := ctx.args | return none
  if ← needsWFGuard k then return none
  return some (.full (.app (.symb "Array") #[← ctx.emitSort k, .app (.symb "Bool") #[]]))

@[crush_lower BoolMap.get]
def boolMapGet : LoweringHandler := fun ctx => do
  let #[_, m, k] := ctx.args | return none
  return some (smt| (select $(← ctx.emitTerm m) $(← ctx.emitTerm k)))

/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
example : False := by
  have h : ∃ m : BoolMap (Pin LeftTag),
      @BoolMap.get (Pin LeftTag) m (@Pin.mk LeftTag false) ≠
        @BoolMap.get (Pin RightTag) m (@Pin.mk RightTag true) :=
    ⟨⟨fun k => k.bit⟩, by decide⟩
  crush

/-! A handler for an alias is consulted before the normal form's encoding. -/

def Bit := Fin 2

-- Inside this namespace, `Bit` resolves to `SoundnessSortHandlerValidity.Bit`.
crush_map_sort Bit => "Bool"

opaque weight : Bit → Int

theorem bit_alias_claimed (s : Bit) : weight s + 0 = weight s := by crush

/-! Handlers that keep naming larger types are cut off at `maxRecDepth` nested encodings. -/

def Tower (_ : Nat) : Type := Int

@[crush_translate_sort]
def towerSort : SortHandler := fun ctx => do
  let .const ``Tower _ := ctx.fn | return none
  let #[n] := ctx.args | return none
  return some (.sameAs (mkApp (mkConst ``Tower) (mkNatSucc n)))

opaque OnTower : Tower 0 → Prop

/-- error: crush: sort handlers nest more than 512 encodings to encode -/
#guard_msgs(error, substring := true) in
example (x : Tower 0) : OnTower x := by crush

/-! ## Total maps

`.totalMap` encodes a map as an SMT array with a guard: a valid value at every Lean key and
one padding value at every other key. -/

structure TMap (κ ν : Type) where
  fn : κ → ν

def TMap.get {κ ν : Type} (m : TMap κ ν) (k : κ) : ν := m.fn k

def tmapLookup (k v : Expr) : Expr := mkApp2 (mkConst ``TMap.get) k v

@[crush_translate_sort]
def tmapSort : SortHandler := fun ctx => do
  let .const ``TMap _ := ctx.fn | return none
  let #[k, v] := ctx.args | return none
  return some (.totalMap k v (tmapLookup k v))

@[crush_lower TMap.get]
def tmapGet : LoweringHandler := fun ctx => do
  let #[kTy, vTy, m, k] := ctx.args | return none
  let some _ ← totalMapEncoding? (mkApp2 (mkConst ``TMap) kTy vTy) (tmapLookup kTy vTy)
    | return none
  return some (smt| (select $(← ctx.emitTerm m) $(← ctx.emitTerm k)))

-- True hypotheses about guarded maps do not yield `False`.
example : True := by
  have ext : ∀ m₁ m₂ : TMap Nat Int, (∀ k, m₁.get k = m₂.get k) → m₁ = m₂ :=
    fun ⟨_⟩ ⟨_⟩ h => congrArg TMap.mk (funext h)
  have values : ∀ (m : TMap Int Nat) k, (0 : Int) ≤ ((m.get k : Nat) : Int) :=
    fun _ _ => Int.natCast_nonneg _
  have noValue : ∀ m : TMap Nat Empty, False := fun m => (m.get 0).elim
  have oneMap : ∀ m₁ m₂ : TMap Empty Int, m₁ = m₂ :=
    fun ⟨_⟩ ⟨_⟩ => congrArg TMap.mk (funext fun k => k.elim)
  fail_if_success have : False := by crush
  set_option crush.backend "cvc5" in
  fail_if_success have : False := by crush
  trivial

-- `⟨Empty.elim⟩` is a map between empty types, so the guard admits exactly one array.
/-- error: crush: could not prove the goal — the solver found a model -/
#guard_msgs(error, substring := true) in
example : ∀ m : TMap Empty Empty, False := by crush

#eval show MetaM Unit from do
  let ty := mkApp2 (mkConst ``TMap) (mkConst ``Empty) (mkConst ``Empty)
  let (guard, st) ← TranslateM.run {} (wfCondition ty (.const "m"))
  unless guard.isSome do throwError "no guard on a map between empty types"
  let defs := st.commands.filterMap fun c =>
    match c with
    | .defFun .. => some (toString c)
    | _ => none
  unless defs.any (·.contains "(= (select") do throwError "the guard does not pad: {defs}"

-- Maps over key types with opposite encodings may not share a sort.
/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
example : False := by
  have h : ∃ m : TMap (Pin LeftTag) Bool,
      @TMap.get (Pin LeftTag) Bool m (@Pin.mk LeftTag false) ≠
        @TMap.get (Pin RightTag) Bool m (@Pin.mk RightTag true) :=
    ⟨⟨fun k => k.bit⟩, by decide⟩
  crush

-- Total-map encodings with different lookups may not share a sort.
structure Wheel where
  fn : Bool → Bool

def Wheel.get (w : Wheel) (k : Bool) : Bool := w.fn k

def Reversed := Wheel

def Reversed.get (w : Reversed) (k : Bool) : Bool := (w : Wheel).fn (!k)

@[crush_translate_sort]
def wheelSort : SortHandler := fun ctx => do
  let bool := mkConst ``Bool
  match ctx.fn with
  | .const ``Wheel _ => return some (.totalMap bool bool (mkConst ``Wheel.get))
  | .const ``Reversed _ => return some (.totalMap bool bool (mkConst ``Reversed.get))
  | _ => return none

@[crush_lower Wheel.get]
def wheelGet : LoweringHandler := fun ctx => do
  let #[w, k] := ctx.args | return none
  return some (smt| (select $(← ctx.emitTerm w) $(← ctx.emitTerm k)))

@[crush_lower Reversed.get]
def reversedGet : LoweringHandler := fun ctx => do
  let #[w, k] := ctx.args | return none
  return some (smt| (select $(← ctx.emitTerm w) $(← ctx.emitTerm k)))

/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
example : False := by
  have h : ∃ w : Wheel, Wheel.get w false ≠ Reversed.get w false := ⟨⟨id⟩, by decide⟩
  crush

-- An alias is checked against its definition's encoding even when only the alias appears.
def NatMap := TMap Int Int

def NatMap.get (m : NatMap) (k : Nat) : Int := TMap.get (κ := Int) m k

@[crush_translate_sort]
def natMapSort : SortHandler := fun ctx => do
  let .const ``NatMap _ := ctx.fn | return none
  return some (.totalMap (mkConst ``Nat) (mkConst ``Int) (mkConst ``NatMap.get))

/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
example : False := by
  have h : ∃ m : NatMap, TMap.get (κ := Int) m (-1) ≠ TMap.get (κ := Int) m (-2) :=
    ⟨(⟨id⟩ : TMap Int Int), by decide⟩
  crush

-- A function type stays a function.
def NatFn := Nat → Int

@[crush_translate_sort]
def natFnSort : SortHandler := fun ctx => do
  let .const ``NatFn _ := ctx.fn | return none
  return some (.totalMap (mkConst ``Nat) (mkConst ``Int) (mkConst ``id [1]))

/-- error: crush: a sort handler encodes the function type -/
#guard_msgs(error, substring := true) in
example : ∃ f : NatFn, f 0 ≠ f 1 := by crush

-- A map inside its own value type: the datatype becomes opaque and the sorts agree.
inductive Grove where
  | seed (n : Nat)
  | branch (children : TMap Nat Grove)

/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
example : False := by
  have h : ∀ (g : Grove) (c : TMap Nat Grove), g = .branch c → c.get 0 = c.get 0 :=
    fun _ _ _ => rfl
  have h' : ∀ (c : TMap Nat Grove), c.get 0 = .seed 1 → Grove.branch c ≠ .seed 1 :=
    fun _ _ e => Grove.noConfusion e
  crush

/-! Structural keys unfold abbreviations, so `Cell AsNat` and `Cell AsInt` share one datatype.
Each new instance must encode its fields like the declaring one: the datatype's guard and
selectors read one encoding. -/

structure Wrap where
  n : Nat

abbrev AsNat := Wrap
abbrev AsInt := Wrap

@[crush_translate_sort]
def asNatSort : SortHandler := fun ctx => do
  let .const ``AsNat _ := ctx.fn | return none
  return some (.sameAs (mkConst ``Nat))

-- The bijection 0, 1, 2, 3, … ↦ 0, -1, 1, -2, …
@[crush_translate_sort]
def asIntSort : SortHandler := fun ctx => do
  let .const ``AsInt _ := ctx.fn | return none
  return some (.full (.app (.symb "Int") #[]))

def oneAsInt : AsInt := ⟨1⟩

@[crush_lower oneAsInt]
def lowerOneAsInt : LoweringHandler := fun _ =>
  return some (.app (.symb "-") #[.lit (.num 1)])

structure Cell (α : Type) where
  x : α

opaque NatCells : TMap Int (Cell AsNat) → Prop

-- `⟨fun _ => ⟨oneAsInt⟩⟩` reads `oneAsInt` at key 0, so these goals are false. The `AsNat`
-- guard (field ≥ 0) used to cover the `AsInt` map, which excludes code -1.
/-- error: crush: a sort handler encodes -/
#guard_msgs(error, substring := true) in
example (m₀ : TMap Int (Cell AsNat)) (h : NatCells m₀) :
    ¬∃ m : TMap Int (Cell AsInt), (m.get 0).x = oneAsInt := by crush

/-- error: crush: a sort handler encodes -/
#guard_msgs(error, substring := true) in
example (h : ∃ m : TMap Int (Cell AsInt), (m.get 0).x = oneAsInt) (m₀ : TMap Int (Cell AsNat)) :
    ¬NatCells m₀ := by crush

-- Field sorts that differ are refused too.
abbrev Flag := Bool

@[crush_translate_sort]
def flagSort : SortHandler := fun ctx => do
  let .const ``Flag _ := ctx.fn | return none
  return some (.full (.app (.indexed "BitVec" #[.inr 1]) #[]))

opaque FlagCell : Cell Flag → Prop

/-- error: crush: the types -/
#guard_msgs(error, substring := true) in
example (c₀ : Cell Flag) (h : FlagCell c₀) (c : Cell Bool) : c.x = true := by crush

/-! A lowering's result is in the encoding of its own type. `oneAsInt` lowers to code -1,
which a consumer reading it as `AsNat` would exclude. Each statement below holds in Lean,
so translating its negation must fail with an encoding conflict, also when only one
container type is declared. -/

example : ∃ x : AsNat, x = oneAsInt := ⟨_, rfl⟩

/-- error: crush: a sort handler encodes -/
#guard_msgs(error, substring := true) in
example : ¬∃ x : AsNat, x = oneAsInt := by crush

example : ∃ c : Cell AsNat, c.x = oneAsInt := ⟨⟨⟨1⟩⟩, rfl⟩

/-- error: crush: a sort handler encodes -/
#guard_msgs(error, substring := true) in
example : ¬∃ c : Cell AsNat, c.x = oneAsInt := by crush

-- A constructor argument.
example : ∃ c : Cell AsNat, c = ⟨oneAsInt⟩ := ⟨_, rfl⟩

/-- error: crush: a sort handler encodes -/
#guard_msgs(error, substring := true) in
example : ¬∃ c : Cell AsNat, c = ⟨oneAsInt⟩ := by crush

-- A projection reading a `Cell AsInt` as a `Cell AsNat`.
example : ∃ x : AsNat, x = @Cell.x AsNat (@Cell.mk AsInt oneAsInt) := ⟨_, rfl⟩

/-- error: crush: a sort handler encodes -/
#guard_msgs(error, substring := true) in
example : ¬∃ x : AsNat, x = @Cell.x AsNat (@Cell.mk AsInt oneAsInt) := by crush

example : ∃ a : Array AsNat, a = #[oneAsInt] := ⟨_, rfl⟩

/-- error: crush: a sort handler encodes -/
#guard_msgs(error, substring := true) in
example : ¬∃ a : Array AsNat, a = #[oneAsInt] := by crush

end SoundnessSortHandlerValidity

import Crush

/-!
Regression tests migrated from another Lean SMT bridge's test corpus, together
with cases derived from bugs reported against it.

Two reasons this file is worth keeping separate from the hand-written tests:

* It is an *independent* corpus. The hand-written tests exercise the paths their
  author was thinking about; these were written by someone else, against a
  different implementation, and so probe places we would not have thought to look.
  Running them found four real gaps (see below).
* Several entries correspond to *reported bugs* in that implementation. Each one is
  a hazard inherent to the Lean→SMT boundary rather than to any particular
  codebase, so they are exactly the cases most worth pinning here.

Gaps this corpus found in `crush`, all now fixed:

1. Named `BitVec.*` functions (`BitVec.not`, `.add`, `.and`, …) were unrecognized —
   only the notation (`~~~`, `+`, `&&&`) was. Lean exposes both, as *different*
   `Expr`s, so the named form silently became an uninterpreted symbol, losing
   every fact about it.
2. Rotations, `BitVec.shiftLeft`/`.ushiftRight`, and the `toInt`/`ofInt` bridges
   were missing entirely.
3. `BitVec.ofNat` with a *symbolic* argument fell through to an uninterpreted
   symbol; only literals worked. It needs `int2bv`.
4. `max`/`min`, `Nat.succ`, `decide`, and the `Nat → Int` coercion (`Nat.cast`)
   were unrecognized.

All four were incompleteness rather than unsoundness — an unrecognized symbol is
uninterpreted, which loses facts but never invents them.
-/

open Crush

set_option crush.trust "trust"
set_option crush.timeout 15

/-! ## Bit-vectors -/

theorem bv_lit_add : (2 : BitVec 7) + (3 : BitVec 7) = (5 : BitVec 7) := by crush
theorem bv_comm' (a b : BitVec 10) : a + b = b + a := by crush
theorem bv_width_one (a b c : BitVec 1) : a = b ∨ b = c ∨ c = a := by crush

-- A `BitVec` whose width is a variable is a dependent type, so crush refuses it
-- with a clear error. It used to become an uninterpreted sort, which let crush
-- prove false statements; see `Test/DependentTypes.lean`. The goal here is true,
-- so this is one of the goals the refusal gives up.
/-- error: crush: cannot translate the dependent type -/
#guard_msgs(error, substring := true) in
theorem bv_symbolic_width {k : Nat} (a : BitVec k) : a = a := by crush

/-! ### Named function forms

Lean exposes both `x + y` (via the `HAdd` instance) and `BitVec.add x y`, and they
elaborate to different `Expr`s. Recognizing only the notation left the named form
uninterpreted. -/

theorem bv_named_not (x : BitVec 4) : BitVec.not x = ~~~x := by crush
theorem bv_named_and (x y : BitVec 4) : BitVec.and x y = x &&& y := by crush
theorem bv_named_or (x y : BitVec 4) : BitVec.or x y = x ||| y := by crush
theorem bv_named_xor (x y : BitVec 4) : BitVec.xor x y = x ^^^ y := by crush
theorem bv_named_add (x y : BitVec 4) : BitVec.add x y = x + y := by crush
theorem bv_named_sub (x y : BitVec 4) : BitVec.sub x y = x - y := by crush
theorem bv_named_mul (x y : BitVec 4) : BitVec.mul x y = x * y := by crush
theorem bv_named_neg (x : BitVec 4) : BitVec.neg x = -x := by crush
theorem bv_named_shl (x : BitVec 8) : BitVec.shiftLeft x 1 = x <<< (1 : Nat) := by crush
theorem bv_named_shr (x : BitVec 8) : BitVec.ushiftRight x 1 = x >>> (1 : Nat) := by crush

-- The reported `BitVec.not` bug: an arity mismatch made this fail outright there.
theorem bv_not_complement (x : BitVec 4) : x + (BitVec.not x) = 0xF#4 := by crush

/-! ### Rotations

SMT-LIB takes the rotation amount as an identifier *index*, not an operand, so only
literal amounts translate. Both sides reduce the amount modulo the width — verified
on seven cases including amounts far exceeding the width. -/

theorem bv_rotl : (2 : BitVec 7).rotateLeft 3 = (16 : BitVec 7) := by crush
theorem bv_rotr : (2 : BitVec 7).rotateRight 3 = (0x20 : BitVec 7) := by crush
theorem bv_rot_dual (x : BitVec 15) : x.rotateLeft 3 = x.rotateRight 12 := by crush
-- The amount is a closed arithmetic expression, not a bare literal.
theorem bv_rot_arith (x : BitVec 8) : x.rotateLeft (7 - 2 * 2) = x.rotateLeft (1 + 2) := by
  crush
-- 104 = 13 * 8, a whole number of turns at width 8.
theorem bv_rot_full (x : BitVec 8) : x.rotateLeft 104 = x := by crush

/-! ### Shifts, width changes, comparisons -/

theorem bv_shr_lit : 434#8 >>> 4 = 0x0b#8 := by crush
theorem bv_ashr_lit : (434#8).sshiftRight 4 = 0xfb#8 := by crush
theorem bv_shl_bv : 101#32 <<< 2#32 = 404#32 := by crush
theorem bv_setwidth_down : BitVec.setWidth 3 5#10 = 5#3 := by crush
theorem bv_sext_up : BitVec.signExtend 20 645#10 = 1048197#20 := by crush

-- Lean's `<`/`≤` on `BitVec` are the UNSIGNED comparisons. A reported bug had them
-- emitted as uninterpreted functions, which produced a spurious counterexample on
-- `bv_ult_inequality` below.
theorem bv_lt_is_ult (a b : BitVec 6) : (a < b) = (a.ult b) := by crush
theorem bv_le_is_ule (a b : BitVec 6) : (a ≤ b) = (a.ule b) := by crush
theorem bv_lit_lt : (2#6) < (3#6) := by crush

theorem bv_ult_inequality (i j max : BitVec 64)
    (h0 : BitVec.ult i max) (h1 : BitVec.ule j (max - i))
    (h2 : BitVec.ult 0#64 j) : BitVec.ult (max - (i + j)) (max - i) := by crush

/-! ### Bridges to the integers

`toNat` is unsigned (`bv2nat`), `toInt` two's-complement signed (`sbv_to_int`), and
`ofNat`/`ofInt` wrap modulo `2 ^ w` exactly as `int2bv` does. -/

theorem bv_tonat : (3#10).toNat = 3 := by crush
theorem bv_toint_pos : (12#10).toInt = 12 := by crush
theorem bv_toint_neg : (686#10).toInt = -338 := by crush
theorem bv_ofint_neg : BitVec.ofInt 4 (-6) = 10#4 := by crush
theorem bv_ofint_pos : BitVec.ofInt 4 10 = 10#4 := by crush

-- `ofNat` applied to a *symbolic* argument needs `int2bv` rather than a literal.
-- The encoding is now right, but this particular round-trip mixes the bit-vector
-- and integer theories and neither z3 nor cvc5 discharges it — hand-writing the
-- same SMT-LIB times out identically, so it is solver difficulty rather than a
-- translation gap.
--
-- What must hold is only that `crush` does **not close** this goal (a false close
-- would be an unsoundness). Which not-proved *verdict* the solver reports —
-- `unknown` (timeout) or `sat` (a counterexample) — is a heuristic/timing artifact
-- that varies across solver builds, so pinning the exact verdict text is
-- non-portable and flipped on CI's Linux z3. Match only the shared `crush:` failure
-- prefix, which every not-proved outcome carries and a false close (no error) does
-- not — so the test still fails loudly if the goal is ever wrongly closed.
/-- error: crush: -/
#guard_msgs(error, substring := true) in
theorem bv_ofnat_symbolic_solver_limit (x y : BitVec 10) :
    BitVec.ofNat 10 (BitVec.toNat x + BitVec.toNat y) = x + y := by crush

/-! ## Arithmetic, `Bool`, and coercions -/

theorem nat_refl (a : Nat) : a = a := by crush
theorem nat_lit_eq : nat_lit 2 = 2 := by crush

-- SMT-LIB has no `max`/`min`; they expand to an `ite`.
theorem nat_maxmin : max 3 4 = 4 ∧ min 1 2 = 1 := by crush
theorem int_maxmin : max (-3 : Int) 4 = 4 ∧ min 1 (-2 : Int) = -2 := by crush

/-! ### Type-directed overloaded operators

A canonical typeclass instance does not imply an SMT theory carrier. Every
operation below is canonical for `OpaqueArithmetic`, but must remain an
uninterpreted function/relation over that datatype rather than being emitted as
integer syntax. Equality congruence proves the goal without knowing the
operations' definitions. -/

private structure OpaqueArithmetic where
  value : Int

private instance : Add OpaqueArithmetic := ⟨fun a b => ⟨a.value + b.value⟩⟩
private instance : Sub OpaqueArithmetic := ⟨fun a b => ⟨a.value - b.value⟩⟩
private instance : Mul OpaqueArithmetic := ⟨fun a b => ⟨a.value * b.value⟩⟩
private instance : Div OpaqueArithmetic := ⟨fun a _ => a⟩
private instance : Mod OpaqueArithmetic := ⟨fun _ b => b⟩
private instance : Neg OpaqueArithmetic := ⟨fun a => ⟨-a.value⟩⟩
private instance : LT OpaqueArithmetic := ⟨fun a b => a.value < b.value⟩
private instance : LE OpaqueArithmetic := ⟨fun a b => a.value ≤ b.value⟩
private instance : Max OpaqueArithmetic := ⟨fun a _ => a⟩
private instance : Min OpaqueArithmetic := ⟨fun _ b => b⟩

set_option crush.trust "reconstruct" in
theorem generic_lt_substitution {alpha} [LT alpha] {x y : alpha}
    (hxy : x < y) (heq : x = y) (hirr : ¬y < y) : False := by
  crush

set_option crush.trust "reconstruct" in
theorem opaque_overloads_are_uninterpreted (a b c : OpaqueArithmetic) (h : a = b) :
    a + c = b + c ∧
    a - c = b - c ∧
    a * c = b * c ∧
    a / c = b / c ∧
    a % c = b % c ∧
    -a = -b ∧
    (a < c ↔ b < c) ∧
    (a ≤ c ↔ b ≤ c) ∧
    (a > c ↔ b > c) ∧
    (a ≥ c ↔ b ≥ c) ∧
    max a c = max b c ∧
    min a c = min b c := by
  crush

private structure ConcreteMembership where
  contains : Int → Bool

private instance : Membership Int ConcreteMembership where
  mem collection x := collection.contains x = true

theorem concrete_class_projection_reduces (collection : ConcreteMembership) (x : Int)
    (hmem : x ∈ collection) (hfalse : collection.contains x = false) : False := by
  crush

private opaque acceptsDecidableEq {α : Type} : DecidableEq α → Bool

-- Dependent decision procedures have no ordinary first-order arrow sort. The
-- result-indexed lowering maps them to the axiomatized singleton decision sort.
theorem dependent_decision_argument_uses_singleton
    (h : acceptsDecidableEq (fun x y : Int => inferInstance) = true) :
    acceptsDecidableEq (fun x y : Int => inferInstance) = true := by
  crush

theorem decisions_are_subsingleton {p : Prop} (a b : Decidable p) : a = b := by
  crush

theorem dependent_decision_procedures_are_subsingleton {α : Type}
    (a b : DecidableEq α) : a = b := by
  crush

theorem decidable_eq_observes_equality (x y : Int) :
    decide (x = y) = true ↔ x = y := by
  crush

-- The equality semantics come from the proposition indexed by the returned
-- `Decidable`, not from the implementation of a particular procedure.
theorem custom_decidable_eq_observes_equality {α : Type}
    (decEq : DecidableEq α) (x y : α) :
    @decide (x = y) (decEq x y) = true ↔ x = y := by
  crush

private class AliasOrder where
  le : Int → Int → Bool

private axiom aliasOrder : AliasOrder
private noncomputable instance : AliasOrder := aliasOrder

private axiom aliasOrder_antisymm :
  ∀ x y, @AliasOrder.le aliasOrder x y = true →
    @AliasOrder.le aliasOrder y x = true → x = y

-- Data instances are implicit-reducible wrappers. Their projections must share
-- SMT identity with projections from the wrapped witness.
theorem implicit_reducible_instance_alias (x y : Int)
    (hxy : AliasOrder.le x y = true) (hyx : AliasOrder.le y x = true) :
    x = y := by
  crush [aliasOrder_antisymm, *]

-- Constructor-guided synthesis is intentionally one witness deep. Nested
-- existentials proceed to SMT instead of saturating speculative candidate bodies.
theorem nested_existential_uses_solver : ∃ x : Int, ∃ y : Int, x = y := by
  crush

-- The `Nat → Int` coercion is the identity here, since `Nat` is already an `Int`
-- restricted to be non-negative.
theorem nat_cast_int : (2 : Int) = ((nat_lit 2 : Nat) : Int) := by crush

theorem nat_succ_add : Nat.succ 5 = 5 + 1 := by crush
theorem nat_sub_le_zero (a b : Nat) (h : a ≤ b) : a - b = 0 := by crush
theorem bool_decide (a : Bool) : decide a = a := by crush

theorem bool_nested_ite {a b c d : Bool} (h : if (if (2 < 3) then a else b) then c else d) :
    (a → c) ∧ (¬ a → d) := by crush

theorem uf_ignores_extra_args {α β : Type} (f : α → Nat → β → α → Nat) :
    ∀ a b c, f a 1 b c = f a 1 b c := by crush

/-! ## Division and modulus by zero

A reported bug mapped Lean's `/` to truncated division when the default `Int./` is
in fact Euclidean, and left `%` uninterpreted. Lean also pins `x / 0 = 0` and
`x % 0 = x`, where SMT-LIB leaves them underspecified. -/

theorem nat_mod_zero' : (10 : Nat) % 0 = 10 := by crush
theorem int_mod_zero' : (10 : Int) % (0 : Int) = 10 := by crush
theorem int_div_zero' : (10 : Int) / (0 : Int) = 0 := by crush

/-! ## Strings -/

theorem str_len_abc : String.length "abc" = 3 := by crush
theorem str_prefix_abcd : String.isPrefixOf "ab" "abcd" := by crush
theorem str_assoc' (a b c : String) : (a ++ b) ++ c = a ++ (b ++ c) := by crush

-- Literals containing characters that need SMT-LIB escaping. Note `\` is *not* an
-- escape character in SMT-LIB, so it must be emitted literally.
theorem str_escapes : "|,\\|" = "|,\\|" := by crush
theorem str_amp : "&" = "&" := by crush

/-! ## Higher-order

A `∃` over a function type, and a function-valued hypothesis — the shapes that
made the other implementation report "Higher order input?". -/

theorem ho_bool_exists (h : ∃ b, !(!b) ≠ b) : False := by crush

/-! ## Parametric datatypes (via monomorphization)

`Prod`, `Option`, `List`, … take type parameters. A *fully-applied* such type
(`Option Int`, `Int × Int`, `List Bool`) is monomorphized into a real SMT datatype at
that instantiation (see `declareDatatype`/`isSupportedDatatypeApp` in
`Translation/Translate.lean`), so its constructors are injective, distinct, and
exhaustive — not merely uninterpreted. Distinct instantiations get distinct sorts, so
`Option Int` and `Option Bool` never conflate. -/

-- Congruence through a monomorphized constructor.
theorem option_congr (x y : Int) (h : x = y) : Option.some x = Option.some y := by crush
theorem prod_congr (x y : Int) (h : x = y) : (x, 0) = (y, 0) := by crush

-- Constructor *injectivity*: now provable, since `Option Int` is a real datatype.
theorem option_inj (x y : Int) (h : Option.some x = Option.some y) :
    x = y := by crush

-- Constructors are distinct: `none ≠ some x`.
theorem option_distinct (x : Int) : (Option.some x) ≠ Option.none := by crush

private inductive ReducibleAliasState where
  | initial
  | accepted

@[reducible] private def acceptedAlias : ReducibleAliasState :=
  .accepted

-- Reducible term aliases share the constructor's SMT identity rather than
-- becoming unrelated nullary uninterpreted symbols.
theorem reducible_term_alias_is_transparent (state : ReducibleAliasState)
    (h : state = acceptedAlias) : state ≠ .initial := by
  crush

-- A `List Int` instantiation: `cons` is injective in both head and tail.
theorem list_cons_inj (a b : Int) (as bs : List Int)
    (h : a :: as = b :: bs) : a = b ∧ as = bs := by crush

/-! ## Definitionally equal datatype parameters

Generated DSLs often package several types in a signature record and expose
datatype aliases through its projections. The projection and constructor paths
must allocate the same SMT datatype when their type arguments are definitionally
equal but not structurally identical before reduction. -/

private structure PackedTypes where
  Event : Type
  Goto : Type

private abbrev packedTypes : PackedTypes where
  Event := Int
  Goto := Bool

private inductive PackedAction (E G : Type) where
  | event (e : E)
  | goto (g : G)

private structure PackedLabel (E G : Type) where
  action : PackedAction E G

private abbrev PackedTypes.Label (P : PackedTypes) :=
  PackedLabel P.Event P.Goto

theorem datatype_projection_constructor_sort_identity
    (lbl : packedTypes.Label) (x : Int)
    (h : lbl.action =
      PackedAction.event (G := Bool) x) :
    lbl.action ≠ PackedAction.goto (E := Int) false := by
  crush [h]

/-! ## Datatypes -/

theorem unit_eq (x y : Unit) : x = y ∧ x = () := by crush

private inductive Color3 where
  | red
  | green
  | ultraviolet

-- Pigeonhole: four values in a three-constructor enumeration must collide.
theorem enum_pigeonhole (x y z t : Color3) :
    x = y ∨ x = z ∨ x = t ∨ y = z ∨ y = t ∨ z = t := by crush

-- η for pairs: `Prod Int Int` is now a real datatype with selectors, so the
-- projection form equals the original.
theorem prod_eta (x : Int × Int) : x = (Prod.fst x, Prod.snd x) := by crush

/-! ## Primitive projections and eta-reduced `Exists` (review round 3, C8) -/

namespace PrimitiveProjections

open Lean Meta Elab Term

structure Pt where
  x : Int
  y : Int

/-- The primitive projection `Expr.proj Pt 0 p`, which source `p.1` does not produce. -/
elab "proj0% " t:ident : term => do
  let e ← elabTerm t none
  return Expr.proj ``Pt 0 e

theorem primitive_projection (p : Pt) (h : (proj0% p) = 3) : p.x + 0 = 3 := by crush

theorem primitive_projection_under_binder (f : Pt → Int)
    (h : ∀ p : Pt, (proj0% p) = f p) (q : Pt) : f q = q.x := by crush

-- An opaque structure (its field sort is refused) reaches the same symbol.
structure FinPt where
  x : Int
  tag : Fin 3

elab "finproj0% " t:ident : term => do
  let e ← elabTerm t none
  return Expr.proj ``FinPt 0 e

theorem primitive_projection_opaque (p : FinPt) (h : (finproj0% p) = 3) :
    p.x = 3 := by crush

/-- A structure encoded as SMT `Int` by a sort handler. -/
structure Wrapped where
  x : Int

@[crush_translate_sort]
def wrappedSort : Crush.SortHandler := fun ctx => do
  let .const ``Wrapped _ := ctx.fn | return none
  return some (.full (.app (.symb "Int") #[]))

@[crush_lower Wrapped.x]
def lowerWrappedX : Crush.LoweringHandler := fun ctx => do
  let #[w] := ctx.args | return none
  return some (← ctx.emitTerm w)

elab "wrappedProj0% " t:ident : term => do
  let e ← elabTerm t none
  return Expr.proj ``Wrapped 0 e

-- A primitive projection reaches the projection function's registered lowering.
theorem primitive_projection_lowering (w : Wrapped) (h : w.x = 3) :
    (wrappedProj0% w) + 0 = 3 := by crush

/-- Encoded as SMT `Int`, with no lowering for its projection. -/
structure Boxed where
  x : Int

@[crush_translate_sort]
def boxedSort : Crush.SortHandler := fun ctx => do
  let .const ``Boxed _ := ctx.fn | return none
  return some (.full (.app (.symb "Int") #[]))

elab "boxedProj0% " t:ident : term => do
  let e ← elabTerm t none
  return Expr.proj ``Boxed 0 e

-- Without the datatype sort there is no selector; the projection is uninterpreted.
theorem projection_without_datatype_sort (b : Boxed) :
    b.x + 0 = (boxedProj0% b) := by crush

/-- A `Nat` field, in a structure that a sort handler encodes as its field. -/
structure BoxedNat where
  x : Nat

-- Sharing `Nat`'s encoding makes a box's value a nonnegative `Int`.
@[crush_translate_sort]
def boxedNatSort : Crush.SortHandler := fun ctx => do
  let .const ``BoxedNat _ := ctx.fn | return none
  return some (.sameAs (mkConst ``Nat))

@[crush_lower BoxedNat.x]
def lowerBoxedNatX : Crush.LoweringHandler := fun ctx => do
  let #[b] := ctx.args | return none
  return some (← ctx.emitTerm b)

-- Neither `BoxedNat`'s selectors nor its `wf` predicate apply to the handler's sort, for a
-- constant, a binder, or a field; `Nat`'s guard does.
theorem handled_sort_without_datatype_validity (b : BoxedNat) : b.x + 0 = b.x := by crush

theorem handled_sort_binder (f : BoxedNat → Int) (h : ∀ b : BoxedNat, f b = b.x)
    (b : BoxedNat) : f b = b.x := by crush

structure BoxedNatPair where
  left : BoxedNat
  right : Nat

theorem handled_sort_field (p : BoxedNatPair) (h : p.right = 3) :
    p.left.x + p.right = p.left.x + 3 := by crush

-- Every box's value casts to a nonnegative integer, which holds of the guarded binder only.
/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
example : False := by
  have h : ∀ b : BoxedNat, (0 : Int) ≤ (b.x : Int) := fun b => Int.natCast_nonneg b.x
  crush

theorem exists_eta (p : Int → Prop) (h : p 3) : Exists p := by crush

/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
theorem exists_eta_needs_witness (p : Int → Prop) : Exists p := by crush

end PrimitiveProjections


/-! ## Nested lets stay linear (review round 3, P2)

A data-valued `let` used more than once is emitted as an SMT `let`, and normalization
no longer zeta-reduces, so a chain of 32 doubling lets translates in linear size
instead of 2^32. A `let` whose value occurs in a type falls back to zeta-reduction. -/

namespace NestedLets

theorem nested_lets_linear (h : ∀ a0 : Int, let a1 := a0 + a0; let a2 := a1 + a1; let a3 := a2 + a2; let a4 := a3 + a3; let a5 := a4 + a4; let a6 := a5 + a5; let a7 := a6 + a6; let a8 := a7 + a7; let a9 := a8 + a8; let a10 := a9 + a9; let a11 := a10 + a10; let a12 := a11 + a11; let a13 := a12 + a12; let a14 := a13 + a13; let a15 := a14 + a14; let a16 := a15 + a15; let a17 := a16 + a16; let a18 := a17 + a17; let a19 := a18 + a18; let a20 := a19 + a19; let a21 := a20 + a20; let a22 := a21 + a21; let a23 := a22 + a22; let a24 := a23 + a23; let a25 := a24 + a24; let a26 := a25 + a25; let a27 := a26 + a26; let a28 := a27 + a27; let a29 := a28 + a28; let a30 := a29 + a29; let a31 := a30 + a30; let a32 := a31 + a31; a32 = a32) (y : Int) (hy : y > 2) : y > 1 := by
  crush

theorem let_used_twice (f : Int → Int) (h : ∀ x : Int, let y := f x; y + y = 2 * f x)
    (z : Int) : f z + f z = 2 * f z := by crush

set_option crush.trust "reconstruct" in
theorem let_used_twice_checked (h : ∀ x : Int, let y := x + 1; y * y ≥ 0 ∧ y - 1 = x)
    (z : Int) : z + 1 - 1 = z := by crush

theorem let_in_type_falls_back (h : ∀ n : Nat, let m := n + 1; (Fin.last m).val = m ∧ m + m > 0)
    (k : Nat) : k + 1 > 0 := by crush

-- A literal is substituted, so the rotations stay indexed.
theorem let_literal_operand (x : BitVec 8) :
    (let n := 1; (x.rotateLeft n).rotateRight n) = x := by crush

-- A let used in a width is substituted.
set_option crush.trust "reconstruct" in
theorem let_width_falls_back (p : Nat → Prop)
    (h : ∀ y : Nat, let n := 2 + 3; (∀ v : BitVec n, v &&& v = v) → p y) (z : Nat) : p z := by
  crush

-- An unrelated failure (`Fin 5`) is not retried once per enclosing let.
set_option linter.unusedVariables false in
theorem let_failure_not_retried (f g : Nat → Nat)
    (h : ∀ y : Nat, let a1 := g 1; let a2 := g 2; let a3 := g 3; let a4 := g 4; let a5 := g 5;
      let a6 := g 6; let a7 := g 7; let a8 := g 8; let a9 := g 9; let a10 := g 10;
      let a11 := g 11; let a12 := g 12; let a13 := g 13; let a14 := g 14; let a15 := g 15;
      let a16 := g 16; let a17 := g 17; let a18 := g 18; let a19 := g 19; let a20 := g 20;
      (∀ i : Fin 5, f i.val = y) ∨ (f a1 = f a1 ∧ f a2 = f a2 ∧ f a3 = f a3 ∧ f a4 = f a4 ∧
      f a5 = f a5 ∧ f a6 = f a6 ∧ f a7 = f a7 ∧ f a8 = f a8 ∧ f a9 = f a9 ∧ f a10 = f a10 ∧
      f a11 = f a11 ∧ f a12 = f a12 ∧ f a13 = f a13 ∧ f a14 = f a14 ∧ f a15 = f a15 ∧
      f a16 = f a16 ∧ f a17 = f a17 ∧ f a18 = f a18 ∧ f a19 = f a19 ∧ f a20 = f a20))
    (z : Nat) : z + 1 > 0 := by crush

-- An inner let's rollback does not hide the outer let's width dependency.
set_option crush.trust "reconstruct" in
theorem let_width_under_inner_let (p : Nat → Prop) (f : Nat → Nat)
    (h : ∀ y : Nat, let n := 2 + 3; let b := f y; (∀ v : BitVec n, v &&& v = v) → p (b + b))
    (z : Nat) : p (f z + f z) := by
  crush

def LetFamily : Nat → Type
  | 0 => Bool
  | _ + 1 => Int

-- A value with a quantified variable can still make the sort closed.
theorem let_sort_reduces (p : Nat → Prop)
    (h : ∀ y : Nat, let n := Nat.succ y; (∀ v : LetFamily n, v = v) → p (n + n))
    (z : Nat) : p (z.succ + z.succ) := by
  crush

-- A let inside an instance argument is substituted.
theorem let_in_instance (g : Nat → Nat) (p : Nat → Prop)
    (h : ∀ y : Nat, let a := g 2; p (@OfNat.ofNat Nat 1 ⟨a⟩ + a + y))
    (z : Nat) : p (@OfNat.ofNat Nat 1 ⟨g 2⟩ + g 2 + z) := by
  crush

-- A computed rotation amount stays indexed.
theorem let_computed_operand (x : BitVec 8) :
    (let n := 2 + 3; (x.rotateLeft n).rotateRight n) = x := by crush

-- Twenty lets summed into a width, and twenty refused values, stay linear.
set_option linter.unusedVariables false in
theorem let_width_sum (h : ∀ y : Nat, let a1 := 0 + 1; let a2 := 0 + 1; let a3 := 0 + 1; let a4 := 0 + 1; let a5 := 0 + 1; let a6 := 0 + 1; let a7 := 0 + 1; let a8 := 0 + 1; let a9 := 0 + 1; let a10 := 0 + 1; let a11 := 0 + 1; let a12 := 0 + 1; let a13 := 0 + 1; let a14 := 0 + 1; let a15 := 0 + 1; let a16 := 0 + 1; let a17 := 0 + 1; let a18 := 0 + 1; let a19 := 0 + 1; let a20 := 0 + 1; ∀ v : BitVec (a1 + a1 + a2 + a2 + a3 + a3 + a4 + a4 + a5 + a5 + a6 + a6 + a7 + a7 + a8 + a8 + a9 + a9 + a10 + a10 + a11 + a11 + a12 + a12 + a13 + a13 + a14 + a14 + a15 + a15 + a16 + a16 + a17 + a17 + a18 + a18 + a19 + a19 + a20 + a20), v = v ∧ y = y)
    (z : Nat) : z + 1 > 0 := by crush

set_option linter.unusedVariables false in
theorem let_values_refused (g : Nat → Nat)
    (h : ∀ y : Nat, let b1 := g y; let b2 := g (Fin.last b1).val + b1; let b3 := g (Fin.last b2).val + b2; let b4 := g (Fin.last b3).val + b3; let b5 := g (Fin.last b4).val + b4; let b6 := g (Fin.last b5).val + b5; let b7 := g (Fin.last b6).val + b6; let b8 := g (Fin.last b7).val + b7; let b9 := g (Fin.last b8).val + b8; let b10 := g (Fin.last b9).val + b9; let b11 := g (Fin.last b10).val + b10; let b12 := g (Fin.last b11).val + b11; let b13 := g (Fin.last b12).val + b12; let b14 := g (Fin.last b13).val + b13; let b15 := g (Fin.last b14).val + b14; let b16 := g (Fin.last b15).val + b15; let b17 := g (Fin.last b16).val + b16; let b18 := g (Fin.last b17).val + b17; let b19 := g (Fin.last b18).val + b18; let b20 := g (Fin.last b19).val + b19; b20 + b20 = y) (z : Nat) : z + 1 > 0 := by crush

def letBump (k : Nat) : Nat := k + 1

-- A chain of lets reaching a width only through inner values.
set_option crush.trust "reconstruct" in
theorem let_chain_to_width (p : Prop) (q : Nat → Prop)
    (h : let a1 := letBump 3; let a2 := letBump a1; let a3 := letBump a2; let a4 := letBump a3; let a5 := letBump a4; let a6 := letBump a5; let a7 := letBump a6; let a8 := letBump a7; let a9 := letBump a8; let a10 := letBump a9; let a11 := letBump a10; let a12 := letBump a11; let a13 := letBump a12; let a14 := letBump a13; let a15 := letBump a14; let a16 := letBump a15; let a17 := letBump a16; let a18 := letBump a17; let a19 := letBump a18; let a20 := letBump a19; (∀ v : BitVec (a20 - 19), v &&& v = v) → q (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + a17 + a18 + a19) → p)
    (hq : ∀ k, q k) : p := by
  crush

-- Counting a let's uses visits a shared subterm once: a 40-deep DAG over an inner binder.
open Lean Meta in
run_meta do
  let nat := mkConst ``Nat
  withLocalDeclD `f (← mkArrow nat (← mkArrow nat nat)) fun f => do
    let mut shared : Expr := .bvar 0
    for _ in [:40] do
      shared := mkApp2 f shared shared
    let body := Expr.lam `z nat (mkApp2 f (.bvar 1) shared) .default
    unless Crush.countLooseBVar0 body 2 == 1 do throwError "miscounted a single use"
    let twice := Expr.lam `z nat (mkApp2 f (.bvar 1) (mkApp2 f shared (.bvar 1))) .default
    unless Crush.countLooseBVar0 twice 2 == 2 do throwError "miscounted two uses"

-- A literal rotation amount read through a `let` captured by a closure substitutes the let.
theorem let_rotation_in_closure :
    (let k := Nat.succ 0
     (fun x : BitVec 8 => x.rotateLeft k) = (fun x => x.rotateLeft 1) ∧ k = 1) ∧ True := by
  crush

end NestedLets

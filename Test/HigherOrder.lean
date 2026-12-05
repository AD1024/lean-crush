import Crush

/-!
Tests for the higher-order encoding: λ-abstractions, function-typed quantifiers,
function equality, and partial application.

Negative tests — goals that are *false* in Lean and must be rejected rather than
closed — are wrapped in `#guard_msgs`, which pins the rejection message, so a
regression that lets `crush` close one **fails the build**. `substring := true`
matches only the stable prefix, keeping the solver-dependent counterexample text
out of the expectation.

The negative tests here guard against a real unsoundness, not merely
incompleteness. An arrow type used to become an opaque sort with a function-typed
bound variable declared as an *unrelated* function symbol, so

```lean
h : ∀ (f : Int → Int), g f = f 0
```

was emitted as `(forall ((q Fn)) (= (g q) (q' 0)))` where `q'` is a fresh constant
unrelated to `q` — asserting that **`g` is constant**, strictly stronger than `h`.
`must_reject_ho_constant` is a goal `crush` therefore *closed*, even though its
negation is provable in Lean.
-/

open Crush

-- These higher-order goals close under the **default `reconstruct` policy** —
-- kernel-checked, not trusted. The `funext`-prefixed reconstruction finishers replay a
-- function-equality `unsat` via `funext`+`simp_all` rather than the `crushSorry` axiom
-- (`#print axioms ho_funext` below pins this). The file used to need `crush.trust
-- "trust"`; the finishers made that unnecessary.
set_option crush.trust "reconstruct"
set_option crush.timeout 10

/-! ## Applying a function-typed hypothesis to a λ

The core defunctionalization path: the λ becomes a closure constant with a defining
axiom `app(clo, x) = body`, and the quantified `f` is applied via `app`. -/

theorem ho_beta (g : (Int → Int) → Int) (h : ∀ (f : Int → Int), g f = f 0) :
    g (fun x => x + 1) = 1 := by crush

theorem ho_id (g : (Int → Int) → Int) (h : ∀ (f : Int → Int), g f = f 0) :
    g (fun x => x) = 0 := by crush

-- A λ whose body needs a theory operator, not just arithmetic.
theorem ho_ite (g : (Int → Int) → Int) (h : ∀ (f : Int → Int), g f = f 0) :
    g (fun x => if x > 0 then x else 42) = 42 := by crush

/-! ## Closures with captured variables

A λ capturing an SMT-bound variable becomes a *parameterized* constructor
`clo : (captures) → Fn` with axiom `app(clo(ȳ), x) = body[x, ȳ]`. -/

theorem ho_capture (g : (Int → Int) → Int) (h : ∀ (f : Int → Int), g f = f 0)
    (n : Int) : g (fun x => x + n) = n := by crush

-- Distinct captures must yield distinct closures, not a shared one.
theorem ho_capture_distinct (g : (Int → Int) → Int)
    (h : ∀ (f : Int → Int), g f = f 0) (n m : Int) (hnm : n ≠ m) :
    g (fun x => x + n) ≠ g (fun x => x + m) := by crush

/-! ## η-expansion of named functions

Passing a *named* function where a function value is expected: `f` keeps its
first-order declaration and additionally gets a closure bridged by
`app(clo, x) = f(x)`. -/

theorem ho_eta (g : (Int → Int) → Int) (f : Int → Int)
    (h : ∀ (u : Int → Int), g u = u 0) (hf : ∀ x, f x = x + 7) : g f = 7 := by crush

/-! ## Extensionality

Function equality needs the extensionality axiom, emitted on demand per arrow
sort. It is load-bearing: `∀ x, f x = g x ⊢ f = g` is `sat` (unprovable) without
it and `unsat` with it — verified directly against z3. -/

theorem ho_funext (f g : Int → Int) (h : ∀ x, f x = g x) : f = g := by crush

-- A goal that is itself an equation between functions is opened by `funext` before
-- translation; for a hypothesis about function values the axiom does the work.
theorem ho_funext_contrapositive (f g : Int → Int) (h : f ≠ g) : ∃ x, f x ≠ g x := by crush

-- The `Nat` shape needs the well-formedness guards on the arrow encoding: the axiom's
-- pointwise binders range over `Int`, where two `Nat` functions need not agree, and the
-- hypothesis only constrains them at nonnegative arguments.
theorem ho_funext_nat (f g : Nat → Nat) (h : ∀ n, f n = g n) : f = g := by crush

-- `app` on a `Nat`-codomain arrow must land in the codomain: without a result guard the
-- solver can satisfy `f 0 < 0` with a negative `Int`.
theorem ho_nat_codomain_nonneg : ¬ ∃ f : Nat → Nat, f 0 < 0 := by crush

/-! ## Higher-order functions of several arguments -/

theorem ho_two_args (c : (Int → Int) → Int → Int) (h : ∀ f x, c f x = f x) :
    c (fun y => y) 5 = 5 := by crush

theorem ho_curried (f : Int → Int → Int) (h : ∀ x y, f x y = x + y) :
    f 1 2 = 3 := by crush

/-! ## Partial application

`app` is *n*-ary over the flattened argument list, so a partially-applied curried
function is handled by the same η-expansion as a named function: `f 1` becomes a
closure with `app(clo, x) = f(1, x)`. -/

theorem ho_partial (f : Int → Int → Int) (g : (Int → Int) → Int)
    (h : ∀ (u : Int → Int), g u = u 0) (hf : ∀ x y, f x y = x + y) :
    g (f 1) = 1 := by crush

/-! ## Non-symbol function heads

The selected function is an `ite` term, not a constant or free variable. It must
be emitted as an arrow-sort value and invoked through `app`; declaring the whole
head syntax as a fresh first-order function disconnects it from `f` and `g`. -/

theorem ho_conditional_head (p : Prop) [Decidable p] (f g : Int → Int)
    (x y : Int) (h : x = y) :
    (if p then f else g) x = (if p then f else g) y := by
  crush

/-! ## Parametric `Except.bind` translation

This is Cedar's `bind_ne_error` shape. The supplied polymorphic equations produce
several `Bind.toBind` instantiations with different function-valued carriers.
Query-directed monomorphization keeps that set finite, so the default
defunctionalized backend now solves the theorem directly under reconstruction. -/

universe u w

private theorem except_bind_ok {alpha beta : Type u} {epsilon : Type w}
    (a : alpha) (f : alpha → Except epsilon beta) :
    (Except.ok a >>= f) = f a := by rfl

private theorem except_bind_err {alpha beta : Type u} {epsilon : Type w}
    (e : epsilon) (f : alpha → Except epsilon beta) :
    (Except.error e >>= f) = Except.error e := by rfl

theorem ho_except_bind {alpha beta epsilon}
    {r : Except epsilon alpha}
    {f : alpha → Except epsilon beta}
    {e : epsilon}
    (hr : r ≠ .error e)
    (hf : ∀ a, r = .ok a → f a ≠ .error e) :
    (r >>= f) ≠ .error e := by
  crush [except_bind_ok, except_bind_err, *]

-- Keep a backend-independent check of the native-HO script as well. The normal
-- cvc5/native integration tests live in `Test/Cvc5.lean`.
set_option crush.backend "none" in
set_option crush.ho.mode "native" in
theorem native_ho_except_bind_translation {alpha beta epsilon}
    {r : Except epsilon alpha}
    {f : alpha → Except epsilon beta}
    {e : epsilon}
    (hr : r ≠ .error e)
    (hf : ∀ a, r = .ok a → f a ≠ .error e) :
    (r >>= f) ≠ .error e := by
  crush [except_bind_ok, except_bind_err, *]
  cases r with
  | error error =>
    simpa only [except_bind_err, ne_eq, Except.error.injEq] using hr
  | ok value =>
    simpa only [except_bind_ok] using hf value rfl

/-! ## The higher-order proofs are kernel-checked, not trusted

`ho_funext` is the function-equality shape that needs `funext`. Its axioms are `funext`'s
own, and `ho_funext_contrapositive`'s the standard-library trio, with **no `crushSorry`**
— so the solver and the encoding are outside the trusted base; the kernel re-checked the
proofs. -/

/-- info: 'ho_funext' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms ho_funext

/-- info: 'ho_funext_contrapositive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ho_funext_contrapositive

/-! ## Negative cases — must be REJECTED

Every goal here is **false in Lean**. `must_reject_ho_constant` is the original
unsoundness: `crush` closed it, yet `g (fun x => x) ≠ g (fun x => x + 1)` is
provable from `h` (the two sides reduce to `0` and `1`). -/

/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
theorem must_reject_ho_constant (g : (Int → Int) → Int)
    (h : ∀ (f : Int → Int), g f = f 0) :
    g (fun x => x) = g (fun x => x + 1) := by crush

-- Distinct closures must not be conflated even with no hypothesis to relate them.
/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
theorem must_reject_closure_conflate (g : (Int → Int) → Int) :
    g (fun x => x) = g (fun x => x + 1) := by crush

-- Extensionality must not be strong enough to equate arbitrary functions.
/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
theorem must_reject_funext_free (f g : Int → Int) : f = g := by crush

/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
theorem must_reject_lambda_eq : (fun x : Int => x) = (fun x : Int => x + 1) := by crush

-- Knowing `g` at one closure says nothing about another.
/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
theorem must_reject_partial_info (g : (Int → Int) → Int) (h : g (fun x => x) = 0) :
    g (fun x => x + 1) = 0 := by crush

-- Different captured values give different results.
/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
theorem must_reject_capture_conflate (g : (Int → Int) → Int)
    (h : ∀ (f : Int → Int), g f = f 0) (n m : Int) :
    g (fun x => x + n) = g (fun x => x + m) := by crush

/-! ## Lambdas with fewer binders than their arity

`fun x => g (x + 1)` at `Int → Int → Int` has one syntactic binder. Its binder takes
the first fresh variable, and the body is applied to the rest. -/

section EtaReducedLambda

set_option crush.timeout 10

theorem eta_reduced_lambda (g : Int → Int → Int) (F : (Int → Int → Int) → Int) (a : Int)
    (h : F (fun x => g (x + 1)) = a) : a = F (fun x => g (x + 1)) := by
  crush

set_option crush.backend "cvc5" in
set_option crush.ho.mode "native" in
theorem eta_reduced_lambda_native (g : Int → Int → Int) (F : (Int → Int → Int) → Int)
    (a : Int) (h : F (fun x => g (x + 1)) = a) : a = F (fun x => g (x + 1)) := by
  crush

-- The emitted script is sort-correct even without a solver.
set_option crush.backend "none" in
theorem eta_reduced_lambda_script (g : Int → Int → Int) (F : (Int → Int → Int) → Int)
    (a : Int) (h : F (fun x => g (x + 1)) = a) : a = F (fun x => g (x + 1)) := by
  crush
  exact h.symm

theorem eta_reduced_lambda_arity3 (g : Int → Int → Int → Int)
    (F : (Int → Int → Int → Int) → Int) (a : Int)
    (h : F (fun x => g (x + 1)) = a) : a = F (fun x => g (x + 1)) := by
  crush

-- The closure denotes `fun x y => g (x + 1) y`, not a function of its last argument.
theorem eta_reduced_lambda_meaning (g : Int → Int → Int) (F : (Int → Int → Int) → Int)
    (h : ∀ k : Int → Int → Int, k 0 5 = g 1 5 → F k = 7) :
    F (fun x => g (x + 1)) = 7 := by
  crush

/-- error: crush: could not prove the goal -/
#guard_msgs(error, substring := true) in
theorem must_reject_eta_reduced_swap (g : Int → Int → Int) (F : (Int → Int → Int) → Int)
    (h : ∀ k : Int → Int → Int, k 0 5 = g 6 0 → F k = 7) :
    F (fun x => g (x + 1)) = 7 := by
  crush

open Lean Elab Term Meta in
/-- `fun x => (fun y => g (x + 1) y)` with metadata between the two binders. -/
elab "mdata_lambda% " g:term : term => do
  let g ← elabTerm g (some (← mkArrow (mkConst ``Int) (← mkArrow (mkConst ``Int) (mkConst ``Int))))
  withLocalDeclD `x (mkConst ``Int) fun x => do
    let inner ← withLocalDeclD `y (mkConst ``Int) fun y => do
      mkLambdaFVars #[y] (mkApp2 g (← mkAppM ``HAdd.hAdd #[x, mkIntLit 1]) y)
    mkLambdaFVars #[x] (mkMData {} inner)

theorem eta_mdata_between_binders (g : Int → Int → Int) (F : (Int → Int → Int) → Int)
    (h : ∀ k : Int → Int → Int, k 0 5 = g 1 5 → F k = 7) :
    F (mdata_lambda% g) = 7 := by
  crush

end EtaReducedLambda

/-! An equation between functions in the goal is opened by extensionality before
translation, so the solver compares applications instead of function values. -/
namespace FunctionEquationGoal

theorem predicates (p q : Nat → Prop) (h : ∀ x, p x ↔ q x) : p = q := by crush

/-- Church numerals: `3 * (2 + (3 + 3)) = 3 * (2 * (2 + 2))`. -/
theorem church_tower {α : Type}
    (add mul : ((α → α) → (α → α)) → ((α → α) → (α → α)) → ((α → α) → (α → α)))
    (hadd : ∀ x y f n, add x y f n = (x f) ((y f) n))
    (hmul : ∀ x y f, mul x y f = x (y f))
    (two three : (α → α) → (α → α))
    (htwo : ∀ f x, two f x = f (f x))
    (hthree : ∀ f x, three f x = f (f (f x))) :
    mul three (add two (add three three)) = mul three (mul two (add two two)) := by
  crush [hadd, hmul, htwo, hthree]

-- Backend `none` emits the script and leaves the goal as it was.
/-- info: crush: backend is `none` -/
#guard_msgs(info, substring := true) in
example (f g : Int → Int) (h : ∀ x, f x = g x) : f = g := by
  set_option crush.backend "none" in crush
  funext x; exact h x

end FunctionEquationGoal

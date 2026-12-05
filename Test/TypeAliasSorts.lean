import Crush

/-!
# Type aliases and types computed by recursion

`emitSort` unfolds an alias at the head of a type with `whnf`. Structural keys, which
name datatype, finite-array, opaque and arrow sorts, unfolded only `abbrev`s in type
arguments. A `def` alias inside a type argument therefore gave one Lean type two SMT
sorts, and a goal mixing the two spellings stopped with an internal SMT sort error.
Keys now unfold type aliases (`isTypeAliasConst`) as well.

A type computed by recursion unfolds to a new type at every level. Translation declared
one SMT sort per level, so its time and script size grew without bound. At most
`maxSortNesting` sorts are now declared one inside another; past that the type stays
opaque. The expensive cases run under `maxHeartbeats` so that a regression fails fast.
-/

open Lean Meta Crush

namespace TypeAliasSorts

set_option crush.timeout 10

def MyNat := Nat
abbrev ANat := Nat
def F := Nat → Nat
def P2 := Nat × Nat
opaque T : Type
def T' := T
def Pairs (α : Type) := List (α × α)

/-! ## An alias inside a type argument shares the sort of what it unfolds to -/

example (x : Option MyNat) (y : Option Nat) (h : x = y) : y = x := by crush
example (x : List MyNat) (y : List Nat) (h : x = y) : y = x := by crush
example (x : MyNat × Nat) (y : Nat × Nat) (h : x = y) : y = x := by crush
example (x : Array MyNat) (y : Array Nat) (h : x = y) : y = x := by crush
example (x : Option P2) (y : Option (Nat × Nat)) (h : x = y) : y = x := by crush
example (x : Option T') (y : Option T) (h : x = y) : y = x := by crush
example (x : Option (Pairs Nat)) (y : Option (List (Nat × Nat))) (h : x = y) : y = x := by
  crush
-- Opaque sorts.
example (x : Option F) (y : Option (Nat → Nat)) (h : x = y) : y = x := by crush
example (s : List F) (t : List (Nat → Nat)) (h : s = t) : t = s := by crush
-- Arrow sorts.
example (f : Nat → MyNat) (g : Nat → Nat) (h : f = g) : g = f := by crush
-- `abbrev` keeps working.
example (x : Option ANat) (y : Option Nat) (h : x = y) : y = x := by crush

/-! ## A quantifier over a function-type alias

The bound variable's sort came from `emitSort` (alias unfolded) and its `app` symbol from
`declareArrowSort` on the alias as written, so they disagreed. -/

opaque k : F → Nat

example (H : ∀ f : F, k f = f 0) : k (fun _ => 1) = 1 := by crush
example (j : Nat → Nat) (hj : j 0 = 5) (H : ∀ f : F, k f = f 0) : k j = 5 := by crush

def g (f : F) : Nat := f 0

-- A false goal: `g (fun _ => 0) = 0` and `g (fun _ => 1) = 1`.
/-- error: crush: could not prove the goal — the solver found a model -/
#guard_msgs (error, substring := true) in
example : g (fun _ => 0) = g (fun _ => 1) := by
  have H : ∀ f : F, g f = f 0 := fun _ => rfl
  crush

def phantomOp (_ : Type) (v : Empty) : Empty := v

-- Unfolding visits each shared subterm once. Built as `Prod T T` 28 times over a `def`
-- alias, this type is a DAG that a tree walk would visit 2^28 times.
set_option maxHeartbeats 20000 in
run_meta do
  let mut ty := mkConst ``MyNat
  for _ in [0:28] do
    ty := mkApp2 (mkConst ``Prod [.zero, .zero]) ty ty
  let term ← withLocalDeclD `v (mkConst ``Empty) fun v => do
    let app := mkApp2 (mkConst ``phantomOp) ty v
    mkForallFVars #[v] (← mkEq app app)
  discard <| TranslateM.run {} (emitTerm term)

/-! ## Shared sorts keep their validity guards

These hypotheses are true. Without the `Nat` guard of the alias, the solver could pick
`-1` and derive `False`. -/

example : True := by
  have h : ∀ p : MyNat × Int, Nat.succ p.1 ≠ 0 := fun _ => Nat.succ_ne_zero _
  have h' : ∀ p : Nat × Int, p.1 + 1 ≠ 0 := fun _ => Nat.succ_ne_zero _
  fail_if_success have : False := by crush
  trivial

example : True := by
  have h : ∀ f : Nat → MyNat, Nat.succ (f 0) ≠ 0 := fun _ => Nat.succ_ne_zero _
  have h' : ∀ f : Nat → Nat, f 0 + 1 ≠ 0 := fun _ => Nat.succ_ne_zero _
  fail_if_success have : False := by crush
  trivial

/-! ## `@[irreducible]` aliases

`emitSort` keeps them opaque, as `whnf` does. A fact elaborated while the alias was
unfolded uses its values at the definition's type; that is refused with a message
naming the alias instead of an internal SMT sort error. -/

@[irreducible] def INat := Nat

section
attribute [local semireducible] INat
theorem inat_succ : ∀ n : INat, (show Nat from n) + 1 ≠ 0 := fun _ => Nat.succ_ne_zero _
end

/-- error: crush: the `@[irreducible]` type definition `TypeAliasSorts.INat` is used both as an opaque type and as its definition -/
#guard_msgs (error, substring := true) in
example : False := by
  have h := inat_succ
  crush

-- Used only as itself, an irreducible alias is an opaque sort.
example (f : INat → Nat) (n : INat) (h : f n = 3) : f n + 1 = 4 := by crush

/-! ## Types computed by recursion

`Tup (fib 22)` unfolds to 17711 nested products, `ArrT (fib 22)` to 17711 nested arrays,
and `FnT (fib 22)` to a function of 17711 arguments. Translating them used to take tens
of seconds and time out the solver. -/

def fib : Nat → Nat | 0 => 0 | 1 => 1 | n+2 => fib n + fib (n+1)
def Tup : Nat → Type | 0 => Unit | n+1 => Nat × Tup n
def ArrT : Nat → Type | 0 => Nat | n+1 => Array (ArrT n)
def FnT : Nat → Type | 0 => Nat | n+1 => Nat → FnT n

set_option maxHeartbeats 20000 in
example (f : Tup (fib 22) → Nat) (x : Tup (fib 22)) (h : f x = 1) : f x + 1 = 2 := by crush

-- A literal size: comparing `Tup 17711` with a deep opaque level for inhabitation
-- evidence used to exceed `maxRecDepth`.
set_option maxHeartbeats 20000 in
example (f : Tup 17711 → Nat) (x : Tup 17711) (h : f x = 1) : f x + 1 = 2 := by crush

set_option maxHeartbeats 20000 in
example (f : ArrT (fib 22) → Nat) (x : ArrT (fib 22)) (h : f x = 1) : f x + 1 = 2 := by
  crush

/-- error: crush: the function type -/
#guard_msgs (error, substring := true) in
set_option maxHeartbeats 20000 in
example (f : FnT (fib 22) → Nat) (x : FnT (fib 22)) (h : f x = 1) : f x + 1 = 2 := by crush

-- At most `maxSortNesting` datatypes are declared for one deep type.
set_option maxHeartbeats 20000 in
run_meta do
  let ty := mkApp (mkConst ``Tup) (mkNatLit 200)
  let prop ← withLocalDeclD `x ty fun x => do mkForallFVars #[x] (← mkEq x x)
  let (script, _) ← buildScript { backend := .none } #[{ prop, proof := none, descr := "deep" }]
  let declared := script.foldl (init := (0 : Nat)) fun n cmd =>
    match cmd with
    | .declDatatypes decls => n + decls.size
    | _ => n
  unless declared ≤ maxSortNesting do
    throwError "declared {declared} datatypes for one type, more than {maxSortNesting}"

-- Shallow instances are still datatypes: their selectors and extensionality work.
example (x : Tup 3) (h : x.1 = 5) : x.1 + 1 = 6 := by crush
example (x y : Tup 3) (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y := by crush
example (x y : ArrT 2) (h : x = y) : y.size = x.size := by crush

-- A recursive type under a constructor with several cases. Decoding a selector compares
-- field types, which can unfold `LstT k` until a runtime limit; that comparison has a
-- local budget, so the deep type stays opaque and the goal is proved.
def LstT : Nat → Type | 0 => Nat | n + 1 => List (LstT n)
example (f : LstT (fib 22) → Nat) (x : LstT (fib 22)) (h : f x = 1) : f x + 1 = 2 := by crush

end TypeAliasSorts

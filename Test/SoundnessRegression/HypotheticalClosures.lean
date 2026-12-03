import Crush

/-!
A λ translated under a hypothesis that translation opened, such as the bounds proof of a
`dite` branch, is a Lean function only where that hypothesis holds. Its closure's defining
equation and validity are asserted under that hypothesis, never globally: for `Nat → Empty`
the validity alone is unsatisfiable, and for `Nat → Option Empty` the equation contradicts
the arrow's result constraint. A symbol whose erased instance uses the hypothesis is
refused. A `let` value whose uses lowering erases is not translated at all.
-/

open Lean Meta Crush

namespace SoundnessHypotheticalClosures

def observe (_ : Nat → Empty) : Bool := true
def verdict (_ : Bool) : Decidable True := isTrue trivial

set_option crush.timeout 5

example (a : Array Empty) : True := by
  have h : (if hi : 0 < a.size then
      let v := observe (fun _ => a[0]'hi)
      verdict v = verdict v
    else True) := by split <;> first | rfl | trivial
  fail_if_success have : False := by crush
  set_option crush.backend "cvc5" in
  fail_if_success have : False := by crush
  trivial

-- The same closure without a shared `let`.
example (a : Array Empty) : True := by
  have h : (if hi : 0 < a.size then
      observe (fun _ => a[0]'hi) = observe (fun _ => a[0]'hi)
    else True) := by split <;> first | rfl | trivial
  fail_if_success have : False := by crush
  set_option crush.backend "cvc5" in
  fail_if_success have : False := by crush
  trivial

def observeOption (_ : Nat → Option Empty) : Bool := true

-- An inhabited result type: every function of the sort returns a valid `Option Empty`.
example (a : Array Empty) : True := by
  have h : (if hi : 0 < a.size then
      observeOption (fun _ => some (a[0]'hi)) = observeOption (fun _ => some (a[0]'hi))
    else True) := by split <;> first | rfl | trivial
  fail_if_success have : False := by crush
  set_option crush.backend "cvc5" in
  fail_if_success have : False := by crush
  trivial

class Source (p : Prop) where
  get : Nat → Empty

set_option warn.classDefReducibility false in
def Source.ofProof {p : Prop} (h : p) (a : Array Empty) (bound : p → 0 < a.size) : Source p :=
  ⟨fun _ => a[0]'(bound h)⟩

-- The branch proof sits in an erased instance argument, not in a λ.
example (a : Array Empty) : True := by
  have h : (if hi : 0 < a.size then
      @Source.get _ (.ofProof hi a id) 0 = @Source.get _ (.ofProof hi a id) 0
    else True) := by split <;> first | rfl | trivial
  fail_if_success have : False := by crush
  set_option crush.backend "cvc5" in
  fail_if_success have : False := by crush
  trivial

/-! The defining equation still holds inside its branch. -/

-- The branch condition mentions the captured index.
example (a : Array Int) (apply : (Int → Int) → Int → Int) (happ : ∀ g n, apply g n = g n)
    (h : ∀ i : Nat, if hi : i < a.size then apply (fun x => x + a[i]'hi) 1 = 0 else True)
    (hpos : 2 < a.size) : a[2] = -1 := by
  crush

set_option crush.backend "cvc5" in
example (a : Array Int) (apply : (Int → Int) → Int → Int) (happ : ∀ g n, apply g n = g n)
    (h : ∀ i : Nat, if hi : i < a.size then apply (fun x => x + a[i]'hi) 1 = 0 else True)
    (hpos : 2 < a.size) : a[2] = -1 := by
  crush

-- A proof binder, and an existential one.
example (a : Array Int) (apply : (Int → Int) → Int → Int) (happ : ∀ g n, apply g n = g n)
    (h : ∀ i : Nat, ∀ hi : i < a.size, apply (fun x => x + a[i]'hi) 1 = 0)
    (hpos : 2 < a.size) : a[2] = -1 := by
  crush

example (a : Array Int) (apply : (Int → Int) → Int → Int) (happ : ∀ g n, apply g n = g n)
    (h : ∃ hi : 2 < a.size, apply (fun x => x + a[2]'hi) 1 = 0) : a[2]! = -1 := by
  crush

-- The goal's own branch.
example (a : Array Int) (apply : (Int → Int) → Int → Int) (happ : ∀ g n, apply g n = g n) :
    (if hi : 0 < a.size then apply (fun x => x + a[0]'hi) 1 = a[0]'hi + 1 else True) := by
  crush

def observeNat (_ : Nat → Nat) : Bool := true

/-- `verdict v` lowers to the singleton `Decidable` value, erasing both uses of `v`. -/
def erasedLet : Prop :=
  let v := observeNat (fun n => n + 1)
  verdict v = verdict v

run_meta do
  let some value := (← getConstInfo ``erasedLet).value? | throwError "no definition"
  let (_, state) ← TranslateM.run {} (emitTerm value)
  if state.commands.any (fun | .declFun name _ _ => name.startsWith "clo" | _ => false) then
    throwError "an erased let value was translated"

def phantomOp (_ : Type) (v : Empty) : Empty := v

-- The erased type argument is checked for opened hypotheses. Built as `Prod T T` 28 times
-- over, it is a DAG that a tree walk would visit 2^28 times.
run_meta do
  let mut shared := mkConst ``Int
  for _ in [0:28] do
    shared := mkApp2 (mkConst ``Prod [.zero, .zero]) shared shared
  let ty := shared
  let term ← withLocalDeclD `v (mkConst ``Empty) fun v => do
    let app := mkApp2 (mkConst ``phantomOp) ty v
    mkForallFVars #[v] (← mkEq app app)
  discard <| TranslateM.run {} (emitTerm term)

end SoundnessHypotheticalClosures

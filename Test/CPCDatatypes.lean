import Crush

/-!
CPC certificates for datatype reasoning, which cvc5 cannot print as Alethe (`DUMMY_SKOLEM`).
Constructors, selectors and testers decode to Lean, and `dt*` rules close by case analysis.
Replay is required: fallback is off.
-/

namespace CPCDatatypesTests

inductive Color where
  | red
  | green
  | ultraviolet

structure Enc where
  cnt : Nat
  flag : Bool

/-- A recursive datatype: a selector of a recursive field has no `Nonempty` instance to
fall back on for the other constructors. -/
inductive Tree where
  | leaf (value : Nat)
  | node (left right : Tree) (key : Nat)

def Tree.size : Tree → Nat
  | .leaf _ => 1
  | .node l r _ => l.size + r.size + 1

set_option crush.backend "cvc5"
set_option crush.timeout 10
set_option crush.trust "reconstruct"
set_option crush.reconstruct "cpc"
set_option crush.reconstruct.fallback false

theorem tree_size (t l r : Tree) (k : Nat) (h : t = .node l r k) (hl : l.size > 0)
    (hr : r.size > 0) (hs : t.size = l.size + r.size + 1) : t.size > 2 := by crush

theorem tree_distinct (l r : Tree) (k m : Nat) (h : Tree.node l r k = Tree.leaf m) : False := by
  crush

theorem tree_injective (l r l' r' : Tree) (k k' : Nat)
    (h : Tree.node l r k = Tree.node l' r' k') : l = l' := by crush

theorem enum_pigeonhole (a b c d : Color) :
    a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by crush

theorem structure_selector (e : Enc) (h : e.cnt > 0) : (Enc.mk e.cnt e.flag).cnt > 0 := by
  crush

theorem structure_congr (e f : Enc) (h : e = f) : e.cnt = f.cnt := by crush

/-- Congruence through a selector, with a conditional structure update on one side: the
shape of a state-machine step. -/
theorem selector_congr_update (machines : Nat → Enc) (i j : Nat)
    (h : machines i = if i = j then { cnt := (machines j).cnt + 1, flag := true } else machines i)
    (hij : i = j) : (machines i).flag = true := by crush

/-- A quantifier over a wrapper of a `Nat`: the solver splits it into an `Int` field, and its
selector lemma `ref (mk b) = b` fails in Lean for a negative `b`. The replay sets that
lemma aside and proves its uses without it. -/
structure Server where
  ref : Nat

theorem wrapper_quantifier (kind : Nat → Nat) (lock : Server)
    (h : ∀ q : Server, kind q.ref = 1 → q = lock) (a b : Server)
    (ha : kind a.ref = 1) (hb : kind b.ref = 1) : a = b := by crush

/-- A hypothesis with `Nat` selectors under several binders, among other hypotheses: its
certificate form is matched part by part, each part without the rest of the context. -/
theorem unique_owner (kind : Nat → Nat) (owns : Nat → Int → Bool)
    (h : ∀ (k : Int) (n1 : Server), ¬kind n1.ref = 0 → kind n1.ref = 1 →
      ∀ n2 : Server, ¬kind n2.ref = 0 → kind n2.ref = 1 →
        owns n1.ref k = true → owns n2.ref k = true → n1 = n2)
    (a b : Server) (k : Int) (ha : kind a.ref = 1) (hb : kind b.ref = 1)
    (oa : owns a.ref k = true) (ob : owns b.ref k = true) : a = b := by crush

theorem list_cons_ne_nil (l : List Int) (a : Int) (h : l = [a]) : l ≠ [] := by crush

/-- A tester of a field of a conditional value: `dt-inst` relates it to a constructor
equation that no evaluation decides, so the value is split by cases. -/
inductive Stage where
  | idle
  | working
  | finished

structure Machine where
  round : Nat
  stage : Stage
  flag : Bool
  kind : Nat

theorem tester_of_conditional (g : Nat → Machine) (a b : Nat)
    (inv : ∀ n, (g n).stage ≠ Stage.finished)
    (h : (if a = b then ({ round := (g a).round, stage := .working, flag := true, kind := 2 } : Machine)
      else g b).stage ≠ Stage.working) :
    (if a = b then ({ round := (g a).round, stage := .working, flag := true, kind := 2 } : Machine)
      else g b).stage = Stage.idle := by crush

theorem predicate_of_conditional (g : Nat → Machine) (a b : Nat) (p : Stage → Prop)
    (hw : p .working) (hi : p .idle) (hf : p .finished) :
    p (if a = b then ({ round := (g a).round, stage := .working, flag := true, kind := 2 } : Machine)
      else g b).stage := by crush

/-- info: 'CPCDatatypesTests.enum_pigeonhole' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms enum_pigeonhole

end CPCDatatypesTests

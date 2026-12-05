import Crush.Solver.Replay.Term

/-! Inverse handlers for CPC's internal terms. These definitions are used only to
state Lean propositions: each occurrence still needs a checked proof. -/

namespace Crush.CPC
open Lean Meta Crush

@[crush_replay "@purify"]
def replayPurification : ReplayTermHandler := fun ctx => do
  let #[value] := ctx.args | return none
  unless ctx.indices.isEmpty do return none
  return some value

@[crush_replay "div_total", crush_replay "mod_total"]
def replayTotalIntDivision : ReplayTermHandler := fun ctx => do
  let #[left, right] := ctx.args | return none
  unless ctx.indices.isEmpty && (← inferType left).isConstOf ``Int do return none
  -- Only nonzero concrete divisors avoid depending on the internal zero convention.
  let some divisor ← getIntValue? right | return none
  if divisor == 0 then return none
  let operation := if ctx.head == "div_total" then ``HDiv.hDiv else ``HMod.hMod
  return some (← mkAppM operation #[left, right])

/-- cvc5's witness for variable `index` of a refuted `∀`: for the first variable,
`ε x, ¬body x`; for a later one, the first witness of the quantifier instantiated with
the witnesses before it. -/
private partial def quantifierSkolem? (ctx : ReplayTermContext) (quantifier : Expr)
    (index : Nat) : MetaM (Option Expr) := do
  let .forallE name type body info := quantifier | return none
  -- An implication is not a quantifier.
  if !body.hasLooseBVars && (← isProp type) then return none
  let some nonempty ← nonemptyFrom? ctx.nonempty type | return none
  let predicate := Expr.lam name type (mkApp (mkConst ``Not) body) info
  let witness :=
    mkApp3 (mkConst ``Classical.epsilon [← getLevel type]) type nonempty predicate
  match index with
  | 0 => return some witness
  | index + 1 => quantifierSkolem? ctx (body.instantiate1 witness) index

@[crush_replay "@quantifiers_skolemize"]
def replayQuantifierSkolem : ReplayTermHandler := fun ctx => do
  let #[quantifier, index] := ctx.args | return none
  unless ctx.indices.isEmpty do return none
  let some index ← getIntValue? index | return none
  unless index ≥ 0 && (← isProp quantifier) do return none
  quantifierSkolem? ctx quantifier index.toNat

end Crush.CPC

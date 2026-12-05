import Lean

/-!
# Local budgets for optional preprocessing

Normalization and ground instantiation run `simp` as an optimization. A looping simp
set, a large term, or a heartbeat limit inside such a call must not abort `crush`:
the step is skipped and its input kept unchanged. Certificate replay with a fallback after
it gets three quarters of the heartbeats left, kernel check included. The pre-SMT pass gets
`crush.preReconstruct.heartbeats`, so a speculative search cannot keep the goal from the
solver.
-/

open Lean Meta

namespace Crush

/-- Step limit for crush's own optional `simp` calls. -/
def localSimpMaxSteps : Nat := 1000

/-- Heartbeat budget for one optional step, capped at half of what remains. -/
def localHeartbeatBudget : Nat := 2000000

/-- Run an optional step under a local heartbeat budget. Any failure, including a
runtime limit such as heartbeats or recursion depth, restores the state and returns
`none`. Interrupts still propagate. -/
def withLocalBudget {α : Type} (action : MetaM α) : MetaM (Option α) := do
  let saved ← saveState
  tryCatchRuntimeEx (do
    let now ← IO.getNumHeartbeats
    let ctx ← readThe Core.Context
    let remaining := ctx.maxHeartbeats - (now - ctx.initHeartbeats)
    let budget := if ctx.maxHeartbeats == 0 then localHeartbeatBudget
      else min localHeartbeatBudget (remaining / 2)
    if budget == 0 then
      throwError "crush: an optional preprocessing step exhausted its local budget"
    withTheReader Core.Context
      ({ · with maxHeartbeats := budget, initHeartbeats := now }) do
        return some (← action)) fun _ => do
    saved.restore
    return none

/-- Run `action` on at most three quarters of the heartbeats left, so a fallback after it
keeps the rest. Replay advances step by step through a certificate that can have thousands
of steps, while the fallback's finishers succeed early or not at all, so replay gets the
larger share. Unlimited when `maxHeartbeats` is 0. -/
def withReplayHeartbeats {m : Type → Type} [Monad m] [MonadLiftT BaseIO m]
    [MonadReaderOf Core.Context m] [MonadWithReaderOf Core.Context m] {α : Type}
    (action : m α) : m α := do
  let ctx ← readThe Core.Context
  if ctx.maxHeartbeats == 0 then return ← action
  let now ← IO.getNumHeartbeats
  let remaining := ctx.maxHeartbeats - (now - ctx.initHeartbeats)
  withTheReader Core.Context
    ({ · with maxHeartbeats := max 1 (remaining / 4 * 3), initHeartbeats := now }) action

/-- Run `action` on at most `limit` heartbeats (raw, as `Core.Context.maxHeartbeats`) and at
most half of the heartbeats left. A `limit` of 0 keeps the enclosing limit. -/
def withHeartbeatLimit {m : Type → Type} [Monad m] [MonadLiftT BaseIO m]
    [MonadReaderOf Core.Context m] [MonadWithReaderOf Core.Context m] {α : Type}
    (limit : Nat) (action : m α) : m α := do
  if limit == 0 then return ← action
  let ctx ← readThe Core.Context
  let now ← IO.getNumHeartbeats
  let remaining := ctx.maxHeartbeats - (now - ctx.initHeartbeats)
  let budget := if ctx.maxHeartbeats == 0 then limit else min limit (max 1 (remaining / 2))
  withTheReader Core.Context
    ({ · with maxHeartbeats := budget, initHeartbeats := now }) action

end Crush

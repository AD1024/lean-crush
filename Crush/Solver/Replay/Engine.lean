import Crush.Solver.Replay.Certificate
import Crush.Solver.Replay.ReplayRules
import Crush.Solver.Replay.PropSkeleton
import Crush.Solver.Replay.Bridge

/-!
# Checked certificate replay

Traverse certificates, decode clauses, construct structural proofs, and dispatch
inferences to registered handlers. Each step is checked before reuse, and the final
proof passes kernel validation. Unknown rules, including solver holes, succeed only
when Lean proves their concrete clauses; otherwise replay declines.

Anchors introduce scoped Lean assumptions. Nested blocks abstract every discharged
hypothesis before exporting their closing proof, preventing local assumptions from
escaping. Built-in handlers live in `ReplayRules` and `ArithmeticRules`; the caller
controls whether a failed replay may fall back to core reconstruction.
-/

open Lean Meta Elab Tactic

namespace Crush.Replay

open Crush.SMT

initialize registerTraceClass `crush.replay
/-- One line as each command starts: the last one printed is where a replay stopped. -/
initialize registerTraceClass `crush.replay.resolution
initialize registerTraceClass `crush.replay.congruence
initialize registerTraceClass `crush.replay.steps

private structure ReplayMethodTelemetry where
  count : Nat := 0
  totalNanos : Nat := 0
  maxNanos : Nat := 0
  slowestStep : String := ""
  deriving Inhabited

private structure ReplayRuleTelemetry where
  attempts : Nat := 0
  successes : Nat := 0
  totalNanos : Nat := 0
  maxNanos : Nat := 0
  slowestStep : String := ""
  methods : Std.HashMap String ReplayMethodTelemetry := {}
  phases : Std.HashMap String ReplayMethodTelemetry := {}
  deriving Inhabited

private structure ReplayTelemetry where
  rules : Std.HashMap String ReplayRuleTelemetry := {}
  deriving Inhabited

private abbrev ReplayTelemetrySession := Option (IO.Ref ReplayTelemetry)

private def slowReplayTraceNanos : Nat := 100000000

namespace ReplayTelemetrySession

def start : CoreM ReplayTelemetrySession := do
  if ← isTracingEnabledFor `crush.replay then
    return some (← IO.mkRef {})
  return none

def mark (session : ReplayTelemetrySession) : BaseIO Nat := do
  if session.isSome then IO.monoNanosNow else return 0

def record (session : ReplayTelemetrySession) (stepId rule method : String)
    (succeeded : Bool) (started : Nat) : TacticM Nat := do
  let some ref := session | return 0
  let finished ← IO.monoNanosNow
  let elapsed := finished - started
  ref.modify fun telemetry =>
    let current := telemetry.rules.getD rule {}
    let currentMethod := current.methods.getD method {}
    let methods := current.methods.insert method {
      count := currentMethod.count + 1
      totalNanos := currentMethod.totalNanos + elapsed
      maxNanos := max currentMethod.maxNanos elapsed
      slowestStep := if elapsed > currentMethod.maxNanos then stepId
        else currentMethod.slowestStep
    }
    { telemetry with rules := telemetry.rules.insert rule {
        attempts := current.attempts + 1
        successes := current.successes + if succeeded then 1 else 0
        totalNanos := current.totalNanos + elapsed
        maxNanos := max current.maxNanos elapsed
        slowestStep := if elapsed > current.maxNanos then stepId else current.slowestStep
        methods
        phases := current.phases
      } }
  return elapsed

def recordPhase (session : ReplayTelemetrySession) (stepId rule phase : String)
    (started : Nat) : TacticM Unit := do
  let some ref := session | return
  let finished ← IO.monoNanosNow
  let elapsed := finished - started
  ref.modify fun telemetry =>
    let current := telemetry.rules.getD rule {}
    let currentPhase := current.phases.getD phase {}
    let phases := current.phases.insert phase {
      count := currentPhase.count + 1
      totalNanos := currentPhase.totalNanos + elapsed
      maxNanos := max currentPhase.maxNanos elapsed
      slowestStep := if elapsed > currentPhase.maxNanos then stepId
        else currentPhase.slowestStep
    }
    { telemetry with rules := telemetry.rules.insert rule { current with phases } }

def report (session : ReplayTelemetrySession) (format : ReplayFormat) (commands : Nat) (succeeded : Bool) :
    TacticM Unit := do
  let some ref := session | return
  let telemetry ← ref.get
  let rows := telemetry.rules.toList.toArray.qsort fun left right =>
    if left.2.totalNanos == right.2.totalNanos then left.1 < right.1
    else left.2.totalNanos > right.2.totalNanos
  let totalAttempts := rows.foldl (fun total row => total + row.2.attempts) 0
  let totalNanos := rows.foldl (fun total row => total + row.2.totalNanos) 0
  let mut lines := #[s!"{format} replay telemetry: success={succeeded}, commands={commands}, \
    recorded_steps={totalAttempts}, summed_ns={totalNanos}"]
  for (rule, stats) in rows do
    let methods := stats.methods.toList.toArray
      |>.qsort (fun left right =>
        if left.2.totalNanos == right.2.totalNanos then left.1 < right.1
        else left.2.totalNanos > right.2.totalNanos)
      |>.map (fun (method, methodStats) =>
        s!"{method}:count={methodStats.count}:summed_ns={methodStats.totalNanos}:\
          max_ns={methodStats.maxNanos}:slowest_step={methodStats.slowestStep}")
    let phases := stats.phases.toList.toArray
      |>.qsort (fun left right =>
        if left.2.totalNanos == right.2.totalNanos then left.1 < right.1
        else left.2.totalNanos > right.2.totalNanos)
      |>.map (fun (phase, phaseStats) =>
        s!"{phase}:count={phaseStats.count}:summed_ns={phaseStats.totalNanos}:\
          max_ns={phaseStats.maxNanos}:slowest_step={phaseStats.slowestStep}")
    lines := lines.push s!"  {rule}: attempts={stats.attempts}, \
      successes={stats.successes}, failures={stats.attempts - stats.successes}, \
      summed_ns={stats.totalNanos}, max_ns={stats.maxNanos}, \
      slowest_step={stats.slowestStep}, \
      methods=[{String.intercalate "," methods.toList}], \
      phases=[{String.intercalate "," phases.toList}]"
  trace[crush.replay] "{String.intercalate "\n" lines.toList}"

end ReplayTelemetrySession

/-- The stage at which checked certificate replay declined. -/
inductive ReplayFailureClass where
  | termGap
  | ruleGap
  | malformedCertificate
  | kernelReject
  | replayException
  deriving BEq, Inhabited, Repr

def ReplayFailureClass.label : ReplayFailureClass → String
  | .termGap => "term-gap"
  | .ruleGap => "rule-gap"
  | .malformedCertificate => "malformed-certificate"
  | .kernelReject => "kernel-reject"
  | .replayException => "replay-exception"

/-- Actionable information about the first concrete point where replay declined. -/
structure ReplayFailure where
  kind : ReplayFailureClass
  stepId : Option String := none
  rule : Option String := none
  term : Option Sexp := none
  detail : String
  deriving Inhabited, Repr

def ReplayFailure.toMessageData (failure : ReplayFailure) : MessageData :=
  let location :=
    match failure.stepId, failure.rule with
    | some step, some rule => m!" at step `{step}` (rule `{rule}`)"
    | some step, none => m!" at step `{step}`"
    | none, some rule => m!" for rule `{rule}`"
    | none, none => m!""
  let term :=
    match failure.term with
    | some term => m!"; certificate term: {term.toStringBounded}"
    | none => m!""
  m!"{failure.kind.label}{location}: {failure.detail}{term}"

/-- What a replay could not prove so far. -/
private structure ReplayFailures where
  /-- The failure to report if the replay fails. -/
  first : Option ReplayFailure := none
  /-- Premise-free steps without a proof, each with its failure. Such a step is a lemma of
  the solver's theory; one that holds only on well-formed values of the encoding is not
  provable in Lean, and its uses are tried without it. -/
  setAside : Std.HashMap String ReplayFailure := {}

private abbrev ReplayFailureRef := IO.Ref ReplayFailures

/-- At most this many steps of one certificate are set aside. -/
private def maxSetAside : Nat := 8

private def rememberFailure (ref : ReplayFailureRef) (failure : ReplayFailure) :
    TacticM Unit := do
  if (← ref.get).first.isNone then
    ref.modify ({ · with first := some failure })

private def clauseSexp (literals : Array Sexp) : Sexp :=
  .list (#[.atom "cl"] ++ literals)

private def replayToProp (e : Expr) : MetaM Expr := do
  let type ← whnf (← inferType e)
  if type.isProp then return e
  if type.isConstOf ``Bool then return ← mkEq e (mkConst ``Bool.true)
  return e

/-- Tactics tried on a step after structural and registered replay decline.

Deliberately cheap and local: a step is a trivial consequence of its premises (that is what
makes an Alethe proof long), so a step needing real search is one we mapped wrong, and
declining beats grinding. -/
private def stepTactics : CoreM (Array ReplayRules.TacticHint) := do
  return #[
    { label := "simp_all", tactic := ← `(tactic| simp_all) },
    { label := "grind", tactic := ← `(tactic| grind) },
    { label := "rfl", tactic := ← `(tactic| rfl) },
    { label := "decide", tactic := ← `(tactic| decide) }]

private theorem boolXorPos1 (left right : Bool) :
    ¬((left ^^ right) = true) ∨ left = true ∨ right = true := by
  cases left <;> cases right <;> decide

private theorem boolXorPos2 (left right : Bool) :
    ¬((left ^^ right) = true) ∨ ¬(left = true) ∨ ¬(right = true) := by
  cases left <;> cases right <;> decide

private theorem boolXorNeg1 (left right : Bool) :
    (left ^^ right) = true ∨ left = true ∨ ¬(right = true) := by
  cases left <;> cases right <;> decide

private theorem boolXorNeg2 (left right : Bool) :
    (left ^^ right) = true ∨ ¬(left = true) ∨ right = true := by
  cases left <;> cases right <;> decide

private theorem iffPos1 (left right : Prop) :
    ¬(left ↔ right) ∨ left ∨ ¬right := by grind

private theorem iffPos2 (left right : Prop) :
    ¬(left ↔ right) ∨ ¬left ∨ right := by grind

private theorem iffNeg1 (left right : Prop) :
    (left ↔ right) ∨ ¬left ∨ ¬right := by grind

private theorem iffNeg2 (left right : Prop) :
    (left ↔ right) ∨ left ∨ right := by grind

private theorem boolEqPos1 (left right : Bool) :
    ¬(left = right) ∨ left = true ∨ ¬(right = true) := by
  cases left <;> cases right <;> decide

private theorem boolEqPos2 (left right : Bool) :
    ¬(left = right) ∨ ¬(left = true) ∨ right = true := by
  cases left <;> cases right <;> decide

private theorem boolEqNeg1 (left right : Bool) :
    left = right ∨ ¬(left = true) ∨ ¬(right = true) := by
  cases left <;> cases right <;> decide

private theorem boolEqNeg2 (left right : Bool) :
    left = right ∨ left = true ∨ right = true := by
  cases left <;> cases right <;> decide

private theorem impliesClause (left right : Prop) :
    ¬(left → right) ∨ ¬left ∨ right := by grind

private theorem impliesNeg1Clause (left right : Prop) :
    (left → right) ∨ left := by grind

private theorem impliesNeg2Clause (left right : Prop) :
    (left → right) ∨ ¬right := by grind

private theorem implicationToClause {left right : Prop} (proof : left → right) :
    ¬left ∨ right := by grind

private def boolXorOperands? (literal : Expr) : Option (Expr × Expr) := do
  let atom := literal.not?.getD literal
  let some (carrier, left, right) := atom.eq? | none
  guard (carrier.isConstOf ``Bool)
  let xor ←
    if right.isConstOf ``Bool.true then some left
    else if left.isConstOf ``Bool.true then some right
    else none
  guard (xor.isAppOfArity ``Bool.xor 2)
  let args := xor.getAppArgs
  return (args[0]!, args[1]!)

private theorem propXorPos1 (left right : Prop) : ¬¬(left ↔ right) ∨ left ∨ right := by
  grind

private theorem propXorPos2 (left right : Prop) : ¬¬(left ↔ right) ∨ ¬left ∨ ¬right := by
  grind

private theorem propXorNeg1 (left right : Prop) : ¬(left ↔ right) ∨ left ∨ ¬right := by
  grind

private theorem propXorNeg2 (left right : Prop) : ¬(left ↔ right) ∨ ¬left ∨ right := by
  grind

/-- The operands of a decoded `Prop` xor `¬(P ↔ Q)` (`xor_neg*`) or its negation
`¬¬(P ↔ Q)` (`xor_pos*`). -/
private def propXorOperands? (literal : Expr) : Option (Expr × Expr) := do
  let some inner := literal.consumeMData.not? | none
  let inner := inner.consumeMData
  inner.iff? <|> inner.not?.bind (·.consumeMData.iff?)

/-- An xor tautology clause, at `Bool` level (`theorems.1`) or `Prop` level (`theorems.2`). -/
private def proveXorClause? (theorems : Name × Name) (target : Expr)
    (literals : Array Expr) : MetaM (Option Expr) := do
  let candidates :=
    (literals.filterMap boolXorOperands?).map (theorems.1, ·) ++
      (literals.filterMap propXorOperands?).map (theorems.2, ·)
  for (theoremName, left, right) in candidates do
    let proof := mkApp2 (mkConst theoremName) left right
    if (← inferType proof).consumeMData == target.consumeMData then
      return some proof
  return none

private def xorTheorems? : String → Option (Name × Name)
  | "xor_pos1" => some (``boolXorPos1, ``propXorPos1)
  | "xor_pos2" => some (``boolXorPos2, ``propXorPos2)
  | "xor_neg1" => some (``boolXorNeg1, ``propXorNeg1)
  | "xor_neg2" => some (``boolXorNeg2, ``propXorNeg2)
  | _ => none

private structure StepProof where
  proof : Expr
  method : String

/-- Prove `target` from the proofs in `premises`, trying the rule's hinted tactic first.

Builds the implication `p₁ → … → pₙ → target`, abstracts exactly its free variables,
proves the resulting closed proposition in an empty context, then applies it to those
variables and the premise proofs. Thus a step tactic cannot inspect any ambient declaration
that is absent from the step itself. -/
private partial def leadingBinders : Expr → Nat
  | .forallE _ _ body _ => leadingBinders body + 1
  | .letE _ _ _ body _ => leadingBinders body + 1
  | .mdata _ e => leadingBinders e
  | _ => 0

/-- Prove a step from the propositional skeleton of its premises and conclusion, before
the conclusion's own binders are opened. -/
private def proveStepBySkeleton (target impl closedType : Expr) (closedArgs premises : Array Expr) :
    TacticM (Option Expr) := do
  let opened := leadingBinders closedType - leadingBinders impl + premises.size
  let saved ← saveState
  tryCatchRuntimeEx (do
    let mv ← withLCtx {} {} do mkFreshExprMVar closedType
    let (_, goal) ← mv.mvarId!.introNP opened
    if ← proveBySkeleton goal (← skeletonDecide) then
      let proof := mkAppN (mkAppN (← instantiateMVars mv) closedArgs) premises
      return some (← validateProofCandidate target proof (validated := premises))
    restoreState saved
    return none
  ) fun _ => do
    restoreState saved
    return none

private def proveStepCore (target : Expr) (premises : Array Expr) (rule : String)
    (_args : Array Sexp := #[]) :
    TacticM (Option StepProof) := do
  let hypTypes ← premises.mapM fun p => do instantiateMVars (← inferType p)
  let impl := hypTypes.foldr (fun ty acc => mkForall `h .default ty acc) target
  let closedImpl ← closeTarget impl
  if let some proof ← proveStepBySkeleton target impl closedImpl.type closedImpl.args premises then
    return some { proof, method := "prop-skeleton" }
  let hint ← ReplayRules.protocolHint? rule
  let hinted := match hint with | some tactic => #[tactic] | none => #[]
  let fallbacks ← stepTactics
  let tactics := hinted ++ fallbacks
  for candidate in tactics do
    let tactic := candidate.tactic
    let saved ← saveState
    let result ← tryCatchRuntimeEx (do
      let mv ← withLCtx {} {} do mkFreshExprMVar closedImpl.type
      -- Rule hints are written in another file; see `ReplayRuleContext.runTactic`.
      let gs ←
        withOptions (fun options =>
            (options.setBool `linter.unusedSimpArgs false).setBool `linter.deprecated false) <|
          Tactic.run mv.mvarId! <|
            Tactic.withSuppressedMessages <|
              Tactic.withoutRecover (evalTactic
                (← `(tactic| (intros; $tactic))))
      if gs.isEmpty then
        let assigned ← instantiateMVars mv
        let proof := mkAppN (mkAppN assigned closedImpl.args) premises
        let proof ← validateProofCandidate target proof (validated := premises)
        return some { proof, method := candidate.label }
      restoreState saved
      return none
    ) fun _ => do
      restoreState saved
      return none
    if result.isSome then return result
  return none

private def proveStep (target : Expr) (premises : Array Expr) (rule : String)
    (args : Array Sexp := #[]) :
    TacticM (Option Expr) :=
  return (← proveStepCore target premises rule args).map (·.proof)

private abbrev ClauseProof := Crush.ReplayClause

/-- `symm`: `b = a` from `a = b`, `b ↔ a` from `a ↔ b`, and the negated forms. -/
private def proveSymmStep? (target : Expr) (premise : ClauseProof) : MetaM (Option Expr) := do
  let target ← whnfR target
  let premiseType ← whnfR premise.clause
  try
    if target.isAppOfArity ``Not 1 && premiseType.isAppOfArity ``Not 1 then
      let inner := premiseType.appArg!
      let flipped ← withLocalDeclD `h target.appArg! fun h => do
        let back ←
          if inner.isAppOfArity ``Iff 2 then mkAppM ``Iff.symm #[h] else mkEqSymm h
        mkLambdaFVars #[h] (mkApp premise.proof back)
      return some flipped
    if premiseType.isAppOfArity ``Iff 2 then
      return some (← mkAppM ``Iff.symm #[premise.proof])
    if premiseType.isAppOfArity ``Eq 3 then
      return some (← mkEqSymm premise.proof)
    return none
  catch _ => return none

/-- Fuel for recursion that follows a certificate term's nesting: nested `:named`
expansions and congruence synthesis. Each level is a level of recursion, so
`maxRecDepth` is the effective bound (cycles are rejected separately). A `w`-bit adder's
carry chain nests about `w` deep. -/
private def nestingFuel : CoreM Nat := return (← read).maxRecDepth

/-- `validateProofCandidate`, declining instead of throwing. -/
private def validatedOrNone (target proof : Expr) : MetaM (Option Expr) := do
  try return some (← validateProofCandidate target proof) catch _ => return none


/-- How one step's replay ended. -/
private inductive StepOutcome where
  | proved (proof : ClauseProof)
  /-- No proof, but later steps may not need one. -/
  | setAside
  | failed

private def unitClauseProof (proof : Expr) : MetaM ClauseProof := do
  let clause ← instantiateMVars (← inferType proof)
  return { proof, clause, literals := #[clause] }

/-- Run an optional replay attempt on at most `beats` heartbeats, declining on any failure,
so a hopeless attempt cannot consume the budget of the steps after it. -/
private def withAttemptBudget {α : Type} (beats : Nat) (attempt : TacticM (Option α)) :
    TacticM (Option α) := do
  let saved ← saveState
  let ctx ← readThe Core.Context
  let now ← IO.getNumHeartbeats
  let budget :=
    if ctx.maxHeartbeats == 0 then beats
    else min beats (ctx.maxHeartbeats - (now - ctx.initHeartbeats))
  tryCatchRuntimeEx
    (withTheReader Core.Context ({ · with maxHeartbeats := max 1 budget, initHeartbeats := now })
      attempt)
    fun _ => do
      saved.restore
      return none

/-- Steps using more heartbeats than this are traced. -/
private def costlyStepHeartbeats : Nat := 2000000

/-- Heartbeats for one certificate step. A certificate step is a small inference: one that
needs more is a rule gap, and stopping there leaves the fallback its budget. -/
private def stepBeats : Nat := 50000000

/-- Run one step on at most `stepBeats` heartbeats, and at most a third of those left.
Returns `none` when that budget runs out; other exceptions propagate. -/
private def withStepBudget {α : Type} (step : TacticM (Option α)) : TacticM (Option α) := do
  let saved ← saveState
  let ctx ← readThe Core.Context
  let now ← IO.getNumHeartbeats
  let budget :=
    if ctx.maxHeartbeats == 0 then stepBeats
    else min stepBeats ((ctx.maxHeartbeats - (now - ctx.initHeartbeats)) / 3)
  tryCatchRuntimeEx
    (withTheReader Core.Context ({ · with maxHeartbeats := max 1 budget, initHeartbeats := now })
      step)
    fun ex => do
      unless ex.isRuntime do throw ex
      saved.restore
      return none

/-- Heartbeats for proving an encoding assumption no source fact matches. -/
private def encodingAssumptionBeats : Nat := 5000000

/-- Heartbeats for the first attempt at such an assumption, from no premise. -/
private def encodingAxiomBeats : Nat := 1000000

/-- Heartbeats for bridging an assumption from all source facts. -/
private def allFactsBridgeBeats : Nat := 20000000

/-- Heartbeats for unifying an assumption with one source fact. -/
private def defEqBeats : Nat := 10000000

/-- Constants that say what a formula is about: not logic, arithmetic, instances, or the
array view. -/
private def subjectConstants (e : Expr) : Std.HashSet Name :=
  e.getUsedConstants.foldl (init := {}) fun names name =>
    let generic := [`Int, `Nat, `Crush, `Decidable, `Classical, `Bool, `Eq, `Ne, `And, `Or,
      `Not, `Iff, `True, `False, `ite, `dite, `Exists, `OfNat, `HAdd, `HSub, `HMul, `HDiv,
      `HMod, `LE, `LT, `GE, `GT, `Inhabited, `Nonempty, `GetElem, `GetElem?, `Neg, `NatCast,
      `IntCast].contains name.getRoot
    if generic || name.isInternal || (name.getString!.startsWith "inst") then names
    else names.insert name

/-- The source facts most likely to be the origin of the decoded assumption `target`, by
shared subject constants and free variables. Textual provenance can miss: cvc5 prints a
function-typed binder differently from the query. -/
private def closestFacts (target : Expr) (facts : List Expr) (limit : Nat := 3) :
    MetaM (Array Expr) := do
  let targetConstants := subjectConstants target
  let targetVars := (collectFVars {} target).fvarSet
  let mut scored : Array (Nat × Expr) := #[]
  for fact in facts do
    if scored.any (·.2.equal fact) then continue
    let type ← instantiateMVars (← inferType fact)
    let constants := subjectConstants type
    let shared := constants.fold (init := 0) fun count name =>
      if targetConstants.contains name then count + 2 else count
    let vars := (collectFVars {} type).fvarIds.foldl (init := 0) fun count var =>
      if targetVars.contains var then count + 1 else count
    if shared + vars > 0 then scored := scored.push (shared + vars, fact)
  return (scored.qsort (·.1 > ·.1)).extract 0 limit |>.map (·.2)

private def proveRegisteredStep (ctx : TermCtx) (rules : ReplayRuleRegistry)
    (id rule : String) (target : Expr) (premises : Array Expr)
    (targetLiterals : Array Expr := #[target]) : TacticM (Option Expr) := do
  let context : ReplayRuleContext := {
    format := ctx.format
    stepId := id
    rule
    target
    targetLiterals
    premises := ← premises.mapM fun proof => unitClauseProof proof
    args := #[]
    decodeTerm := toExpr? ctx (← nestingFuel)
    decodeSort := sortToType? ctx
    toProp := replayToProp
  }
  if let some proof ← runReplayRuleHandlers rules context then return some proof
  proveStep target premises rule

private structure ResolutionCandidate where
  left : Nat
  right : Nat
  leftPivot : Nat
  rightPivot : Nat
  result : Array Expr
  score : Nat

private structure BinaryResolutionCandidate where
  leftPivot : Nat
  rightPivot : Nat
  result : Array Expr
  score : Nat

private def wideResolutionThreshold : Nat := 8

private def premiseReferenceCounts (commands : Array Command) :
    Std.HashMap String Nat := Id.run do
  let mut counts : Std.HashMap String Nat := {}
  for command in commands do
    if let .step _ _ _ premises _ _ := command then
      for premise in premises do
        counts := counts.insert premise (counts.getD premise 0 + 1)
  return counts

private def mkClause (literals : Array Expr) : MetaM Expr := do
  if literals.isEmpty then return mkConst ``False
  let mut clause := literals.back!
  for i in [1:literals.size] do
    clause ← mkAppM ``Or #[literals[literals.size - 1 - i]!, clause]
  return clause

private partial def sameLiteral (left right : Expr) (fuel : Nat := 16) : MetaM Bool := do
  let left := left.consumeMData
  let right := right.consumeMData
  if left == right then return true
  if fuel == 0 then return false
  let left ← whnf left
  let right ← whnf right
  if left.consumeMData == right.consumeMData then return true
  match left.consumeMData, right.consumeMData with
  | .app .., .app .. =>
    let leftArgs := left.getAppArgs
    let rightArgs := right.getAppArgs
    unless leftArgs.size == rightArgs.size &&
        left.getAppFn.consumeMData == right.getAppFn.consumeMData do
      return false
    for i in [:leftArgs.size] do
      unless ← sameLiteral leftArgs[i]! rightArgs[i]! (fuel - 1) do
        return false
    return true
  | .forallE _ leftDomain leftBody _, .forallE _ rightDomain rightBody _ =>
    unless ← sameLiteral leftDomain rightDomain (fuel - 1) do
      return false
    if leftBody.consumeMData == rightBody.consumeMData then return true
    withLocalDeclD `x leftDomain fun x =>
      sameLiteral (leftBody.instantiate1 x) (rightBody.instantiate1 x) (fuel - 1)
  | _, _ => return false

private def complementary (left right : Expr) : MetaM Bool := do
  if left.isAppOfArity ``Not 1 then
    if ← sameLiteral left.getAppArgs[0]! right then return true
  if right.isAppOfArity ``Not 1 then
    return ← sameLiteral left right.getAppArgs[0]!
  return false

private def contradictionProof? (left leftProof right rightProof : Expr) :
    MetaM (Option Expr) := do
  if left.isAppOfArity ``Not 1 then
    if ← sameLiteral left.getAppArgs[0]! right then
      return some (mkApp leftProof rightProof)
  if right.isAppOfArity ``Not 1 then
    if ← sameLiteral left right.getAppArgs[0]! then
      return some (mkApp rightProof leftProof)
  return none

private def containsLiteral (literals : Array Expr) (literal : Expr) : MetaM Bool := do
  -- A syntactic match is the common case; `sameLiteral` may reduce with `whnf`.
  let literal' := literal.consumeMData
  if literals.any (·.consumeMData == literal') then return true
  for existing in literals do
    if ← sameLiteral existing literal then return true
  return false

private def insertLiteral (literals : Array Expr) (literal : Expr) : MetaM (Array Expr) := do
  if ← containsLiteral literals literal then return literals
  return literals.push literal

private def resolveAt (left right : Array Expr) (leftIndex rightIndex : Nat) :
    MetaM (Array Expr) := do
  let mut result := #[]
  for i in [:left.size] do
    unless i == leftIndex do
      result ← insertLiteral result left[i]!
  for i in [:right.size] do
    unless i == rightIndex do
      result ← insertLiteral result right[i]!
  return result

private def clauseSubset (left right : Array Expr) : MetaM Bool := do
  for literal in left do
    unless ← containsLiteral right literal do return false
  return true

/-- Proofs of `¬lᵢ` for the literals, from index `start`, of a refuted right-associated
clause. -/
private partial def refuteLiterals (clause : Expr) (literals : Array Expr) (refutation : Expr)
    (acc : Std.HashMap Expr Expr) (start : Nat := 0) : Std.HashMap Expr Expr :=
  if literals.size ≤ start + 1 then
    match literals[start]? with
    | some literal => acc.insert literal.consumeMData refutation
    | none => acc
  else
    let clause := clause.consumeMData
    if !clause.isAppOfArity ``Or 2 then acc else
    let left := clause.getArg! 0
    let right := clause.getArg! 1
    let side (inj : Name) (lit : Expr) : Expr :=
      .lam `h lit (mkApp refutation (mkApp3 (mkConst inj) left right (.bvar 0))) .default
    refuteLiterals right literals (side ``Or.inr right)
      (acc.insert literals[start]!.consumeMData (side ``Or.inl left)) (start + 1)

/-- Eliminate a proof of a right-associated clause into `motive`, with the case of each
literal given by `branch literal h`, where `h` is the loose `.bvar 0` (or `proof` itself
for a one-literal clause). Built directly, with no abstraction: every argument is closed.
`clause` holds the literals from index `start`. -/
private partial def elimClauseDirect (clause : Expr) (literals : Array Expr)
    (proof motive : Expr) (branch : Expr → Expr → Option Expr) (start : Nat := 0) :
    Option Expr := do
  if literals.size ≤ start then
    guard (clause.consumeMData.isConstOf ``False)
    return mkApp2 (mkConst ``False.elim [Level.zero]) motive proof
  if literals.size == start + 1 then return ← branch literals[start]! proof
  let clause := clause.consumeMData
  guard (clause.isAppOfArity ``Or 2)
  let left := clause.getArg! 0
  let right := clause.getArg! 1
  let leftCase ← branch literals[start]! (.bvar 0)
  let rightCase ← elimClauseDirect right literals (.bvar 0) motive branch (start + 1)
  return mkApp6 (mkConst ``Or.elim) left right motive proof
    (.lam `h left leftCase .default) (.lam `h right rightCase .default)

/-- `proof` of the literal at `index` of a right-associated clause with `size` literals,
injected into the clause. Built directly; `proof` may be a loose `.bvar 0`. -/
private def injectAt (clause : Expr) (size index : Nat) (proof : Expr) : Option Expr := do
  let mut levels : Array (Expr × Expr) := #[]
  let mut current := clause.consumeMData
  for _ in [:index] do
    guard (current.isAppOfArity ``Or 2)
    levels := levels.push (current.getArg! 0, current.getArg! 1)
    current := (current.getArg! 1).consumeMData
  let mut result := proof
  if index + 1 < size then
    guard (current.isAppOfArity ``Or 2)
    result := mkApp3 (mkConst ``Or.inl) (current.getArg! 0) (current.getArg! 1) proof
  for (left, right) in levels.reverse do
    result := mkApp3 (mkConst ``Or.inr) left right result
  return result

/-- The index of a literal syntactically equal to `literal`. -/
private def literalIndex? (literals : Array Expr) (literal : Expr) : Option Nat :=
  let key := literal.consumeMData
  literals.findIdx? (·.consumeMData == key)

/-- Inject a proof of one literal into a right-associated clause containing it. -/
private partial def injectLiteral (target : Expr) (targetLiterals : Array Expr)
    (literal proof : Expr) : MetaM (Option Expr) := do
  if let some index := literalIndex? targetLiterals literal then
    if let some proof := injectAt target targetLiterals.size index proof then
      return some proof
  injectLiteralModuloDefEq target targetLiterals literal proof
where
  /-- The first target literal `sameLiteral` accepts. -/
  injectLiteralModuloDefEq (target : Expr) (targetLiterals : Array Expr)
      (literal proof : Expr) : MetaM (Option Expr) := do
    let some first := targetLiterals[0]? | return none
    if targetLiterals.size == 1 then
      if ← sameLiteral literal first then return some proof
      return none
    let target := target.consumeMData
    unless target.isAppOfArity ``Or 2 do return none
    let left := target.getAppArgs[0]!
    let right := target.getAppArgs[1]!
    if ← sameLiteral literal first then
      return some (mkApp3 (mkConst ``Or.inl) left right proof)
    let some rightProof ← injectLiteralModuloDefEq right
        (targetLiterals.extract 1 targetLiterals.size) literal proof
      | return none
    return some (mkApp3 (mkConst ``Or.inr) left right rightProof)

private partial def projectConjunct? (conjunction proof literal : Expr) :
    MetaM (Option Expr) := do
  if ← sameLiteral conjunction literal then return some proof
  let conjunction := conjunction.consumeMData
  unless conjunction.isAppOfArity ``And 2 do return none
  let left := conjunction.getAppArgs[0]!
  let right := conjunction.getAppArgs[1]!
  let leftProof := mkApp3 (mkConst ``And.left) left right proof
  if let some result ← projectConjunct? left leftProof literal then
    return some result
  let rightProof := mkApp3 (mkConst ``And.right) left right proof
  projectConjunct? right rightProof literal

private partial def injectProposition? (target proposition proof : Expr) :
    MetaM (Option Expr) := do
  if ← sameLiteral target proposition then return some proof
  let target := target.consumeMData
  unless target.isAppOfArity ``Or 2 do return none
  let left := target.getAppArgs[0]!
  let right := target.getAppArgs[1]!
  if let some leftProof ← injectProposition? left proposition proof then
    return some (mkApp3 (mkConst ``Or.inl) left right leftProof)
  let some rightProof ← injectProposition? right proposition proof | return none
  return some (mkApp3 (mkConst ``Or.inr) left right rightProof)

/-- `not_or`: `¬ lᵢ` from `¬ (l₁ ∨ … ∨ lₙ)`. -/
private def proveNotOrStep? (target : Expr) (premise : ClauseProof) : MetaM (Option Expr) := do
  let target ← whnfR target
  let premiseType ← whnfR premise.clause
  unless target.isAppOfArity ``Not 1 && premiseType.isAppOfArity ``Not 1 do return none
  let disjunction := premiseType.appArg!
  try
    withLocalDeclD `h target.appArg! fun h => do
      let some injected ← injectProposition? disjunction target.appArg! h | return none
      return some (← mkLambdaFVars #[h] (mkApp premise.proof injected))
  catch _ => return none

private def excludedMiddleClause? (antecedent target : Expr)
    (positive : Expr → MetaM (Option (Expr × Expr))) : MetaM (Option Expr) := do
  let notAntecedent ← mkAppM ``Not #[antecedent]
  let positiveBranch? ← withLocalDeclD `hpos antecedent fun hpos => do
    let some (proposition, proof) ← positive hpos | return none
    let some result ← injectProposition? target proposition proof | return none
    return some (← mkLambdaFVars #[hpos] result)
  let some positiveBranch := positiveBranch? | return none
  let negativeBranch? ← withLocalDeclD `hneg notAntecedent fun hneg => do
    let some result ← injectProposition? target notAntecedent hneg | return none
    return some (← mkLambdaFVars #[hneg] result)
  let some negativeBranch := negativeBranch? | return none
  let cases ← mkAppM ``Classical.em #[antecedent]
  return some (mkApp6 (mkConst ``Or.elim)
    antecedent notAntecedent target cases positiveBranch negativeBranch)

private def casesProposition? (proposition target : Expr)
    (positive negative : Expr → MetaM (Option Expr)) : MetaM (Option Expr) := do
  let negation ← mkAppM ``Not #[proposition]
  let positiveBranch? ← withLocalDeclD `hpos proposition fun proof => do
    let some result ← positive proof | return none
    return some (← mkLambdaFVars #[proof] result)
  let some positiveBranch := positiveBranch? | return none
  let negativeBranch? ← withLocalDeclD `hneg negation fun proof => do
    let some result ← negative proof | return none
    return some (← mkLambdaFVars #[proof] result)
  let some negativeBranch := negativeBranch? | return none
  let cases ← mkAppM ``Classical.em #[proposition]
  return some (mkApp6 (mkConst ``Or.elim)
    proposition negation target cases positiveBranch negativeBranch)

private def iffRuleTheorems? : String → Option (Name × Name × Bool)
  | "equiv_pos1" => some (``iffPos1, ``boolEqPos1, true)
  | "equiv_pos2" => some (``iffPos2, ``boolEqPos2, true)
  | "equiv_neg1" => some (``iffNeg1, ``boolEqNeg1, false)
  | "equiv_neg2" => some (``iffNeg2, ``boolEqNeg2, false)
  | _ => none

private def proveIffRuleClause? (rule : String) (target : Expr)
    (literals : Array Expr) : MetaM (Option Expr) := do
  let some (propTheorem, boolTheorem, negated) := iffRuleTheorems? rule
    | return none
  for literal in literals do
    let literal := literal.consumeMData
    let some atom := if negated then literal.not? else some literal | continue
    if let some (left, right) := atom.consumeMData.iff? then
      let proof := mkApp2 (mkConst propTheorem) left right
      if (← inferType proof).consumeMData == target.consumeMData then
        return some proof
    if let some (carrier, left, right) := atom.consumeMData.eq? then
      if carrier.isConstOf ``Bool then
        let proof := mkApp2 (mkConst boolTheorem) left right
        if (← inferType proof).consumeMData == target.consumeMData then
          return some proof
  return none

private def implicationRuleTheorem? : String → Option (Name × Bool)
  | "implies" => some (``impliesClause, true)
  | "implies_neg1" => some (``impliesNeg1Clause, false)
  | "implies_neg2" => some (``impliesNeg2Clause, false)
  | _ => none

private def proveImplicationRuleClause? (rule : String) (target : Expr)
    (literals : Array Expr) : MetaM (Option Expr) := do
  let some (theoremName, negated) := implicationRuleTheorem? rule | return none
  for literal in literals do
    let literal := literal.consumeMData
    let some implication := if negated then literal.not? else some literal | continue
    let .forallE _ left right _ := implication.consumeMData | continue
    if right.hasLooseBVars then continue
    let proof := mkApp2 (mkConst theoremName) left right
    if (← inferType proof).consumeMData == target.consumeMData then
      return some proof
  return none

private def proveImplicationPremiseClause? (target : Expr)
    (premise : ClauseProof) : MetaM (Option Expr) := do
  let .forallE _ _ body _ := premise.clause.consumeMData | return none
  if body.hasLooseBVars then return none
  let proof ← mkAppM ``implicationToClause #[premise.proof]
  if (← inferType proof).consumeMData == target.consumeMData then return some proof
  return none

private partial def conjunctionLeaves (proposition : Expr) : Array Expr :=
  let proposition := proposition.consumeMData
  if proposition.isAppOfArity ``And 2 then
    conjunctionLeaves proposition.getAppArgs[0]! ++
      conjunctionLeaves proposition.getAppArgs[1]!
  else
    #[proposition]

private partial def buildConjunctionProof (proposition : Expr)
    (leaves proofs : Array Expr) (index : Nat := 0) :
    MetaM (Option (Expr × Nat)) := do
  let proposition := proposition.consumeMData
  if proposition.isAppOfArity ``And 2 then
    let left := proposition.getAppArgs[0]!
    let right := proposition.getAppArgs[1]!
    let some (leftProof, next) ← buildConjunctionProof left leaves proofs index
      | return none
    let some (rightProof, next) ← buildConjunctionProof right leaves proofs next
      | return none
    return some (mkApp4 (mkConst ``And.intro) left right leftProof rightProof, next)
  let some leaf := leaves[index]? | return none
  let some proof := proofs[index]? | return none
  unless ← sameLiteral proposition leaf do return none
  return some (proof, index + 1)

/-- `φ` from refutations: `¬φ` refuted gives `φ`; a conjunction holds when its parts do. -/
private partial def proveFromRefuted? (refuted : Std.HashMap Expr Expr) (e : Expr) :
    Option Expr :=
  let e := e.consumeMData
  match refuted[mkNot e]? with
  | some neg => some (mkApp2 (mkConst ``Classical.byContradiction) e neg)
  | none => do
    guard (e.isAppOfArity ``And 2)
    let left := e.getArg! 0
    let right := e.getArg! 1
    return mkApp4 (mkConst ``And.intro) left right
      (← proveFromRefuted? refuted left) (← proveFromRefuted? refuted right)

/-- `(φ₁ ∧ … ∧ φₙ) ∨ ¬φ₁ ∨ … ∨ ¬φₙ` directly: assume the clause false; each `¬φᵢ` is
then refuted, so `φᵢ` holds, and the refuted conjunction gives `False`. -/
private def proveConjunctionByRefutation? (target : Expr) (literals : Array Expr) :
    MetaM (Option Expr) :=
  withLocalDeclD `htarget (mkNot target) fun hTarget => do
    let refuted := refuteLiterals target literals hTarget {}
    for conjunction in literals do
      let conjunction := conjunction.consumeMData
      unless conjunction.isAppOfArity ``And 2 do continue
      let some refuteConjunction := refuted[conjunction]? | continue
      let some proof := proveFromRefuted? refuted conjunction | continue
      let byContra ← mkLambdaFVars #[hTarget] (mkApp refuteConjunction proof)
      return some (mkApp2 (mkConst ``Classical.byContradiction) target byContra)
    return none

private def proveConjunctionTautologyClause? (target : Expr) (literals : Array Expr) :
    MetaM (Option Expr) := do
  if let some proof ← proveConjunctionByRefutation? target literals then
    return some proof
  for conjunction in literals do
    let leaves := conjunctionLeaves conjunction
    unless leaves.size > 1 do continue
    let rec proveLeaves : Nat → Nat → Array Expr → MetaM (Option Expr)
      | 0, _, proofs => do
        let some (proof, _) ← buildConjunctionProof conjunction leaves proofs
          | return none
        return ← injectLiteral target literals conjunction proof
      | remaining + 1, index, proofs => do
        let some leaf := leaves[index]? | return none
        casesProposition? leaf target
          (fun proof => proveLeaves remaining (index + 1) (proofs.push proof))
          (fun proof => do
            let negation ← mkAppM ``Not #[leaf]
            injectLiteral target literals negation proof)
    if let some proof ← proveLeaves leaves.size 0 #[] then return some proof
  return none

private def proveNotAndClause? (target : Expr) (targetLiterals : Array Expr)
    (premise : ClauseProof) : MetaM (Option Expr) := do
  let premiseClause := premise.clause.consumeMData
  unless premiseClause.isAppOfArity ``Not 1 do return none
  let conjunction := premiseClause.getAppArgs[0]!
  let leaves := conjunctionLeaves conjunction
  unless leaves.size > 1 do return none
  let rec proveLeaves : Nat → Nat → Array Expr → MetaM (Option Expr)
    | 0, _, proofs => do
      let some (conjunctionProof, _) ← buildConjunctionProof conjunction leaves proofs
        | return none
      let falseProof := mkApp premise.proof conjunctionProof
      return some (mkApp2 (mkConst ``False.elim [Level.zero]) target falseProof)
    | remaining + 1, index, proofs => do
      let some leaf := leaves[index]? | return none
      casesProposition? leaf target
        (fun proof => proveLeaves remaining (index + 1) (proofs.push proof))
        (fun proof => do
          let negation ← mkAppM ``Not #[leaf]
          injectLiteral target targetLiterals negation proof)
  proveLeaves leaves.size 0 #[]

private partial def buildConjunctionFromPremises (proposition : Expr)
    (premises : Array ClauseProof) (index : Nat := 0) :
    MetaM (Option (Expr × Nat)) := do
  if let some premise := premises[index]? then
    if proposition.consumeMData == premise.clause.consumeMData then
      return some (premise.proof, index + 1)
  let proposition := proposition.consumeMData
  unless proposition.isAppOfArity ``And 2 do return none
  let left := proposition.getAppArgs[0]!
  let right := proposition.getAppArgs[1]!
  let some (leftProof, next) ← buildConjunctionFromPremises left premises index
    | return none
  let some (rightProof, next) ← buildConjunctionFromPremises right premises next
    | return none
  return some (mkApp4 (mkConst ``And.intro) left right leftProof rightProof, next)

private def proveAndIntroStep? (target : Expr) (targetLiterals : Array Expr)
    (premises : Array ClauseProof) : MetaM (Option Expr) := do
  unless targetLiterals.size == 1 && !premises.isEmpty do return none
  let conjunction := targetLiterals[0]!
  let some (proof, next) ←
      buildConjunctionFromPremises conjunction premises
    | return none
  unless next == premises.size do return none
  if (← inferType proof).consumeMData == target.consumeMData then return some proof
  return none

private def proveReflexiveClause? (target : Expr) : MetaM (Option Expr) := do
  if let some (left, right) := target.iff? then
    unless ← sameLiteral left right do return none
    let forward ← withLocalDeclD `h left fun proof => mkLambdaFVars #[proof] proof
    let backward ← withLocalDeclD `h right fun proof => mkLambdaFVars #[proof] proof
    return some (mkApp4 (mkConst ``Iff.intro) left right forward backward)
  if let some (carrier, left, right) := target.eq? then
    unless ← sameLiteral left right do return none
    let level ← getLevel carrier
    return some (mkApp2 (mkConst ``Eq.refl [level]) carrier left)
  return none

/-- An equation whose sides agree up to reducible unfolding and projections of
constructors. -/
private def proveDefEqClause? (target : Expr) : MetaM (Option Expr) := do
  let (left, right) ← match target.iff?, target.eq? with
    | some sides, _ => pure sides
    | none, some (_, left, right) => pure (left, right)
    | none, none => return none
  unless ← withReducible (withNewMCtxDepth (isDefEq left right)) do return none
  let proof ← if target.iff?.isSome then pure (mkApp (mkConst ``Iff.refl) left) else mkEqRefl left
  -- Later steps read the statement off the proof.
  mkExpectedTypeHint proof target

private def proveProjectionClause? (target : Expr) (targetLiterals : Array Expr) :
    MetaM (Option Expr) := do
  for negative in targetLiterals do
    let negative := negative.consumeMData
    unless negative.isAppOfArity ``Not 1 do continue
    let antecedent := negative.getAppArgs[0]!
    let proof? ← excludedMiddleClause? antecedent target fun hpos => do
      for literal in targetLiterals do
        if let some proof ← projectConjunct? antecedent hpos literal then
          return some (literal, proof)
      return some (antecedent, hpos)
    if let some proof := proof? then return some proof
  return none

private def proveIffClause? (target : Expr) (premise : ClauseProof) :
    MetaM (Option Expr) := do
  let some (left, right) := premise.clause.iff? | return none
  let forward? ← excludedMiddleClause? left target fun hleft =>
    return some (right, mkApp4 (mkConst ``Iff.mp) left right premise.proof hleft)
  if let some proof := forward? then return some proof
  excludedMiddleClause? right target fun hright =>
    return some (left, mkApp4 (mkConst ``Iff.mpr) left right premise.proof hright)

/-- Eliminate the exact top-level literals of a right-associated clause. -/
private partial def eliminateClause (clause : Expr) (literals : Array Expr)
    (proof target : Expr)
    (onLiteral : Expr → Expr → MetaM (Option Expr)) : MetaM (Option Expr) := do
  if literals.isEmpty then
    if clause.consumeMData.isConstOf ``False then
      return some (mkApp2 (mkConst ``False.elim [Level.zero]) target proof)
    return none
  if literals.size == 1 then
    return ← onLiteral literals[0]! proof
  let clause := clause.consumeMData
  unless clause.isAppOfArity ``Or 2 do return none
  let left := clause.getAppArgs[0]!
  let right := clause.getAppArgs[1]!
  let leftProof? ← withLocalDeclD `hleft left fun hleft => do
    let some result ← onLiteral literals[0]! hleft | return none
    return some (← mkLambdaFVars #[hleft] result)
  let some leftProof := leftProof? | return none
  let rightProof? ← withLocalDeclD `hright right fun hright => do
    let some result ← eliminateClause right
        (literals.extract 1 literals.size) hright target onLiteral
      | return none
    return some (← mkLambdaFVars #[hright] result)
  let some rightProof := rightProof? | return none
  return some (mkApp6 (mkConst ``Or.elim) left right target proof leftProof rightProof)

/-- Weaken a clause by reordering its literals or adding alternatives. -/
private def weakenClause (source : Expr) (sourceLiterals : Array Expr) (proof : Expr)
    (target : Expr) (targetLiterals : Array Expr) : MetaM (Option Expr) := do
  -- Syntactically equal literals need no search.
  let direct := elimClauseDirect source sourceLiterals proof target fun literal h => do
    injectAt target targetLiterals.size (← literalIndex? targetLiterals literal) h
  if direct.isSome then return direct
  eliminateClause source sourceLiterals proof target fun literal literalProof =>
    injectLiteral target targetLiterals literal literalProof

/-- Construct one binary propositional-resolution proof without invoking a tactic. -/
private def resolveClauses (leftClause : Expr) (leftLiterals : Array Expr)
    (rightClause : Expr) (rightLiterals : Array Expr)
    (target : Expr) (targetLiterals : Array Expr) (leftProof rightProof
    leftPivot rightPivot : Expr) : MetaM (Option Expr) := do
  eliminateClause leftClause leftLiterals leftProof target
      fun leftLiteral leftLiteralProof => do
    if ← sameLiteral leftLiteral leftPivot then
      eliminateClause rightClause rightLiterals rightProof target
          fun rightLiteral rightLiteralProof => do
        if ← sameLiteral rightLiteral rightPivot then
          let some falseProof ← contradictionProof?
              leftLiteral leftLiteralProof rightLiteral rightLiteralProof
            | return none
          return some (mkApp2 (mkConst ``False.elim [Level.zero]) target falseProof)
        injectLiteral target targetLiterals rightLiteral rightLiteralProof
    else
      injectLiteral target targetLiterals leftLiteral leftLiteralProof

private def bestBinaryResolution? (left right target : Array Expr) :
    MetaM (Option BinaryResolutionCandidate) := do
  let mut best : Option BinaryResolutionCandidate := none
  for leftIndex in [:left.size] do
    for rightIndex in [:right.size] do
      unless ← complementary left[leftIndex]! right[rightIndex]! do
        continue
      let result ← resolveAt left right leftIndex rightIndex
      let mut foreign := 0
      for literal in result do
        unless ← containsLiteral target literal do foreign := foreign + 1
      let candidate := {
        leftPivot := leftIndex
        rightPivot := rightIndex
        result
        score := foreign * 1024 + result.size
      }
      if best.all (candidate.score < ·.score) then
        best := some candidate
  return best

private def bestResolution? (pool : Array ClauseProof) (target : Array Expr) :
    MetaM (Option ResolutionCandidate) := do
  let mut best : Option ResolutionCandidate := none
  for i in [:pool.size] do
    for j in [i + 1:pool.size] do
      let some binary ← bestBinaryResolution?
          pool[i]!.literals pool[j]!.literals target | continue
      let candidate := {
        left := i
        right := j
        leftPivot := binary.leftPivot
        rightPivot := binary.rightPivot
        result := binary.result
        score := binary.score
      }
      if best.all (candidate.score < ·.score) then
        best := some candidate
  return best

private def weakenClauseProof? (target : Expr) (targetLiterals : Array Expr)
    (entry : ClauseProof) :
    TacticM (Option Expr) := do
  -- CPC does not distinguish a clause from its `or` formula: the entry may be the target
  -- as one literal.
  if entry.clause.consumeMData == target.consumeMData then return some entry.proof
  unless ← clauseSubset entry.literals targetLiterals do return none
  let some proof ← weakenClause entry.clause entry.literals entry.proof
      target targetLiterals | return none
  return some proof

/-- Replay a resolution node by unit propagation, linear in its literals: assume the
target clause false, then visit the premises from last to first. Each must have at most
one literal not yet refuted (syntactically); that literal holds, which refutes its
complement. A premise with none gives `False`. Otherwise this declines. -/
private partial def proveResolutionByPropagation? (target : Expr) (targetLiterals : Array Expr)
    (premises : Array ClauseProof) : MetaM (Option Expr) := do
  -- `refuted` maps a literal to a closed proof of its negation.
  let rec go (premises : Array ClauseProof) (i : Nat) (refuted : Std.HashMap Expr Expr) :
      Option Expr := do
    let premise ← premises[i]?
    let unknown := premise.literals.filter (!refuted.contains ·.consumeMData)
    let some u := unknown[0]? |
      -- Every literal is refuted: the premise is contradictory.
      elimClauseDirect premise.clause premise.literals premise.proof (mkConst ``False)
        fun literal h => return mkApp (← refuted[literal.consumeMData]?) h
    let u := u.consumeMData
    guard (i != 0 && unknown.all (·.consumeMData == u))
    let proofU ← elimClauseDirect premise.clause premise.literals premise.proof u
      fun literal h => do
        let literal := literal.consumeMData
        if literal == u then return h
        return mkApp4 (mkConst ``absurd [Level.zero]) literal u h (← refuted[literal]?)
    -- `u` holds, so `¬u` is refuted and, for `u = ¬v`, so is `v`.
    let notU := mkNot u
    let refuted := refuted.insert notU (.lam `h notU (mkApp (.bvar 0) proofU) .default)
    let refuted := match u.not? with
      | some v => refuted.insert v.consumeMData proofU
      | none => refuted
    go premises (i - 1) refuted
  if premises.isEmpty then return none
  if targetLiterals.isEmpty then return go premises (premises.size - 1) {}
  withLocalDeclD `htarget (mkNot target) fun hTarget => do
    let refuted := refuteLiterals target targetLiterals hTarget {}
    let some falseProof := go premises (premises.size - 1) refuted | return none
    let byContra ← mkLambdaFVars #[hTarget] falseProof
    return some (mkApp2 (mkConst ``Classical.byContradiction) target byContra)

/-- Where unit propagation over a resolution node stops, for tracing. -/
private def propagationReport (targetLiterals : Array Expr) (premises : Array ClauseProof) :
    String := Id.run do
  let mut refuted : Std.HashSet Expr := {}
  for literal in targetLiterals do refuted := refuted.insert literal.consumeMData
  for offset in [:premises.size] do
    let i := premises.size - 1 - offset
    let unknown := premises[i]!.literals.filter (!refuted.contains ·.consumeMData)
    let some u := unknown[0]? | return s!"premise {i} is refuted"
    let u := u.consumeMData
    unless unknown.all (·.consumeMData == u) do
      return s!"premise {i} has {unknown.size} of {premises[i]!.literals.size} literals open"
    refuted := refuted.insert (mkNot u)
    if let some v := u.not? then refuted := refuted.insert v.consumeMData
  return "every premise is a unit; none is refuted"

/-- Resolve premises in certificate order when cvc5 emits a linear resolution node. -/
private def proveOrderedResolutionStep? (target : Expr)
    (targetLiterals : Array Expr) (premises : Array ClauseProof) :
    TacticM (Option Expr) := do
  let some first := premises[0]? | return none
  let mut current := first
  if let some proof ← weakenClauseProof? target targetLiterals current then
    return some proof
  for i in [1:premises.size] do
    let next := premises[i]!
    let some candidate ←
        bestBinaryResolution? current.literals next.literals targetLiterals
      | return none
    let intermediate ← mkClause candidate.result
    let some proof ← resolveClauses current.clause current.literals
        next.clause next.literals intermediate candidate.result current.proof next.proof
        current.literals[candidate.leftPivot]! next.literals[candidate.rightPivot]!
      | return none
    current := { proof, clause := intermediate, literals := candidate.result }
    if let some proof ← weakenClauseProof? target targetLiterals current then
      return some proof
  return none

/-- Treat `entry` as the unit clause of its whole formula when that formula, not one of its
top-level disjuncts, is the pivot: CPC does not distinguish a clause from an `or` formula. -/
private def asPivotClause (entry : ClauseProof) (pivot : Expr) : MetaM ClauseProof := do
  if ← containsLiteral entry.literals pivot then return entry
  if ← sameLiteral entry.clause pivot then return { entry with literals := #[entry.clause] }
  return entry

/-- `chain_resolution` and `chain_m_resolution` from their certificate pivots: CPC lists
each pivot and whether it is positive in the clause resolved so far, so the chain needs no
search. -/
private def proveResolutionByPivots? (ctx : TermCtx) (target : Expr)
    (targetLiterals : Array Expr) (premises : Array ClauseProof) (args : Array Sexp) :
    TacticM (Option Expr) := do
  let (polarities, pivots) ← match args with
    | #[_, .list polarities, .list pivots] | #[.list polarities, .list pivots] =>
      pure (polarities, pivots)
    | _ => return none
  unless polarities[0]? == some (.atom "@list") && pivots[0]? == some (.atom "@list") do
    return none
  let polarities := polarities.extract 1 polarities.size
  let pivots := pivots.extract 1 pivots.size
  unless polarities.size == pivots.size && premises.size == pivots.size + 1 do return none
  let mut current := premises[0]!
  for i in [:pivots.size] do
    let some pivot ← toExpr? ctx (← nestingFuel) pivots[i]! | return none
    let pivot ← replayToProp pivot
    let (leftPivot, rightPivot) :=
      if polarities[i]! == .atom "true" then (pivot, mkNot pivot) else (mkNot pivot, pivot)
    let left ← asPivotClause current leftPivot
    let right ← asPivotClause premises[i + 1]! rightPivot
    if (literalIndex? left.literals leftPivot).isNone ||
        (literalIndex? right.literals rightPivot).isNone then
      trace[crush.replay.resolution] "pivot {i} is not a literal as written: {pivot}\nleft: \
        {left.literals}\nright: {right.literals}"
    let mut result := #[]
    for literal in left.literals do
      unless (← sameLiteral literal leftPivot) || (← containsLiteral result literal) do
        result := result.push literal
    for literal in right.literals do
      unless (← sameLiteral literal rightPivot) || (← containsLiteral result literal) do
        result := result.push literal
    let intermediate ← mkClause result
    let some proof ← resolveClauses left.clause left.literals right.clause right.literals
        intermediate result left.proof right.proof leftPivot rightPivot
      | return none
    current := { proof, clause := intermediate, literals := result }
  weakenClauseProof? target targetLiterals current

/-- Replay a resolution node structurally when its clause graph is small or linear.
Propagation compares literals syntactically and goes first; `byPivots` and the searches
after it compare them up to reduction, which is costly on large literals. -/
private def proveResolutionStep (target : Expr) (targetLiterals : Array Expr)
    (premises : Array ClauseProof) (byPivots : TacticM (Option Expr) := pure none) :
    TacticM (Option Expr) := do
  let mut pool := premises
  if let some proof ← proveResolutionByPropagation? target targetLiterals pool then
    return some proof
  trace[crush.replay.resolution] "propagation over {premises.size} premises: \
    {propagationReport targetLiterals premises}"
  if let some proof ← byPivots then
    return some proof
  -- Certificate order next, for every width: it is linear in the premises, while
  -- greedy pairing searches all pairs and often declines narrow chains to `grind`.
  if let some proof ← proveOrderedResolutionStep? target targetLiterals pool then
    return some proof
  if pool.size >= wideResolutionThreshold then
    return none
  while !pool.isEmpty do
    for entry in pool do
      if let some proof ← weakenClauseProof? target targetLiterals entry then
        return some proof
    if pool.size < 2 then break
    let some candidate ← bestResolution? pool targetLiterals | break
    let intermediate ← mkClause candidate.result
    let left := pool[candidate.left]!
    let right := pool[candidate.right]!
    let some proof ← resolveClauses left.clause left.literals right.clause right.literals
        intermediate candidate.result left.proof right.proof
        left.literals[candidate.leftPivot]! right.literals[candidate.rightPivot]!
      | break
    let mut next := #[]
    for i in [:pool.size] do
      unless i == candidate.left || i == candidate.right do
        next := next.push pool[i]!
    pool := next.push { proof, clause := intermediate, literals := candidate.result }
  return none

/-- Replay a clause permutation or contraction by structural weakening. -/
private def proveWeakeningStep (target : Expr) (targetLiterals : Array Expr)
    (premise : ClauseProof) : MetaM (Option Expr) :=
  weakenClause premise.clause premise.literals premise.proof
    target targetLiterals

private structure RelationView where
  isIff : Bool
  carrier : Expr
  left : Expr
  right : Expr
  deriving Inhabited

private structure RelationProof where
  view : RelationView
  proof : Expr
  deriving Inhabited

private def relationView? (type : Expr) : Option RelationView :=
  if let some (left, right) := type.iff? then
    some { isIff := true, carrier := mkSort .zero, left, right }
  else if let some (carrier, left, right) := type.eq? then
    some { isIff := false, carrier, left, right }
  else
    none

private def relationProof? (entry : ClauseProof) : Option RelationProof :=
  (relationView? entry.clause).map fun view => { view, proof := entry.proof }

private def reverseRelation (relation : RelationProof) : MetaM RelationProof := do
  let view := relation.view
  let proof ←
    if view.isIff then
      pure (mkApp3 (mkConst ``Iff.symm) view.left view.right relation.proof)
    else
      let level ← getLevel view.carrier
      pure (mkApp4 (mkConst ``Eq.symm [level])
        view.carrier view.left view.right relation.proof)
  return {
    view := { view with left := view.right, right := view.left }
    proof
  }

/-- Whether two equations' carriers agree, such as `BitVec (1 - 0 + 1 + 1)` and
`BitVec ([a, b].length + 1)`. -/
private def sameCarrier (left right : Expr) : MetaM Bool := do
  if ← sameLiteral left right then return true
  withNewMCtxDepth <| isDefEq left right

private def composeRelations (left right : RelationProof) :
    MetaM (Option RelationProof) := do
  unless left.view.isIff == right.view.isIff do return none
  unless ← sameLiteral left.view.right right.view.left do return none
  unless left.view.isIff || (← sameCarrier left.view.carrier right.view.carrier) do
    return none
  let proof ←
    if left.view.isIff then
      pure (mkApp5 (mkConst ``Iff.trans)
        left.view.left left.view.right right.view.right left.proof right.proof)
    else
      let level ← getLevel left.view.carrier
      pure (mkApp6 (mkConst ``Eq.trans [level])
        left.view.carrier left.view.left left.view.right right.view.right
        left.proof right.proof)
  return some {
    view := { left.view with right := right.view.right }
    proof
  }

private def relationAsEquality (relation : RelationProof) :
    MetaM RelationProof := do
  if !relation.view.isIff then return relation
  return {
    view := {
      isIff := false
      carrier := mkSort .zero
      left := relation.view.left
      right := relation.view.right
    }
    proof := mkApp3 (mkConst ``propext)
      relation.view.left relation.view.right relation.proof
  }

private def sameCongruenceTerm (left right : Expr) : Bool :=
  left.consumeMData == right.consumeMData

/-- Specialize a premise's leading quantifiers to the locals in `vars` with the same names.
A quantifier with no such local stays, ahead of the rest: CPC closes a premise over its
variables in an order of its own, so one bound further in may come first. -/
private partial def specializeByName (vars : Array Expr) (premise : ClauseProof) :
    MetaM ClauseProof := do
  let some (proof, clause) ← go (← instantiateMVars premise.clause) premise.proof #[] false
    | return premise
  return { proof, clause, literals := #[clause] }
where
  go (type proof : Expr) (kept : Array Expr) (specialized : Bool) :
      MetaM (Option (Expr × Expr)) := do
    if let .forallE name domain body info := type then
      let mut found := none
      for var in vars do
        if (← var.fvarId!.getUserName) == name then found := some var
      if let some var := found then
        if ← isDefEqGuarded (← inferType var) domain then
          return ← go (body.instantiate1 var) (mkApp proof var) kept true
      if body.hasLooseBVars || !(← isProp domain) then
        return ← withLocalDecl name info domain fun var =>
          go (body.instantiate1 var) (mkApp proof var) (kept.push var) specialized
    if !specialized then return none
    return some (← mkLambdaFVars kept proof, ← mkForallFVars kept type)

private theorem natEqToNat {m : Nat} {e : Int} (h : Int.ofNat m = e) : m = e.toNat := by
  subst h; rfl

private theorem toNatEqNat {m : Nat} {e : Int} (h : e = Int.ofNat m) : e.toNat = m := by
  subst h; rfl

/-- The source-level equation under a decoding cast: `a = b` from equal array views, `m = n`
from `Int.ofNat m = Int.ofNat n`, where a numeral counts as a cast, and `m = e.toNat` from
`Int.ofNat m = e`. A function applied to an array or a `Nat` decodes with the cast removed,
so its congruence needs the equation in this form. -/
private def underCast? (relation : RelationProof) : MetaM (Option RelationProof) := do
  if relation.view.isIff then return none
  let left := relation.view.left
  let right := relation.view.right
  -- A cast `Nat` or a numeral reads as its `Nat`; against any other integer term `e`, the
  -- `Nat` argument reads `e.toNat`.
  let asNat? (e : Expr) : Option Expr :=
    if e.isAppOfArity ``Int.ofNat 1 then some e.appArg!
    else if e.isAppOfArity ``OfNat.ofNat 3 && (e.getArg! 0).isConstOf ``Int then
      (e.getArg! 1).rawNatLit?.map mkNatLit
    else none
  match asNat? left, asNat? right with
  | some nat, none =>
    return some {
      view := { isIff := false, carrier := mkConst ``Nat, left := nat
                right := mkApp (mkConst ``Int.toNat) right }
      proof := mkApp3 (mkConst ``natEqToNat) nat right relation.proof }
  | none, some nat =>
    return some {
      view := { isIff := false, carrier := mkConst ``Nat
                left := mkApp (mkConst ``Int.toNat) left, right := nat }
      proof := mkApp3 (mkConst ``toNatEqNat) nat left relation.proof }
  | some leftNat, some rightNat =>
    return some {
      view := { isIff := false, carrier := mkConst ``Nat, left := leftNat, right := rightNat }
      proof := mkApp3 (mkConst ``Int.ofNat.inj) leftNat rightNat relation.proof }
  | none, none => pure ()
  unless left.isAppOfArity ``FinArrayView.ofArray 3 &&
      right.isAppOfArity ``FinArrayView.ofArray 3 do return none
  try
    let proof ← mkAppM ``FinArrayView.ofArray_inj #[relation.proof]
    let some (carrier, left, right) := (← inferType proof).eq? | return none
    return some { view := { isIff := false, carrier, left, right }, proof }
  catch _ => return none

/-- The equations a congruence may use: premises that are relations, and premises still
under quantifiers, which become relations below a binder of the same name. -/
private structure CongruencePremises where
  relations : Array RelationProof := #[]
  quantified : Array ClauseProof := #[]

private def CongruencePremises.add (premises : CongruencePremises) (premise : ClauseProof) :
    MetaM CongruencePremises := do
  let some relation := relationProof? premise
    | return { premises with quantified := premises.quantified.push premise }
  let relation ← relationAsEquality relation
  let mut relations := premises.relations.push relation
  if let some inner ← underCast? relation then relations := relations.push inner
  return { premises with relations }

/-- The premises below the binder of `var`: each quantified premise with a leading variable
of `var`'s name is specialized to it. -/
private def CongruencePremises.under (premises : CongruencePremises) (var : Expr) :
    MetaM CongruencePremises := do
  let mut result : CongruencePremises := { relations := premises.relations }
  for premise in premises.quantified do
    result ← result.add (← specializeByName #[var] premise)
  return result

/-- Whether two argument lists of `fn` differ at a position the rest of `fn`'s type mentions,
as the `stop := as.size` of `Array.filter` mentions `as`. Congruence of applications cannot
replace such an argument. -/
private def differsAtDependentArgument (fn : Expr) (left right : Array Expr) : MetaM Bool := do
  -- The caller's `(← …)` runs before its size check does.
  if left.size != right.size then return false
  let mut type ← inferType fn
  for i in [:left.size] do
    let .forallE _ _ body _ ← whnf type | return false
    if left[i]! != right[i]! && body.hasLooseBVars then return true
    type := body.instantiate1 left[i]!
  return false

/-- Congruence of `ite`, for any decision procedures of the two conditions. -/
private theorem iteCongr.{u} {α : Sort u} {c c' : Prop} (decision : Decidable c)
    (decision' : Decidable c') {a a' b b' : α} (hc : c = c') (ha : a = a') (hb : b = b') :
    @ite α c decision a b = @ite α c' decision' a' b' := by
  subst hc ha hb
  cases decision <;> cases decision' <;> first | rfl | contradiction

private partial def synthesizeCongruenceEquality
    (left right : Expr) (premises : CongruencePremises)
    (fuel : Nat) : MetaM (Option Expr) := do
  let left := left.consumeMData
  let right := right.consumeMData
  if sameCongruenceTerm left right then
    return some (← mkEqRefl left)
  for relation in premises.relations do
    if sameCongruenceTerm left relation.view.left &&
        sameCongruenceTerm right relation.view.right then
      return some relation.proof
    if sameCongruenceTerm left relation.view.right &&
        sameCongruenceTerm right relation.view.left then
      return some (← reverseRelation relation).proof
  if fuel == 0 then return none
  -- Datatype selectors decode to primitive projections, which are not applications.
  if let .proj structName index leftStruct := left then
    let .proj rightName rightIndex rightStruct := right | return none
    unless structName == rightName && index == rightIndex do return none
    let some structProof ←
        synthesizeCongruenceEquality leftStruct rightStruct premises (fuel - 1)
      | return none
    try
      let projection ← withLocalDeclD `s (← inferType leftStruct) fun s =>
        mkLambdaFVars #[s] (.proj structName index s)
      return some (← mkCongrArg projection structProof)
    catch _ =>
      return none
  -- Binders: the bodies at one fresh variable, by the premises that quantify it.
  if let .forallE name domain leftBody info := left then
    let .forallE _ rightDomain rightBody _ := right | return none
    if !leftBody.hasLooseBVars && !rightBody.hasLooseBVars then
      let some domainProof ←
          synthesizeCongruenceEquality domain rightDomain premises (fuel - 1)
        | return none
      let some bodyProof ←
          synthesizeCongruenceEquality leftBody rightBody premises (fuel - 1)
        | return none
      return ← observing? (mkAppM ``implies_congr #[domainProof, bodyProof])
    unless sameCongruenceTerm domain rightDomain do return none
    return ← withLocalDecl name info domain fun var => do
      let some bodyProof ← synthesizeCongruenceEquality (leftBody.instantiate1 var)
          (rightBody.instantiate1 var) (← premises.under var) (fuel - 1)
        | return none
      observing? do mkAppM ``forall_congr #[← mkLambdaFVars #[var] bodyProof]
  if let .lam name domain leftBody info := left then
    let .lam _ rightDomain rightBody _ := right | return none
    unless sameCongruenceTerm domain rightDomain do return none
    return ← withLocalDecl name info domain fun var => do
      let some bodyProof ← synthesizeCongruenceEquality (leftBody.instantiate1 var)
          (rightBody.instantiate1 var) (← premises.under var) (fuel - 1)
        | return none
      observing? do mkAppM ``funext #[← mkLambdaFVars #[var] bodyProof]
  -- A new condition changes the type of `ite`'s decision procedure, which congruence of
  -- applications cannot follow.
  if left.isAppOfArity ``ite 5 && right.isAppOfArity ``ite 5 then
    let leftArgs := left.getAppArgs
    let rightArgs := right.getAppArgs
    let some condition ←
        synthesizeCongruenceEquality leftArgs[1]! rightArgs[1]! premises (fuel - 1)
      | return none
    let some thenProof ←
        synthesizeCongruenceEquality leftArgs[3]! rightArgs[3]! premises (fuel - 1)
      | return none
    let some elseProof ←
        synthesizeCongruenceEquality leftArgs[4]! rightArgs[4]! premises (fuel - 1)
      | return none
    return ← observing? (mkAppM ``iteCongr
      #[leftArgs[2]!, rightArgs[2]!, condition, thenProof, elseProof])
  let unrelated : MetaM (Option Expr) := do
    trace[crush.replay.congruence] "no equation between{indentExpr left}\nand{indentExpr right}"
    return none
  let .app leftFn leftArg := left | unrelated
  let .app rightFn rightArg := right | unrelated
  -- An argument the function's type mentions is replaced under the whole application,
  -- whose type no longer mentions it.
  let fn := left.getAppFn
  let leftArgs := left.getAppArgs
  let rightArgs := right.getAppArgs
  if sameCongruenceTerm fn right.getAppFn && leftArgs.size == rightArgs.size &&
      (← differsAtDependentArgument fn leftArgs rightArgs) then
    let mut proof ← mkEqRefl left
    for i in [:leftArgs.size] do
      if sameCongruenceTerm leftArgs[i]! rightArgs[i]! then continue
      let some argumentProof ←
          synthesizeCongruenceEquality leftArgs[i]! rightArgs[i]! premises (fuel - 1)
        | return none
      let replaced ← observing? <| withLocalDeclD `x (← inferType leftArgs[i]!) fun x => do
        let context ← mkLambdaFVars #[x] <| mkAppN fn <|
          rightArgs.extract 0 i ++ #[x] ++ leftArgs.extract (i + 1) leftArgs.size
        mkCongrArg context argumentProof
      let some replaced := replaced | return none
      proof ← mkEqTrans proof replaced
    return some proof
  let some functionProof ←
      synthesizeCongruenceEquality leftFn rightFn premises (fuel - 1)
    | return none
  let some argumentProof ←
      synthesizeCongruenceEquality leftArg rightArg premises (fuel - 1)
    | return none
  try
    return some (← mkCongr functionProof argumentProof)
  catch error =>
    trace[crush.replay.congruence] "congruence does not apply to{indentExpr left}\n\
      {error.toMessageData}"
    return none

/-- CPC closes each conclusion's free variables with `∀`. Prove `target = ∀ xs, body`
under the binders, from premises specialized to the same variables by name. -/
private partial def withOpenedClosure (target : Expr) (premises : Array ClauseProof)
    (k : Expr → Array ClauseProof → TacticM (Option (Expr × String))) :
    TacticM (Option (Expr × String)) := do
  go (← instantiateMVars target) #[]
where
  go (type : Expr) (vars : Array Expr) : TacticM (Option (Expr × String)) := do
    if let .forallE name domain body info := type then
      unless !body.hasLooseBVars && (← isProp domain) do
        return ← withLocalDecl name info domain fun var =>
          go (body.instantiate1 var) (vars.push var)
    if vars.isEmpty then return none
    let premises ← premises.mapM fun premise => specializeByName vars premise
    let some (proof, method) ← k type premises | return none
    return some (← mkLambdaFVars vars proof, method ++ ":closure")

private def proveCongruenceStep? (target : Expr)
    (premises : Array ClauseProof) : MetaM (Option Expr) := do
  let some targetView := relationView? target | return none
  let mut available : CongruencePremises := {}
  for premise in premises do
    available ← available.add premise
  let some equality ← synthesizeCongruenceEquality
      targetView.left targetView.right available (← nestingFuel)
    | return none
  if targetView.isIff then
    return some (mkApp3 (mkConst ``Eq.to_iff)
      targetView.left targetView.right equality)
  return some equality

/-- The structural `cong` step as the replay runs it: on the conclusion as given, then under
the variables it is closed over. -/
def congruenceStep? (target : Expr) (premises : Array ReplayClause) : TacticM (Option Expr) := do
  if let some proof ← proveCongruenceStep? target premises then return some proof
  let closed ← withOpenedClosure target premises fun body premises => do
    return (← proveCongruenceStep? body premises).map (·, "structural:congruence")
  return closed.map (·.1)

/-- View an equation as an `Iff` for an `Iff` chain: `a = b` over `Prop` directly, and
over `Bool` as `(a = true) ↔ (b = true)`, the form Bool atoms decode to. -/
private def relationAsIff (relation : RelationProof) : MetaM RelationProof := do
  let view := relation.view
  if view.isIff then return relation
  if view.carrier.isProp then
    return { view := { view with isIff := true },
             proof := mkApp3 (mkConst ``Iff.of_eq) view.left view.right relation.proof }
  unless view.carrier.isConstOf ``Bool do return relation
  let isTrue (b : Expr) := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) b (mkConst ``Bool.true)
  let motive := Expr.lam `b (mkConst ``Bool) (isTrue (.bvar 0)) .default
  let equation ← mkCongrArg motive relation.proof
  let left := isTrue view.left
  let right := isTrue view.right
  return { view := { isIff := true, carrier := mkSort .zero, left, right },
           proof := mkApp3 (mkConst ``Iff.of_eq) left right equation }

private def proveTransStep? (target : Expr) (premises : Array ClauseProof) :
    MetaM (Option Expr) := do
  let some targetView := relationView? target | return none
  let mut relations := #[]
  let mut allRelations := #[]
  for premise in premises do
    let some relation := relationProof? premise | return none
    let relation ← if targetView.isIff then relationAsIff relation else pure relation
    allRelations := allRelations.push relation
    unless sameCongruenceTerm relation.view.left relation.view.right do
      relations := relations.push relation
  if relations.isEmpty then relations := allRelations
  let some first := relations[0]? | return none
  let mut current := first
  for i in [1:relations.size] do
    let next := relations[i]!
    let next ←
      if ← sameLiteral current.view.right next.view.left then
        pure next
      else if ← sameLiteral current.view.right next.view.right then
        reverseRelation next
      else
        return none
    let some composed ← composeRelations current next | return none
    current := composed
  if current.view.isIff != targetView.isIff then return none
  if !targetView.isIff &&
      !(← sameCarrier current.view.carrier targetView.carrier) then
    return none
  if (← sameLiteral current.view.left targetView.left) &&
      (← sameLiteral current.view.right targetView.right) then
    return some current.proof
  if (← sameLiteral current.view.left targetView.right) &&
      (← sameLiteral current.view.right targetView.left) then
    return some (← reverseRelation current).proof
  return none

/-- `subproof`, structurally: prove the clause `target` = `¬A₁ ∨ … ∨ ¬Aₙ ∨ C…` from
`impl : A₁ → … → Aₙ → D` by cases on each `Aᵢ` (`Classical.em`). A false `Aᵢ` injects
its literal `¬Aᵢ`; when all hold, `D` (literals `bodyLiterals`) weakens into `target`. -/
private partial def proveSubproofStructurally? (target : Expr) (targetLiterals : Array Expr)
    (bodyLiterals : Array Expr) (impl : Expr) (assumptions : Nat) : MetaM (Option Expr) := do
  if assumptions == 0 then
    let body ← instantiateMVars (← inferType impl)
    if let some proof ← weakenClause body bodyLiterals impl target targetLiterals then
      return some proof
    return ← injectProposition? target body impl
  let .forallE _ hypothesis _ _ ← whnfR (← inferType impl) | return none
  unless ← isProp hypothesis do return none
  let some holds ← withLocalDeclD `hsub hypothesis fun h => do
      let some proof ← proveSubproofStructurally? target targetLiterals bodyLiterals
          (mkApp impl h) (assumptions - 1) | return none
      return some (← mkLambdaFVars #[h] proof)
    | return none
  let negated := mkNot hypothesis
  let some fails ← withLocalDeclD `hnsub negated fun h => do
      let some proof ← injectLiteral target targetLiterals negated h | return none
      return some (← mkLambdaFVars #[h] proof)
    | return none
  return some (mkApp6 (mkConst ``Or.elim) hypothesis negated target
    (mkApp (mkConst ``Classical.em) hypothesis) holds fails)

/-- `bind`, structurally: from `impl : ∀ x₁ … xₙ, A ↔ B`, prove `(Q x̄, A) ↔ (Q x̄, B)`
for quantifiers `Q` read off `lhs`, by `forall_congr'` and `exists_congr`. -/
private partial def proveBindStructurally? (lhs impl : Expr) (binders : Nat) :
    MetaM (Option Expr) := do
  if binders == 0 then return some impl
  let lhs ← whnfR lhs
  if let .forallE name domain body _ := lhs then
    let some congruence ← withLocalDeclD name domain fun x => do
        let some inner ← proveBindStructurally? (body.instantiate1 x) (mkApp impl x)
            (binders - 1) | return none
        return some (← mkLambdaFVars #[x] inner)
      | return none
    return some (← mkAppM ``forall_congr' #[congruence])
  if lhs.isAppOfArity ``Exists 2 then
    let domain := lhs.appFn!.appArg!
    let predicate := lhs.appArg!
    let some congruence ← withLocalDeclD `x domain fun x => do
        let some inner ← proveBindStructurally? (mkApp predicate x).headBeta (mkApp impl x)
            (binders - 1) | return none
        return some (← mkLambdaFVars #[x] inner)
      | return none
    return some (← mkAppM ``exists_congr #[congruence])
  return none

/-- `sko_forall` and `sko_ex`, structurally: from `body : P ε ↔ ψ`, where `ε` is the
anchor's choice term for each of `binders` quantifiers, prove `(Q x, P x) ↔ ψ` with
`forall_iff_epsilon` or `exists_iff_epsilon`. -/
private def proveSkolemStructurally? (ctx : TermCtx) (rule : String) (conclusion body : Expr)
    (binders : Nat) : MetaM (Option Expr) := do
  let some (lhs, _) := (← whnfR conclusion).iff? | return none
  let mut current := lhs
  let mut chain : Option Expr := none
  for _ in [:binders] do
    let current' ← whnfR current
    let (domain, predicate, lemma) ←
      if rule == "sko_forall" then
        let .forallE name domain body _ := current' | return none
        pure (domain, Expr.lam name domain body .default, ``forall_iff_epsilon)
      else
        unless current'.isAppOfArity ``Exists 2 do return none
        pure (current'.appFn!.appArg!, current'.appArg!, ``exists_iff_epsilon)
    let some nonempty ← nonemptyProof? ctx domain | return none
    let step ← mkAppM lemma #[nonempty, predicate]
    let some (_, next) := (← inferType step).iff? | return none
    chain ← match chain with
      | none => pure (some step)
      | some previous => pure (some (← mkAppM ``Iff.trans #[previous, step]))
    current := next.headBeta
  let some steps := chain | return none
  try return some (← mkAppM ``Iff.trans #[steps, body]) catch _ => return none

/-- Replay a parsed Alethe proof into a Lean proof of `False`.

`facts` maps a `crush_fact_<n>` assumption id to the Lean proof of that hypothesis (from
`TranslateState.facts`); `symbols` is the emitted-symbol → Lean-term map. -/
partial def replay (proof : Proof) (rawSexps : Array Sexp)
    (facts : Std.HashMap String Expr) (symbols : Std.HashMap String Expr)
    (encodingEvidence : Array Expr := #[]) (format : ReplayFormat := .alethe) :
    TacticM (Except ReplayFailure Expr) := do
  -- Collect named bindings before annotation stripping discards their definitions.
  let named := rawSexps.foldl (fun acc s => collectNamed s acc) {}
  let decoders ← getReplayTermHandlers
  let replayRules ← getReplayRuleHandlers format
  trace[crush.replay.steps] "replay of {proof.commands.size} commands from {facts.size} facts"
  -- Inhabitation evidence for `choice` terms over types without a `Nonempty` instance.
  let nonempty ← nonemptyEvidence (encodingEvidence ++ facts.toArray.map (·.2))
  trace[crush.replay.steps] "inhabitation evidence collected"
  let namedCache ← NamedCache.new
  let ctx : TermCtx := { symbols, named, decoders, nonempty, namedCache := some namedCache, format }
  let facts := proof.factAliases.toList.foldl (fun facts (id, source) =>
    match facts.get? source with
    | some proof => facts.insert id proof
    | none => facts) facts
  let failureRef ← IO.mkRef ({} : ReplayFailures)
  let telemetry ← ReplayTelemetrySession.start
  let referenceCounts := premiseReferenceCounts proof.commands
  let result ← go failureRef telemetry ctx replayRules facts proof.commands
    referenceCounts 0 {} #[]
  telemetry.report format proof.commands.size result.isSome
  match result with
  | some proof => return .ok proof
  | none =>
    let failure := (← failureRef.get).first
    return .error (failure.getD {
      kind := .malformedCertificate
      detail := "certificate contains no replayable empty clause" })
where
  /-- Replay `cmds` from index `i` under proof environment `env`, returning the proof of the
  first empty clause reached. -/
  go (failureRef : ReplayFailureRef) (telemetry : ReplayTelemetrySession) (ctx : TermCtx)
      (replayRules : ReplayRuleRegistry)
      (facts : Std.HashMap String Expr) (cmds : Array Command)
      (referenceCounts : Std.HashMap String Nat)
      (i : Nat) (env : Std.HashMap String ClauseProof) (scopedProofs : Array Expr) :
      TacticM (Option Expr) := do
    let mut i := i
    let mut env := env
    while h : i < cmds.size do
      match cmds[i] with
      | .assume id term =>
        let assumeBeats ← IO.getNumHeartbeats
        -- Bridge each decoded assumption to its source proof before storing it.
        -- Encoding axioms require proofs in an empty context. Skipped untranslatable
        -- axioms remain unavailable to every later inference.
        match facts.get? id with
        | some sourceProof =>
          ctx.resetUndecoded
          let some target ← toExpr? ctx (← nestingFuel) term
            | rememberFailure failureRef {
                kind := .termGap
                stepId := some id
                term := some term
                detail := "selected SMT assumption could not be decoded" ++
                  (← ctx.undecodedNote) }
              return none
          let target ← replayToProp target
          let sourceType ← instantiateMVars (← inferType sourceProof)
          trace[crush.replay.steps] "assumption {id}"
          -- Unification can unfold a large source fact without end; a match is quick.
          let direct ← withAttemptBudget defEqBeats do
            return if ← isDefEqGuarded sourceType target then some sourceProof else none
          let direct ← match direct with
            | some proof => pure (some proof)
            | none => withAttemptBudget stepBeats <|
                bridgeStructurally? sourceProof sourceType target
          let proof? ← match direct with
            | some proof => pure (some proof)
            | none =>
              match ← withAttemptBudget stepBeats <|
                  proveRegisteredStep ctx replayRules id "assume" target #[sourceProof] with
              | some proof => pure (some proof)
              | none =>
                -- The encoding may rely on other facts, such as an index bound.
                let others := (facts.toList.map (·.2)).toArray.filter (!·.equal sourceProof)
                if others.isEmpty then
                  pure none
                else
                  withAttemptBudget allFactsBridgeBeats <|
                    proveRegisteredStep ctx replayRules id "assume" target
                      (#[sourceProof] ++ others)
          let some proof := proof?
            | trace[crush.result] "{ctx.format} replay: assumption bridge failed at {id}; \
                source: {sourceType}; target: {target}"
              rememberFailure failureRef {
                kind := .ruleGap
                stepId := some id
                term := some term
                detail := "decoded SMT assumption was not derivable from its Lean source fact" }
              return none
          let proof := mkApp2 (mkConst ``id [Level.zero]) target proof
          env := env.insert id { proof, clause := target, literals := #[target] }
        | none =>
          match ← toExpr? ctx (← nestingFuel) term with
          | some target =>
            let target ← replayToProp target
            let mut proof? := none
            let mut path := "none"
            -- CPC prints literals and indexed operators differently from SMT-LIB.
            -- If textual provenance did not match, check the Lean bridge against
            -- selected source proofs; no certificate assumption becomes a hypothesis.
            trace[crush.replay.steps] "encoding assumption {id}"
            if ctx.format == .cpc then
              for (_, source) in facts.toList do
                let sourceType ← inferType source
                proof? ← withAttemptBudget defEqBeats do
                  return if ← isDefEqGuarded sourceType target then some source else none
                if proof?.isSome then
                  path := "source"
                  break
              -- An axiom of the encoding holds on its own. Trying that first is cheap;
              -- with every fact as a premise the same proof can cost the whole budget.
              if proof?.isNone then
                proof? ← withAttemptBudget encodingAxiomBeats <|
                  proveRegisteredStep ctx replayRules id "assume" target #[]
                path := "axiom"
              if proof?.isNone then
                for source in ← closestFacts target (facts.toList.map (·.2)) do
                  proof? ← withAttemptBudget allFactsBridgeBeats <|
                    proveRegisteredStep ctx replayRules id "assume" target #[source]
                  path := "closest-fact"
                  if proof?.isSome then break
              if proof?.isNone then
                proof? ← withAttemptBudget encodingAssumptionBeats <|
                  proveRegisteredStep ctx replayRules id "assume" target
                    (facts.toList.toArray.map (·.2))
                path := "all-facts"
            if proof?.isNone then
              proof? ← withAttemptBudget encodingAssumptionBeats <|
                proveRegisteredStep ctx replayRules id "assume" target #[]
              path := "no-premise"
            if let some proof := proof? then
              let proof := mkApp2 (mkConst ``id [Level.zero]) target proof
              env := env.insert id { proof, clause := target, literals := #[target] }
              if (← IO.getNumHeartbeats) - assumeBeats > costlyStepHeartbeats then
                trace[crush.replay] "costly encoding assumption {id} ({path}): {target}"
            else
              trace[crush.result] "{ctx.format} replay: skipped unproved encoding assumption \
                {id}: {target}"
          | none =>
            trace[crush.result] "{ctx.format} replay: skipped untranslatable encoding \
                                 assumption {id}"
        let used := (← IO.getNumHeartbeats) - assumeBeats
        if used > costlyStepHeartbeats then
          trace[crush.replay] "costly replay step: id={id}, rule=assume, kheartbeats={used / 1000}"
          if let (some source, some entry) := (facts.get? id, env.get? id) then
            trace[crush.replay] "costly assumption {id}: source: {← inferType source}; \
              target: {entry.clause}"
        i := i + 1
      | .anchor .. =>
        let some (stepId, pf, next) ←
            replayAnchor failureRef telemetry ctx replayRules facts cmds
              referenceCounts i env scopedProofs
          | return none
        env := env.insert stepId pf
        if pf.literals.isEmpty then
          trace[crush.result] "{ctx.format} replay: succeeded at {stepId}"
          return some pf.proof
        i := next
      | .step id clause rule premises args _ =>
        match ← replayStep failureRef telemetry ctx replayRules referenceCounts env
            scopedProofs id clause rule premises args with
        | .failed => return none
        | .setAside => pure ()
        | .proved pf =>
          env := env.insert id pf
          -- The empty clause is `False`: the refutation is complete.
          if clause.isEmpty then
            trace[crush.result] "{ctx.format} replay: succeeded at {id}"
            return some pf.proof
        i := i + 1
    trace[crush.result] "{ctx.format} replay: declined (no empty-clause step)"
    rememberFailure failureRef {
      kind := .malformedCertificate
      detail := "certificate contains no empty-clause step" }
    return none

  /-- Replay one ordinary derived step from the proofs currently in scope. -/
  replayStep (failureRef : ReplayFailureRef) (telemetry : ReplayTelemetrySession)
      (ctx : TermCtx)
      (replayRules : ReplayRuleRegistry)
      (referenceCounts : Std.HashMap String Nat)
      (env : Std.HashMap String ClauseProof) (scopedProofs : Array Expr)
      (id : String)
      (clause : Array Sexp) (rule : String) (premises : Array String)
      (args : Array Sexp) : TacticM StepOutcome := do
    trace[crush.replay.steps] "step {id} ({rule})"
    let started ← telemetry.mark
    let beats0 ← IO.getNumHeartbeats
    -- Record this step's own failure apart from one an earlier step left.
    let earlier := (← failureRef.get).first
    failureRef.modify ({ · with first := none })
    let result ← withStepBudget <|
      replayStepCore failureRef telemetry ctx replayRules referenceCounts env
        scopedProofs id clause rule premises args
    let failures ← failureRef.get
    let mut setAside := false
    if result.isSome then
      failureRef.set { failures with first := earlier }
    else
      -- Only a step stopped by its budget has recorded no failure.
      let own : ReplayFailure := failures.first.getD {
        kind := .ruleGap, stepId := some id, rule := some rule
        term := some (clauseSexp clause)
        detail := "the step exceeded its heartbeat budget" }
      if premises.isEmpty && !clause.isEmpty && failures.setAside.size < maxSetAside then
        setAside := true
        trace[crush.result] "{ctx.format} replay: set aside unproved step {id} (rule `{rule}`)"
        failureRef.set { first := earlier, setAside := failures.setAside.insert id own }
      else
        -- A step that needed a set-aside premise fails for that premise's reason.
        let cause := (premises.findSome? (failures.setAside.get? ·)).getD own
        failureRef.set { failures with first := earlier.orElse fun _ => some cause }
    let method := (result.map fun result => result.2).getD
      (if setAside then "set-aside" else "failed")
    -- Heartbeats, not time, are what a replay runs out of.
    let used := (← IO.getNumHeartbeats) - beats0
    if used > costlyStepHeartbeats then
      trace[crush.replay] "costly replay step: id={id}, rule={rule}, method={method}, \
        kheartbeats={used / 1000}"
    let elapsed ← telemetry.record id rule method result.isSome started
    if elapsed >= slowReplayTraceNanos && (← isTracingEnabledFor `crush.replay) then
      let targetExpr := (result.map fun replayed => replayed.1.clause).getD (mkConst ``False)
      let target := (toString (← ppExpr targetExpr)).replace "\n" " "
      let premiseClauses ← premises.filterMap (env.get? ·)
        |>.mapM fun premise =>
          return (toString (← ppExpr premise.clause)).replace "\n" " "
      let premiseIds := String.intercalate "," premises.toList
      trace[crush.replay] "slow replay step: id={id}, rule={rule}, method={method}, \
        elapsed_ns={elapsed}, premises=[{premiseIds}], target={target}, \
        premise_clauses={premiseClauses}, args={args}, clause={clause}"
    match result with
    | some (proof, _) => return .proved proof
    | none => return if setAside then .setAside else .failed

  replayStepCore (failureRef : ReplayFailureRef) (telemetry : ReplayTelemetrySession)
      (ctx : TermCtx)
      (replayRules : ReplayRuleRegistry)
      (referenceCounts : Std.HashMap String Nat)
      (env : Std.HashMap String ClauseProof) (scopedProofs : Array Expr)
      (id : String)
      (clause : Array Sexp) (rule : String) (premises : Array String)
      (args : Array Sexp) : TacticM (Option (ClauseProof × String)) := do
    let decodeStarted ← telemetry.mark
    ctx.resetUndecoded
    let targetLiterals? ← clauseLiteralsToExprs? ctx (← nestingFuel) clause
    let some targetLiterals := targetLiterals?
      | trace[crush.result] "{ctx.format} replay: declined (untranslatable clause at {id}: \
                             {clause})"
        telemetry.recordPhase id rule "decode" decodeStarted
        rememberFailure failureRef {
          kind := .termGap
          stepId := some id
          rule := some rule
          term := some (clauseSexp clause)
          detail := "certificate clause could not be decoded as a Lean proposition" ++
            (← ctx.undecodedNote) }
        return none
    let target ← mkClause targetLiterals
    telemetry.recordPhase id rule "decode" decodeStarted
    let mut premiseProofs : Array ClauseProof := #[]
    let mut withoutPremise := false
    for premise in premises do
      let some pf := env.get? premise
        | if (← failureRef.get).setAside.contains premise then
            withoutPremise := true
            continue
          trace[crush.result] "{ctx.format} replay: declined (missing premise {premise} of {id})"
          rememberFailure failureRef {
            kind := .malformedCertificate
            stepId := some id
            rule := some rule
            term := some (clauseSexp clause)
            detail := s!"referenced premise `{premise}` has no replayed proof" }
          return none
      premiseProofs := premiseProofs.push pf
    let dispatchStarted ← telemetry.mark
    if withoutPremise then
      -- Decoding can already make the two sides agree, e.g. a selector on its constructor.
      let proof? ← match ← proveDefEqClause? target with
        | some proof => pure (some (proof, "structural:defeq"))
        | none => withOpenedClosure target #[] fun body _ =>
            return (← proveDefEqClause? body).map (·, "structural:defeq")
      if let some (proof, method) := proof? then
        telemetry.recordPhase id rule s!"dispatch:{method}" dispatchStarted
        return some ({ proof, clause := target, literals := targetLiterals }, method)
    let actualProofs := premiseProofs.map (·.proof)
    let handlerError ← IO.mkRef (none : Option MessageData)
    -- Prove the step over local premises, then apply it to their proofs: no premise proof
    -- then sits under a binder, where abstraction would copy it at every depth, and an
    -- auxiliary theorem checks only this step.
    let stepProof? : Option StepProof ←
        withLocalDeclsDND (premiseProofs.map fun p => (`hpremise, p.clause)) fun locals => do
      let premiseProofs := premiseProofs.zipWith (fun p h => { p with proof := h }) locals
      let prems := locals
      let replayContext : ReplayRuleContext := {
        format := ctx.format
        stepId := id
        rule
        target
        targetLiterals
        premises := premiseProofs
        args
        scopedProofs
        decodeTerm := toExpr? ctx (← nestingFuel)
        decodeSort := sortToType? ctx
        toProp := replayToProp
      }
      let structuralFor : Expr → Array Expr → Array ClauseProof →
          TacticM (Option (Expr × String)) := fun target targetLiterals premiseProofs => do
        let initialStructural : Option (Expr × String) ←
          -- A premise that already is the conclusion (e.g. `or` on a one-literal clause).
          if let some premise := premiseProofs.find? fun premise =>
              premise.clause.consumeMData == target.consumeMData then
            pure (some (premise.proof, "structural:premise"))
          else if premiseProofs.isEmpty then
            if let some proof ← proveReflexiveClause? target then
              pure (some (proof, "structural:reflexivity"))
            else if let some theorems := xorTheorems? rule then
              let proof? ← proveXorClause? theorems target targetLiterals
              pure (proof?.map fun proof : Expr => (proof, "structural:xor"))
            else if rule == "equiv_pos1" || rule == "equiv_pos2" ||
                rule == "equiv_neg1" || rule == "equiv_neg2" then
              let proof? ← proveIffRuleClause? rule target targetLiterals
              pure (proof?.map fun proof : Expr => (proof, "structural:iff-clause"))
            else if rule == "implies" || rule == "implies_neg1" ||
                rule == "implies_neg2" then
              let proof? ← proveImplicationRuleClause? rule target targetLiterals
              pure (proof?.map fun proof : Expr => (proof, "structural:implies-clause"))
            else if rule == "and_neg" || rule == "and_intro" ||
                (ctx.format == .cpc && rule == "cnf_and_neg") then
              let proof? ← proveConjunctionTautologyClause? target targetLiterals
              pure (proof?.map fun proof : Expr => (proof, "structural:and-tautology"))
            else if let some proof ← proveProjectionClause? target targetLiterals then
              pure (some (proof, "structural:projection"))
            else
              pure none
          else if premiseProofs.size == 1 then
            if rule == "symm" then
              let proof? ← proveSymmStep? target premiseProofs[0]!
              pure (proof?.map fun proof : Expr => (proof, "structural:symm"))
            else if rule == "and" then
              let premise := premiseProofs[0]!
              let proof? ← projectConjunct? premise.clause premise.proof target
              pure (proof?.map fun proof : Expr => (proof, "structural:and"))
            else if rule == "not_or" then
              let proof? ← proveNotOrStep? target premiseProofs[0]!
              pure (proof?.map fun proof : Expr => (proof, "structural:not-or"))
            else if rule == "implies" || (ctx.format == .cpc && rule == "implies_elim") then
              let proof? ← proveImplicationPremiseClause? target premiseProofs[0]!
              pure (proof?.map fun proof : Expr => (proof, "structural:implies-elim"))
            else if rule == "not_and" then
              let proof? ← proveNotAndClause? target targetLiterals premiseProofs[0]!
              pure (proof?.map fun proof : Expr => (proof, "structural:not-and"))
            else
              let proof? ← proveIffClause? target premiseProofs[0]!
              pure (proof?.map fun proof : Expr => (proof, "structural:iff"))
          else
            pure none
        let structural : Option (Expr × String) ← match initialStructural with
        | some result => pure (some result)
        | none =>
          if rule == "and_intro" then
            let proof? ← proveAndIntroStep? target targetLiterals premiseProofs
            pure (proof?.map fun proof : Expr => (proof, "structural:and-intro"))
          else if rule == "cong" || (ctx.format == .cpc && rule == "nary_cong") then
            let proof? ← proveCongruenceStep? target premiseProofs
            pure (proof?.map fun proof : Expr => (proof, "structural:congruence"))
          else if rule == "trans" then
            let proof? ← proveTransStep? target premiseProofs
            pure (proof?.map fun proof : Expr => (proof, "structural:transitivity"))
          else if (rule == "resolution" || rule == "th_resolution" || (ctx.format == .cpc &&
              (rule == "chain_resolution" || rule == "chain_m_resolution"))) &&
              premiseProofs.size > 1 then
            let byPivots : TacticM (Option Expr) :=
              if ctx.format == .cpc then
                proveResolutionByPivots? ctx target targetLiterals premiseProofs args
              else pure none
            let proof? ← proveResolutionStep target targetLiterals premiseProofs byPivots
            pure (proof?.map fun proof : Expr => (proof, "structural:resolution"))
          else if (rule == "reordering" || rule == "contraction") &&
              premiseProofs.size == 1 then
            let proof? ← proveWeakeningStep target targetLiterals premiseProofs[0]!
            pure (proof?.map fun proof : Expr => (proof, "structural:weakening"))
          else
            pure none
        return structural
      let structural ← structuralFor target targetLiterals premiseProofs
      let structural ← match structural with
        | some result => pure (some result)
        | none =>
          if ctx.format == .cpc then
            withOpenedClosure target premiseProofs fun body premises =>
              structuralFor body #[body] premises
          else pure none
      let structuralProof : Option StepProof ← match structural with
      | some (proof, method) => do
        -- A structural proof that does not check falls through to the rule handlers.
        let saved ← saveState
        try
          let proof ← validateProofCandidate target proof
            (validated := premiseProofs.map (·.proof) ++ scopedProofs)
          pure (some { proof, method })
        catch _ =>
          saved.restore
          pure none
      | none =>
        pure none
      let proof? : Option StepProof ← match structuralProof with
      | some proof => pure (some proof)
      | none =>
        let result? ← runReplayRuleHandlersDetailed replayRules replayContext
          (onError := fun message => handlerError.modify (·.orElse fun _ => some message))
        pure (result?.map fun result => { proof := result.proof, method := result.source })
      let proof? ← match proof? with
      | some proof => pure (some proof)
      | none => proveStepCore target prems rule args
      let proof? ←
        match proof? with
        | some proof => pure (some proof)
        | none =>
          if scopedProofs.isEmpty then
            pure none
          else
            let result? ← proveStepCore target (prems ++ scopedProofs) rule args
            pure (result?.map fun result =>
              { result with method := result.method ++ ":scope" })
      let some replayed := proof? | return none
      let stepFn ← mkLambdaFVars locals replayed.proof
      if (rule == "resolution" || rule == "th_resolution" || (ctx.format == .cpc &&
          (rule == "chain_resolution" || rule == "chain_m_resolution"))) &&
          (referenceCounts.getD id 0 > 1 ||
            premiseProofs.size >= wideResolutionThreshold) then
        -- Synchronous and uncached: under `Elab.async`, `addDecl` checks in the
        -- background and re-adds a rejected theorem as an axiom, and the type-keyed
        -- cache could hand this call a theorem created by an earlier `crush` call.
        let aux ← withOptions (Elab.async.set · false) <|
          mkAuxTheorem (← mkForallFVars locals target) stepFn (zetaDelta := true)
            (kind? := some `crushReplayStep) (cache := false)
        return some { replayed with proof := aux }
      return some { replayed with proof := stepFn }
    let proof? := stepProof?.map fun replayed =>
      { replayed with proof := mkAppN replayed.proof actualProofs }
    let some replayed := proof?
      | let premiseTypes := premiseProofs.map (·.clause)
        telemetry.recordPhase id rule "dispatch:failed" dispatchStarted
        trace[crush.replay] "replay declined at {id}: rule={rule}, args={args}"
        trace[crush.result] "{ctx.format} replay: declined (rule `{rule}` at {id} not \
                             replayed; args: {args}; target: {target}; \
                             premises: {premiseTypes})"
        let detail := "Lean could not prove this concrete inference from its replayed premises"
        -- A broken registered handler is reported, not only traced.
        let failure : ReplayFailure ← match ← handlerError.get with
          | some message => pure {
              kind := .replayException, stepId := some id, rule := some rule
              term := some (clauseSexp clause)
              detail := s!"{detail}; {← message.toString}" }
          | none => pure {
              kind := .ruleGap, stepId := some id, rule := some rule
              term := some (clauseSexp clause), detail }
        rememberFailure failureRef failure
        return none
    telemetry.recordPhase id rule s!"dispatch:{replayed.method}" dispatchStarted
    let pf := replayed.proof
    return some ({ proof := pf, clause := target, literals := targetLiterals }, replayed.method)

  /-- Replay an anchored subproof or binder congruence and return its closed proof. -/
  replayAnchor (failureRef : ReplayFailureRef) (telemetry : ReplayTelemetrySession)
      (ctx : TermCtx)
      (replayRules : ReplayRuleRegistry)
      (facts : Std.HashMap String Expr) (cmds : Array Command)
      (referenceCounts : Std.HashMap String Nat)
      (index : Nat) (env : Std.HashMap String ClauseProof) (scopedProofs : Array Expr) :
      TacticM (Option (String × ClauseProof × Nat)) := do
    let started ← telemetry.mark
    let (stepId, rule) :=
      match cmds[index]? with
      | some (.anchor stepId _) =>
        match findClose cmds (index + 1) stepId with
        | some close => match cmds[close]? with
          | some (.step _ _ rule _ _ _) => (stepId, rule)
          | _ => (stepId, "anchor")
        | none => (stepId, "anchor")
      | _ => (s!"command-{index}", "anchor")
    let result ← replayAnchorCore failureRef telemetry ctx replayRules facts cmds
      referenceCounts index env scopedProofs
    let _ ← telemetry.record stepId rule "anchor:inclusive" result.isSome started
    return result

  replayAnchorCore (failureRef : ReplayFailureRef) (telemetry : ReplayTelemetrySession)
      (ctx : TermCtx) (replayRules : ReplayRuleRegistry)
      (facts : Std.HashMap String Expr) (cmds : Array Command)
      (referenceCounts : Std.HashMap String Nat)
      (index : Nat) (env : Std.HashMap String ClauseProof) (scopedProofs : Array Expr) :
      TacticM (Option (String × ClauseProof × Nat)) := do
    if let some (.anchor stepId _) := cmds[index]? then
      trace[crush.replay.steps] "anchor {stepId}"
    let some (.anchor stepId anchorArgs) := cmds[index]?
      | rememberFailure failureRef {
          kind := .malformedCertificate
          detail := s!"command {index} was expected to be an anchor" }
        return none
    let some close := findClose cmds (index + 1) stepId
      | trace[crush.result] "{ctx.format} replay: declined (anchor {stepId} unclosed)"
        rememberFailure failureRef {
          kind := .malformedCertificate
          stepId := some stepId
          detail := "anchor has no matching closing step" }
        return none
    let .step _ closeClause closeRule _ _ discharge := cmds[close]!
      | trace[crush.result] "{ctx.format} replay: declined (invalid close for anchor {stepId})"
        rememberFailure failureRef {
          kind := .malformedCertificate
          stepId := some stepId
          detail := "anchor close is not an Alethe step" }
        return none
    let (assumptions, bodyStart) := collectAssumptions cmds (index + 1) close
    ctx.resetUndecoded
    let some conclusionLiterals ← clauseLiteralsToExprs? ctx (← nestingFuel) closeClause
      | trace[crush.result] "{ctx.format} replay: declined (untranslatable anchored \
                             conclusion {stepId})"
        rememberFailure failureRef {
          kind := .termGap
          stepId := some stepId
          rule := some closeRule
          term := some (clauseSexp closeClause)
          detail := "anchored conclusion could not be decoded as a Lean proposition" ++
            (← ctx.undecodedNote) }
        return none
    let conclusion ← mkClause conclusionLiterals
    let pf? ←
      if closeRule == "subproof" || (ctx.format == .cpc && closeRule == "scope") then
        let localIds := assumptions.map (·.1)
        unless discharge.size == localIds.size &&
            discharge.all localIds.contains && localIds.all discharge.contains do
          trace[crush.result] "{ctx.format} replay: declined (subproof {stepId} discharges \
                               {discharge}, but binds {localIds})"
          rememberFailure failureRef {
            kind := .malformedCertificate
            stepId := some stepId
            rule := some closeRule
            term := some (clauseSexp closeClause)
            detail := "subproof discharge list does not match its local assumptions" }
          return none
        let rec bindAssumptions (j : Nat) (innerEnv : Std.HashMap String ClauseProof)
            (locals : Array Expr) : TacticM (Option Expr) := do
          if h : j < assumptions.size then
            let (localId, localTerm) := assumptions[j]
            ctx.resetUndecoded
            let some hypTy ← toExpr? ctx (← nestingFuel) localTerm
              | trace[crush.result] "{ctx.format} replay: declined (untranslatable local assume \
                                     {localId})"
                rememberFailure failureRef {
                  kind := .termGap
                  stepId := some localId
                  rule := some closeRule
                  term := some localTerm
                  detail := "local subproof assumption could not be decoded" ++
                    (← ctx.undecodedNote) }
                return none
            let hypTy ← replayToProp hypTy
            withLocalDeclD (`hsub ++ localId.toName) hypTy fun hlocal => do
              let localProof : ClauseProof :=
                { proof := hlocal, clause := hypTy, literals := #[hypTy] }
              bindAssumptions (j + 1) (innerEnv.insert localId localProof)
                (locals.push hlocal)
          else
            let some body ← goInner failureRef telemetry ctx replayRules facts cmds
                bodyStart close innerEnv referenceCounts (scopedProofs ++ locals)
              | trace[crush.result] "{ctx.format} replay: declined (subproof {stepId} body)"
                return none
            let implication ← mkLambdaFVars locals body
            -- A CPC scope concludes exactly the implication its block proves.
            if ctx.format == .cpc then
              try
                let proof ← validateProofCandidate conclusion implication
                  (validated := scopedProofs)
                trace[crush.replay] "scope {stepId} discharged directly"
                return some proof
              catch _ =>
                trace[crush.replay] "scope {stepId}: block proves {← inferType implication}; \
                  conclusion {conclusion}"
            let structural ← tryCatchRuntimeEx
              (proveSubproofStructurally? conclusion conclusionLiterals
                (conclusionLiterals.extract locals.size conclusionLiterals.size)
                implication locals.size)
              fun _ => pure none
            if let some proof := structural then
              if let some proof ← validatedOrNone conclusion proof then
                trace[crush.replay] "subproof {stepId} discharged structurally"
                return some proof
            proveRegisteredStep ctx replayRules stepId closeRule conclusion
              (#[implication] ++ scopedProofs) conclusionLiterals
        bindAssumptions 0 env #[]
      else if closeRule == "bind" then
        unless assumptions.isEmpty && discharge.isEmpty do
          trace[crush.result] "{ctx.format} replay: declined (bind anchor {stepId} has assumptions)"
          rememberFailure failureRef {
            kind := .malformedCertificate
            stepId := some stepId
            rule := some closeRule
            detail := "binder anchor unexpectedly contains local assumptions" }
          return none
        let binders := bindDeclarations anchorArgs
        if binders.isEmpty then
          trace[crush.result] "{ctx.format} replay: declined (bind anchor {stepId} has no binders)"
          rememberFailure failureRef {
            kind := .malformedCertificate
            stepId := some stepId
            rule := some closeRule
            detail := "binder anchor contains no binder declarations" }
          return none
        let rec bindVariables (j : Nat) (innerCtx : TermCtx)
            (locals : Array Expr) : TacticM (Option Expr) := do
          if h : j < binders.size then
            let (name, sort) := binders[j]
            let some type ← sortToType? innerCtx sort
              | trace[crush.result] "{ctx.format} replay: declined (unknown bind sort {sort})"
                rememberFailure failureRef {
                  kind := .termGap
                  stepId := some stepId
                  rule := some closeRule
                  term := some sort
                  detail := "binder sort could not be decoded as a Lean type" }
                return none
            withLocalDeclD name.toName type fun bound => do
              bindVariables (j + 1)
                (← innerCtx.bindLocal name bound)
                (locals.push bound)
          else
            applyAnchorAssignments failureRef innerCtx stepId closeRule anchorArgs
                fun assignedCtx => do
              let some body ←
                  goInner failureRef telemetry assignedCtx replayRules facts cmds
                    bodyStart close env referenceCounts scopedProofs
                | trace[crush.result] "{ctx.format} replay: declined (bind anchor {stepId} body)"
                  return none
              let generalized ← mkLambdaFVars locals body
              let structural ← tryCatchRuntimeEx (do
                  let some (lhs, _) := (← whnfR conclusion).iff? | return none
                  proveBindStructurally? lhs generalized locals.size)
                fun _ => pure none
              if let some proof := structural then
                if let some proof ← validatedOrNone conclusion proof then
                  trace[crush.replay] "bind {stepId} discharged structurally"
                  return some proof
              proveStep conclusion (#[generalized] ++ scopedProofs) "bind"
        bindVariables 0 ctx #[]
      else if closeRule == "sko_forall" || closeRule == "sko_ex" then
        unless assumptions.isEmpty && discharge.isEmpty do
          trace[crush.result] "{ctx.format} replay: declined ({closeRule} anchor {stepId} \
                               has assumptions)"
          rememberFailure failureRef {
            kind := .malformedCertificate
            stepId := some stepId
            rule := some closeRule
            detail := "Skolem anchor unexpectedly contains local assumptions" }
          return none
        let assignments := anchorAssignments anchorArgs
        if assignments.isEmpty then
          trace[crush.result] "{ctx.format} replay: declined ({closeRule} anchor {stepId} \
                               has no assignment)"
          rememberFailure failureRef {
            kind := .malformedCertificate
            stepId := some stepId
            rule := some closeRule
            detail := "Skolem anchor contains no assignment" }
          return none
        applyAnchorAssignments failureRef ctx stepId closeRule anchorArgs
            fun assignedCtx => do
          let some body ←
              goInner failureRef telemetry assignedCtx replayRules facts cmds
                bodyStart close env referenceCounts scopedProofs
            | trace[crush.result] "{ctx.format} replay: declined ({closeRule} anchor \
                                   {stepId} body)"
              return none
          let structural ← tryCatchRuntimeEx
            (proveSkolemStructurally? assignedCtx closeRule conclusion body assignments.size)
            fun _ => pure none
          if let some proof := structural then
            if let some proof ← validatedOrNone conclusion proof then
              trace[crush.replay] "{closeRule} {stepId} discharged structurally"
              return some proof
          proveStep conclusion (#[body] ++ scopedProofs) closeRule
      else
        trace[crush.result] "{ctx.format} replay: declined (unsupported anchor rule \
                             `{closeRule}` at {stepId})"
        rememberFailure failureRef {
          kind := .ruleGap
          stepId := some stepId
          rule := some closeRule
          term := some (clauseSexp closeClause)
          detail := "anchor rule is not supported by the replay engine" }
        return none
    let some pf := pf?
      | trace[crush.result] "{ctx.format} replay: declined (anchor {stepId} discharge)"
        rememberFailure failureRef {
          kind := .ruleGap
          stepId := some stepId
          rule := some closeRule
          term := some (clauseSexp closeClause)
          detail := "Lean could not discharge the anchored conclusion" }
        return none
    return some
      (stepId, { proof := pf, clause := conclusion, literals := conclusionLiterals },
        close + 1)

  /-- Replay a subproof block's steps, `[from, upto)`, returning the proof of the last one
  (the block's inner conclusion). -/
  goInner (failureRef : ReplayFailureRef) (telemetry : ReplayTelemetrySession)
      (ctx : TermCtx)
      (replayRules : ReplayRuleRegistry)
      (facts : Std.HashMap String Expr) (cmds : Array Command)
      («from» upto : Nat) (env : Std.HashMap String ClauseProof)
      (referenceCounts : Std.HashMap String Nat)
      (scopedProofs : Array Expr) :
      TacticM (Option Expr) := do
    let mut i := «from»
    let mut env := env
    let mut last : Option Expr := none
    while i < upto do
      match cmds[i]! with
      | .anchor .. =>
        let some (stepId, pf, next) ←
            replayAnchor failureRef telemetry ctx replayRules facts cmds
              referenceCounts i env scopedProofs
          | return none
        if next > upto then
          trace[crush.result] "{ctx.format} replay: declined (nested subproof {stepId} \
                               crosses its parent boundary)"
          rememberFailure failureRef {
            kind := .malformedCertificate
            stepId := some stepId
            detail := "nested subproof crosses its parent boundary" }
          return none
        env := env.insert stepId pf
        last := some pf.proof
        i := next
      | .step id clause rule premises args _ =>
        match ← replayStep failureRef telemetry ctx replayRules referenceCounts env
            scopedProofs id clause rule premises args with
        | .failed => return none
        | .setAside => last := none
        | .proved pf =>
          env := env.insert id pf
          last := some pf.proof
        i := i + 1
      | .assume id _ =>
        trace[crush.result] "{ctx.format} replay: declined (stray local assumption {id})"
        rememberFailure failureRef {
          kind := .malformedCertificate
          stepId := some id
          detail := "local assumption does not immediately follow an anchor" }
        return none
    return last

  /-- Consecutive local assumptions immediately following an anchor. -/
  collectAssumptions (cmds : Array Command) («from» upto : Nat) :
      Array (String × Sexp) × Nat := Id.run do
    let mut assumptions := #[]
    let mut i := «from»
    while i < upto do
      match cmds[i]! with
      | .assume id term =>
        assumptions := assumptions.push (id, term)
        i := i + 1
      | _ => break
    return (assumptions, i)

  /-- Binder declarations from an anchor's `:args` payload. -/
  bindDeclarations (args : Array Sexp) : Array (String × Sexp) := Id.run do
    let mut declarations := #[]
    for i in [:args.size] do
      if args[i]? != some (Sexp.atom ":args") then continue
      let some (Sexp.list entries) := args[i + 1]? | continue
      for entry in entries do
        let Sexp.list pair := entry | continue
        let some (Sexp.atom name) := pair[0]? | continue
        let some sort := pair[1]? | continue
        if name != ":=" && pair.size == 2 then
          declarations := declarations.push (name, sort)
    return declarations

  /-- Explicit substitutions from a Skolem anchor's `:args` payload. -/
  anchorAssignments (args : Array Sexp) : Array (String × Sexp × Sexp) := Id.run do
    let mut assignments := #[]
    for i in [:args.size] do
      if args[i]? != some (Sexp.atom ":args") then continue
      let some (Sexp.list entries) := args[i + 1]? | continue
      for entry in entries do
        let Sexp.list parts := entry | continue
        if parts.size != 3 || parts[0]? != some (Sexp.atom ":=") then continue
        let some (Sexp.list binder) := parts[1]? | continue
        let some (Sexp.atom name) := binder[0]? | continue
        let some sort := binder[1]? | continue
        let some value := parts[2]? | continue
        if binder.size == 2 then
          assignments := assignments.push (name, sort, value)
    return assignments

  /-- Apply the explicit substitutions carried by bind and Skolem anchors. -/
  applyAnchorAssignments {α : Type} (failureRef : ReplayFailureRef)
      (ctx : TermCtx) (stepId rule : String) (args : Array Sexp)
      (onDone : TermCtx → TacticM (Option α)) : TacticM (Option α) := do
    let assignments := anchorAssignments args
    let rec go (index : Nat) (ctx : TermCtx) : TacticM (Option α) := do
      if h : index < assignments.size then
        let (name, sort, valueTerm) := assignments[index]
        let some expectedType ← sortToType? ctx sort
          | trace[crush.result] "{ctx.format} replay: declined (unknown assignment sort {sort})"
            rememberFailure failureRef {
              kind := .termGap
              stepId := some stepId
              rule := some rule
              term := some sort
              detail := s!"sort of assignment `{name}` could not be decoded" }
            return none
        let some value ← toExpr? ctx (← nestingFuel) valueTerm
          | trace[crush.result] "{ctx.format} replay: declined (untranslatable assignment \
                                 for {name})"
            rememberFailure failureRef {
              kind := .termGap
              stepId := some stepId
              rule := some rule
              term := some valueTerm
              detail := s!"value of assignment `{name}` could not be decoded" }
            return none
        unless ← isDefEq expectedType (← inferType value) do
          trace[crush.result] "{ctx.format} replay: declined (ill-typed assignment for {name})"
          rememberFailure failureRef {
            kind := .termGap
            stepId := some stepId
            rule := some rule
            term := some valueTerm
            detail := s!"value of assignment `{name}` has the wrong Lean type" }
          return none
        go (index + 1) (← ctx.bindLocal name value)
      else
        onDone ctx
    go 0 ctx

  /-- Index of the step that closes `stepId`, at or after `from`. -/
  findClose (cmds : Array Command) («from» : Nat) (stepId : String) : Option Nat := Id.run do
    let mut i := «from»
    while i < cmds.size do
      if let .step id _ rule _ _ _ := cmds[i]! then
        if id == stepId &&
            (rule == "subproof" || rule == "scope" || rule == "bind" ||
             rule == "sko_ex" || rule == "sko_forall") then
          return some i
      i := i + 1
    return none

/-- Compatibility wrapper for callers interested only in replay success. -/
def replay? (proof : Proof) (rawSexps : Array Sexp)
    (facts : Std.HashMap String Expr) (symbols : Std.HashMap String Expr) :
    TacticM (Option Expr) := do
  return (← replay proof rawSexps facts symbols).toOption

end Crush.Replay

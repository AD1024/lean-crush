import Lean
import Crush.Frontend.Config
import Crush.Frontend.Collect
import Crush.Translation.Preprocess
import Crush.Translation.Monomorphize
import Crush.Translation.Instantiate
import Crush.Translation.Translate
import Crush.Translation.DefaultLowerings
import Crush.Util.Profile
import Crush.Util.Budget
import Crush.Solver.Process
import Crush.Solver.KernelCheck
import Crush.Solver.Reconstruct
import Crush.Solver.Alethe
import Crush.Solver.CPC
import Crush.SMT.Check
import Crush.SMT.Print
import Crush.SMT.Result

/-!
# The `crush` tactic

The driver validates configuration, collects and preprocesses facts, specializes
polymorphic lemmas, generates bounded instances, translates and checks the SMT script,
and runs the solver. Checked shortcuts may close the goal earlier, except in
script-only mode. A weakened ground query retries with the full facts unless unsat.

Discharge follows `crush.trust`: `trust` uses `crushSorry` while retaining fact and
encoding dependencies; `reconstruct` requires a kernel-checked replay or core proof;
`reconstructOrTrust` warns before falling back to the axiom. Reconstruction shares
one declaration snapshot taken before hint elaboration. Models describe the encoding,
and unknown or timeout results never discharge a goal.
-/

open Lean Elab Tactic Meta

namespace Crush

/-- The trust axiom, used only under `crush.trust`. Deliberately `Prop`-only (not
`Sort u`), so it cannot be used to fabricate data, and auditable via
`#print axioms`: any theorem closed by trusting the solver names it. The proof
dependencies are retained by `crushSorryWith`, so trusting SMT does not hide
axioms, `sorry`s, unsafe constants, or recursive calls from declaration checks. -/
axiom crushSorry (P : Prop) : P

/-- Retain the query's logical dependencies in an opaque application, including
the evidence that justified its encoding. -/
theorem crushSorryWith (P : Prop) {Q : Prop} (_dependencies : Q) : P := crushSorry P

initialize registerTraceClass `crush
initialize registerTraceClass `crush.script
initialize registerTraceClass `crush.result
initialize registerTraceClass `crush.mono
initialize registerTraceClass `crush.inst

open SMT

/-- Resolve the SMT-LIB logic string: explicit `crush.logic`, else a permissive
default (`ALL`, or `HO_ALL` when higher-order support must be switched on) passed
through the backend's own mapping.

`BackendSpec.logic` rewrites the default only; an explicit `crush.logic` is
authoritative. -/
def resolveLogic (cfg : Config) : String :=
  match cfg.logic with
  | some l => l
  | none =>
    -- Only cvc5 enables native function solving through an HO_-prefixed logic.
    let dflt :=
      if cfg.hoMode == .native && (cfg.backend == .cvc5 || cfg.backend == .none) then
        "HO_ALL"
      else
        "ALL"
    match Solver.backendSpec cfg.backend with
    | some spec => spec.logic dflt
    | none => dflt

/-- Resolve leftover lemma universes in fact copies without specializing the caller's
goal or local context. Provenance must use the same universe choices as its proposition. -/
private def resolveFactUniverses (facts : Array Fact) : MetaM (Array Fact) := do
  let mut callerLevels := {}
  for decl in ← getLCtx do
    callerLevels := collectLevelMVars callerLevels (← instantiateMVars decl.type)
    if let some value := decl.value? then
      callerLevels := collectLevelMVars callerLevels (← instantiateMVars value)
  for fact in facts do
    if !fact.negated then continue
    for expression in #[some fact.prop, fact.proof, fact.negationTransform,
        fact.reconstructionProof, fact.instanceOf] do
      if let some expression := expression then
        callerLevels := collectLevelMVars callerLevels (← instantiateMVars expression)
  let resolve : Expr → MetaM Expr := fun expression => do
    let expression ← instantiateMVars expression
    return expression.replaceLevel fun
      | .mvar id => if callerLevels.result.contains id then none else some .zero
      | _ => none
  facts.mapM fun fact => do
    return { fact with
      prop := ← resolve fact.prop
      proof := ← fact.proof.mapM resolve
      negationTransform := ← fact.negationTransform.mapM resolve
      reconstructionProof := ← fact.reconstructionProof.mapM resolve
      instanceOf := ← fact.instanceOf.mapM resolve }

/-- The `@[irreducible]` definitions of types or type formers that `e` mentions. -/
private def irreducibleTypeDefs (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  e.getUsedConstants.filterM fun c => do
    let some (.defnInfo info) := env.find? c | return false
    unless (← getReducibilityStatus c) == .irreducible do return false
    isTypeFormerType info.type

/-- Translate all facts into assertion commands, each `:named` for unsat-core
provenance, prepended by the declarations they induce. Returns the full script
(minus `check-sat`) and the final `TranslateState` (for provenance lookup). -/
partial def buildScript (cfg : Config) (facts : Array Fact)
    (levelParams : Option (List Name) := none) :
    MetaM (Array SMT.Command × TranslateState) := do
  let facts ← resolveFactUniverses facts
  let (_, st) ← TranslateM.run cfg (levelParams := levelParams) do
    for fact in facts do
      let saved ← Meta.saveState
      let previous ← get
      tryCatchRuntimeEx (do
        let id ← TranslateM.recordFact fact.descr fact.proof (some fact.prop)
          fact.negationTransform fact.reconstructionProof fact.instanceOf
        let body ← emitTerm fact.prop
        let named := Term.annot body #[.named s!"{factNamePrefix}{id}"]
        TranslateM.emitCommand (.assert named)
      ) fun exception => do
        saved.restore
        set previous
        -- Omitting a premise weakens the query; omitting the negated goal is unsound.
        if fact.negated then throw exception
        if cfg.backend == .none then
          logWarning m!"crush: skipping unsupported premise {fact.descr}: {exception.toMessageData}"
        trace[crush] "skipping fact {fact.descr}: {exception.toMessageData}"
  -- Declarations precede their uses; prepend only the logic selection.
  let script := #[Command.setLogic (resolveLogic cfg)] ++ st.commands
  match checkScript script with
  | .ok () => return (script, st)
  | .error err =>
    let command := script[err.commandIndex]?.map commandToString |>.getD "<missing command>"
    let factId? :=
      match script[err.commandIndex]? with
      | some (.assert (.annot _ attrs)) =>
        attrs.findSome? fun
          | SMT.Attr.named name =>
            if name.startsWith factNamePrefix then
              (name.drop factNamePrefix.length).toNat?
            else none
          | _ => none
      | _ => none
    let fact? : Option FactSource := factId?.bind fun id => st.facts[id]?
    -- An automatically added fact that the encoding cannot type consistently is
    -- dropped, as an untranslatable premise is; a requested fact is an error.
    if let some source := fact? then
      if facts.any (fun f => f.optional && f.descr == source.descr) then
        trace[crush] "dropping {source.descr}: {err.message}"
        return ← buildScript cfg (facts.filter (fun f => !(f.optional && f.descr == source.descr)))
          levelParams
    let source ←
      match fact? with
      | some fact =>
        match fact.prop with
        | some prop => pure s!"`{toString (← ppExpr prop)}` ({fact.descr})"
        | none => pure fact.descr
      | none => pure s!"generated command {err.commandIndex}"
    -- `emitSort` keeps an `@[irreducible]` type definition opaque, as `whnf` does. A fact
    -- elaborated while it was unfolded uses its values as values of the definition.
    let irreducibleTypes ← match fact? with
      | some { prop := some prop, .. } => irreducibleTypeDefs prop
      | _ => pure #[]
    unless irreducibleTypes.isEmpty do
      let names := ", ".intercalate (irreducibleTypes.toList.map (s!"`{·}`"))
      let plain := " ".intercalate (irreducibleTypes.toList.map toString)
      throwError "crush: the `@[irreducible]` type definition {names} is used both as an \
        opaque type and as its definition in {source}. crush keeps `@[irreducible]` type \
        definitions opaque; unfold them first (for example `unfold {plain} at *`).\n\
        SMT sort error: {err.message}"
    throwError "crush: internal SMT sort error while translating {source}: \
      {err.message}\nSMT command: {command}"

/-- Structural tags of symbols that exist only in the higher-order encoding. -/
private def encodingTags : Array String := #["arrow-sort", "arrow-app", "closure"]

/-- Whether the model assigns a value that only the encoding can hold: a symbol from
the higher-order encoding, or a negative integer standing where a `Nat` belongs. -/
private def mentionsEncodedSort (st : TranslateState) (entries : Array ModelEntry) :
    MetaM Bool := do
  for entry in entries do
    if let some tag := st.nameToAtom.get? entry.name then
      if encodingTags.contains tag then return true
    let some origin := st.nameToExpr.get? entry.name | continue
    let isNat ←
      try
        let type ← whnf (← inferType origin)
        pure (type.isConstOf ``Nat)
      catch _ =>
        pure false
    if isNat && entry.value.contains "(- " then return true
  return false

/-- Render a `sat` model into a short message.

Labels come from `nameToExpr`, the Lean head a symbol was allocated for; `nameToAtom`
holds only a structural key's tag, which several distinct symbols share. Entries named
`crush_fact_<n>` are the solver echoing our own named assertions and are dropped. -/
def formatCounterexample (modelText : String) (st : TranslateState) :
    MetaM MessageData := do
  let entries := (parseModel modelText).filter fun e => !e.name.startsWith factNamePrefix
  if entries.isEmpty then
    return m!"model (no assignments to report)"
  let labels ← entries.mapM fun entry =>
    match st.nameToExpr.get? entry.name with
    | some origin =>
      -- Replay specializes erased arguments in a lambda; keep model labels at the
      -- original head so distinct SMT instances still receive disambiguating names.
      let origin :=
        if (st.nameToAtom.getD entry.name "").startsWith "function-signature:" then
          origin.getLambdaBody.getAppFn
        else origin
      return toString (← ppExpr origin)
    | none => return entry.name
  let mut labelCounts : Std.HashMap String Nat := {}
  for label in labels do
    labelCounts := labelCounts.insert label (labelCounts.getD label 0 + 1)
  let mut lines : Array MessageData := #[]
  for i in [0:entries.size] do
    let e := entries[i]!
    let baseLabel := labels[i]!
    let label :=
      if labelCounts.getD baseLabel 0 > 1 then s!"{baseLabel} [{e.name}]"
      else baseLabel
    lines := lines.push m!"  {label} := {e.value}"
  let body := m!"model:{indentD (MessageData.joinSep lines.toList "\n")}"
  if ← mentionsEncodedSort st entries then
    return body ++ m!"\nSome values above are in encoding sorts (`Nat` as `Int`, \
                      functions as an uninterpreted sort), where a model need not \
                      describe any Lean value."
  return body

private def reconstructionCandidates (goal : MVarId) (proofs : Array Expr) :
    TacticM (Array Name) := goal.withContext do
  let saved ← saveState
  try
    let mut excluded : Std.HashSet Name := {}
    for proof in proofs do
      if let .const name _ := proof.getAppFn then
        excluded := excluded.insert name
    let suggestions ← Lean.LibrarySuggestions.select goal {
      maxSuggestions := 16
      caller := some "crush-reconstruct"
      filter := fun name => do
        if name == `Crush.crushSorry then return false
        let some info := (← getEnv).find? name | return false
        isProp info.type
    }
    restoreState saved
    let mut candidates : Array Name := #[]
    for suggestion in suggestions do
      if candidates.size >= 6 then break
      unless excluded.contains suggestion.name || candidates.contains suggestion.name do
        candidates := candidates.push suggestion.name
    return candidates
  catch _ =>
    restoreState saved
    return #[]

private def reconstructionFailureDetails (goal : MVarId) (st : TranslateState)
    (coreIds : Array Nat) (proofs : Array Expr)
    (manualHints : Array (Expr × String)) : TacticM MessageData := goal.withContext do
  let mut seenCore : Std.HashSet Nat := {}
  let mut coreLines : Array MessageData := #[]
  for id in coreIds do
    if seenCore.contains id then continue
    seenCore := seenCore.insert id
    let some source := st.facts[id]? | continue
    let proposition : MessageData ←
      match source.prop with
      | some prop => pure m!"{← ppExpr (← instantiateMVars prop)}"
      | none => pure m!"<proposition unavailable>"
    coreLines := coreLines.push m!"- {source.descr}: {proposition}"
  let mut proofLines : Array MessageData := #[]
  let mut seenTypes : Std.HashSet Expr := {}
  for proof in proofs do
    try
      let type ← instantiateMVars (← inferType proof)
      unless seenTypes.contains type do
        seenTypes := seenTypes.insert type
        proofLines := proofLines.push m!"- {← ppExpr type}"
    catch _ => pure ()
  let mut otherLines : Array MessageData := #[]
  for source in st.facts do
    if otherLines.size >= 6 then break
    if seenCore.contains source.id || source.proof.isNone then continue
    let proposition : MessageData ←
      match source.prop with
      | some prop => pure m!"{← ppExpr (← instantiateMVars prop)}"
      | none => pure m!"<proposition unavailable>"
    otherLines := otherLines.push m!"- {source.descr}: {proposition}"
  let candidates ← reconstructionCandidates goal proofs
  let candidateLines := candidates.map fun name => m!"- {name}"
  let manualLines := manualHints.map fun (_, descr) => m!"- {descr}"
  let showLines (lines : Array MessageData) : MessageData :=
    indentD <| if lines.isEmpty then m!"(none)"
    else MessageData.joinSep lines.toList "\n"
  let renderSection (title : String) (lines : Array MessageData) : MessageData :=
    m!"{title}:" ++ showLines lines
  return renderSection "SMT core assertions" coreLines ++ m!"\n" ++
    renderSection "Lean facts supplied to reconstruction" proofLines ++ m!"\n" ++
    renderSection "Explicit reconstruction hints" manualLines ++ m!"\n" ++
    renderSection "Other selected facts outside the core" otherLines ++ m!"\n" ++
    renderSection "Candidate library lemmas (best effort)" candidateLines

private structure ReplayCertificateStats where
  commands : Nat
  assumes : Nat
  steps : Nat
  anchors : Nat

private inductive ProofReplayAttempt where
  | success (certificate : ReplayCertificateStats)
  | declined (failure : Option Replay.ReplayFailure)

private structure RunProfileContext where
  decl : String
  goalHash : UInt64

private def captureRunProfileContext (goal : MVarId) : TacticM RunProfileContext :=
  goal.withContext do
    let decl := (← Term.getDeclName?).getD `anonymous |>.toString
    let target := toString (← ppExpr (← goal.getType))
    return { decl, goalHash := hash target }

private def reportRunProfile (cfg : Config) (session : Profiler.Session)
    (context? : Option RunProfileContext) (outcome replay detail : String)
    (metrics : Array (String × Nat) := #[]) :
    TacticM Unit := do
  unless cfg.profile do return
  let profiler ← session.get
  logInfo profiler.report
  if cfg.profileMachine then
    let context := context?.getD { decl := "anonymous", goalHash := 0 }
    IO.println
      (profiler.machineRecord context.decl context.goalHash outcome replay detail metrics)

private partial def sexpNodeCount : SMT.Sexp → Nat
  | .atom _ | .str _ => 1
  | .list items => items.foldl (fun total item => total + sexpNodeCount item) 1

private def replayProfileMetrics (cfg : Config) (certificate : ReplayCertificateStats)
    (proofSexps : Array SMT.Sexp) : Array (String × Nat) :=
  if cfg.profile && cfg.profileMachine then
    let nodes := proofSexps.foldl (fun total sexp => total + sexpNodeCount sexp) 0
    let bodyBytes :=
      proofSexps.foldl (fun total sexp => total + sexp.toString.utf8ByteSize) 0
    let separatorBytes := if proofSexps.isEmpty then 0 else proofSexps.size - 1
    #[
      ("certificate_commands", certificate.commands),
      ("certificate_assumes", certificate.assumes),
      ("certificate_steps", certificate.steps),
      ("certificate_anchors", certificate.anchors),
      ("certificate_sexp_nodes", nodes),
      ("certificate_bytes", bodyBytes + separatorBytes)
    ]
  else
    #[]

private def replayDeclineLabel (cfg : Config) (proofSexps : Array SMT.Sexp)
    (failure? : Option Replay.ReplayFailure) : String :=
  if cfg.reconstruct == .core then
    "not-attempted"
  else
    match failure? with
    | some failure => failure.kind.label
    | none =>
      if Replay.proofError? proofSexps |>.isSome then "certificate-error"
      else if proofSexps.isEmpty then "no-certificate"
      else "malformed-certificate"

/-- The replay gap a fallback covered, for the profile record: rule and reason, without
the certificate term. -/
private def replayGapNote (failure? : Option Replay.ReplayFailure) : String :=
  match failure? with
  | none => ""
  | some failure =>
    let rule := match failure.rule with
      | some rule => s!" rule `{rule}`:"
      | none => ""
    s!"; replay gap:{rule} {failure.detail.take 160}"

/-- Try to close `goal` by replaying the solver's proof certificate
(`Crush/Solver/Alethe/Replay.lean`).

The certificate refutes the *negated* goal, so the shape is a proof by contradiction:
`Classical.byContradiction` turns `G` into `¬G ⊢ False`, the fresh `¬G` hypothesis is bound
to the certificate's assumption for the negated goal (the thing being refuted, so it has no
Lean proof of its own), and replay produces the `False`.

Returns a structured decline, leaving `goal` untouched, whenever anything is missing or a
step cannot be replayed, so the caller can report it or use the finisher ladder. -/
def tryProofReplay (goal : MVarId) (cfg : Config) (st : TranslateState)
    (proofSexps : Array SMT.Sexp)
    (snapshot? : Option KernelCheckSnapshot := none) : TacticM ProofReplayAttempt := do
  if cfg.reconstruct == .core then return .declined none
  if proofSexps.isEmpty then return .declined none
  let format := cfg.reconstruct.format
  let proof ← match format with
    | .alethe =>
      let some proof := Alethe.parseProofSexps proofSexps | return .declined none
      pure proof
    | .cpc =>
      match CPC.parseProofSexps proofSexps with
      | .error detail => return .declined (some { kind := .malformedCertificate, detail })
      | .ok proof => pure (CPC.withFactAliases proof st.commands)
  let certificate : ReplayCertificateStats :=
    if cfg.profile && cfg.profileMachine then
      let (assumes, steps, anchors) := proof.stats
      { commands := proof.commands.size, assumes, steps, anchors }
    else
      { commands := 0, assumes := 0, steps := 0, anchors := 0 }
  if ← isTracingEnabledFor `crush.result then
    let features := proof.features
    trace[crush.result] "{format} certificate features: operators={features.operators}, \
      indexed={features.indexedOperators}, sorts={features.sorts}, rules={features.rules}"
  goal.withContext do
    let saved ← saveState
    let snapshot ← snapshot?.getDM KernelCheckSnapshot.capture
    -- `byContradiction` gives us `¬G` as a hypothesis and `False` as the goal.
    let goalType ← instantiateMVars (← goal.getType)
    let negGoal ← mkAppM ``Not #[goalType]
    let decline (failure : Replay.ReplayFailure) : TacticM ProofReplayAttempt := do
      trace[crush.result] "{format} replay: declined ({failure.toMessageData})"
      restoreState saved
      return .declined (some failure)
    -- With a fallback after replay, replay and the kernel check of its proof together get
    -- three quarters of the heartbeats left.
    let budgeted (action : TacticM ProofReplayAttempt) :=
      if !cfg.reconstructFallback then action else withReplayHeartbeats action
    budgeted do
    let replayed : Except Replay.ReplayFailure Expr ← tryCatchRuntimeEx (do
      withLocalDeclD `hneg negGoal fun hneg => do
        -- Map each `crush_fact_<n>` assumption to a Lean proof: a real hypothesis for an
        -- asserted fact, and the freshly-introduced `¬G` for the negated goal.
        let mut facts : Std.HashMap String Expr := {}
        for src in st.facts do
          let name := s!"{factNamePrefix}{src.id}"
          match src.proof with
          | some p =>
            facts := facts.insert name p
          | none =>
            let proof := src.negationTransform.map (fun transform => mkApp transform hneg)
              |>.getD hneg
            facts := facts.insert name proof
        match ← Replay.replay proof proofSexps facts st.nameToExpr st.encodingEvidence format with
        | .ok falseProof => return .ok (← mkLambdaFVars #[hneg] falseProof)
        | .error failure => return .error failure
    ) fun e => do
      let detail ← (← addMessageContext e.toMessageData).toString
      pure (.error {
        kind := .replayException
        detail } : Except Replay.ReplayFailure Expr)
    match replayed with
    | .error failure => decline failure
    | .ok lam =>
      tryCatchRuntimeEx (do
        -- Assemble `byContradiction (fun hneg => falseProof)` and hand it to the kernel.
        let pf ← mkAppOptM ``Classical.byContradiction #[some goalType, some lam]
        goal.assign (← kernelCheckProof snapshot goalType pf)
        return .success certificate
      ) fun e => do
        -- Running out of heartbeats is not the kernel refusing the proof.
        let kind := if e.isRuntime then .replayException else .kernelReject
        let detail ← (← addMessageContext e.toMessageData).toString
        decline { kind, detail := s!"final validation: {detail}" }

/-- Whether a fact multiplies, divides or reduces two non-literal integers. -/
private def hasNonlinearArith (facts : Array Fact) : MetaM Bool := do
  let literal (e : Expr) : Bool :=
    e.nat?.isSome || e.int?.isSome || e.isAppOfArity ``OfNat.ofNat 3
  let nonlinear (e : Expr) : Bool :=
    (e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``HDiv.hDiv 6 ||
      e.isAppOfArity ``HMod.hMod 6) &&
    !literal e.appFn!.appArg!.consumeMData && !literal e.appArg!.consumeMData
  for fact in facts do
    if ((← instantiateMVars fact.prop).find? nonlinear).isSome then return true
  return false

/-- Close a goal that is already one of the selected facts.

Only the collected facts are checked. Every visible hypothesis is among them (a
hypothesis the user cleared is no longer visible). This runs before
translation because quantified nonlinear assumptions can otherwise make an identity query
expensive for SMT despite the Lean proof being a single local constant. -/
private def closeFromSelectedFacts (snapshot : KernelCheckSnapshot)
    (goal : MVarId) (facts : Array Fact) : TacticM Bool :=
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    for fact in facts do
      let some proof := fact.proof | continue
      let saved ← saveState
      let closed ← tryCatchRuntimeEx (do
        let proof ← instantiateMVars proof
        if ← isDefEqGuarded (← inferType proof) target then
          let proof ← instantiateMVars proof
          goal.assign (← kernelCheckProof snapshot target proof)
          return true
        restoreState saved
        return false
      ) fun _ => do
        restoreState saved
        return false
      if closed then return true
    return false

/-- Preserve every dependency of the actual SMT query in the trusted proof term.

The negated goal has no proof, but its normalization bridge can depend on selected
equations, so retain that bridge as well. Using every asserted fact also works
when the backend returns no unsat core. A balanced conjunction avoids linear
proof depth for large contexts; no dependency is hidden behind a reducible let. -/
private def trustedProof (goalType : Expr) (st : TranslateState) : MetaM Expr := do
  let mut seen : Std.HashSet Expr := {}
  let mut dependencies : Array (Expr × Expr) := #[]
  let mut candidates := st.encodingEvidence
  for fact in st.facts do
    if let some proof := fact.proof then
      let some prop := fact.prop
        | throwError "crush: asserted proof has no recorded proposition"
      candidates := candidates.push (mkExpectedPropHint proof prop)
    for candidate in #[fact.negationTransform, fact.reconstructionProof, fact.instanceOf] do
      let some proof := candidate | continue
      candidates := candidates.push proof
  for proof in candidates do
    let proof ← instantiateMVars proof
    if proof.hasExprMVar then
      throwError "crush: trusted dependency contains unresolved metavariables"
    checkDependencyLevelParams st.levelParams "a trusted dependency" proof
    if proof.hasLevelMVar then
      checkDependencyUniverses proof
    if seen.contains proof then continue
    seen := seen.insert proof
    dependencies := dependencies.push (← inferType proof, proof)
  if dependencies.isEmpty then
    dependencies := #[(mkConst ``True, mkConst ``True.intro)]
  while dependencies.size > 1 do
    let mut combined : Array (Expr × Expr) := #[]
    for i in [:((dependencies.size + 1) / 2)] do
      let (leftType, leftProof) := dependencies[2 * i]!
      if let some (rightType, rightProof) := dependencies[2 * i + 1]? then
        combined := combined.push
          (mkApp2 (mkConst ``And) leftType rightType,
           mkApp4 (mkConst ``And.intro) leftType rightType leftProof rightProof)
      else
        combined := combined.push (leftType, leftProof)
    dependencies := combined
  let (dependencyType, dependencyProof) := dependencies[0]!
  return mkApp3 (mkConst ``crushSorryWith) goalType dependencyType dependencyProof

/-- Universe parameters a trusted dependency may mention: the enclosing declaration's
(`Term.getLevelNames`), plus any that occur in the goal or its local context, so a
caller outside the declaration's elaboration scope is not rejected. -/
private def callerLevelParams (goal : MVarId) : TacticM (List Name) := goal.withContext do
  let mut used : CollectLevelParams.State := {}
  used := collectLevelParams used (← instantiateMVars (← goal.getType))
  for decl in ← getLCtx do
    used := collectLevelParams used (← instantiateMVars decl.type)
    if let some value := decl.value? then
      used := collectLevelParams used (← instantiateMVars value)
  let mut names ← Term.getLevelNames
  for param in used.params do
    unless names.contains param do
      names := names ++ [param]
  return names

/-- The quantified fallback query is skipped when less of `crush.timeout` remains (in
milliseconds). -/
def fallbackFloorMs : Nat := 1000

/-- How `runCrush` closed its goal, for the excluded-lemma warning. -/
private def closedByKernel (method : String) : String := s!"{method} (kernel-checked)"
private def closedByTrust : String := "trusted (`Crush.crushSorry`)"

/-- The core driver. Returns how the goal was closed, or `none` when it was left open
(`crush.backend "none"`). -/
private def runCrushCore (goal : MVarId) (cfg : Config) (hints : Hints)
    (reconstructionHints : Array (Expr × String))
    (reconstructionFinisher? : Option (TSyntax `tactic))
    (snapshot : KernelCheckSnapshot) : TacticM (Option String) :=
  withOptions (fun options => options
    |>.setBool `crush.reconstruct.trustBvDecide cfg.trustBvDecide
    |>.setBool `crush.reconstruct.trustNativeDecide cfg.trustNativeDecide) <|
  goal.withContext do
  cfg.validate
  let snapshot := snapshot.withConfig cfg
  if cfg.trust == .reconstruct && cfg.backend != .none then
    checkReconstructionGoalAxioms (← goal.getType)
  -- Without fallback, a certificate must be replayed: skip early closure so replay is tested.
  let forceReplay := cfg.trust != .trust && cfg.reconstruct != .core &&
    !cfg.reconstructFallback
  -- `crush.reconstruct` is not consulted under trust, and backend `none` runs no solver.
  if cfg.trust != .trust && (cfg.reconstruct == .alethe || cfg.reconstruct == .cpc) &&
      cfg.backend != .cvc5 && cfg.backend != .none then
    throwError "crush: `crush.reconstruct {cfg.reconstruct}` requires the cvc5 backend, but \
                `crush.backend` is `{cfg.backend}`"
  -- Native mode requires cvc5 for execution; other solvers use defunctionalization.
  -- Backend none may still emit a native script.
  let cfg ←
    if cfg.hoMode == .native && !nativeSupported cfg.backend then do
      logWarning m!"crush: `crush.ho.mode native` requires a higher-order capable \
                    backend (cvc5); `{cfg.backend}` is first-order only. Falling \
                    back to `defunctionalize`."
      pure { cfg with hoMode := .defunctionalize }
    else pure cfg
  -- Retain completed phase timings when later work declines.
  let prof ← Profiler.Session.start cfg.profile
  let profileContext? ←
    if cfg.profile then some <$> captureRunProfileContext goal else pure none
  let premiseMax :=
    if cfg.premises && hints.allowPremiseSelection && !hints.only then cfg.premiseMax else 0
  let collected ←
    prof.time "collect" (collectFactsWithRewrite goal hints cfg.autoUnfold premiseMax)
  trace[crush] "selected {collected.selectedPremises} library premise(s)"
  -- `backend = none` is an emission/debugging mode, so it must still produce the script
  -- even when Lean can close the goal without consulting a solver.
  -- Automatic facts serve the SMT query; the pre-SMT passes keep to requested ones.
  let requestedFacts := collected.facts.filter (!·.optional)
  if cfg.backend != .none && !forceReplay then
    if ← closeFromSelectedFacts snapshot goal collected.facts then
      trace[crush.result] "goal is one of the selected facts; skipped SMT"
      reportRunProfile cfg prof profileContext? "selected-fact" "not-attempted"
        "closed from a selected Lean fact"
      return some (closedByKernel "a selected fact")
    -- Keep pre-solver search settings independent of the discharge trust policy.
    let saved ← saveState
    let preLimit := cfg.preHeartbeats * 1000
    let preStart ← IO.getNumHeartbeats
    let closed ← prof.time "pre-reconstruct" <| tryCatchRuntimeEx
      (withHeartbeatLimit preLimit <|
        tryPreReconstruct goal requestedFacts (selectedRuleSearch := cfg.preRuleSearch)
          (snapshot? := some snapshot))
      fun e => do
        trace[crush.reconstruct] "pre-SMT reconstruction declined: {e.toMessageData}"
        restoreState saved
        return false
    -- The pass's stages catch the limit themselves, so it is detected here.
    if !closed && preLimit != 0 && (← IO.getNumHeartbeats) - preStart ≥ preLimit then
      trace[crush.reconstruct] "pre-SMT reconstruction reached its heartbeat limit \
        (`crush.preReconstruct.heartbeats` = {cfg.preHeartbeats}); declined"
    if closed then
      trace[crush.result] "pre-translation checked proof succeeded; skipped SMT"
      reportRunProfile cfg prof profileContext? "pre-reconstructed" "not-attempted"
        "closed before SMT translation"
      return some (closedByKernel "pre-SMT reconstruction")
  -- Probe: translate once to learn which constants stay uninterpreted, then add their
  -- equations (`automaticEquationFacts`). A head with a lowering or handler never
  -- appears, so only meaning the solver would otherwise lack is added.
  let collected ←
    if cfg.autoUnfold && !hints.only && cfg.backend != .none then do
      -- The added facts are optional: an error or a runtime limit here leaves them out.
      let saved ← saveState
      let automatic? ← tryCatchRuntimeEx (do
          let (_, probeSt) ← prof.time "probe"
            (buildScript cfg collected.facts (levelParams := some (← callerLevelParams goal)))
          let heads := probeSt.uninterpretedHeads.toArray
          if heads.isEmpty then return none
          return some (← automaticEquationFacts heads collected.facts hints.excludedConstants))
        fun e => do
          trace[crush] "automatic equations skipped: {e.toMessageData}"
          saved.restore
          return none
      match automatic? with
      | none => pure collected
      | some (autoFacts, rewrites) =>
        let (goalFacts, others) := collected.facts.partition (·.negated)
        pure { collected with
          facts := others ++ autoFacts ++ goalFacts
          rewriteLemmas := collected.rewriteLemmas ++ rewrites }
    else pure collected
  let normalized ←
    prof.time "normalize"
      (normalizeFacts collected.facts collected.rewriteLemmas hints.excludedConstants)
  trace[crush] "normalized {normalized.rewritten} fact(s) with \
                {collected.rewriteLemmas.size} selected equation lemma(s)"
  let facts := normalized.facts
  -- Specialize facts so their SMT symbols match the query's concrete instantiations.
  let mono ← prof.time "monomorphize" (monomorphizeFacts cfg facts)
  let facts := mono.facts
  trace[crush.mono] "generated {mono.generated} instance(s); \
                     dropped: {mono.dropped}; rejected: {mono.rejected}; \
                     exhausted: {mono.exhausted}"
  -- Report completeness losses from monomorphization bounds.
  if mono.exhausted then
    logWarning m!"crush: monomorphization hit its bound after {mono.generated} \
                  instance(s) (`crush.mono.fuel` = {cfg.monoFuel}, \
                  `crush.mono.rounds` = {cfg.monoRounds}); the fact set may be \
                  incomplete. Raise the bound if the goal is not provable."
  -- A proof/proposition mismatch is an internal specialization error;
  -- report it rather than silently omitting the failed instance.
  unless mono.rejected.isEmpty do
    logWarning m!"crush: monomorphization produced {mono.rejected.size} \
                  instance(s) that failed certification and were dropped \
                  ({mono.rejected}); this indicates an internal bug in the \
                  monomorphizer. The affected facts were not asserted."
  let instantiated ←
    prof.time "instantiate"
      (instantiateGroundFacts cfg facts (hints.excludedConstants.toArray))
  -- Deferred (library) facts, with their instances, wait for a last query.
  let deferredFacts := instantiated.facts.filter (·.deferred)
  let fullFacts := instantiated.facts.filter (!·.deferred)
  trace[crush.inst] "generated {instantiated.generated} ground instance(s); \
                     exhausted: {instantiated.exhausted}"
  if instantiated.exhausted then
    logWarning m!"crush: ground instantiation hit its bound after \
                  {instantiated.generated} instance(s) (`crush.inst.fuel` = \
                  {cfg.instFuel}, `crush.inst.rounds` = {cfg.instRounds}); \
                  raise the bound if an explicit lemma is not being instantiated."
  -- Try the soundly weakened ground-only query first. `unsat` is conclusive;
  -- every other verdict retries with the complete quantified fact set.
  let reducedFacts :=
    if cfg.backend == .none then none
    else instantiated.groundFacts.map (·.filter (!·.deferred))
  let firstFacts := reducedFacts.getD fullFacts
  let staged := reducedFacts.isSome
  let levelParams ← callerLevelParams goal
  let (firstScript, firstSt) ←
    prof.time "translate" (buildScript cfg firstFacts (levelParams := some levelParams))
  let mut script := firstScript
  let mut st := firstSt
  -- The facts and configuration behind `script`, to re-translate its core.
  let mut scriptFacts := firstFacts
  let mut scriptCfg := cfg
  -- Proof production slows cvc5 several-fold, so solving queries ask for a verdict and a
  -- core only; the certificate is requested afterwards for the core (see below).
  let certify := cfg.trust != .trust && cfg.backend == .cvc5 && cfg.reconstruct != .core
  let solving (c : Config) : Config := { c with solveOnly := certify }
  if cfg.traceScript then
    logInfo m!"crush SMT script:{indentD (scriptToString script)}"
  trace[crush.script] "{scriptToString script}"
  if cfg.backend == .none then
    Solver.maybeSave cfg script
    logInfo m!"crush: backend is `none`; emitted {script.size} commands, no solver run."
    reportRunProfile cfg prof profileContext? "script-emitted" "not-attempted"
      "backend disabled"
    return none
  -- Saved before the run, so a query that throws still leaves its script on disk.
  Solver.maybeSave cfg script
  -- `crush.timeout` is a per-call limit: both queries are killed at one deadline. The
  -- weakened query gets at most half of it, so a stall there leaves the fallback time.
  -- Whole seconds, as z3's `-T` takes them.
  let budget ← Solver.QueryBudget.start cfg
  -- With nonlinear arithmetic, first try it uninterpreted: a sound weakening that often
  -- matches the terms where the nonlinear engine diverges. It gets a third of the time.
  let mut nonlinearResult? := none
  if ← hasNonlinearArith fullFacts then
    let cfgNL := { cfg with abstractNonlinear := true }
    let (nlScript, nlSt) ← prof.time "translate-nonlinear"
      (buildScript cfgNL fullFacts (levelParams := some levelParams))
    let nlResult ← prof.time "solve-nonlinear"
      (Solver.runQuery (solving cfgNL) nlScript (some budget)
        (limitMs? := some (max 1 (cfg.timeout / 3) * 1000)) (getModel := false))
    if let .unsat .. := nlResult then
      trace[crush.result] "the query with nonlinear arithmetic uninterpreted is unsatisfiable"
      script := nlScript
      st := nlSt
      scriptFacts := fullFacts
      scriptCfg := cfgNL
      nonlinearResult? := some nlResult
  -- With library facts pending, the other queries leave two fifths of the time for them.
  let reserveMs := if deferredFacts.isEmpty then 0 else cfg.timeout * 1000 * 2 / 5
  let mainMs := cfg.timeout * 1000 - reserveMs
  -- Without instances the weakened query only drops facts: it is quick or it fails.
  let weakenedShare := if instantiated.generated == 0 then 5 else 2
  let firstLimit :=
    if staged then some (max 1000 (mainMs / weakenedShare))
    else if reserveMs > 0 then some (max 1000 mainMs) else none
  -- A model of the weakened query is never reported, so it needs only a verdict.
  let solveFirst : TacticM Solver.Result := prof.time "solve" <|
    Solver.runQuery (solving cfg) script (some budget) (limitMs? := firstLimit)
      (getModel := !staged)
  let firstResult ← match nonlinearResult? with
    | some result => pure result
    | none => solveFirst
  let mut result := firstResult
  if staged && nonlinearResult?.isNone then
    match result with
    | .unsat .. =>
      trace[crush.result] "ground-instance query was unsatisfiable; skipped quantified fallback"
    | .sat .. | .unknown .. =>
      let msLeft? ← budget.solverMsLeft
      if msLeft?.any (· < fallbackFloorMs) then
        let msLeft := msLeft?.getD 0
        trace[crush.result] "ground-instance query did not close the goal, and only \
          {msLeft} ms of `crush.timeout` remain; skipped quantified fallback"
        if let .sat _ rejected := result then
          let note := if rejected.isEmpty then "" else s!"; {rejected}"
          result := .unknown s!"timeout: the ground-instance query was satisfiable, and \
            only {msLeft} ms remained for the quantified query{note}"
      else
        trace[crush.result] "ground-instance query did not close the goal; retrying with \
                             retained quantified templates"
        let (fallbackScript, fallbackSt) ←
          prof.time "translate-fallback"
            (buildScript cfg fullFacts (levelParams := some levelParams))
        script := fallbackScript
        st := fallbackSt
        scriptFacts := fullFacts
        if cfg.traceScript then
          logInfo m!"crush SMT fallback script:{indentD (scriptToString script)}"
        trace[crush.script] "{scriptToString script}"
        Solver.maybeSave cfg script
        let fallbackLimit := (← budget.solverMsLeft).map fun left => max 1000 (left - reserveMs)
        let fallbackResult ←
          prof.time "solve-fallback"
            (Solver.runQuery (solving cfg) script (some budget)
              (limitMs? := if reserveMs > 0 then fallbackLimit else none))
        result := fallbackResult
  -- Library facts last, with the remaining time; only an `unsat` replaces the result.
  if !deferredFacts.isEmpty && !(result matches .unsat ..) then
    let msLeft? ← budget.solverMsLeft
    if msLeft?.all (· ≥ fallbackFloorMs) then
      trace[crush.result] "retrying with {deferredFacts.size} automatic equation(s)"
      let (libraryScript, librarySt) ← prof.time "translate-library"
        (buildScript cfg (fullFacts ++ deferredFacts) (levelParams := some levelParams))
      Solver.maybeSave cfg libraryScript
      let libraryResult ← prof.time "solve-library"
        (Solver.runQuery (solving cfg) libraryScript (some budget))
      if libraryResult matches .unsat .. then
        script := libraryScript
        st := librarySt
        scriptFacts := fullFacts ++ deferredFacts
        result := libraryResult
  match result with
  | .unsat coreSexp proofSexps complete =>
    -- Without a core (not requested, unsupported, or cut off by the deadline),
    -- reconstruction uses every asserted fact.
    let coreIds :=
      if coreSexp.isSome then unsatCoreFactIds coreSexp
      else st.facts.map (·.id)
    if coreSexp.isSome then
      trace[crush.result] "unsat; core facts: {coreIds}"
    else
      trace[crush.result] "unsat; no unsat core, so every asserted fact is used"
    match cfg.trust with
    | .trust =>
      let goalType ← goal.getType
      goal.assign (← trustedProof goalType st)
      reportRunProfile cfg prof profileContext? "verified" "not-requested"
        "solver returned unsat; closed under the trust policy"
      return some closedByTrust
    | .reconstruct | .reconstructOrTrust =>
      -- Certify the core: re-translate the core facts and the negated goal, and ask for
      -- a certificate of that smaller query. Without one, replay declines and the core
      -- of the solving query still guides reconstruction.
      -- `coreUnproved`: the query on the core did not return `unsat`, so it has no certificate.
      let (certSt, coreIds, proofSexps, complete, certScript, coreUnproved) ← do
        if !certify || coreSexp.isNone then
          pure (st, coreIds, proofSexps, complete, script, false)
        else
          let coreDescrs : Std.HashSet String := coreIds.foldl (init := {}) fun acc id =>
            match st.facts[id]? with
            | some src => acc.insert src.descr
            | none => acc
          let coreFacts := scriptFacts.filter fun f => f.negated || coreDescrs.contains f.descr
          -- A solver call of its own, with a fresh `crush.timeout`: a certificate cut off
          -- by the solving queries' deadline cannot be replayed.
          do
            let (coreScript, coreSt) ← prof.time "translate-certificate"
              (buildScript scriptCfg coreFacts (levelParams := some levelParams))
            Solver.maybeSave cfg coreScript
            match ← prof.time "solve-certificate"
                (Solver.runQuery scriptCfg coreScript none (getModel := false)) with
            | .unsat certCore certProof certComplete =>
              trace[crush.result] "certified the core of {coreFacts.size} fact(s)"
              let certIds :=
                if certCore.isSome then unsatCoreFactIds certCore else coreSt.facts.map (·.id)
              pure (coreSt, certIds, certProof, certComplete, coreScript, false)
            | _ =>
              trace[crush.result] "the core query did not return `unsat`; no certificate"
              pure (st, coreIds, #[], false, script, true)
      st := certSt
      script := certScript
      let coreProofs := coreHypotheses st coreIds
      let mut reconstructionProofs := coreProofs
      for (proof, _) in reconstructionHints do
        unless reconstructionProofs.contains proof do
          reconstructionProofs := reconstructionProofs.push proof
      trace[crush.result] "reconstructing from core: {coreDescriptions st coreIds}"
      -- Replay certificates before core reconstruction unless core-only mode is requested.
      let replayAttempt ← prof.time "replay" (tryProofReplay goal cfg st proofSexps (snapshot? := some snapshot))
      if let .success certificate := replayAttempt then
        trace[crush.result] "proof replay succeeded; no axiom used"
        reportRunProfile cfg prof profileContext? s!"{cfg.reconstruct.format}-reconstructed" "success"
          s!"{cfg.reconstruct.format.displayName} certificate replay succeeded"
          (replayProfileMetrics cfg certificate proofSexps)
        return some (closedByKernel s!"{cfg.reconstruct.format.displayName} replay")
      let replayFailure? :=
        match replayAttempt with
        | .success _ => none
        | .declined failure => failure
      let replayLabel := replayDeclineLabel cfg proofSexps replayFailure?
      -- Without fallback, another finisher must not mask a replay failure.
      if cfg.reconstruct != .core && !cfg.reconstructFallback then
        let name := cfg.reconstruct.format.displayName
        let article := if cfg.reconstruct.format == .alethe then "an" else "a"
        let detail : MessageData :=
          if let some reason := Replay.proofError? proofSexps then
            m!"cvc5 did not emit {article} {name} certificate: {reason}"
          else if coreUnproved then
            m!"the query on the unsat core did not return `unsat`, so cvc5 gave no {name} \
              certificate"
          else if proofSexps.isEmpty && !complete then
            m!"cvc5 reported `unsat`, but the call's deadline passed while it was printing \
              the {name} certificate; increase `crush.timeout`"
          else if proofSexps.isEmpty then
            m!"cvc5 did not return {article} {name} certificate"
          else if let some failure := replayFailure? then
            m!"{name} replay failed with {failure.toMessageData}"
          else
            m!"the {name} certificate could not be parsed"
        reportRunProfile cfg prof profileContext? "reconstruction-failed"
          replayLabel (← detail.toString)
        throwError m!"crush: {detail}. Set `crush.reconstruct.fallback` to true \
          to try checked core-guided reconstruction."
      let ok ←
        prof.time "reconstruct"
          (tryReconstruct goal reconstructionProofs (← finisherTactics)
            reconstructionFinisher? (snapshot? := some snapshot))
      -- `auto` ends with Alethe: cvc5 prints one format per run, so ask again for the same
      -- query. Its replay gets the remaining heartbeats, as nothing checked follows it.
      if !ok && cfg.reconstruct == .auto && cfg.backend == .cvc5 then
        do
          let aletheCfg := { cfg with reconstruct := .alethe, reconstructFallback := false }
          -- Like the CPC certificate, a solver call of its own on the core query.
          let aletheResult ← prof.time "solve-alethe"
            (Solver.runQuery aletheCfg script none)
          if let .unsat _ aletheSexps _ := aletheResult then
            let attempt ← prof.time "replay-alethe"
              (tryProofReplay goal aletheCfg st aletheSexps (snapshot? := some snapshot))
            if let .success certificate := attempt then
              trace[crush.result] "Alethe replay succeeded after CPC and core reconstruction"
              reportRunProfile cfg prof profileContext? "alethe-reconstructed" replayLabel
                "Alethe certificate replay succeeded after CPC and core reconstruction"
                (replayProfileMetrics cfg certificate aletheSexps)
              return some (closedByKernel "Alethe replay")
      if ok then
        trace[crush.result] "reconstruction succeeded; no axiom used"
        reportRunProfile cfg prof profileContext? "core-reconstructed" replayLabel
          ("core-directed reconstruction succeeded" ++ replayGapNote replayFailure?)
        return some (closedByKernel "core reconstruction")
      else if cfg.trust == .reconstructOrTrust then
        if let some diagnostic ← snapshot.axiomFailure? then
          logWarning m!"crush: solver reported `unsat`, but checked reconstruction \
                        rejected a proof: {diagnostic}; \
                        closing with the `crushSorry` axiom (trusting the solver). \
                        Set `crush.trust` to `reconstruct` to make this an error."
        else
          logWarning m!"crush: solver reported `unsat`, but no finishing tactic could \
                      replay it from the {coreProofs.size} core \
                      hypothes{if coreProofs.size == 1 then "is" else "es"} and \
                      {reconstructionHints.size} reconstruction \
                      hint{if reconstructionHints.size == 1 then "" else "s"}; \
                      closing with the `crushSorry` axiom (trusting the solver). \
                      Set `crush.trust` to `reconstruct` to make this an error."
        let goalType ← goal.getType
        goal.assign (← trustedProof goalType st)
        reportRunProfile cfg prof profileContext? "trusted-fallback" replayLabel
          "core-directed reconstruction failed; closed under the trust policy"
        return some closedByTrust
      else
        if let some diagnostic ← snapshot.axiomFailure? then
          reportRunProfile cfg prof profileContext? "reconstruction-failed" replayLabel
            (← diagnostic.toString)
          throwError "crush: solver reported `unsat`, but checked reconstruction \
                      rejected a proof: {diagnostic}"
        let details ← reconstructionFailureDetails
          goal st coreIds reconstructionProofs reconstructionHints
        reportRunProfile cfg prof profileContext? "reconstruction-failed" replayLabel
          ("core-directed reconstruction did not close the goal" ++
            replayGapNote replayFailure?)
        throwError m!"crush: solver reported `unsat`, but reconstruction failed — no \
                      finishing tactic could replay it from the core \
                      ({coreDescriptions st coreIds}).\n{details}\n\
                      Add reconstruction-only facts \
                      with `crush ... with [lemma, h]`, or provide a checked finisher \
                      with `crush ... using (simp_all [definitions]; omega)`. Enable \
                      `trace.crush.reconstruct` for failed proof-search steps, or set \
                      `crush.trust` to \"reconstructOrTrust\" to accept the solver's \
                      verdict anyway."
  | .sat modelText diagnostics =>
    -- The verdict is about the encoding, which is incomplete in places, so the message
    -- reports a model rather than claiming the Lean goal is false.
    reportRunProfile cfg prof profileContext? "sat" "not-attempted"
      "solver returned sat"
    -- A refused command weakens the query, so the model covers only the accepted fragment.
    let rejected :=
      if diagnostics.isEmpty then m!"" else
        m!"\nThe solver refused part of the query, so the model covers only what it \
           accepted — usually an emitted operator this backend or this version of it does \
           not support: {diagnostics}"
    throwError m!"crush: could not prove the goal — the solver found a \
                  {← formatCounterexample modelText st}\n\
                  The encoding is incomplete, so a model does not necessarily \
                  describe a Lean counterexample.{rejected}"
  | .unknown reason =>
    let reason := if reason.isEmpty then "no reason given" else reason
    reportRunProfile cfg prof profileContext? "unknown" "not-attempted" reason
    throwError m!"crush: solver returned `unknown` ({reason}). \
                  Try increasing `crush.timeout` or adding hypotheses."

/-- The constants of `proof`, following declarations generated after `snapshot`
(auxiliary lemmas created while building the proof). -/
private def proofConstants (proof : Expr) (snapshot? : Option KernelCheckSnapshot) :
    MetaM (Std.HashSet Name) := do
  let env ← getEnv
  let mut seen : Std.HashSet Name := {}
  let mut work := proof.getUsedConstants
  while !work.isEmpty do
    let name := work.back!
    work := work.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some snapshot := snapshot? | continue
    if snapshot.contains name then continue
    let some info := env.find? name | continue
    work := work ++ info.type.getUsedConstants
    if let some value := info.value? (allowOpaque := true) then
      work := work ++ value.getUsedConstants
  return seen

/-- One line describing an excluded constant: its kind and the axioms it depends on. -/
private def describeExcludedConstant (name : Name) : MetaM MessageData := do
  let info ← getConstInfo name
  let kind := match info with
    | .axiomInfo _ => "an axiom"
    | .thmInfo _ => "a theorem"
    | .defnInfo _ => "a definition"
    | .opaqueInfo _ => "an opaque definition"
    | _ => "a declaration"
  if info matches .axiomInfo _ then return m!"`{name}`: {kind}"
  let axioms := (← collectAxioms name).qsort Name.lt
  if axioms.isEmpty then return m!"`{name}`: {kind}; depends on no axioms"
  let axioms := axioms.toList.map fun axiomName => m!"`{axiomName}`"
  return m!"`{name}`: {kind}; depends on {MessageData.joinSep axioms ", "}"

/-- Warn when a finished proof uses a constant that the hint list excluded with `-name`.

crush removes such constants from everything it collects itself, but it cannot hide
them from Lean code it runs without assembling it: instance synthesis, simprocs, and
reconstruction tactics. `closedBy` says how the goal was closed. The kernel unfolding a
definition by definitional reduction leaves no constant, so this check cannot see it. -/
def warnExcludedUses (proof : Expr) (excluded : Array ExcludedHint) (closedBy : String)
    (snapshot? : Option KernelCheckSnapshot := none) : MetaM Unit := do
  if excluded.isEmpty then return
  let used ← proofConstants (← instantiateMVars proof) snapshot?
  for entry in excluded do
    for name in entry.watched do
      unless used.contains name do continue
      let source :=
        if entry.isDefinition then m!" (`-{entry.name}`)" else m!""
      logWarning m!"crush: the proof uses `{name}`, which the hint list excludes{source}.\
        \n  closed by: {closedBy}\n  {← describeExcludedConstant name}"

/-- An equation between functions holds when they agree at every argument. The solver then
refutes an equation between applications; for one between function values it would have
to instantiate an extensionality axiom. Only a type that reads as an arrow is opened. -/
private partial def openFunctionEquation (goal : MVarId) : MetaM MVarId := goal.withContext do
  let some (type, _, _) := (← whnfR (← instantiateMVars (← goal.getType))).eq? | return goal
  unless (← whnfR type).isArrow do return goal
  let some [pointwise] ← observing? (goal.apply (← mkConstWithFreshMVarLevels ``funext))
    | return goal
  let (_, opened) ← pointwise.intro1
  openFunctionEquation opened

/-- The core driver, given a resolved goal, config, and collected hints. -/
def runCrush (goal : MVarId) (cfg : Config) (hints : Hints := {})
    (reconstructionHints : Array (Expr × String) := #[])
    (reconstructionFinisher? : Option (TSyntax `tactic) := none)
    (snapshot? : Option KernelCheckSnapshot := none) : TacticM Unit := do
  let snapshot ← snapshot?.getDM KernelCheckSnapshot.capture
  -- Backend `none` leaves the goal open, so it keeps the goal as written.
  let goal ← if cfg.backend == .none then pure goal else openFunctionEquation goal
  let some closedBy ← runCrushCore goal cfg hints reconstructionHints
      reconstructionFinisher? snapshot | return
  unless hints.excluded.isEmpty do
    warnExcludedUses (mkMVar goal) hints.excluded closedBy (some snapshot)

/-! ## Tactic syntax and the hint grammar

```
crush only? [h₁, …, foo, f, -bar, *] u[f₁, …] d[g₁, …] with [r₁, …] using <tactic>
```

Hint lists follow `grind`: every form uses all local facts, and a list only adds.
A listed lemma `foo` is asserted with eager instantiation, as is a listed local
hypothesis; a definition name `f` adds its equations, as `u[f]` does. `*` gives every
local hypothesis eager instantiation. `only` drops automatically collected lemmas
(`@[crush_unfold]`/`@[crush_defeq]` equations, `@[reducible]` rewrites, premise
selection), and `-bar` removes one global constant from them; a warning reports a
finished proof that still uses it. Use `clear h` to hide a hypothesis. `u[...]` adds
equation lemmas and `d[...]` adds unfold equations. `with [...]` supplies
reconstruction-only proofs, and `using` tries a finisher in the isolated
reconstruction context before kernel validation.
-/

/-- `-foo` removes the global constant `foo` from automatically collected lemmas. -/
syntax crushHintErase := "-" ident
syntax crushHintElem := crushHintErase <|> term <|> "*"
syntax crushHints := ("[" crushHintElem,* "]")?
syntax crushUnfolds := "u[" ident,* "]"
syntax crushDefeqs := "d[" ident,* "]"
syntax crushUOrD := crushUnfolds <|> crushDefeqs
syntax crushReconstructionHints := "with" "[" term,* "]"
syntax crushReconstructionFinisher := "using" tacticSeq

/-- `crush` tactic. See the module comment for the hint grammar. -/
syntax (name := crushTac) "crush" (&" only")? crushHints (ppSpace crushUOrD)*
  (ppSpace crushReconstructionHints)? (ppSpace crushReconstructionFinisher)? : tactic

/-- Resolve an `ident` hint to the constant name it names, erroring helpfully. -/
private def resolveHintConst (i : TSyntax `ident) : TacticM Name := do
  match ← Term.resolveId? i with
  | some (.const n _) => return n
  | some e =>
    match e.getAppFn with
    | .const n _ => return n
    | _ => throwError "crush: `{i}` does not name a constant to unfold."
  | none => throwError "crush: unknown identifier `{i}`."

/-- Gather the equation-lemma names requested by all `u[…]`/`d[…]` groups. `u[f]`
adds `f`'s full equation set; `d[f]` adds its single unfold equation. Also returns the
constants named. -/
private def parseUOrDs (stxs : Array (TSyntax ``crushUOrD)) :
    TacticM (Array Name × Array Name) := do
  let mut names : Array Name := #[]
  let mut named : Array Name := #[]
  for stx in stxs do
    match stx with
    | `(crushUOrD| u[ $[$is],* ]) =>
      for i in is do
        let n ← resolveHintConst i
        named := named.push n
        let eqns ← eqnLemmasFor n .unfold
        if eqns.isEmpty then throwError "crush: `{n}` has no equational lemmas to unfold."
        names := names ++ eqns
    | `(crushUOrD| d[ $[$is],* ]) =>
      for i in is do
        let n ← resolveHintConst i
        named := named.push n
        let eqns ← eqnLemmasFor n .defeq
        if eqns.isEmpty then throwError "crush: `{n}` has no unfold equation."
        names := names ++ eqns
    | _ => throwUnsupportedSyntax
  return (names, named)

private def elaborateHint (term : TSyntax `term) : TacticM Expr := do
  let errorsBefore := (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
  let proof ← Tactic.withoutRecover <| Tactic.elabTerm term none
  let proof ← instantiateMVars proof
  let errorsAfter := (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
  if proof.hasSyntheticSorry || errorsAfter > errorsBefore then
    throwError "crush: hint elaboration failed or left unsolved goals"
  return proof

/-- The parsed `[…]` hint list. -/
private structure ParsedHintList where
  terms : Array (Expr × String) := #[]
  /-- Equation lemmas of definition names in the list. -/
  eqnLemmas : Array Name := #[]
  /-- Global constants the list names, as a lemma or a definition. -/
  named : Array Name := #[]
  excluded : Array ExcludedHint := #[]
  /-- `*`: swept local hypotheses get eager instantiation. -/
  instantiateHyps : Bool := false

/-- A definition named in the list stands for its equations, as in `u[f]`. -/
private def definitionHint? (term : TSyntax `term) : TacticM (Option Name) := do
  unless term.raw.isIdent do return none
  let some (.const name _) ← (try Term.resolveId? term catch _ => pure none) | return none
  let info ← getConstInfo name
  unless info matches .defnInfo _ do return none
  if ← isProp info.type then return none
  return some name

/-- Resolve `-name`. A local hypothesis cannot be excluded: the hint list never
removes context, so the user is pointed at `clear`. -/
private def resolveExcludedHint (id : TSyntax `ident) : TacticM ExcludedHint := do
  if ((← getLCtx).findFromUserName? id.getId).isSome then
    throwErrorAt id "crush: `-{id.getId}` names a local hypothesis, and a hint list \
      cannot remove hypotheses. Use `clear {id.getId}` before `crush` to exclude it."
  let name ← realizeGlobalConstNoOverloadWithInfo id
  let info ← getConstInfo name
  if (info matches .defnInfo _) && !(← isProp info.type) then
    let mut constants := #[name]
    for eqn in (← eqnLemmasFor name .unfold) ++ (← eqnLemmasFor name .defeq) do
      unless constants.contains eqn do constants := constants.push eqn
    return { name, isDefinition := true, constants }
  return { name, constants := #[name] }

/-- Parse the `[…]` hint list into elaborated proof terms, equation lemmas, and
exclusions. Every form keeps the local context; see the grammar above. -/
private def parseHintList (goal : MVarId) (stx : TSyntax ``crushHints) :
    TacticM ParsedHintList := goal.withContext do
  match stx with
  | `(crushHints| ) => return {}
  | `(crushHints| [ $[$elems],* ]) =>
    let mut parsed : ParsedHintList := {}
    for elem in elems do
      match elem with
      | `(crushHintElem| *) => parsed := { parsed with instantiateHyps := true }
      | `(crushHintElem| - $id:ident) =>
        parsed := { parsed with excluded := parsed.excluded.push (← resolveExcludedHint id) }
      | `(crushHintElem| $t:term) =>
        if let some name ← definitionHint? t then
          let eqns ← eqnLemmasFor name .unfold
          if eqns.isEmpty then throwError "crush: `{name}` has no equational lemmas to unfold."
          parsed := { parsed with
            eqnLemmas := parsed.eqnLemmas ++ eqns, named := parsed.named.push name }
        else
          let e ← elaborateHint t
          let descr := (t.raw.reprint.getD "hint").trimAscii.toString
          parsed := { parsed with terms := parsed.terms.push (e, s!"hint {descr}") }
          if let .const name _ := e.getAppFn then
            parsed := { parsed with named := parsed.named.push name }
      | _ => throwUnsupportedSyntax
    return parsed
  | _ => throwUnsupportedSyntax

/-- `-name` and a request for the same constant contradict each other. -/
private def checkExclusionConflicts (excluded : Array ExcludedHint)
    (requested : Array Name) : TacticM Unit := do
  for entry in excluded do
    for name in requested do
      if entry.constants.contains name then
        throwError "crush: `{name}` is excluded by `-{entry.name}` but also requested \
          by the hint list, `u[...]` or `d[...]`."

private def parseReconstructionHints (goal : MVarId)
    (stx? : Option (TSyntax ``crushReconstructionHints)) :
    TacticM (Array (Expr × String)) := goal.withContext do
  let some stx := stx? | return #[]
  let `(crushReconstructionHints| with [ $[$terms],* ]) := stx
    | throwUnsupportedSyntax
  let mut hints : Array (Expr × String) := #[]
  for term in terms do
    let proof ← elaborateHint term
    let proof ←
      if proof.hasExprMVar || proof.hasLevelMVar then
        pure (← abstractMVars proof (levels := false)).expr
      else
        pure proof
    let type ← instantiateMVars (← inferType proof)
    let descr := (term.raw.reprint.getD "hint").trimAscii.toString
    unless ← isProp type do
      throwError "crush: reconstruction hint {descr} has type `{type}`, which is not a \
                  `Prop`; only proof terms can be used for reconstruction."
    if proof.getUsedConstants.contains `Crush.crushSorry then
      throwError "crush: reconstruction hint {descr} depends on `Crush.crushSorry`, \
                  which is forbidden in checked reconstruction."
    hints := hints.push (proof, descr)
  return hints

private def parseReconstructionFinisher
    (stx? : Option (TSyntax ``crushReconstructionFinisher)) :
    TacticM (Option (TSyntax `tactic)) := do
  let some stx := stx? | return none
  let `(crushReconstructionFinisher| using $seq:tacticSeq) := stx
    | throwUnsupportedSyntax
  return some (← `(tactic| ($seq:tacticSeq)))

@[tactic crushTac]
def evalCrush : Tactic := fun stx => do
  -- Hint elaboration and preprocessing can generate declarations before the first
  -- proof attempt. Keep one boundary for the entire invocation, including hints.
  let snapshot ← KernelCheckSnapshot.capture
  let `(tactic|
      crush $[only%$onlyTk]? $hintsStx:crushHints $[$uordStxs:crushUOrD]*
        $[$reconstructionHintsStx:crushReconstructionHints]?
        $[$reconstructionFinisherStx:crushReconstructionFinisher]?) := stx
    | throwUnsupportedSyntax
  let cfg ← Config.ofOptionsChecked (← getOptions)
  let goal ← getMainGoal
  discard <| getPropositionalGoalType goal
  -- Intro any leading binders so ∀-goals become closed props under hypotheses.
  let (_, goal) ← goal.intros
  replaceMainGoal [goal]
  -- Parse the hint grammar: `crush only? <hints> <uord>*`.
  let parsed ← parseHintList goal hintsStx
  let (uordLemmas, uordNames) ← parseUOrDs uordStxs
  checkExclusionConflicts parsed.excluded
    (parsed.named ++ parsed.eqnLemmas ++ uordNames ++ uordLemmas)
  let reconstructionHints ←
    parseReconstructionHints goal reconstructionHintsStx
  let reconstructionFinisher? ←
    parseReconstructionFinisher reconstructionFinisherStx
  if cfg.trust == .trust &&
      (!reconstructionHints.isEmpty || reconstructionFinisher?.isSome) then
    throwError "crush: `with [...]` and `using` customize checked reconstruction, but \
                `crush.trust` is set to \"trust\". Set it to \"reconstruct\" or \
                \"reconstructOrTrust\" for this invocation."
  let hints : Hints := {
    terms := parsed.terms
    eqnLemmas := parsed.eqnLemmas ++ uordLemmas
    allHyps := true
    instantiateHyps := parsed.instantiateHyps
    allowPremiseSelection := true
    only := onlyTk.isSome
    excluded := parsed.excluded }
  runCrush goal cfg hints reconstructionHints reconstructionFinisher?
    (snapshot? := some snapshot)

end Crush

import Lean

/-!
# Configuration options for lean-crush

Registered `crush.*` options support `set_option`, completion, and option help.
`Config.ofOptions` resolves them into a pure record while retaining parse errors;
`Config.validate` rejects invalid configurations before proof automation begins.
-/

open Lean

namespace Crush

/-- Which backend family to target. Selects the concrete solver process and the
translation profile (logic string, theory availability). -/
inductive Backend where
  | z3
  | cvc5
  | bitwuzla
  /-- Emit an SMT-LIB script only; do not spawn a solver. -/
  | none
  deriving BEq, Hashable, Inhabited, Repr

instance : ToString Backend where
  toString
    | .z3 => "z3" | .cvc5 => "cvc5" | .bitwuzla => "bitwuzla" | .none => "none"

/-- Every backend value. Kept beside the constructors so a new one is added here too. -/
def Backend.all : Array Backend := #[.z3, .cvc5, .bitwuzla, .none]

instance : KVMap.Value Backend where
  toDataValue b := toString b
  ofDataValue?
    | "z3" => some .z3 | "cvc5" => some .cvc5
    | "bitwuzla" => some .bitwuzla | "none" => some .none
    | _ => none

/-- How to treat a solver `unsat` result. -/
inductive TrustMode where
  /-- Close the goal with the `crushSorry` axiom (fast, unsound-by-trust). The default. -/
  | trust
  /-- Attempt to reconstruct a checkable Lean proof; error if reconstruction fails,
  so the `crushSorry` axiom is never used. -/
  | reconstruct
  /-- Reconstruct if possible, else fall back to trust with a warning. -/
  | reconstructOrTrust
  deriving BEq, Hashable, Inhabited, Repr

instance : ToString TrustMode where
  toString
    | .trust => "trust" | .reconstruct => "reconstruct"
    | .reconstructOrTrust => "reconstructOrTrust"

instance : KVMap.Value TrustMode where
  toDataValue m := toString m
  ofDataValue?
    | "trust" => some .trust | "reconstruct" => some .reconstruct
    | "reconstructOrTrust" => some .reconstructOrTrust
    | _ => none

/-- Which reconstruction path(s) to use under a reconstructing `TrustMode`.

There are two independent ways to turn an `unsat` into a Lean proof, with different
reach, so this selects between them:

* replaying the solver's proof certificate step by step (`Crush/Solver/Alethe/Replay.lean`),
  which needs cvc5 and handles long inference chains;
* the core-directed finisher ladder (`Crush/Solver/Reconstruct.lean`), which requires a
  backend-provided unsat core and one Lean tactic to re-find the whole argument. -/
inductive ReconstructMode where
  /-- Try Alethe certificate replay first, then the finisher ladder. The default: replay
  reaches goals the ladder cannot, and declining is cheap, so trying both closes the most. -/
  | auto
  /-- Alethe certificate replay only; do not fall back to the ladder. For working on replay
  itself, where a silent fallback would mask whether replay actually succeeded. -/
  | alethe
  /-- Core-directed finisher ladder only; ignore any certificate. Also what a backend
  that emits no Alethe proof (z3) effectively gets. -/
  | core
  deriving BEq, Hashable, Inhabited, Repr

instance : ToString ReconstructMode where
  toString
    | .auto => "auto" | .alethe => "alethe" | .core => "core"

instance : KVMap.Value ReconstructMode where
  toDataValue m := toString m
  ofDataValue?
    | "auto" => some .auto | "alethe" => some .alethe | "core" => some .core
    | _ => none

/-- Strategy for eliminating higher-order features before hitting first-order SMT. -/
inductive HOMode where
  /-- Monomorphize + lambda-lift + defunctionalize applied HO args (default). -/
  | defunctionalize
  /-- Pass HO constructs straight to a HO-capable solver (cvc5 `--ho`). -/
  | native
  deriving BEq, Hashable, Inhabited, Repr

instance : ToString HOMode where
  toString
    | .defunctionalize => "defunctionalize"
    | .native => "native"

instance : KVMap.Value HOMode where
  toDataValue m := toString m
  ofDataValue?
    | "defunctionalize" => some .defunctionalize
    | "native" => some .native
    | _ => none

end Crush

open Crush

register_option crush.backend : Backend := {
  defValue := Backend.z3
  descr := "SMT backend to invoke: z3, cvc5, bitwuzla, or none (emit script only)."
}

register_option crush.timeout : Nat := {
  defValue := 10
  descr := "Per-call solver wall-clock limit in seconds; 0 means no limit. Each query \
            gets what is left of it as the solver's own limit, and every query of the \
            call is killed 2 s after it. A ground-instance query that runs first gets \
            at most half of it, in whole seconds; the quantified fallback after it is \
            skipped when less than one second is left."
}

register_option crush.trust : TrustMode := {
  defValue := TrustMode.trust
  descr := "How to discharge the goal on `unsat`: trust (default), reconstruct, or \
            reconstructOrTrust. On solver `unsat`, trust closes with `Crush.crushSorry`, \
            trusting the solver and translation. Reconstruct requires a checked proof and \
            fails if none is found; reconstructOrTrust allows a warned trusted fallback. \
            A trusted discharge records `Crush.crushSorry` in `#print axioms`. Checked \
            proofs found before SMT do not use this fallback, even under trust."
}

register_option crush.ho.mode : HOMode := {
  defValue := HOMode.defunctionalize
  descr := "Higher-order elimination strategy: defunctionalize or native."
}

register_option crush.mono.fuel : Nat := {
  defValue := 512
  descr := "Maximum number of monomorphization instances generated before giving up."
}

register_option crush.mono.rounds : Nat := {
  defValue := 8
  descr := "Maximum saturation rounds for the monomorphization E-matching loop."
}

register_option crush.mono.certify : Bool := {
  defValue := false
  descr := "Type-check each generated monomorphization instance (its proof term must \
            have its proposition) and drop any that fail. Off by default: under the \
            `reconstruct` policy the kernel re-checks the proof during replay anyway, \
            so this only adds value under `trust`/`reconstructOrTrust`, where it turns \
            the pass's soundness from argued into checked at each call."
}

register_option crush.inst.fuel : Nat := {
  defValue := 128
  descr := "Maximum number of proof-producing ground term instances generated from \
            explicit hints and selected premises before translation."
}

register_option crush.inst.rounds : Nat := {
  defValue := 3
  descr := "Maximum saturation rounds for ground term instantiation. Set either \
            this option or `crush.inst.fuel` to 0 to disable the pass."
}

register_option crush.save : String := {
  defValue := ""
  descr := "If nonempty, write the generated SMT-LIB script to this path before solving."
}

register_option crush.additionalArgs : String := {
  defValue := ""
  descr := "Extra space-separated command-line flags passed verbatim to the solver."
}

register_option crush.logic : String := {
  defValue := ""
  descr := "Override the auto-detected SMT-LIB logic string (e.g. \"UFNIA\"). Empty = auto."
}

register_option crush.trace.script : Bool := {
  defValue := false
  descr := "Log the full generated SMT-LIB script as an info message."
}

register_option crush.autoUnfold : Bool := {
  defValue := true
  descr := "Automatically fold the equation lemmas of `@[crush_unfold]`/`@[crush_defeq]` \
            definitions reachable from the goal into each query (like always-on u[…]/d[…])."
}

register_option crush.preReconstruct.ruleSearch : Bool := {
  defValue := false
  descr := "In the pre-SMT pass, search the selected facts for a backward rule that \
            closes the goal, discharging the premises it generates with bounded Lean \
            automation. Disabled by default: the pass then applies only a selected \
            universal rule that closes the goal outright, generating no premises. The \
            rest of the pass — empty-inductive elimination, existential witnesses, the \
            datatype split — runs either way. Both settings apply under every trust \
            policy, so the stages up to the solver call do not depend on whether a \
            kernel-checked proof is required. Enabling it closes goals the solver would \
            otherwise have to reach, and spends time on searches that fail."
}

register_option crush.preReconstruct.heartbeats : Nat := {
  defValue := 50000
  descr := "Heartbeat limit (in thousands, like `maxHeartbeats`) of the pre-SMT pass, \
            capped at half of what the enclosing limit leaves. A pass that reaches it \
            declines and the goal goes to the solver. 0 leaves the pass only the \
            enclosing limit."
}

register_option crush.reconstruct : ReconstructMode := {
  defValue := ReconstructMode.auto
  descr := "Which reconstruction path to use when `crush.trust` asks for one: auto \
            (default — try the Alethe certificate, then the finisher ladder), alethe \
            (cvc5 Alethe certificate only, no ladder fallback), or core (finisher ladder \
            only, ignoring any certificate). Both paths end in a kernel-checked term and \
            neither can close a goal on the solver's word; they differ in reach. Alethe \
            replay handles long chains of trivial inferences (Boolean pigeonhole, deep EUF \
            conflicts) but needs cvc5 ≥ 1.3; the ladder needs one Lean tactic to re-find \
            the whole argument and an unsat core (available from Z3 and cvc5, but not \
            currently Bitwuzla). Under `alethe`, a goal whose \
            certificate cannot be replayed fails rather than falling back — useful when \
            working on replay itself, where a silent fallback hides whether it worked."
}

register_option crush.reconstruct.trustBvDecide : Bool := {
  defValue := false
  descr := "Allow reconstruction tactics to use `bv_decide`. This trusts the native \
            code generator used to check `bv_decide`'s LRAT certificate and records an \
            auditable `_native.bv_decide.ax_*` dependency. Disabled by default, so \
            reconstruction otherwise accepts only kernel-checkable generated declarations."
}

register_option crush.reconstruct.trustNativeDecide : Bool := {
  defValue := false
  descr := "Allow core reconstruction to use `native_decide`. This trusts Lean's native \
            compiler, runtime, and the executable definitions reached by the decision \
            procedure, and records an auditable `_native.native_decide.ax_*` dependency. \
            Disabled by default."
}

register_option crush.profile : Bool := {
  defValue := false
  descr := "Log a per-phase wall-clock breakdown of the tactic (collect, normalize, \
            monomorphize, instantiate, translate, solve, reconstruct) as an info \
            message, to find where time goes."
}

register_option crush.profile.machine : Bool := {
  defValue := false
  descr := "When `crush.profile` is enabled, also print one machine-readable TSV record \
            containing the declaration, goal hash, outcome, reconstruction status, and \
            nanoseconds spent in each phase. Intended for benchmark tooling."
}

register_option crush.premises : Bool := {
  defValue := false
  descr := "Use Lean's registered LibrarySuggestions engine to add relevant library \
            theorems to `crush` calls. A hint list keeps premise selection; \
            `crush only [...]` disables it, and `-foo` excludes one theorem."
}

register_option crush.premises.max : Nat := {
  defValue := 32
  descr := "Maximum number of LibrarySuggestions premises added when \
            `crush.premises` is enabled."
}

namespace Crush

/-- Resolved configuration, read once from the option environment at tactic entry. -/
structure Config where
  backend        : Backend   := .z3
  timeout        : Nat       := 10
  trust          : TrustMode := .trust
  hoMode         : HOMode    := .defunctionalize
  monoFuel       : Nat       := 512
  monoRounds     : Nat       := 8
  monoCertify    : Bool      := false
  instFuel       : Nat       := 128
  instRounds     : Nat       := 3
  savePath       : String    := ""
  additionalArgs : Array String := #[]
  logic          : Option String := none
  traceScript    : Bool      := false
  autoUnfold     : Bool      := true
  preRuleSearch  : Bool      := false
  preHeartbeats  : Nat       := 50000
  reconstruct    : ReconstructMode := .auto
  trustBvDecide  : Bool      := false
  trustNativeDecide : Bool   := false
  profile        : Bool      := false
  profileMachine : Bool      := false
  premises       : Bool      := false
  premiseMax     : Nat       := 32
  /-- Retained parser failure, checked before running proof automation. -/
  optionError?   : Option String := none
  deriving Inhabited

/-- Retain invalid values so pure configuration parsing cannot silently select a default. -/
private def readEnumOption {α : Type} [KVMap.Value α]
    (opts : Options) (opt : Lean.Option α) (choices : String) : α × Option String :=
  match opts.find? opt.name with
  | none => (opt.defValue, none)
  | some raw =>
    match KVMap.Value.ofDataValue? raw with
    | some value => (value, none)
    | none =>
      (opt.defValue, some s!"crush: invalid value '{toString raw}' for option '{opt.name}'; expected {choices}")

/-- Read options into a `Config`, retaining invalid enum values for `Config.validate`.
`runCrush` validates the resulting configuration before attempting any proof, even
when the parsed options differ from the ambient option environment. -/
def Config.ofOptions (opts : Options) : Config := Id.run do
  let (backend, backendError?) := readEnumOption opts crush.backend "z3, cvc5, bitwuzla, or none"
  let (trustMode, trustError?) := readEnumOption opts crush.trust "trust, reconstruct, or reconstructOrTrust"
  let (hoMode, hoError?) := readEnumOption opts crush.ho.mode "defunctionalize or native"
  let (reconstruct, reconstructError?) := readEnumOption opts crush.reconstruct "auto, alethe, or core"
  let split (s : String) : Array String :=
    (s.splitOn " ").toArray.filterMap (fun w =>
      let w := w.trimAscii.toString
      if w.isEmpty then none else some w)
  let logicStr := crush.logic.get opts
  return {
    backend        := backend
    timeout        := crush.timeout.get opts
    trust          := trustMode
    hoMode         := hoMode
    monoFuel       := crush.mono.fuel.get opts
    monoRounds     := crush.mono.rounds.get opts
    monoCertify    := crush.mono.certify.get opts
    instFuel       := crush.inst.fuel.get opts
    instRounds     := crush.inst.rounds.get opts
    savePath       := crush.save.get opts
    additionalArgs := split (crush.additionalArgs.get opts)
    logic          := if logicStr.isEmpty then none else some logicStr
    traceScript    := crush.trace.script.get opts
    autoUnfold     := crush.autoUnfold.get opts
    preRuleSearch  := crush.preReconstruct.ruleSearch.get opts
    preHeartbeats  := crush.preReconstruct.heartbeats.get opts
    reconstruct    := reconstruct
    trustBvDecide  := crush.reconstruct.trustBvDecide.get opts
    trustNativeDecide := crush.reconstruct.trustNativeDecide.get opts
    profile        := crush.profile.get opts
    profileMachine := crush.profile.machine.get opts
    premises       := crush.premises.get opts
    premiseMax     := crush.premises.max.get opts
    optionError?   := backendError?.orElse fun _ => trustError?.orElse fun _ =>
      hoError?.orElse fun _ => reconstructError? }

/-- Reject a configuration parsed from invalid options before it can authorize a proof. -/
def Config.validate {m : Type → Type} [Monad m] [MonadError m] (cfg : Config) : m Unit := do
  if let some error := cfg.optionError? then
    throwError "{error}"

/-- Parse and immediately validate options when a monadic entry point is convenient. -/
def Config.ofOptionsChecked {m : Type → Type} [Monad m] [MonadError m]
    (opts : Options) : m Config := do
  let cfg := Config.ofOptions opts
  cfg.validate
  return cfg

end Crush

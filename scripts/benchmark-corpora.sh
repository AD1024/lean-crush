#!/usr/bin/env bash

set -u
set -o pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
CRUSH_ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
source "$SCRIPT_DIR/benchmark-common.sh"

CURATED_REPO="${CURATED_REPO:-}"
LOOM_REPO="${LOOM_REPO:-}"
VELVET_REPO="${VELVET_REPO:-}"

LOOM_REPO_URL="${LOOM_REPO_URL:-https://github.com/AD1024/loom.git}"
VELVET_REPO_URL="${VELVET_REPO_URL:-https://github.com/AD1024/velvet.git}"
BENCHMARK_SOURCE_CACHE="${BENCHMARK_SOURCE_CACHE:-$CRUSH_ROOT/BenchmarkResults/sources}"

LOOM_CRUSH_TREE="${LOOM_CRUSH_TREE:-}"
VELVET_CRUSH_TREE="${VELVET_CRUSH_TREE:-}"
# Every non-Crush backend shares one tree per corpus: Crush's revision plus the
# LeanHammer patch, which brings the pinned lean-auto, Duper and lean-smt.
LOOM_BASELINES_TREE="${LOOM_BASELINES_TREE:-}"
VELVET_BASELINES_TREE="${VELVET_BASELINES_TREE:-}"

CURATED_PROFILES="${CURATED_PROFILES:-}"
# Every lane measures this one revision of each corpus, so all see the same
# VCs, helper lemmas, simp set and hints; only the backend differs.
LOOM_CRUSH_REF="${LOOM_CRUSH_REF:-ec16b95ff8bbd047248de031cabd3160847e4b1b}"
VELVET_CRUSH_REF="${VELVET_CRUSH_REF:-e90d79341bb8ef510ec868623e74cfe98feaa4e8}"

REPEATS="${REPEATS:-1}"
TIMEOUT="${TIMEOUT:-5}"
DUPER_TIMEOUT="${DUPER_TIMEOUT:-5}"
SOLVER="${SOLVER:-cvc5}"
CRUSH_MODES="${CRUSH_MODES:-verify core alethe cpc portfolio}"
CRUSH_PROFILE="${CRUSH_PROFILE:-true}"
CRUSH_TRACE_INST="${CRUSH_TRACE_INST:-false}"
CRUSH_TRACE_REPLAY="${CRUSH_TRACE_REPLAY:-false}"
MAX_HEARTBEATS="${MAX_HEARTBEATS:-1000000}"
MAX_RECURSION_DEPTH="${MAX_RECURSION_DEPTH:-1000000}"
GRIND_SPLITS="${GRIND_SPLITS:-20}"
# Preprocessing every lane gets before its backend: `none` (default) gives each
# backend the VC as Loom generates it; `loom` first runs Loom's abstraction
# simplification, whose simp set supplies array axioms, structure injectivity
# and unfolding that would otherwise be credited to a backend.
PREPROCESS="${PREPROCESS:-none}"
SMT_REPO_URL="${SMT_REPO_URL:-https://github.com/ufmg-smite/lean-smt.git}"
SMT_REV="${SMT_REV:-e50256657e5d213241005bcf353f28d13f3e6ea7}"
SMT_TIMEOUT="${SMT_TIMEOUT:-$TIMEOUT}"
SMT_MONO="${SMT_MONO:-true}"
# LeanHammer at upstream's last Lean 4.32 commit, unmodified; the generated
# prelude selects its premises locally. It pins the same Duper and lean-smt
# revisions as those lanes; `patched_pins` checks that they resolve so.
HAMMER_REPO_URL="${HAMMER_REPO_URL:-https://github.com/AD1024/LeanHammer.git}"
HAMMER_REV="${HAMMER_REV:-c24da67b4e91bc71068160d1a4b64299caa71dfb}"
DUPER_REV="${DUPER_REV:-ca7c5862bee2e62e019e6a1b70ce95612b6b6365}"
AUTO_REV="${AUTO_REV:-1175ff6b958ad9513fe4830f9fca11ebe59eb78d}"
CVC5_BINDINGS_REV="${CVC5_BINDINGS_REV:-a3ffc29af30f97e41e32356f21296d0a3e0f7c04}"
HAMMER_LANE="hammer"
# Where the lean-smt and LeanHammer trees live. Each needs the corpus
# Mathlib build plus its backend's, so the trees are worth keeping between
# runs: each is created from the pinned revision on first use and reused
# afterwards. Unset means temporary worktrees, rebuilt every run.
SMT_TREE_ROOT="${SMT_TREE_ROOT:-}"
# Shared with scripts/benchmark-curated.sh so both harnesses normalize
# into the same `lean-smt` headline row.
SMT_LANE="smt-only"

RUN_AUTO="${RUN_AUTO:-true}"
RUN_CRUSH="${RUN_CRUSH:-true}"
RUN_DUPER="${RUN_DUPER:-true}"
RUN_GRIND="${RUN_GRIND:-true}"
# Only the pinned Curated tree requires lean-smt already. Loom, Cashmere,
# and Velvet do not, so this lane adds the dependency to the corpus it
# measures (see `provision_patched_tree`). Off by default because that mutates
# the tree's lakefile and manifest.
RUN_SMT="${RUN_SMT:-false}"
# LeanHammer is added the same way, so it is off by default too.
RUN_HAMMER="${RUN_HAMMER:-false}"
RUN_CURATED="${RUN_CURATED:-true}"
RUN_LOOM="${RUN_LOOM:-true}"
RUN_CASHMERE="${RUN_CASHMERE:-true}"
RUN_VELVET="${RUN_VELVET:-true}"
USE_MATHLIB_CACHE="${USE_MATHLIB_CACHE:-true}"
KEEP_WORKTREES="${KEEP_WORKTREES:-false}"
# The top-level runner opts into reclaiming its managed SMT caches too.
# Explicit *_TREE inputs always remain caller-owned.
RECLAIM_BUILD_TREES="${RECLAIM_BUILD_TREES:-false}"
RESUME="${RESUME:-false}"

CASHMERE_CASES="${CASHMERE_CASES:-}"
VELVET_CASES="${VELVET_CASES:-}"
OUT_DIR="${OUT_DIR:-$CRUSH_ROOT/BenchmarkResults/corpora-$(date +%Y%m%d-%H%M%S)}"
TMP_ROOT="$(mktemp -d "${TMPDIR:-/tmp}/lean-crush-corpora.XXXXXX")"

RESULTS="$OUT_DIR/results.tsv"
RUNS="$OUT_DIR/runs.tsv"
METADATA="$OUT_DIR/metadata.tsv"
SUMMARY="$OUT_DIR/summary.tsv"
COMPARISON="$OUT_DIR/comparison.tsv"
MEASUREMENTS="$OUT_DIR/measurements.tsv"
PROFILES="$OUT_DIR/profile-events.tsv"
CHECKPOINTS="$OUT_DIR/checkpoints.tsv"

WORKTREES=()
ADDED_WORKTREE=""
TRUNCATED_RUNS=0

die() {
  printf 'error: %s\n' "$*" >&2
  exit 1
}

is_true() {
  [[ "$1" == "true" ]]
}

is_crush_lane() {
  [[ "$1" == crush-* ]]
}

is_smt_lane() {
  [[ "$1" == "$SMT_LANE" ]]
}

is_hammer_lane() {
  [[ "$1" == "$HAMMER_LANE" ]]
}

smt_config="(timeout := $SMT_TIMEOUT)"
if is_true "$SMT_MONO"; then
  smt_config="+mono $smt_config"
fi

crush_lane_trust() {
  case "$1" in
    crush-verify) printf 'trust\n' ;;
    crush-core|crush-alethe|crush-cpc|crush-portfolio) printf 'reconstruct\n' ;;
    *) printf '%s\n' '-' ;;
  esac
}

crush_lane_reconstruct() {
  case "$1" in
    crush-core) printf 'core\n' ;;
    crush-alethe) printf 'alethe\n' ;;
    crush-cpc) printf 'cpc\n' ;;
    # Crush's default mode: CPC replay, then core-guided reconstruction, then a
    # retry with an Alethe certificate.
    crush-verify|crush-portfolio) printf 'auto\n' ;;
    *) printf '%s\n' '-' ;;
  esac
}

# A strict lane counts certificate replay alone: no fallback, and no closing a
# VC before the solver runs.
crush_lane_fallback() {
  case "$1" in
    crush-alethe|crush-cpc) printf 'false\n' ;;
    *) printf 'true\n' ;;
  esac
}

CRUSH_LANES=()
if is_true "$RUN_CRUSH"; then
  for mode in $CRUSH_MODES; do
    case "$mode" in
      verify|core|alethe|cpc|portfolio)
        CRUSH_LANES+=("crush-$mode")
        ;;
      *)
        die "unknown Crush measurement mode: $mode"
        ;;
    esac
  done
fi

find_solver() {
  local name="$1"
  local configured="$2"
  local candidate
  if [[ -n "$configured" && -x "$configured" ]]; then
    printf '%s\n' "$configured"
    return
  fi
  candidate="$(command -v "$name" 2>/dev/null || true)"
  if [[ -n "$candidate" && -x "$candidate" ]]; then
    printf '%s\n' "$candidate"
    return
  fi
  for candidate in \
      "$LOOM_REPO/.lake/build/$name" \
      "$VELVET_REPO/.lake/packages/Loom/.lake/build/$name"; do
    if [[ -x "$candidate" ]]; then
      printf '%s\n' "$candidate"
      return
    fi
  done
  return 1
}

Z3_BIN="$(find_solver z3 "${Z3_BIN:-}")" ||
  die "z3 not found; set Z3_BIN to an executable"
CVC5_BIN="$(find_solver cvc5 "${CVC5_BIN:-}")" ||
  die "cvc5 not found; set CVC5_BIN to an executable"
# Crush and lean-auto spawn `cvc5` by name; make it this one.
PATH="$(cd "$(dirname "$CVC5_BIN")" && pwd):$PATH"
export PATH

check_repo() {
  local repo="$1"
  local label="$2"
  benchmark_is_git_repo "$repo" ||
    die "$label repository not found at $repo"
}

check_ref() {
  local repo="$1"
  local ref="$2"
  git -C "$repo" rev-parse --verify "${ref}^{commit}" >/dev/null 2>&1 ||
    die "ref $ref is unavailable in $repo"
}

cleanup() {
  local entry repo path
  if is_true "$KEEP_WORKTREES"; then
    printf 'Temporary worktrees retained at %s\n' "$TMP_ROOT"
    return
  fi
  if [[ "${#WORKTREES[@]}" -gt 0 ]]; then
    for entry in "${WORKTREES[@]}"; do
      repo="${entry%%|*}"
      path="${entry#*|}"
      benchmark_release_worktree "$repo" "$path" || true
    done
  fi
  # Generated query files are disposable; retained worktrees are not.
  # Keep the scratch root if a protected worktree still lives below it.
  local retained=false
  for entry in ${WORKTREES[@]+"${WORKTREES[@]}"}; do
    path="${entry#*|}"
    [[ "$path" == "$TMP_ROOT/"* && -d "$path" ]] && retained=true
  done
  [[ "$retained" == true ]] || rm -rf "$TMP_ROOT"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM

add_worktree() {
  local repo="$1"
  local ref="$2"
  local name="$3"
  local path="$TMP_ROOT/$name"
  benchmark_add_worktree "$repo" "$ref" "$path" >/dev/null ||
    die "failed to create worktree for $repo at $ref"
  WORKTREES+=("$repo|$path")
  ADDED_WORKTREE="$path"
}

release_worktree() {
  local target="$1" entry repo path
  local remaining=()
  is_true "$KEEP_WORKTREES" && return 0
  # Only paths registered by this run are eligible; never remove a source
  # checkout, a caller-supplied tree, or any result/log directory.
  for entry in ${WORKTREES[@]+"${WORKTREES[@]}"}; do
    repo="${entry%%|*}"
    path="${entry#*|}"
    if [[ "$path" == "$target" ]]; then
      benchmark_release_worktree "$repo" "$path" ||
        die "failed to reclaim completed build tree $path"
      [[ ! -d "$path" ]] || remaining+=("$entry")
    else
      remaining+=("$entry")
    fi
  done
  WORKTREES=(${remaining[@]+"${remaining[@]}"})
}

seed_solvers() {
  local tree="$1"
  local dir
  for dir in "$tree/.lake/build" "$tree/.lake/packages/Loom/.lake/build"; do
    if [[ "$dir" == *"/packages/Loom/"* && ! -d "$tree/.lake/packages/Loom" ]]; then
      continue
    fi
    mkdir -p "$dir"
    if [[ ! -x "$dir/z3" ]]; then
      cp "$Z3_BIN" "$dir/z3"
    fi
    if [[ ! -x "$dir/cvc5" ]]; then
      cp "$CVC5_BIN" "$dir/cvc5"
    fi
    chmod +x "$dir/z3" "$dir/cvc5"
  done
}

sync_local_crush_sources() {
  local tree="$1"
  benchmark_sync_crush_sources "$CRUSH_ROOT" "$tree" ||
    die "failed to synchronize local Crush sources"
}

prepare_tree() {
  local label="$1"
  local tree="$2"
  shift 2
  printf 'Preparing %s\n' "$label"

  if ! (cd "$tree" && lake env printenv LEAN_PATH) \
      > "$OUT_DIR/dependencies-$label.log" 2>&1; then
    tail -n 80 "$OUT_DIR/dependencies-$label.log" >&2
    die "$label dependency setup failed"
  fi
  if is_true "$USE_MATHLIB_CACHE"; then
    printf 'Fetching cached dependencies for %s\n' "$label"
    if ! benchmark_fetch_cache "$tree" "$OUT_DIR/cache-$label.log"; then
      printf '\n' >&2
      printf '  ================================================================\n' >&2
      printf '  Mathlib cache MISS for %s\n' "$label" >&2
      printf '  This tree will build Mathlib from source, which takes hours.\n' >&2
      printf '  See %s\n' "$OUT_DIR/cache-$label.log" >&2
      printf '  Re-run with REQUIRE_MATHLIB_CACHE=true to stop here instead.\n' >&2
      printf '  ================================================================\n\n' >&2
      printf '%s\n' "$label" >> "$OUT_DIR/cache-misses.txt"
      if is_true "${REQUIRE_MATHLIB_CACHE:-false}"; then
        die "Mathlib cache unavailable for $label and REQUIRE_MATHLIB_CACHE is set"
      fi
    fi
  fi

  # Loom resolves solver paths relative to its own package. Seed both possible
  # locations after Lake has materialized dependencies so no download target runs.
  seed_solvers "$tree"
  if [[ "$label" == *"-crush" ]]; then
    sync_local_crush_sources "$tree"
  fi

  if ! (cd "$tree" && lake build "$@") > "$OUT_DIR/build-$label.log" 2>&1; then
    tail -n 80 "$OUT_DIR/build-$label.log" >&2
    die "$label build failed; see $OUT_DIR/build-$label.log"
  fi
}

# The pinned corpus revisions do not depend on the baseline backends, so their
# tree gets them from a recorded patch under scripts/patches that adds
# `require Hammer`; LeanHammer brings the pinned lean-auto, Duper and lean-smt.
# The patch touches only the root lakefile: `lake update Hammer` then resolves
# the new require by name and leaves every revision the corpus already pinned
# where it was, which `assert_update_kept_pins` verifies rather than assumes.
is_patched_kind() {
  [[ "$1" == baselines ]]
}

patched_package() {
  printf 'Hammer\n'
}

patched_require() {
  printf 'require Hammer from git "%s" @ "%s"\n' "$HAMMER_REPO_URL" "$HAMMER_REV"
}

# Revisions the baselines tree must resolve to: the backends every suite pins.
patched_pins() {
  printf 'Hammer=%s Duper=%s Smt=%s auto=%s cvc5=%s\n' \
    "$HAMMER_REV" "$DUPER_REV" "$SMT_REV" "$AUTO_REV" "$CVC5_BINDINGS_REV"
}

apply_backend_patch() {
  local label="$1"
  local tree="$2"
  local patch_name="$3"
  local patch_file="$TMP_ROOT/$patch_name.patch"

  sed -e "s|@SMT_REPO_URL@|$SMT_REPO_URL|g" -e "s|@SMT_REV@|$SMT_REV|g" \
    -e "s|@HAMMER_REPO_URL@|$HAMMER_REPO_URL|g" -e "s|@HAMMER_REV@|$HAMMER_REV|g" \
    "$SCRIPT_DIR/patches/$patch_name.patch.in" > "$patch_file"
  if ! patch -d "$tree" -p1 --forward --batch < "$patch_file"; then
    die "failed to apply the pinned $patch_name patch to $label"
  fi
}

validate_patched_tree() {
  local kind="$1"
  local label="$2"
  local tree="$3"

  grep -Fq "$(patched_require "$kind")" "$tree/lakefile.lean" ||
    die "$label is not patched for $(patched_package "$kind") at its pinned revision; delete the kept tree to rebuild it"
}

assert_update_kept_pins() {
  local before="$1"
  local after="$2"
  shift 2

  if ! python3 - "$before" "$after" "$@" <<'PYTHON'
import json
import sys


def pins(path):
    with open(path, encoding="utf-8") as stream:
        manifest = json.load(stream)
    return {
        package["name"]: package.get("rev")
        for package in manifest.get("packages", [])
    }


before, after = pins(sys.argv[1]), pins(sys.argv[2])
moved = sorted(name for name, rev in before.items() if after.get(name) != rev)
for name in moved:
    print(
        f"error: {name} moved from {before[name]} to {after.get(name)}",
        file=sys.stderr,
    )
for expected in sys.argv[3:]:
    name, rev = expected.split("=", 1)
    if after.get(name) != rev:
        print(
            f"error: {name} resolved to {after.get(name)}, expected {rev}",
            file=sys.stderr,
        )
        moved.append(name)
raise SystemExit(1 if moved else 0)
PYTHON
  then
    die "dependency resolution disturbed the pinned dependency graph"
  fi
}

provision_patched_tree() {
  local kind="$1"
  local label="$2"
  local tree="$3"
  local patch_name="$4"
  local manifest="$tree/lake-manifest.json"
  local before="$TMP_ROOT/manifest-before-$label.json"
  local package
  package="$(patched_package "$kind")"

  if grep -Fq "require $package from git" "$tree/lakefile.lean"; then
    printf 'Reusing the patched %s tree\n' "$label"
    validate_patched_tree "$kind" "$label" "$tree"
    return
  fi
  apply_backend_patch "$label" "$tree" "$patch_name"
  validate_patched_tree "$kind" "$label" "$tree"
  cp "$manifest" "$before" || die "$label has no lake manifest to compare"
  printf 'Resolving %s for %s\n' "$package" "$label"
  if ! (cd "$tree" && lake update "$package") \
      > "$OUT_DIR/$kind-update-$label.log" 2>&1; then
    tail -n 80 "$OUT_DIR/$kind-update-$label.log" >&2
    die "failed to resolve $package for $label"
  fi
  # Word splitting is intended: one NAME=REV argument per pin.
  # shellcheck disable=SC2046
  assert_update_kept_pins "$before" "$manifest" $(patched_pins "$kind")
}

# A patched tree is expensive enough to keep between runs, so SMT_TREE_ROOT
# names a directory the harness does not clean up. Sets RESOLVED_PATCHED_TREE.
RESOLVED_PATCHED_TREE=""
resolve_patched_tree() {
  local configured="$1"
  local repo="$2"
  local ref="$3"
  local name="$4"
  local path

  RESOLVED_PATCHED_TREE=""
  if [[ -n "$configured" ]]; then
    [[ -d "$configured" ]] || die "$name tree not found at $configured"
    RESOLVED_PATCHED_TREE="$(cd "$configured" && pwd)"
    return
  fi
  if [[ -n "$SMT_TREE_ROOT" ]]; then
    mkdir -p "$SMT_TREE_ROOT"
    path="$(cd "$SMT_TREE_ROOT" && pwd)/$name"
    if [[ ! -d "$path" ]]; then
      benchmark_add_worktree "$repo" "$ref" "$path" >/dev/null ||
        die "failed to create the $name tree at $path"
    fi
    if is_true "$RECLAIM_BUILD_TREES"; then
      WORKTREES+=("$repo|$path")
    fi
    RESOLVED_PATCHED_TREE="$path"
    return
  fi
  add_worktree "$repo" "$ref" "$name"
  RESOLVED_PATCHED_TREE="$ADDED_WORKTREE"
}

# lean-cvc5 precompiles its bindings, so lean-smt (alone or inside LeanHammer)
# reaches cvc5 through FFI. `lake env lean` does not load a dependency's shared
# library on its own, and the missing extern only surfaces when the tactic first
# calls it -- which would look like a solver failure instead of a setup error.
cvc5_dynlib_path() {
  local tree="$1"
  local candidate
  for candidate in \
      "$tree/.lake/packages/cvc5/.lake/build/lib/libcvc5_cvc5.dylib" \
      "$tree/.lake/packages/cvc5/.lake/build/lib/libcvc5_cvc5.so"; do
    if [[ -f "$candidate" ]]; then
      printf '%s\n' "$candidate"
      return 0
    fi
  done
  return 1
}

record_metadata() {
  local suite="$1"
  local backend="$2"
  local ref="$3"
  local tree="$4"
  local commit toolchain crush_commit crush_dirty duper_commit trust reconstruct
  local smt_commit hammer_commit
  commit="$(git -C "$tree" rev-parse HEAD)"
  toolchain="$(tr -d '\r\n' < "$tree/lean-toolchain")"
  crush_commit="-"
  crush_dirty="false"
  duper_commit="-"
  smt_commit="-"
  hammer_commit="-"
  if is_crush_lane "$backend"; then
    crush_commit="$(git -C "$CRUSH_ROOT" rev-parse HEAD)"
    if [[ -n "$(git -C "$CRUSH_ROOT" status --porcelain -- \
        . ':(exclude)BenchmarkResults')" ]]; then
      crush_dirty="true"
    fi
  fi
  if [[ "$backend" == "duper" ]]; then
    duper_commit="$(git -C "$tree/.lake/packages/Duper" rev-parse HEAD)"
  fi
  if is_smt_lane "$backend"; then
    smt_commit="$(git -C "$tree/.lake/packages/Smt" rev-parse HEAD)"
  fi
  if is_hammer_lane "$backend"; then
    hammer_commit="$(git -C "$tree/.lake/packages/Hammer" rev-parse HEAD)"
  fi
  trust="$(crush_lane_trust "$backend")"
  reconstruct="$(crush_lane_reconstruct "$backend")"
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
    "$suite" "$backend" "$ref" "$commit" "$toolchain" "$SOLVER" "$TIMEOUT" \
    "$DUPER_TIMEOUT" "$MAX_HEARTBEATS" "$MAX_RECURSION_DEPTH" "$trust" \
    "$reconstruct" "$crush_commit" "$duper_commit" "$crush_dirty" "$tree" \
    "$CRUSH_PROFILE" "$CRUSH_TRACE_REPLAY" "$smt_commit" "$SMT_TIMEOUT" \
    "$SMT_MONO" "$hammer_commit" "$PREPROCESS" \
    >> "$METADATA"
}

# Every lane gets the same preprocessing and the same premises, so a VC one
# backend proves and another does not reflects the backends, not the harness.
# Loom's per-tool wrappers used to differ here: `loom_crush` and `loom_duper`
# ran Loom's abstraction simplification and passed the `@[solverHint]` lemmas,
# `loom_auto` ran half of that inside a `try` that discarded its errors, and
# lean-smt, `grind` and LeanHammer got neither. The harness now runs the
# preprocessing itself (PREPROCESS), then calls each backend directly with the
# hints and every local hypothesis.

# Fills the @NAME@ placeholders of a literal Lean template on stdin.
emit_lean() {
  sed -e "s|@SOLVER@|$SOLVER|g" -e "s|@TIMEOUT@|$TIMEOUT|g" \
    -e "s|@DUPER_TIMEOUT@|$DUPER_TIMEOUT|g" -e "s|@GRIND_SPLITS@|$GRIND_SPLITS|g" \
    -e "s|@SMT_CONFIG@|$smt_config|g" -e "s|@MAX_HEARTBEATS@|$MAX_HEARTBEATS|g" \
    -e "s|@CRUSH_PROFILE@|$CRUSH_PROFILE|g" -e "s|@CRUSH_TRACE_INST@|$CRUSH_TRACE_INST|g" \
    -e "s|@CRUSH_TRACE_REPLAY@|$CRUSH_TRACE_REPLAY|g" \
    -e "s|@TRUST@|${trust:-}|g" -e "s|@RECONSTRUCT@|${reconstruct:-}|g" \
    -e "s|@REPLAY_FALLBACK@|${replay_fallback:-true}|g"
}

write_common_prelude() {
  local output="$1"

  emit_lean >> "$output" <<'LEAN'

private def corpusBenchMaxHeartbeats : Nat := @MAX_HEARTBEATS@ * 1000

open Lean Elab Tactic Meta

/-- The corpus's `@[solverHint]` lemmas. Every backend receives the same ones. -/
private def corpusBenchHints : TacticM (Array Name) := do
  return solverHints.getState (← getEnv)

private def corpusBenchIntros : TacticM Unit := do
  let (_, goal) ← (← getMainGoal).intros
  replaceMainGoal [goal]

/-- Every message logged so far. Elaboration snapshots move messages from the
unreported to the reported part of the log, so both are read. -/
private def corpusBenchLog : TacticM (Array Message) := do
  return (← Core.getMessageLog).reportedPlusUnreported.toArray

/-- The axioms `e` rests on, through every constant it mentions. -/
private def corpusBenchAxioms (e : Expr) : CoreM (Array Name) := do
  let mut axioms : NameSet := {}
  for constant in e.getUsedConstants do
    for ax in ← collectAxioms constant do
      axioms := axioms.insert ax
  return axioms.toList.toArray.qsort Name.lt

/-- A backend that returns with no goal left has proved the VC only if the kernel accepts
the proof it left. The harness rolls the state back and closes every VC with `sorry`
afterwards, so nothing else would look at that proof. Throws when the proof has a
metavariable or the kernel rejects it as a proof of the goal; returns the axioms it rests
on, which a lane that trusts its solver shows here. -/
private def corpusBenchCheckProof (goal : MVarId) : TacticM (Array Name) := goal.withContext do
  -- A universe level left open is checked at zero.
  let closeLevels (e : Expr) : Expr :=
    e.replaceLevel fun level => if level.isMVar then some Level.zero else none
  let proof := closeLevels (← instantiateMVars (mkMVar goal))
  let type := closeLevels (← instantiateMVars (← goal.getType))
  if proof.hasExprMVar then
    throwError "kernel check: the backend left a metavariable in its proof"
  let env ← getEnv
  let lctx ← getLCtx
  let level ← match Kernel.check env lctx type with
    | .ok sort =>
      let .sort level := sort.consumeMData
        | throwError "kernel check: the goal is not a type"
      pure level
    | .error ex =>
      throwError "kernel check: the kernel rejects the goal: {ex.toMessageData (← getOptions)}"
  match Kernel.check env lctx (mkApp2 (mkConst ``id [level]) type proof) with
  | .ok _ => corpusBenchAxioms proof
  | .error ex =>
    throwError "kernel check: the kernel rejects the backend's proof: \
      {ex.toMessageData (← getOptions)}"

/-- An abort carries no message of its own; report the errors logged before it. -/
private def corpusBenchFailureText (ex : Exception) (logBefore : Nat) : TacticM String := do
  if ex matches .internal .. then
    let log ← corpusBenchLog
    let errors ← ((log.extract logBefore log.size).filter (·.severity == .error)).mapM
      (·.data.toString)
    unless errors.isEmpty do
      return String.intercalate " | " errors.toList
  ex.toMessageData.toString
LEAN

  if [[ "$PREPROCESS" == loom ]]; then
    cat >> "$output" <<'LEAN'

/-- Loom's abstraction simplification, run before every backend. -/
private def corpusBenchPreprocess : TacticM Unit := do
  evalTactic (← `(tactic| try simp only [loomAbstractionSimp] at *))
  evalTactic (← `(tactic| try solve | simp_all only [loomAbstractionSimp]))
LEAN
  else
    cat >> "$output" <<'LEAN'

private def corpusBenchPreprocess : TacticM Unit := pure ()
LEAN
  fi
}

# lean-smt replays cvc5's Alethe certificate in Lean. An Alethe rule it cannot
# replay is left behind as an open goal rather than reported as an error, so the
# lane checks the goal list itself and emits its own machine record. The record
# uses `CRUSH_PROFILE`'s field layout and reconstruction vocabulary so both
# tools normalize into one report.
write_smt_backend() {
  local output="$1"

  emit_lean >> "$output" <<'LEAN'

private def smtBenchSanitize (value : String) : String :=
  value.replace "\t" " " |>.replace "\n" " " |>.replace "\r" " "

private def smtBenchRecord (decl : String) (goalHash : UInt64)
    (outcome replay detail : String) (nanos : Nat) : String :=
  s!"SMT_PROFILE\t1\t{smtBenchSanitize decl}\t{goalHash}\t{outcome}\t\
{replay}\t{smtBenchSanitize detail}\t{nanos}\t\t"

private def smtBenchContains (text needle : String) : Bool :=
  (text.splitOn needle).length > 1

/-- Classify a lean-smt diagnostic with the shared reconstruction vocabulary.
Kept identical to the Curated lane so one taxonomy covers every corpus. -/
private def smtBenchOutcome (message : String) : String × String :=
  let text := message.toLower
  if smtBenchContains text "either it is false" ||
      smtBenchContains text "could not produce a counter-example" then
    ("sat", "-")
  else if smtBenchContains text "try providing more hints" ||
      smtBenchContains text "solver returned unknown" then
    ("unknown", "-")
  else if smtBenchContains text "failed to reconstruct proof for unsat result" then
    ("reconstruction-failed", "no-certificate")
  else if smtBenchContains text "failed to reconstruct sort" ||
      smtBenchContains text "failed to reconstruct term" ||
      smtBenchContains text "expected a sort, but got" then
    ("reconstruction-failed", "term-gap")
  -- lean-smt's own translators report the first two. The rest are cvc5
  -- rejecting a query lean-smt had already built, which is still an encoding
  -- limit and not a replay one: no proof existed to replay.
  else if smtBenchContains text "no translator matched" ||
      smtBenchContains text "cannot translate" ||
      smtBenchContains text "monomorphization failed" ||
      smtBenchContains text "not declared as a type" ||
      smtBenchContains text "has variable width" ||
      smtBenchContains text "invalid datatype declaration" then
    ("translation-failed", "-")
  else if smtBenchContains text "unexpected check-sat result" then
    ("reconstruction-failed", "certificate-error")
  else if smtBenchContains text "maximum number of heartbeats" ||
      smtBenchContains text "deterministic) timeout" ||
      smtBenchContains text "timed out" then
    ("timeout", "-")
  -- Any other error raised through the cvc5 API. Kept distinct so it is not
  -- silently attributed to certificate replay.
  else if smtBenchContains text "cvc5.error" then
    ("solver-error", "-")
  else
    ("reconstruction-failed", "replay-exception")

private def runCorpusSmt : TacticM Unit := withMainContext do
  let decl := toString ((← Term.getDeclName?).getD `anonymous)
  let goalText := (toString (← ppExpr (← (← getMainGoal).getType)))
    |>.replace "\t" " "
    |>.replace "\n" " "
  let goalHash := hash goalText
  let hints : Array (TSyntax `Smt.Tactic.smtHintElem) ←
    (← corpusBenchHints).mapM fun name => `(Smt.Tactic.smtHintElem| $(mkIdent name):term)
  let start ← IO.monoNanosNow
  -- CoreM's ordinary `try` rethrows heartbeat exhaustion without running the
  -- handler, which would drop this VC's record entirely.
  let failure? ← tryCatchRuntimeEx
    (do
      -- lean-auto's monomorphizer: skip terms it cannot handle, as for lean-auto.
      withOptions (·.setBool `auto.mono.ignoreNonQuasiHigherOrder true) do
        evalTactic (← `(tactic| smt @SMT_CONFIG@ [*, $hints,*]))
      pure none)
    (fun ex => pure (some ex))
  let nanos := (← IO.monoNanosNow) - start
  match failure? with
  | none =>
    let remaining ← getUnsolvedGoals
    if remaining.isEmpty then
      IO.println (smtBenchRecord decl goalHash "alethe-reconstructed" "-" "-" nanos)
    else
      IO.println (smtBenchRecord decl goalHash "reconstruction-failed" "rule-gap"
        s!"{remaining.length} replayed step(s) left as open goals" nanos)
      throwError "lean-smt did not close the goal: \
{remaining.length} open goal(s) remain after proof replay"
  | some ex =>
    let message ← ex.toMessageData.toString
    let (outcome, replay) := smtBenchOutcome message
    IO.println (smtBenchRecord decl goalHash outcome replay message nanos)
    throw ex

elab "corpus_backend" : tactic => runCorpusSmt
LEAN
}

write_backend() {
  local output="$1"
  local backend="$2"
  local trust reconstruct replay_fallback

  if is_smt_lane "$backend"; then
    write_smt_backend "$output"
  elif is_hammer_lane "$backend"; then
    # Five seconds per solver call, as for every lane, and no cap on the whole
    # call, which the other lanes do not have either.
    # Local premise selection: the cloud default would send goals off the machine.
    emit_lean >> "$output" <<'LEAN'

set_library_suggestions open Lean.LibrarySuggestions in sineQuaNonSelector.intersperse currentFile

elab "corpus_bench_hammer" : tactic => withMainContext do
  let hints : Array Term := (← corpusBenchHints).map fun name => mkIdent name
  if hints.isEmpty then
    evalTactic (← `(tactic| hammer))
  else
    evalTactic (← `(tactic| hammer [$hints,*]))
  -- `hammer` returns with the goal open when every strategy fails.
  unless (← getUnsolvedGoals).isEmpty do
    throwError "LeanHammer found no proof: every strategy failed"

macro "corpus_backend" : tactic =>
  `(tactic|
    set_option hammer.solverTimeoutDefault @TIMEOUT@ in
    set_option hammer.wallclockTimeoutDefault 0 in
    set_option auto.mono.ignoreNonQuasiHigherOrder true in
    corpus_bench_hammer)
LEAN
  elif [[ "$backend" == "auto" ]]; then
    # lean-auto querying cvc5 and trusting its verdict, as in the Curated lane.
    emit_lean >> "$output" <<'LEAN'

elab "corpus_backend" : tactic => withMainContext do
  let mut hints : Array (TSyntax ``Auto.hintelem) := #[← `(Auto.hintelem| *)]
  for name in ← corpusBenchHints do
    hints := hints.push (← `(Auto.hintelem| $(mkIdent name):term))
  withOptions (fun opts => opts
      |>.setBool `auto.smt true
      |>.set `auto.smt.solver.name "@SOLVER@"
      |>.set `auto.smt.timeout (@TIMEOUT@ : Nat)
      |>.setBool `auto.smt.trust true
      |>.setBool `auto.native false
      |>.setBool `auto.mono.ignoreNonQuasiHigherOrder true) do
    evalTactic (← `(tactic| auto [$hints,*]))
LEAN
  elif is_crush_lane "$backend"; then
    trust="$(crush_lane_trust "$backend")"
    reconstruct="$(crush_lane_reconstruct "$backend")"
    replay_fallback="$(crush_lane_fallback "$backend")"
    # The call `loom_crush` made, without the preprocessing the harness runs.
    emit_lean >> "$output" <<'LEAN'

elab "corpus_bench_crush" : tactic => withMainContext do
  let terms ← (← corpusBenchHints).mapM fun name => do
    return ((← mkConstWithFreshMVarLevels name), s!"solverHint {name}")
  Crush.runCrush (← getMainGoal) (Crush.Config.ofOptions (← getOptions))
    { terms, allHyps := true, allowPremiseSelection := true }

macro "corpus_backend" : tactic =>
  `(tactic|
    set_option crush.backend "@SOLVER@" in
    set_option crush.timeout @TIMEOUT@ in
    set_option crush.trust "@TRUST@" in
    set_option crush.reconstruct "@RECONSTRUCT@" in
    set_option crush.reconstruct.fallback @REPLAY_FALLBACK@ in
    set_option crush.profile @CRUSH_PROFILE@ in
    set_option crush.profile.machine true in
    set_option trace.crush.inst @CRUSH_TRACE_INST@ in
    set_option trace.crush.replay @CRUSH_TRACE_REPLAY@ in
    corpus_bench_crush)
LEAN
  elif [[ "$backend" == "grind" ]]; then
    emit_lean >> "$output" <<'LEAN'

elab "corpus_backend" : tactic => withMainContext do
  let params : Array (TSyntax `Lean.Parser.Tactic.grindParam) ←
    (← corpusBenchHints).mapM fun name =>
      `(Lean.Parser.Tactic.grindParam| $(mkIdent name):term)
  evalTactic (← `(tactic| grind (splits := @GRIND_SPLITS@) [$params,*]))
LEAN
  else
    # The call `loom_duper` made, without the preprocessing the harness runs.
    emit_lean >> "$output" <<'LEAN'

elab "corpus_bench_duper" : tactic => withMainContext do
  let hints : Array Term := (← corpusBenchHints).map fun name => mkIdent name
  evalTactic (← `(tactic| duper [*, $hints,*]))

macro "corpus_backend" : tactic =>
  `(tactic|
    set_option duper.maxSaturationTime @DUPER_TIMEOUT@ in
    corpus_bench_duper)
LEAN
  fi
}

write_prelude() {
  local output="$1"
  local backend="$2"

  if is_smt_lane "$backend"; then
    printf 'import Smt\n' >> "$output"
  elif is_hammer_lane "$backend"; then
    printf 'import Hammer\n' >> "$output"
  elif [[ "$backend" == auto ]]; then
    printf 'import Auto\n' >> "$output"
  elif [[ "$backend" == duper ]]; then
    printf 'import Duper\n' >> "$output"
  fi
  write_common_prelude "$output"
  write_backend "$output" "$backend"

  cat >> "$output" <<'EOF'

private def corpusBenchContains (text needle : String) : Bool :=
  (text.splitOn needle).length > 1

private def corpusBenchCategory (msg : String) : String :=
  let msg := msg.toLower
  if corpusBenchContains msg "kernel check:" then "kernel"
  else if corpusBenchContains msg "timed out" ||
      corpusBenchContains msg "timeout at" ||
      corpusBenchContains msg "deterministic) timeout" ||
      corpusBenchContains msg "solver exited without a verdict" ||
      corpusBenchContains msg "heartbeat" ||
      corpusBenchContains msg "maxsaturation" ||
      corpusBenchContains msg "saturation time" ||
      corpusBenchContains msg "saturation limit" then "timeout"
  else if corpusBenchContains msg "translation" ||
      corpusBenchContains msg "unsupported" ||
      corpusBenchContains msg "higher-order" ||
      corpusBenchContains msg "cannot translate" ||
      corpusBenchContains msg "cannot encode" then "translation"
  else if corpusBenchContains msg "unknown" then "unknown"
  else if corpusBenchContains msg "not provable" ||
      corpusBenchContains msg "the goal is false" then "sat"
  else if corpusBenchContains msg "reconstruction" ||
      corpusBenchContains msg "alethe" then "reconstruction"
  else "tactic"

/-- One VC: shared preprocessing, then the lane's backend, then the kernel's check of the
proof that was left. A pass records whether preprocessing alone closed the goal
(`preprocess`) or the backend did, after a `CORPUS_AXIOMS` line with the proof's axioms.
The kernel's check is not part of the time: Lean runs it when a declaration is added,
after the tactic has returned. -/
private def runCorpusBench : TacticM Unit := do
  withMainContext do
    let goal <- getMainGoal
    let goalText := (toString (← ppExpr (← goal.getType)))
      |>.replace "\t" " "
      |>.replace "\n" " "
    let goalHash := hash goalText
    let proofName := (← Term.getDeclName?).getD `anonymous
    let saved <- saveState
    let logBefore := (← corpusBenchLog).size
    let closedBy ← IO.mkRef "backend"
    let start <- IO.monoMsNow
    -- CoreM's ordinary `try` deliberately rethrows heartbeat exceptions.
    -- Catch them outside the bounded reader so later VCs can still run.
    let failure? ← tryCatchRuntimeEx
      (do
        Lean.withCurrHeartbeats do
          withTheReader Core.Context
              (fun ctx => { ctx with maxHeartbeats := corpusBenchMaxHeartbeats }) do
            corpusBenchPreprocess
            if (← getUnsolvedGoals).isEmpty then
              closedBy.set "preprocess"
            else
              corpusBenchIntros
              evalTactic (← `(tactic| corpus_backend))
              unless (← getUnsolvedGoals).isEmpty do
                throwError "backend returned without closing the goal"
        pure none)
      (fun ex => pure (some ex))
    let elapsed := (← IO.monoMsNow) - start
    let failure? ← match failure? with
      | some ex => pure (some ex)
      | none =>
        tryCatchRuntimeEx
          (do
            let axioms ← corpusBenchCheckProof goal
            IO.println s!"CORPUS_AXIOMS\t{proofName}\t{goalHash}\t{", ".intercalate (axioms.toList.map toString)}"
            pure none)
          (fun ex => pure (some ex))
    match failure? with
    | none =>
      saved.restore
      IO.println s!"CORPUS_BENCH\t{proofName}\t-\t{goalHash}\tpass\t-\t{elapsed}\t{← closedBy.get}\t{goalText}"
      let goal <- getMainGoal
      let proof <- mkSorry (← goal.getType) true
      goal.assign proof
      replaceMainGoal []
    | some ex =>
      let msg := (← corpusBenchFailureText ex logBefore)
        |>.replace "\t" " "
        |>.replace "\n" " "
      saved.restore
      IO.println s!"CORPUS_BENCH\t{proofName}\t-\t{goalHash}\tfail\t{corpusBenchCategory msg}\t{elapsed}\t{msg}\t{goalText}"
      let goal <- getMainGoal
      let proof <- mkSorry (← goal.getType) true
      goal.assign proof
      replaceMainGoal []

syntax "corpus_bench_solver" : tactic

elab_rules : tactic
  | `(tactic| corpus_bench_solver) => runCorpusBench

macro_rules
  | `(tactic| loom_solver) => `(tactic| corpus_bench_solver)

EOF
}

write_benchmark_file() {
  local source="$1"
  local output="$2"
  local backend="$3"
  local last_import

  last_import="$(awk '/^import / { line = NR } END { print line + 0 }' "$source")"
  [[ "$last_import" -gt 0 ]] || die "no imports found in $source"
  head -n "$last_import" "$source" > "$output"
  write_prelude "$output" "$backend"

  tail -n "+$((last_import + 1))" "$source" |
    sed -E \
      -e 's/loom_solve_async!?([[:space:]]+[0-9]+)?/corpus_bench_goals/g' \
      -e 's/loom_solve[!?]/corpus_bench_goals/g' \
      -e 's/loom_solve/corpus_bench_goals/g' \
      -e 's/corpus_bench_goals/loom_solve/g' \
      -e 's/[[:space:]]*<;>[[:space:]]*try[[:space:]]+loom_crush//g' \
      -e 's/[[:space:]]*<;>[[:space:]]*try[[:space:]]+loom_auto//g' \
      -e 's/[[:space:]]*<;>[[:space:]]*try[[:space:]]+loom_duper//g' \
      -e 's/[[:space:]]*<;>[[:space:]]*loom_crush//g' \
      -e 's/[[:space:]]*<;>[[:space:]]*loom_auto//g' \
      -e 's/[[:space:]]*<;>[[:space:]]*loom_duper//g' \
      -e 's/[[:space:]]*<;>[[:space:]]*loom_smt[[:space:]]+\[\*\]//g' \
      -e 's/loom_crush/corpus_bench_solver/g' \
      -e 's/loom_auto/corpus_bench_solver/g' \
      -e 's/loom_duper/corpus_bench_solver/g' \
      -e 's/loom_smt[[:space:]]+\[[^]]*\]/corpus_bench_solver/g' \
      -e 's/^([[:space:]]*set_option[[:space:]]+maxHeartbeats)[[:space:]]+[0-9]+([[:space:]]+in)?[[:space:]]*$/\1 0\2/' \
      >> "$output"
}

write_loom_fixture() {
  local output="$1"
  local backend="$2"
  printf 'import CaseStudies.Tactic\n' > "$output"
  write_prelude "$output" "$backend"
  cat >> "$output" <<'EOF'

example (balance amount oldBalance : Int)
    (h : balance + amount = oldBalance) :
    balance = oldBalance - amount := by
  corpus_bench_solver

example (arr : Nat -> Int) (i : Nat) (mx mx' : Int)
    (h : forall j, j < i -> arr j <= mx)
    (hmx' : mx' = if arr i >= mx then arr i else mx) :
    forall j, j < i + 1 -> arr j <= mx' := by
  corpus_bench_solver

example (arr arr' : Nat -> Int) (i : Nat) (key : Int)
    (hupd : forall k, arr' k = if k = i then key else arr k)
    (h : forall j, j < i -> arr j <= key) (hkey : arr i <= key) :
    forall j, j <= i -> arr' j <= key := by
  corpus_bench_solver

example (sum rest total : Int)
    (hinvariant : sum + rest = total) (hnonnegative : 0 <= sum) :
    sum + rest = total /\ 0 <= sum := by
  corpus_bench_solver
EOF
}

append_records() {
  local suite="$1"
  local backend="$2"
  local ref="$3"
  local commit="$4"
  local toolchain="$5"
  local repeat="$6"
  local file="$7"
  local log="$8"

  awk -v suite="$suite" -v backend="$backend" -v ref="$ref" \
      -v commit="$commit" -v toolchain="$toolchain" -v repeat="$repeat" \
      -v file="$file" -v measurements="$MEASUREMENTS" '
    BEGIN { FS = OFS = "\t"; occurrence = 0 }
    {
      if (index($0, "CORPUS_BENCH\t") != 1) next
      split($0, result, "\t")
      occurrence++
      print suite, backend, ref, commit, toolchain, repeat, file,
            result[2], occurrence, result[4], result[5], result[6],
            result[7], result[8], result[9]
      vcKey = file "|" occurrence "|" result[4]
      print suite, backend, repeat, vcKey, result[5], result[6],
            result[7], result[8] >> measurements
    }
  ' "$log" >> "$RESULTS"
}

append_profile_records() {
  local suite="$1"
  local backend="$2"
  local repeat="$3"
  local file="$4"
  local log="$5"

  awk -v suite="$suite" -v lane="$backend" -v repeat="$repeat" \
      -v file="$file" -v profiles="$PROFILES" '
    BEGIN { FS = OFS = "\t"; pending = 0; occurrence = 0 }
    {
      if (index($0, "CRUSH_PROFILE\t") == 1 ||
          index($0, "SMT_PROFILE\t") == 1) {
        split($0, profile, "\t")
        pending++
        declaration[pending] = profile[3]
        profileHash[pending] = profile[4]
        outcome[pending] = profile[5]
        replay[pending] = profile[6]
        detail[pending] = profile[7]
        totalNanos[pending] = profile[8]
        phases[pending] = profile[9]
        metrics[pending] = profile[10]
        next
      }
      if (index($0, "CORPUS_BENCH\t") != 1) next
      split($0, result, "\t")
      occurrence++
      vcKey = file "|" occurrence "|" result[4]
      for (i = 1; i <= pending; i++) {
        print suite, lane, repeat, vcKey, declaration[i], profileHash[i],
              outcome[i], replay[i], detail[i], totalNanos[i], phases[i],
              metrics[i] >> profiles
        delete declaration[i]
        delete profileHash[i]
        delete outcome[i]
        delete replay[i]
        delete detail[i]
        delete totalNanos[i]
        delete phases[i]
        delete metrics[i]
      }
      pending = 0
    }
  ' "$log"
}

remove_checkpoint_rows() {
  local suite="$1"
  local backend="$2"
  local repeat="$3"
  local label="$4"
  local temporary="$OUT_DIR/.resume.$$.tsv"

  awk -F '\t' -v OFS='\t' -v suite="$suite" -v backend="$backend" \
    -v repeat="$repeat" -v file="$label" \
    'NR == 1 || !($1 == suite && $2 == backend && $6 == repeat && $7 == file)' \
    "$RESULTS" > "$temporary" && mv "$temporary" "$RESULTS"
  awk -F '\t' -v OFS='\t' -v suite="$suite" -v backend="$backend" \
    -v repeat="$repeat" -v file="$label" \
    'NR == 1 || !($1 == suite && $2 == backend && $3 == repeat && $4 == file)' \
    "$RUNS" > "$temporary" && mv "$temporary" "$RUNS"
  awk -F '\t' -v OFS='\t' -v suite="$suite" -v backend="$backend" \
    -v repeat="$repeat" -v file="$label" '
      NR == 1 || !($1 == suite && $2 == backend && $3 == repeat &&
        substr($4, 1, length(file) + 1) == file "|")
    ' "$MEASUREMENTS" > "$temporary" && mv "$temporary" "$MEASUREMENTS"
  awk -F '\t' -v OFS='\t' -v suite="$suite" -v backend="$backend" \
    -v repeat="$repeat" -v file="$label" '
      NR == 1 || !($1 == suite && $2 == backend && $3 == repeat &&
        substr($4, 1, length(file) + 1) == file "|")
    ' "$PROFILES" > "$temporary" && mv "$temporary" "$PROFILES"
  awk -F '\t' -v OFS='\t' -v suite="$suite" -v backend="$backend" \
    -v repeat="$repeat" -v file="$label" \
    'NR == 1 || !($1 == suite && $2 == backend && $3 == repeat && $4 == file)' \
    "$CHECKPOINTS" > "$temporary" && mv "$temporary" "$CHECKPOINTS"
}

checkpoint_complete() {
  local suite="$1" backend="$2" repeat="$3" file="$4"
  is_true "$RESUME" || return 1
  awk -F '\t' -v suite="$suite" -v backend="$backend" \
    -v repeat="$repeat" -v file="$file" '
      NR > 1 && $1 == suite && $2 == backend && $3 == repeat && $4 == file {
        found = 1
      }
      END { exit !found }
    ' "$CHECKPOINTS"
}

lane_pending() {
  local suite="$1" backend="$2" repeat file
  shift 2
  for ((repeat = 1; repeat <= REPEATS; repeat++)); do
    for file in "$@"; do
      checkpoint_complete "$suite" "$backend" "$repeat" "$file" || return 0
    done
  done
  return 1
}

run_lean_file() {
  local suite="$1"
  local backend="$2"
  local ref="$3"
  local tree="$4"
  local repeat="$5"
  local label="$6"
  local generated="$7"
  local log="$OUT_DIR/logs/$suite/$backend/${label//\//_}.$repeat.log"
  local started elapsed exit_code vc_count commit toolchain truncated message
  local dynlib

  if checkpoint_complete "$suite" "$backend" "$repeat" "$label"; then
    printf 'checkpoint: skipping %s %s run %s: %s\n' \
      "$suite" "$backend" "$repeat" "$label"
    return
  fi
  if is_true "$RESUME"; then
    remove_checkpoint_rows "$suite" "$backend" "$repeat" "$label"
  fi

  commit="$(git -C "$tree" rev-parse HEAD)"
  toolchain="$(tr -d '\r\n' < "$tree/lean-toolchain")"
  printf '%-9s %-5s run %s: %s\n' "$suite" "$backend" "$repeat" "$label"
  started="$(date +%s)"
  if is_crush_lane "$backend"; then
    "$CRUSH_ROOT/scripts/with-local-crush.sh" "$tree" \
      "-DElab.async=false" "-DmaxHeartbeats=0" \
      "-DmaxRecDepth=$MAX_RECURSION_DEPTH" \
      "$generated" > "$log" 2>&1
  elif is_smt_lane "$backend" || is_hammer_lane "$backend"; then
    dynlib="$(cvc5_dynlib_path "$tree")" ||
      die "cvc5 bindings are not built in $tree; $backend cannot load them"
    (cd "$tree" && lake env lean "-DElab.async=false" "-DmaxHeartbeats=0" \
      "-DmaxRecDepth=$MAX_RECURSION_DEPTH" "--load-dynlib=$dynlib" \
      "$generated") > "$log" 2>&1
  else
    (cd "$tree" && lake env lean "-DElab.async=false" "-DmaxHeartbeats=0" \
      "-DmaxRecDepth=$MAX_RECURSION_DEPTH" "$generated") \
      > "$log" 2>&1
  fi
  exit_code=$?
  elapsed="$(( $(date +%s) - started ))"
  truncated="false"
  message="-"
  if grep -qE \
      '^.*:[0-9]+:[0-9]+: error: .*maximum number of heartbeats' "$log"; then
    truncated="true"
    message="declaration heartbeat exhaustion"
    TRUNCATED_RUNS=$((TRUNCATED_RUNS + 1))
    printf 'warning: %s %s was truncated by its declaration heartbeat limit\n' \
      "$suite" "$label" >&2
  fi
  vc_count="$(awk '/CORPUS_BENCH\t/ { n++ } END { print n + 0 }' "$log")"
  append_records "$suite" "$backend" "$ref" "$commit" "$toolchain" \
    "$repeat" "$label" "$log"
  append_profile_records "$suite" "$backend" "$repeat" "$label" "$log"
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
    "$suite" "$backend" "$repeat" "$label" "$exit_code" "$elapsed" "$vc_count" \
    "$truncated" "$message" \
    >> "$RUNS"
  if [[ "$truncated" == "false" ]]; then
    printf '%s\t%s\t%s\t%s\n' "$suite" "$backend" "$repeat" "$label" \
      >> "$CHECKPOINTS"
  fi
}

run_fixture() {
  local backend="$1"
  local ref="$2"
  local tree="$3"
  local repeat generated
  mkdir -p "$TMP_ROOT/generated/loom/$backend" "$OUT_DIR/logs/loom/$backend"
  generated="$TMP_ROOT/generated/loom/$backend/LoomBackend.lean"
  write_loom_fixture "$generated" "$backend"
  for repeat in $(seq 1 "$REPEATS"); do
    run_lean_file "loom" "$backend" "$ref" "$tree" "$repeat" \
      "LoomBackend.lean" "$generated"
  done
}

run_files() {
  local suite="$1"
  local backend="$2"
  local ref="$3"
  local tree="$4"
  shift 4
  local files=("$@")
  local repeat file source generated

  mkdir -p "$TMP_ROOT/generated/$suite/$backend" "$OUT_DIR/logs/$suite/$backend"
  for repeat in $(seq 1 "$REPEATS"); do
    for file in "${files[@]}"; do
      if checkpoint_complete "$suite" "$backend" "$repeat" "$file"; then
        printf 'checkpoint: skipping %s %s run %s: %s\n' \
          "$suite" "$backend" "$repeat" "$file"
        continue
      fi
      source="$tree/$file"
      if [[ ! -f "$source" ]]; then
        if is_true "$RESUME"; then
          remove_checkpoint_rows "$suite" "$backend" "$repeat" "$file"
        fi
        printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
          "$suite" "$backend" "$repeat" "$file" "missing" "0" "0" \
          "true" "source file missing" \
          >> "$RUNS"
        continue
      fi
      generated="$TMP_ROOT/generated/$suite/$backend/${file//\//_}"
      write_benchmark_file "$source" "$generated" "$backend"
      run_lean_file "$suite" "$backend" "$ref" "$tree" "$repeat" "$file" "$generated"
    done
  done
}

write_reports() {
  awk -F '\t' '
    BEGIN {
      OFS = "\t"
      print "suite", "backend", "attempted", "passed", "failed", "pass_pct",
            "total_ms", "mean_ms", "min_ms", "max_ms", "successful_mean_ms"
    }
    NR > 1 {
      key = $1 SUBSEP $2
      seen[key] = 1
      attempted[key]++
      total[key] += $13
      if (!(key in minimum) || $13 < minimum[key]) minimum[key] = $13
      if (!(key in maximum) || $13 > maximum[key]) maximum[key] = $13
      if ($11 == "pass") {
        passed[key]++
        elapsed[key] += $13
      }
    }
    END {
      for (key in seen) {
        split(key, p, SUBSEP)
        failed = attempted[key] - passed[key]
        pct = attempted[key] ? 100 * passed[key] / attempted[key] : 0
        successfulMean = passed[key] ? elapsed[key] / passed[key] : 0
        printf "%s\t%s\t%d\t%d\t%d\t%.1f\t%.1f\t%.1f\t%.1f\t%.1f\t%.1f\n",
          p[1], p[2], attempted[key], passed[key], failed, pct,
          total[key], attempted[key] ? total[key] / attempted[key] : 0,
          minimum[key], maximum[key], successfulMean
      }
    }
  ' "$RESULTS" > "$SUMMARY"

}

check_repo "$CRUSH_ROOT" "lean-crush"
if ! is_true "$RUN_AUTO" && ! is_true "$RUN_CRUSH" && ! is_true "$RUN_DUPER" &&
    ! is_true "$RUN_GRIND" && ! is_true "$RUN_SMT" && ! is_true "$RUN_HAMMER"; then
  die "at least one backend must be enabled"
fi
if is_true "$RUN_SMT" && [[ "$SOLVER" != "cvc5" ]]; then
  die "RUN_SMT requires SOLVER=cvc5; lean-smt drives cvc5 through in-process bindings"
fi
case "$RESUME" in
  true|false) ;;
  *) die "RESUME must be true or false" ;;
esac
case "$PREPROCESS" in
  loom|none) ;;
  *) die "PREPROCESS must be loom or none" ;;
esac

mkdir -p "$OUT_DIR/logs"
printf 'Building local Crush\n'
if ! (cd "$CRUSH_ROOT" && lake build Crush) \
    > "$OUT_DIR/build-crush.log" 2>&1; then
  tail -n 80 "$OUT_DIR/build-crush.log" >&2
  die "local Crush build failed"
fi

if is_true "$RUN_CURATED" && [[ -n "$CURATED_REPO" ]]; then
  # The suite keeps one backend per branch and builds a tree for each, so it
  # provisions itself. Only a caller-supplied checkout is resolved here.
  CURATED_REPO="$(cd "$CURATED_REPO" && pwd)"
  check_repo "$CURATED_REPO" "Curated"
fi
if is_true "$RUN_LOOM" || is_true "$RUN_CASHMERE"; then
  if [[ -z "$LOOM_REPO" ]]; then
    LOOM_REPO="$(benchmark_ensure_repo "Loom" "$LOOM_REPO_URL" \
      "$LOOM_CRUSH_REF" "$BENCHMARK_SOURCE_CACHE/loom")" || die "failed to provision Loom"
  else
    LOOM_REPO="$(cd "$LOOM_REPO" && pwd)"
  fi
  check_repo "$LOOM_REPO" "Loom"
  check_ref "$LOOM_REPO" "$LOOM_CRUSH_REF"
fi
if is_true "$RUN_VELVET"; then
  if [[ -z "$VELVET_REPO" ]]; then
    VELVET_REPO="$(benchmark_ensure_repo "Velvet" "$VELVET_REPO_URL" \
      "$VELVET_CRUSH_REF" "$BENCHMARK_SOURCE_CACHE/velvet")" || die "failed to provision Velvet"
  else
    VELVET_REPO="$(cd "$VELVET_REPO" && pwd)"
  fi
  check_repo "$VELVET_REPO" "Velvet"
  check_ref "$VELVET_REPO" "$VELVET_CRUSH_REF"
fi

initialize_tsv() {
  local file="$1"
  local header="$2"
  if ! is_true "$RESUME" || [[ ! -f "$file" ]]; then
    printf '%b\n' "$header" > "$file"
  fi
}

legacy_checkpoints=false
if is_true "$RESUME" && [[ ! -f "$CHECKPOINTS" ]]; then
  legacy_checkpoints=true
fi

initialize_tsv "$RESULTS" 'suite\tbackend\tref\tcommit\ttoolchain\trepeat\tfile\tproof\tvc\tgoal_hash\tstatus\tcategory\tmilliseconds\tmessage\tgoal'
initialize_tsv "$RUNS" 'suite\tbackend\trepeat\tfile\texit_code\twall_seconds\tvc_count\ttruncated\tmessage'
initialize_tsv "$METADATA" 'suite\tbackend\tref\tcommit\ttoolchain\tsolver\ttimeout\tduper_timeout\tvc_max_heartbeats\tmax_rec_depth\tcrush_trust\tcrush_reconstruct\tcrush_commit\tduper_commit\tcrush_dirty\tworktree\tcrush_profile\tcrush_trace_replay\tsmt_commit\tsmt_timeout\tsmt_mono\thammer_commit\tpreprocess'
initialize_tsv "$MEASUREMENTS" 'suite\tlane\trepeat\tvc_key\tstatus\tcategory\tmilliseconds\tmessage'
initialize_tsv "$PROFILES" 'suite\tlane\trepeat\tvc_key\tdeclaration\tgoal_hash\toutcome\treplay\tdetail\ttotal_nanos\tphases\tmetrics'
initialize_tsv "$CHECKPOINTS" 'suite\tbackend\trepeat\tfile'
if is_true "$legacy_checkpoints"; then
  awk -F '\t' -v OFS='\t' 'NR > 1 && $8 == "false" { print $1, $2, $3, $4 }' \
    "$RUNS" >> "$CHECKPOINTS"
fi

if is_true "$RUN_CURATED"; then
  printf 'Running Curated focused suite\n'
  curated_out="$OUT_DIR/curated"
  if [[ -z "$CURATED_PROFILES" ]]; then
    curated_profiles=()
    if is_true "$RUN_AUTO"; then
      curated_profiles+=("auto-smt")
    fi
    if is_true "$RUN_DUPER"; then
      curated_profiles+=("duper-only")
    fi
    if is_true "$RUN_CRUSH"; then
      for lane in "${CRUSH_LANES[@]}"; do
        curated_profiles+=("$lane")
      done
    fi
    if is_true "$RUN_SMT"; then
      curated_profiles+=("smt-only")
    fi
    if is_true "$RUN_HAMMER"; then
      curated_profiles+=("$HAMMER_LANE")
    fi
    if is_true "$RUN_GRIND"; then
      curated_profiles+=("grind-only")
    fi
    CURATED_PROFILES="${curated_profiles[*]}"
  fi
  if CURATED_REPO="$CURATED_REPO" CURATED_TREES="${CURATED_TREES:-$CRUSH_ROOT/BenchmarkResults/curated-trees}" \
      REPEATS="$REPEATS" OUT_DIR="$curated_out" \
      RESUME="$RESUME" \
      PROFILES="$CURATED_PROFILES" \
      SOLVER="$SOLVER" TIMEOUT="$TIMEOUT" DUPER_TIMEOUT="$DUPER_TIMEOUT" \
      MAX_HEARTBEATS="$MAX_HEARTBEATS" CRUSH_PROFILE="$CRUSH_PROFILE" \
      MAX_RECURSION_DEPTH="$MAX_RECURSION_DEPTH" \
      SMT_TIMEOUT="${SMT_TIMEOUT:-$TIMEOUT}" SMT_MONO="${SMT_MONO:-true}" \
      "$CRUSH_ROOT/scripts/benchmark-curated.sh" \
      > "$OUT_DIR/curated.log" 2>&1; then
    tail -n 12 "$OUT_DIR/curated.log"
  else
    tail -n 80 "$OUT_DIR/curated.log" >&2
    die "Curated benchmark failed"
  fi
fi

CASHMERE_FILES=(
  "CaseStudies/Cashmere/Cashmere.lean"
  "CaseStudies/Cashmere/CashmereIncorrectnessLogic.lean"
)

VELVET_FILES=(
  "Velvet/Examples/EncodeDecodeStr.lean"
  "Velvet/Examples/Examples.lean"
  "Velvet/Examples/Examples_Total.lean"
  "Velvet/Examples/GCD.lean"
  "Velvet/Examples/IsNonPrime.lean"
  "Velvet/Examples/IsSorted.lean"
  "Velvet/Examples/MaxElem.lean"
  "Velvet/Examples/MemAlloc.lean"
  "Velvet/Examples/Recursion.lean"
  "Velvet/Examples/SmallHeartBeats.lean"
  "Velvet/Examples/SpMSpV_Example.lean"
  "Velvet/Examples/SubstringSearch.lean"
  "Velvet/Examples/SumOfDigits.lean"
  "Velvet/Examples/TestLoopControl.lean"
  "Velvet/Examples/TestMatch.lean"
  "Velvet/Examples/Total_Partial_example.lean"
)

if [[ -n "$CASHMERE_CASES" ]]; then
  read -r -a CASHMERE_FILES <<< "$CASHMERE_CASES"
fi
if [[ -n "$VELVET_CASES" ]]; then
  read -r -a VELVET_FILES <<< "$VELVET_CASES"
fi

# Provision one environment at a time. The Crush modes and grind share a
# tree; Loom and Cashmere also share their backend trees. Finish every user
# of a tree before releasing it, without touching any measurement settings.
group_lane_pending() {
  local family="$1" lane="$2"
  if [[ "$family" == loom ]]; then
    if is_true "$RUN_LOOM" && lane_pending loom "$lane" LoomBackend.lean; then
      return 0
    fi
    if is_true "$RUN_CASHMERE" &&
        lane_pending cashmere "$lane" "${CASHMERE_FILES[@]}"; then
      return 0
    fi
    return 1
  fi
  lane_pending velvet "$lane" "${VELVET_FILES[@]}"
}

run_backend_group() {
  local family="$1" kind="$2" repo="$3" ref="$4" configured="$5"
  shift 5
  local label="$family-$kind" tree lane
  local pending=() targets=()
  for lane in "$@"; do
    if group_lane_pending "$family" "$lane"; then
      pending+=("$lane")
    fi
  done
  if [[ "${#pending[@]}" == 0 ]]; then
    printf 'checkpoint: all %s measurements complete; skipping build\n' "$label"
    if is_patched_kind "$kind" && [[ -z "$configured" && -n "$SMT_TREE_ROOT" ]] &&
        is_true "$RECLAIM_BUILD_TREES" && ! is_true "$KEEP_WORKTREES"; then
      benchmark_release_worktree "$repo" "$SMT_TREE_ROOT/$label" ||
        die "failed to reclaim completed build tree $SMT_TREE_ROOT/$label"
    fi
    return 0
  fi

  if is_patched_kind "$kind"; then
    resolve_patched_tree "$configured" "$repo" "$ref" "$label"
    tree="$RESOLVED_PATCHED_TREE"
  elif [[ -n "$configured" ]]; then
    tree="$(cd "$configured" && pwd)" || die "$label tree not found: $configured"
  else
    add_worktree "$repo" "$ref" "$label"
    tree="$ADDED_WORKTREE"
  fi
  [[ "$(git -C "$tree" rev-parse HEAD)" == \
      "$(git -C "$tree" rev-parse "${ref}^{commit}")" ]] ||
    die "$label tree is not at $ref"
  if [[ "$family" == loom ]]; then
    targets=(CaseStudies.Tactic CaseStudies.Cashmere.Syntax_Cashmere)
  else
    targets=(Velvet.Std)
  fi
  if is_patched_kind "$kind"; then
    provision_patched_tree "$kind" "$label" "$tree" "$family-hammer"
    targets+=("$(patched_package "$kind")")
  fi
  prepare_tree "$label" "$tree" "${targets[@]}"
  if is_patched_kind "$kind"; then
    cvc5_dynlib_path "$tree" >/dev/null ||
      die "the $label build produced no cvc5 bindings"
    # Without its Zipperposition binary LeanHammer only warns and drops a strategy.
    compgen -G "$tree/.lake/packages/auto/.lake/build/zipperposition*" >/dev/null ||
      die "the $label build has no Zipperposition binary for LeanHammer"
  fi

  for lane in "${pending[@]}"; do
    if [[ "$family" == loom ]]; then
      if is_true "$RUN_LOOM" && lane_pending loom "$lane" LoomBackend.lean; then
        record_metadata loom "$lane" "$ref" "$tree"
        run_fixture "$lane" "$ref" "$tree"
      fi
      if is_true "$RUN_CASHMERE" &&
          lane_pending cashmere "$lane" "${CASHMERE_FILES[@]}"; then
        record_metadata cashmere "$lane" "$ref" "$tree"
        run_files cashmere "$lane" "$ref" "$tree" "${CASHMERE_FILES[@]}"
      fi
    else
      record_metadata velvet "$lane" "$ref" "$tree"
      run_files velvet "$lane" "$ref" "$tree" "${VELVET_FILES[@]}"
    fi
  done
  release_worktree "$tree"
}

shared_crush_lanes=()
if is_true "$RUN_CRUSH"; then
  shared_crush_lanes=("${CRUSH_LANES[@]}")
fi
if is_true "$RUN_GRIND"; then
  shared_crush_lanes+=(grind)
fi
baseline_lanes=()
is_true "$RUN_AUTO" && baseline_lanes+=(auto)
is_true "$RUN_DUPER" && baseline_lanes+=(duper)
is_true "$RUN_SMT" && baseline_lanes+=("$SMT_LANE")
is_true "$RUN_HAMMER" && baseline_lanes+=("$HAMMER_LANE")

if is_true "$RUN_LOOM" || is_true "$RUN_CASHMERE"; then
  if [[ "${#shared_crush_lanes[@]}" -gt 0 ]]; then
    run_backend_group loom crush "$LOOM_REPO" "$LOOM_CRUSH_REF" "$LOOM_CRUSH_TREE" \
      "${shared_crush_lanes[@]}"
  fi
  if [[ "${#baseline_lanes[@]}" -gt 0 ]]; then
    run_backend_group loom baselines "$LOOM_REPO" "$LOOM_CRUSH_REF" "$LOOM_BASELINES_TREE" \
      "${baseline_lanes[@]}"
  fi
fi

if is_true "$RUN_VELVET"; then
  if [[ "${#shared_crush_lanes[@]}" -gt 0 ]]; then
    run_backend_group velvet crush "$VELVET_REPO" "$VELVET_CRUSH_REF" "$VELVET_CRUSH_TREE" \
      "${shared_crush_lanes[@]}"
  fi
  if [[ "${#baseline_lanes[@]}" -gt 0 ]]; then
    run_backend_group velvet baselines "$VELVET_REPO" "$VELVET_CRUSH_REF" \
      "$VELVET_BASELINES_TREE" "${baseline_lanes[@]}"
  fi
fi
write_reports
if ! python3 "$SCRIPT_DIR/benchmark-report.py" \
    --measurements "$MEASUREMENTS" --profiles "$PROFILES" \
    --out-dir "$OUT_DIR" --require-uniform-headline; then
  die "failed to generate measurement reports"
fi

printf '\nAll-VC headline summary:\n'
column -t -s $'\t' "$OUT_DIR/headline-summary.tsv" 2>/dev/null ||
  cat "$OUT_DIR/headline-summary.tsv"
printf '\nMatched-VC comparison:\n'
column -t -s $'\t' "$COMPARISON" 2>/dev/null || cat "$COMPARISON"
printf '\nReconstruction coverage:\n'
column -t -s $'\t' "$OUT_DIR/reconstruction-summary.tsv" 2>/dev/null ||
  cat "$OUT_DIR/reconstruction-summary.tsv"
printf '\nReconstruction failures:\n'
column -t -s $'\t' "$OUT_DIR/reconstruction-failures.tsv" 2>/dev/null ||
  cat "$OUT_DIR/reconstruction-failures.tsv"
printf '\nAlethe replay scaling:\n'
column -t -s $'\t' "$OUT_DIR/alethe-replay-scaling-summary.tsv" 2>/dev/null ||
  cat "$OUT_DIR/alethe-replay-scaling-summary.tsv"
printf '\nResults: %s\n' "$OUT_DIR"

if [[ "$TRUNCATED_RUNS" -gt 0 ]]; then
  die "$TRUNCATED_RUNS benchmark run(s) were truncated before all VCs were emitted"
fi

missing_headline="$(
  awk -F '\t' 'NR > 1 { missing += $8 } END { print missing + 0 }' \
    "$OUT_DIR/headline-summary.tsv"
)"
if [[ "$missing_headline" -gt 0 ]]; then
  die "$missing_headline headline VC attempt(s) are missing"
fi

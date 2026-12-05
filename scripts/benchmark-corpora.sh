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

LOOM_AUTO_TREE="${LOOM_AUTO_TREE:-}"
LOOM_CRUSH_TREE="${LOOM_CRUSH_TREE:-}"
LOOM_DUPER_TREE="${LOOM_DUPER_TREE:-}"
VELVET_AUTO_TREE="${VELVET_AUTO_TREE:-}"
VELVET_CRUSH_TREE="${VELVET_CRUSH_TREE:-}"
VELVET_DUPER_TREE="${VELVET_DUPER_TREE:-}"
LOOM_SMT_TREE="${LOOM_SMT_TREE:-}"
VELVET_SMT_TREE="${VELVET_SMT_TREE:-}"

CURATED_PROFILES="${CURATED_PROFILES:-}"
LOOM_AUTO_REF="${LOOM_AUTO_REF:-78928abc9054b31d0bea85985496490baae95244}"
LOOM_CRUSH_REF="${LOOM_CRUSH_REF:-ec16b95ff8bbd047248de031cabd3160847e4b1b}"
LOOM_DUPER_REF="${LOOM_DUPER_REF:-616f9cd8db660dcd74a1c92b0d19bb50420e1c59}"
VELVET_AUTO_REF="${VELVET_AUTO_REF:-d254391d5e84546f96576e5b67dfb6bafe9fc301}"
VELVET_CRUSH_REF="${VELVET_CRUSH_REF:-e90d79341bb8ef510ec868623e74cfe98feaa4e8}"
VELVET_DUPER_REF="${VELVET_DUPER_REF:-5a1180338958908323a921255a8d158cf1f26c95}"
# The lean-smt lane measures the Crush revision of each corpus so both see
# byte-identical verification conditions; only the backend tactic differs.
LOOM_SMT_REF="${LOOM_SMT_REF:-$LOOM_CRUSH_REF}"
VELVET_SMT_REF="${VELVET_SMT_REF:-$VELVET_CRUSH_REF}"

REPEATS="${REPEATS:-1}"
TIMEOUT="${TIMEOUT:-5}"
DUPER_TIMEOUT="${DUPER_TIMEOUT:-5}"
SOLVER="${SOLVER:-cvc5}"
CRUSH_MODES="${CRUSH_MODES:-verify core alethe portfolio}"
CRUSH_PROFILE="${CRUSH_PROFILE:-true}"
CRUSH_TRACE_INST="${CRUSH_TRACE_INST:-false}"
CRUSH_TRACE_REPLAY="${CRUSH_TRACE_REPLAY:-false}"
MAX_HEARTBEATS="${MAX_HEARTBEATS:-1000000}"
MAX_RECURSION_DEPTH="${MAX_RECURSION_DEPTH:-1000000}"
GRIND_SPLITS="${GRIND_SPLITS:-20}"
SMT_REPO_URL="${SMT_REPO_URL:-https://github.com/ufmg-smite/lean-smt.git}"
SMT_REV="${SMT_REV:-e50256657e5d213241005bcf353f28d13f3e6ea7}"
SMT_TIMEOUT="${SMT_TIMEOUT:-$TIMEOUT}"
SMT_MONO="${SMT_MONO:-true}"
# Where the lean-smt trees live. A corpus lean-smt lane needs the corpus
# Mathlib build plus lean-smt's, so the trees are worth keeping between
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
# measures (see `provision_smt_tree`). Off by default because that mutates
# the tree's lakefile and manifest.
RUN_SMT="${RUN_SMT:-false}"
RUN_CURATED="${RUN_CURATED:-true}"
RUN_LOOM="${RUN_LOOM:-true}"
RUN_CASHMERE="${RUN_CASHMERE:-true}"
RUN_VELVET="${RUN_VELVET:-true}"
USE_MATHLIB_CACHE="${USE_MATHLIB_CACHE:-true}"
KEEP_WORKTREES="${KEEP_WORKTREES:-false}"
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

smt_config="(timeout := $SMT_TIMEOUT)"
if is_true "$SMT_MONO"; then
  smt_config="+mono $smt_config"
fi

crush_lane_trust() {
  case "$1" in
    crush-verify) printf 'trust\n' ;;
    crush-core|crush-alethe|crush-portfolio) printf 'reconstruct\n' ;;
    *) printf '%s\n' '-' ;;
  esac
}

crush_lane_reconstruct() {
  case "$1" in
    crush-core) printf 'core\n' ;;
    crush-alethe) printf 'alethe\n' ;;
    crush-verify|crush-portfolio) printf 'auto\n' ;;
    *) printf '%s\n' '-' ;;
  esac
}

# `crush.reconstruct "alethe"` falls back to core reconstruction by default; the strict
# Alethe lane turns that off so it counts certificate replay alone.
crush_lane_fallback() {
  case "$1" in
    crush-alethe) printf 'false\n' ;;
    *) printf 'true\n' ;;
  esac
}

CRUSH_LANES=()
if is_true "$RUN_CRUSH"; then
  for mode in $CRUSH_MODES; do
    case "$mode" in
      verify|core|alethe|portfolio)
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
      git -C "$repo" worktree remove --force "$path" >/dev/null 2>&1 || true
    done
  fi
  rm -rf "$TMP_ROOT"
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

# The pinned Loom and Velvet revisions predate lean-smt, so the lane has to add
# the dependency to the corpus it measures. The edit is a recorded patch under
# scripts/patches, applied the same way as the PLean grind backend, so a run is
# reproducible from the pinned revision alone. It touches only the root lakefile:
# `lake update Smt` then resolves the new require by name and leaves every
# revision the corpus already pinned exactly where it was, which
# `assert_smt_update_kept_pins` verifies rather than assumes. Measuring against
# a re-resolved Mathlib would make this lane incomparable to the others.
smt_patch_marker='require Smt from git'

apply_smt_patch() {
  local label="$1"
  local tree="$2"
  local patch_name="$3"
  local patch_file="$TMP_ROOT/$patch_name.patch"

  sed -e "s|@SMT_REPO_URL@|$SMT_REPO_URL|g" -e "s|@SMT_REV@|$SMT_REV|g" \
    "$SCRIPT_DIR/patches/$patch_name.patch.in" > "$patch_file"
  if ! patch -d "$tree" -p1 --forward --batch < "$patch_file"; then
    die "failed to apply the pinned lean-smt patch to $label"
  fi
}

validate_smt_tree() {
  local label="$1"
  local tree="$2"

  grep -Fq "$smt_patch_marker \"$SMT_REPO_URL\" @ \"$SMT_REV\"" \
      "$tree/lakefile.lean" ||
    die "$label is not patched for lean-smt $SMT_REV"
}

assert_smt_update_kept_pins() {
  local before="$1"
  local after="$2"
  local rev="$3"

  if ! python3 - "$before" "$after" "$rev" <<'PYTHON'
import json
import sys


def pins(path):
    with open(path, encoding="utf-8") as stream:
        manifest = json.load(stream)
    return {
        package["name"]: package.get("rev")
        for package in manifest.get("packages", [])
    }


before, after, expected = pins(sys.argv[1]), pins(sys.argv[2]), sys.argv[3]
moved = sorted(name for name, rev in before.items() if after.get(name) != rev)
for name in moved:
    print(
        f"error: {name} moved from {before[name]} to {after.get(name)}",
        file=sys.stderr,
    )
if after.get("Smt") != expected:
    print(
        f"error: Smt resolved to {after.get('Smt')}, expected {expected}",
        file=sys.stderr,
    )
    moved.append("Smt")
raise SystemExit(1 if moved else 0)
PYTHON
  then
    die "lean-smt resolution disturbed the pinned dependency graph"
  fi
}

provision_smt_tree() {
  local label="$1"
  local tree="$2"
  local patch_name="$3"
  local manifest="$tree/lake-manifest.json"
  local before="$TMP_ROOT/manifest-before-$label.json"

  if grep -Fq "$smt_patch_marker" "$tree/lakefile.lean"; then
    printf 'Reusing the patched %s tree\n' "$label"
    validate_smt_tree "$label" "$tree"
    return
  fi
  apply_smt_patch "$label" "$tree" "$patch_name"
  validate_smt_tree "$label" "$tree"
  cp "$manifest" "$before" || die "$label has no lake manifest to compare"
  printf 'Resolving lean-smt for %s\n' "$label"
  if ! (cd "$tree" && lake update Smt) \
      > "$OUT_DIR/smt-update-$label.log" 2>&1; then
    tail -n 80 "$OUT_DIR/smt-update-$label.log" >&2
    die "failed to resolve lean-smt for $label"
  fi
  assert_smt_update_kept_pins "$before" "$manifest" "$SMT_REV"
}

# A lean-smt tree is expensive enough to keep between runs, so SMT_TREE_ROOT
# names a directory the harness does not clean up. Sets RESOLVED_SMT_TREE.
RESOLVED_SMT_TREE=""
resolve_smt_tree() {
  local configured="$1"
  local repo="$2"
  local ref="$3"
  local name="$4"
  local path

  RESOLVED_SMT_TREE=""
  if [[ -n "$configured" ]]; then
    [[ -d "$configured" ]] || die "$name tree not found at $configured"
    RESOLVED_SMT_TREE="$(cd "$configured" && pwd)"
    return
  fi
  if [[ -n "$SMT_TREE_ROOT" ]]; then
    mkdir -p "$SMT_TREE_ROOT"
    path="$(cd "$SMT_TREE_ROOT" && pwd)/$name"
    if [[ ! -d "$path" ]]; then
      benchmark_add_worktree "$repo" "$ref" "$path" >/dev/null ||
        die "failed to create the $name tree at $path"
    fi
    RESOLVED_SMT_TREE="$path"
    return
  fi
  add_worktree "$repo" "$ref" "$name"
  RESOLVED_SMT_TREE="$ADDED_WORKTREE"
}

# lean-cvc5 precompiles its bindings, so the tactic reaches cvc5 through FFI.
# `lake env lean` does not load a dependency's shared library on its own, and
# the missing extern only surfaces when the tactic first calls it -- which
# would look like a solver failure instead of a setup error.
smt_dynlib_path() {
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
  local smt_commit
  commit="$(git -C "$tree" rev-parse HEAD)"
  toolchain="$(tr -d '\r\n' < "$tree/lean-toolchain")"
  crush_commit="-"
  crush_dirty="false"
  duper_commit="-"
  smt_commit="-"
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
  trust="$(crush_lane_trust "$backend")"
  reconstruct="$(crush_lane_reconstruct "$backend")"
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\t%s\n' \
    "$suite" "$backend" "$ref" "$commit" "$toolchain" "$SOLVER" "$TIMEOUT" \
    "$DUPER_TIMEOUT" "$MAX_HEARTBEATS" "$MAX_RECURSION_DEPTH" "$trust" \
    "$reconstruct" "$crush_commit" "$duper_commit" "$crush_dirty" "$tree" \
    "$CRUSH_PROFILE" "$CRUSH_TRACE_REPLAY" "$smt_commit" "$SMT_TIMEOUT" \
    "$SMT_MONO" \
    >> "$METADATA"
}

# lean-smt replays cvc5's Alethe certificate in Lean. An Alethe rule it cannot
# replay is left behind as an open goal rather than reported as an error, so the
# lane checks the goal list itself and emits its own machine record. The record
# uses `CRUSH_PROFILE`'s field layout and reconstruction vocabulary so both
# tools normalize into one report.
write_smt_backend() {
  local output="$1"

  printf 'import Smt\n' >> "$output"
  cat >> "$output" <<'LEAN'

open Lean Elab Tactic Meta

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
LEAN
  cat >> "$output" <<LEAN

private def runCorpusSmt : TacticM Unit := withMainContext do
  let decl := toString ((<- Term.getDeclName?).getD \`anonymous)
  let goalText := (toString (<- ppExpr (<- (<- getMainGoal).getType)))
    |>.replace "\t" " "
    |>.replace "\n" " "
  let goalHash := hash goalText
  let start <- IO.monoNanosNow
  -- CoreM's ordinary \`try\` rethrows heartbeat exhaustion without running the
  -- handler, which would drop this VC's record entirely.
  let failure? <- tryCatchRuntimeEx
    (do
      evalTactic (<- \`(tactic| smt $smt_config [*]))
      pure none)
    (fun ex => pure (some ex))
  let nanos := (<- IO.monoNanosNow) - start
  match failure? with
  | none =>
    let remaining <- getUnsolvedGoals
    if remaining.isEmpty then
      IO.println (smtBenchRecord decl goalHash "alethe-reconstructed" "-" "-" nanos)
    else
      IO.println (smtBenchRecord decl goalHash "reconstruction-failed" "rule-gap"
        s!"{remaining.length} replayed step(s) left as open goals" nanos)
      throwError "lean-smt did not close the goal: \
{remaining.length} open goal(s) remain after proof replay"
  | some ex =>
    let message <- ex.toMessageData.toString
    let (outcome, replay) := smtBenchOutcome message
    IO.println (smtBenchRecord decl goalHash outcome replay message nanos)
    throw ex

syntax "corpus_bench_smt" : tactic

elab_rules : tactic
  | \`(tactic| corpus_bench_smt) => runCorpusSmt

macro "corpus_backend" : tactic =>
  \`(tactic| corpus_bench_smt)
LEAN
}

write_prelude() {
  local output="$1"
  local backend="$2"
  local trust reconstruct

  if is_smt_lane "$backend"; then
    write_smt_backend "$output"
  elif [[ "$backend" == "auto" ]]; then
    cat >> "$output" <<EOF

macro "corpus_backend" : tactic =>
  \`(tactic|
    set_option loom.solver "$SOLVER" in
    set_option loom.solver.smt.timeout $TIMEOUT in
    loom_auto)
EOF
  elif is_crush_lane "$backend"; then
    trust="$(crush_lane_trust "$backend")"
    reconstruct="$(crush_lane_reconstruct "$backend")"
    fallback="$(crush_lane_fallback "$backend")"
    cat >> "$output" <<EOF

macro "corpus_backend" : tactic =>
  \`(tactic|
    set_option crush.backend "$SOLVER" in
    set_option crush.timeout $TIMEOUT in
    set_option crush.trust "$trust" in
    set_option crush.reconstruct "$reconstruct" in
    set_option crush.reconstruct.fallback $fallback in
    set_option crush.profile $CRUSH_PROFILE in
    set_option crush.profile.machine true in
    set_option trace.crush.inst $CRUSH_TRACE_INST in
    set_option trace.crush.replay $CRUSH_TRACE_REPLAY in
    loom_crush)
EOF
  elif [[ "$backend" == "grind" ]]; then
    cat >> "$output" <<EOF

macro "corpus_backend" : tactic =>
  \`(tactic| grind (splits := $GRIND_SPLITS))
EOF
  else
    cat >> "$output" <<EOF

macro "corpus_backend" : tactic =>
  \`(tactic|
    set_option duper.maxSaturationTime $DUPER_TIMEOUT in
    loom_duper)
EOF
  fi

  cat >> "$output" <<EOF

private def corpusBenchMaxHeartbeats : Nat := $MAX_HEARTBEATS * 1000
EOF

  cat >> "$output" <<'EOF'

open Lean Elab Tactic Meta

private def corpusBenchContains (text needle : String) : Bool :=
  (text.splitOn needle).length > 1

private def corpusBenchCategory (msg : String) : String :=
  let msg := msg.toLower
  if corpusBenchContains msg "timed out" ||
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

private def runCorpusBench : TacticM Unit := do
  withMainContext do
    let goal <- getMainGoal
    let goalText := (toString (← ppExpr (← goal.getType)))
      |>.replace "\t" " "
      |>.replace "\n" " "
    let goalHash := hash goalText
    let proofName := (← Term.getDeclName?).getD `anonymous
    let saved <- saveState
    let start <- IO.monoMsNow
    -- CoreM's ordinary `try` deliberately rethrows heartbeat exceptions.
    -- Catch them outside the bounded reader so later VCs can still run.
    let failure? ← tryCatchRuntimeEx
      (do
        Lean.withCurrHeartbeats do
          withTheReader Core.Context
              (fun ctx => { ctx with maxHeartbeats := corpusBenchMaxHeartbeats }) do
            evalTactic (← `(tactic| corpus_backend))
            unless (← getUnsolvedGoals).isEmpty do
              throwError "backend returned without closing the goal"
        pure none)
      (fun ex => pure (some ex))
    let elapsed := (← IO.monoMsNow) - start
    match failure? with
    | none =>
      saved.restore
      IO.println s!"CORPUS_BENCH\t{proofName}\t-\t{goalHash}\tpass\t-\t{elapsed}\t-\t{goalText}"
      let goal <- getMainGoal
      let proof <- mkSorry (← goal.getType) true
      goal.assign proof
      replaceMainGoal []
    | some ex =>
      let msg := (← ex.toMessageData.toString)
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

  if is_true "$RESUME" && awk -F '\t' -v suite="$suite" \
      -v backend="$backend" -v repeat="$repeat" -v file="$label" '
        NR > 1 && $1 == suite && $2 == backend && $3 == repeat && $4 == file {
          found = 1
        }
        END { exit !found }
      ' "$CHECKPOINTS"; then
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
  elif is_smt_lane "$backend"; then
    dynlib="$(smt_dynlib_path "$tree")" ||
      die "cvc5 bindings are not built in $tree; lean-smt cannot load them"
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
    ! is_true "$RUN_GRIND" && ! is_true "$RUN_SMT"; then
  die "at least one backend must be enabled"
fi
if is_true "$RUN_SMT" && [[ "$SOLVER" != "cvc5" ]]; then
  die "RUN_SMT requires SOLVER=cvc5; lean-smt drives cvc5 through in-process bindings"
fi
case "$RESUME" in
  true|false) ;;
  *) die "RESUME must be true or false" ;;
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
  loom_need_auto=false
  loom_need_crush=false
  loom_need_duper=false
  loom_need_smt=false
  if is_true "$RUN_AUTO" && [[ -z "$LOOM_AUTO_TREE" ]]; then
    loom_need_auto=true
  fi
  if (is_true "$RUN_CRUSH" || is_true "$RUN_GRIND") &&
      [[ -z "$LOOM_CRUSH_TREE" ]]; then
    loom_need_crush=true
  fi
  if is_true "$RUN_DUPER" && [[ -z "$LOOM_DUPER_TREE" ]]; then
    loom_need_duper=true
  fi
  if is_true "$RUN_SMT" && [[ -z "$LOOM_SMT_TREE" ]]; then
    loom_need_smt=true
  fi
  if is_true "$loom_need_auto" || is_true "$loom_need_crush" ||
      is_true "$loom_need_duper" || is_true "$loom_need_smt"; then
    loom_managed=false
    if [[ -z "$LOOM_REPO" ]]; then
      loom_managed=true
      if is_true "$loom_need_auto"; then
        LOOM_REPO="$(benchmark_ensure_repo "Loom" "$LOOM_REPO_URL" \
          "$LOOM_AUTO_REF" "$BENCHMARK_SOURCE_CACHE/loom")" ||
          die "failed to provision Loom"
      elif is_true "$loom_need_crush"; then
        LOOM_REPO="$(benchmark_ensure_repo "Loom" "$LOOM_REPO_URL" \
          "$LOOM_CRUSH_REF" "$BENCHMARK_SOURCE_CACHE/loom")" ||
          die "failed to provision Loom"
      elif is_true "$loom_need_duper"; then
        LOOM_REPO="$(benchmark_ensure_repo "Loom" "$LOOM_REPO_URL" \
          "$LOOM_DUPER_REF" "$BENCHMARK_SOURCE_CACHE/loom")" ||
          die "failed to provision Loom"
      else
        LOOM_REPO="$(benchmark_ensure_repo "Loom" "$LOOM_REPO_URL" \
          "$LOOM_SMT_REF" "$BENCHMARK_SOURCE_CACHE/loom")" ||
          die "failed to provision Loom"
      fi
    else
      LOOM_REPO="$(cd "$LOOM_REPO" && pwd)"
    fi
    check_repo "$LOOM_REPO" "Loom"
    if is_true "$loom_need_auto"; then
      if is_true "$loom_managed"; then
        benchmark_ensure_repo "Loom" "$LOOM_REPO_URL" "$LOOM_AUTO_REF" \
          "$LOOM_REPO" >/dev/null ||
          die "failed to provision Loom auto revision"
      else
        check_ref "$LOOM_REPO" "$LOOM_AUTO_REF"
      fi
    fi
    if is_true "$loom_need_crush"; then
      if is_true "$loom_managed"; then
        benchmark_ensure_repo "Loom" "$LOOM_REPO_URL" "$LOOM_CRUSH_REF" \
          "$LOOM_REPO" >/dev/null ||
          die "failed to provision Loom Crush revision"
      else
        check_ref "$LOOM_REPO" "$LOOM_CRUSH_REF"
      fi
    fi
    if is_true "$loom_need_duper"; then
      if is_true "$loom_managed"; then
        benchmark_ensure_repo "Loom" "$LOOM_REPO_URL" "$LOOM_DUPER_REF" \
          "$LOOM_REPO" >/dev/null ||
          die "failed to provision Loom Duper revision"
      else
        check_ref "$LOOM_REPO" "$LOOM_DUPER_REF"
      fi
    fi
    if is_true "$loom_need_smt"; then
      if is_true "$loom_managed"; then
        benchmark_ensure_repo "Loom" "$LOOM_REPO_URL" "$LOOM_SMT_REF" \
          "$LOOM_REPO" >/dev/null ||
          die "failed to provision Loom lean-smt revision"
      else
        check_ref "$LOOM_REPO" "$LOOM_SMT_REF"
      fi
    fi
  fi
fi
if is_true "$RUN_VELVET"; then
  velvet_need_auto=false
  velvet_need_crush=false
  velvet_need_duper=false
  velvet_need_smt=false
  if is_true "$RUN_AUTO" && [[ -z "$VELVET_AUTO_TREE" ]]; then
    velvet_need_auto=true
  fi
  if (is_true "$RUN_CRUSH" || is_true "$RUN_GRIND") &&
      [[ -z "$VELVET_CRUSH_TREE" ]]; then
    velvet_need_crush=true
  fi
  if is_true "$RUN_DUPER" && [[ -z "$VELVET_DUPER_TREE" ]]; then
    velvet_need_duper=true
  fi
  if is_true "$RUN_SMT" && [[ -z "$VELVET_SMT_TREE" ]]; then
    velvet_need_smt=true
  fi
  if is_true "$velvet_need_auto" || is_true "$velvet_need_crush" ||
      is_true "$velvet_need_duper" || is_true "$velvet_need_smt"; then
    velvet_managed=false
    if [[ -z "$VELVET_REPO" ]]; then
      velvet_managed=true
      if is_true "$velvet_need_auto"; then
        VELVET_REPO="$(benchmark_ensure_repo "Velvet" "$VELVET_REPO_URL" \
          "$VELVET_AUTO_REF" "$BENCHMARK_SOURCE_CACHE/velvet")" ||
          die "failed to provision Velvet"
      elif is_true "$velvet_need_crush"; then
        VELVET_REPO="$(benchmark_ensure_repo "Velvet" "$VELVET_REPO_URL" \
          "$VELVET_CRUSH_REF" "$BENCHMARK_SOURCE_CACHE/velvet")" ||
          die "failed to provision Velvet"
      elif is_true "$velvet_need_duper"; then
        VELVET_REPO="$(benchmark_ensure_repo "Velvet" "$VELVET_REPO_URL" \
          "$VELVET_DUPER_REF" "$BENCHMARK_SOURCE_CACHE/velvet")" ||
          die "failed to provision Velvet"
      else
        VELVET_REPO="$(benchmark_ensure_repo "Velvet" "$VELVET_REPO_URL" \
          "$VELVET_SMT_REF" "$BENCHMARK_SOURCE_CACHE/velvet")" ||
          die "failed to provision Velvet"
      fi
    else
      VELVET_REPO="$(cd "$VELVET_REPO" && pwd)"
    fi
    check_repo "$VELVET_REPO" "Velvet"
    if is_true "$velvet_need_auto"; then
      if is_true "$velvet_managed"; then
        benchmark_ensure_repo "Velvet" "$VELVET_REPO_URL" \
          "$VELVET_AUTO_REF" "$VELVET_REPO" >/dev/null ||
          die "failed to provision Velvet auto revision"
      else
        check_ref "$VELVET_REPO" "$VELVET_AUTO_REF"
      fi
    fi
    if is_true "$velvet_need_crush"; then
      if is_true "$velvet_managed"; then
        benchmark_ensure_repo "Velvet" "$VELVET_REPO_URL" \
          "$VELVET_CRUSH_REF" "$VELVET_REPO" >/dev/null ||
          die "failed to provision Velvet Crush revision"
      else
        check_ref "$VELVET_REPO" "$VELVET_CRUSH_REF"
      fi
    fi
    if is_true "$velvet_need_duper"; then
      if is_true "$velvet_managed"; then
        benchmark_ensure_repo "Velvet" "$VELVET_REPO_URL" \
          "$VELVET_DUPER_REF" "$VELVET_REPO" >/dev/null ||
          die "failed to provision Velvet Duper revision"
      else
        check_ref "$VELVET_REPO" "$VELVET_DUPER_REF"
      fi
    fi
    if is_true "$velvet_need_smt"; then
      if is_true "$velvet_managed"; then
        benchmark_ensure_repo "Velvet" "$VELVET_REPO_URL" \
          "$VELVET_SMT_REF" "$VELVET_REPO" >/dev/null ||
          die "failed to provision Velvet lean-smt revision"
      else
        check_ref "$VELVET_REPO" "$VELVET_SMT_REF"
      fi
    fi
  fi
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
initialize_tsv "$METADATA" 'suite\tbackend\tref\tcommit\ttoolchain\tsolver\ttimeout\tduper_timeout\tvc_max_heartbeats\tmax_rec_depth\tcrush_trust\tcrush_reconstruct\tcrush_commit\tduper_commit\tcrush_dirty\tworktree\tcrush_profile\tcrush_trace_replay\tsmt_commit\tsmt_timeout\tsmt_mono'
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

if is_true "$RUN_LOOM" || is_true "$RUN_CASHMERE"; then
  if is_true "$RUN_AUTO"; then
    if [[ -n "$LOOM_AUTO_TREE" ]]; then
      loom_auto_tree="$(cd "$LOOM_AUTO_TREE" && pwd)"
    else
      add_worktree "$LOOM_REPO" "$LOOM_AUTO_REF" "loom-auto"
      loom_auto_tree="$ADDED_WORKTREE"
    fi
    [[ "$(git -C "$loom_auto_tree" rev-parse HEAD)" == \
        "$(git -C "$loom_auto_tree" rev-parse "${LOOM_AUTO_REF}^{commit}")" ]] ||
      die "LOOM_AUTO_TREE is not at $LOOM_AUTO_REF"
    prepare_tree "loom-auto" "$loom_auto_tree" \
      CaseStudies.Tactic CaseStudies.Cashmere.Syntax_Cashmere
  fi
  if is_true "$RUN_CRUSH" || is_true "$RUN_GRIND"; then
    if [[ -n "$LOOM_CRUSH_TREE" ]]; then
      loom_crush_tree="$(cd "$LOOM_CRUSH_TREE" && pwd)"
    else
      add_worktree "$LOOM_REPO" "$LOOM_CRUSH_REF" "loom-crush"
      loom_crush_tree="$ADDED_WORKTREE"
    fi
    [[ "$(git -C "$loom_crush_tree" rev-parse HEAD)" == \
        "$(git -C "$loom_crush_tree" rev-parse "${LOOM_CRUSH_REF}^{commit}")" ]] ||
      die "LOOM_CRUSH_TREE is not at $LOOM_CRUSH_REF"
    prepare_tree "loom-crush" "$loom_crush_tree" \
      CaseStudies.Tactic CaseStudies.Cashmere.Syntax_Cashmere
  fi
  if is_true "$RUN_DUPER"; then
    if [[ -n "$LOOM_DUPER_TREE" ]]; then
      loom_duper_tree="$(cd "$LOOM_DUPER_TREE" && pwd)"
    else
      add_worktree "$LOOM_REPO" "$LOOM_DUPER_REF" "loom-duper"
      loom_duper_tree="$ADDED_WORKTREE"
    fi
    [[ "$(git -C "$loom_duper_tree" rev-parse HEAD)" == \
        "$(git -C "$loom_duper_tree" rev-parse "${LOOM_DUPER_REF}^{commit}")" ]] ||
      die "LOOM_DUPER_TREE is not at $LOOM_DUPER_REF"
    prepare_tree "loom-duper" "$loom_duper_tree" \
      CaseStudies.Tactic CaseStudies.Cashmere.Syntax_Cashmere
  fi
  if is_true "$RUN_SMT"; then
    resolve_smt_tree "$LOOM_SMT_TREE" "$LOOM_REPO" "$LOOM_SMT_REF" "loom-smt"
    loom_smt_tree="$RESOLVED_SMT_TREE"
    [[ "$(git -C "$loom_smt_tree" rev-parse HEAD)" == \
        "$(git -C "$loom_smt_tree" rev-parse "${LOOM_SMT_REF}^{commit}")" ]] ||
      die "the loom-smt tree is not at $LOOM_SMT_REF"
    provision_smt_tree "loom-smt" "$loom_smt_tree" "loom-smt"
    prepare_tree "loom-smt" "$loom_smt_tree" \
      CaseStudies.Tactic CaseStudies.Cashmere.Syntax_Cashmere Smt
    smt_dynlib_path "$loom_smt_tree" >/dev/null ||
      die "the loom-smt build produced no cvc5 bindings"
  fi
fi

if is_true "$RUN_LOOM"; then
  if is_true "$RUN_AUTO"; then
    record_metadata "loom" "auto" "$LOOM_AUTO_REF" "$loom_auto_tree"
    run_fixture "auto" "$LOOM_AUTO_REF" "$loom_auto_tree"
  fi
  if is_true "$RUN_CRUSH"; then
    for lane in "${CRUSH_LANES[@]}"; do
      record_metadata "loom" "$lane" "$LOOM_CRUSH_REF" "$loom_crush_tree"
      run_fixture "$lane" "$LOOM_CRUSH_REF" "$loom_crush_tree"
    done
  fi
  if is_true "$RUN_GRIND"; then
    record_metadata "loom" "grind" "$LOOM_CRUSH_REF" "$loom_crush_tree"
    run_fixture "grind" "$LOOM_CRUSH_REF" "$loom_crush_tree"
  fi
  if is_true "$RUN_DUPER"; then
    record_metadata "loom" "duper" "$LOOM_DUPER_REF" "$loom_duper_tree"
    run_fixture "duper" "$LOOM_DUPER_REF" "$loom_duper_tree"
  fi
  if is_true "$RUN_SMT"; then
    record_metadata "loom" "$SMT_LANE" "$LOOM_SMT_REF" "$loom_smt_tree"
    run_fixture "$SMT_LANE" "$LOOM_SMT_REF" "$loom_smt_tree"
  fi
fi

if is_true "$RUN_CASHMERE"; then
  if is_true "$RUN_AUTO"; then
    record_metadata "cashmere" "auto" "$LOOM_AUTO_REF" "$loom_auto_tree"
    run_files "cashmere" "auto" "$LOOM_AUTO_REF" "$loom_auto_tree" "${CASHMERE_FILES[@]}"
  fi
  if is_true "$RUN_CRUSH"; then
    for lane in "${CRUSH_LANES[@]}"; do
      record_metadata "cashmere" "$lane" "$LOOM_CRUSH_REF" "$loom_crush_tree"
      run_files "cashmere" "$lane" "$LOOM_CRUSH_REF" "$loom_crush_tree" "${CASHMERE_FILES[@]}"
    done
  fi
  if is_true "$RUN_GRIND"; then
    record_metadata "cashmere" "grind" "$LOOM_CRUSH_REF" "$loom_crush_tree"
    run_files "cashmere" "grind" "$LOOM_CRUSH_REF" "$loom_crush_tree" "${CASHMERE_FILES[@]}"
  fi
  if is_true "$RUN_DUPER"; then
    record_metadata "cashmere" "duper" "$LOOM_DUPER_REF" "$loom_duper_tree"
    run_files "cashmere" "duper" "$LOOM_DUPER_REF" "$loom_duper_tree" "${CASHMERE_FILES[@]}"
  fi
  if is_true "$RUN_SMT"; then
    record_metadata "cashmere" "$SMT_LANE" "$LOOM_SMT_REF" "$loom_smt_tree"
    run_files "cashmere" "$SMT_LANE" "$LOOM_SMT_REF" "$loom_smt_tree" \
      "${CASHMERE_FILES[@]}"
  fi
fi

if is_true "$RUN_VELVET"; then
  if is_true "$RUN_AUTO"; then
    if [[ -n "$VELVET_AUTO_TREE" ]]; then
      velvet_auto_tree="$(cd "$VELVET_AUTO_TREE" && pwd)"
    else
      add_worktree "$VELVET_REPO" "$VELVET_AUTO_REF" "velvet-auto"
      velvet_auto_tree="$ADDED_WORKTREE"
    fi
    [[ "$(git -C "$velvet_auto_tree" rev-parse HEAD)" == \
        "$(git -C "$velvet_auto_tree" rev-parse "${VELVET_AUTO_REF}^{commit}")" ]] ||
      die "VELVET_AUTO_TREE is not at $VELVET_AUTO_REF"
    prepare_tree "velvet-auto" "$velvet_auto_tree" Velvet.Std
  fi
  if is_true "$RUN_CRUSH" || is_true "$RUN_GRIND"; then
    if [[ -n "$VELVET_CRUSH_TREE" ]]; then
      velvet_crush_tree="$(cd "$VELVET_CRUSH_TREE" && pwd)"
    else
      add_worktree "$VELVET_REPO" "$VELVET_CRUSH_REF" "velvet-crush"
      velvet_crush_tree="$ADDED_WORKTREE"
    fi
    [[ "$(git -C "$velvet_crush_tree" rev-parse HEAD)" == \
        "$(git -C "$velvet_crush_tree" rev-parse "${VELVET_CRUSH_REF}^{commit}")" ]] ||
      die "VELVET_CRUSH_TREE is not at $VELVET_CRUSH_REF"
    prepare_tree "velvet-crush" "$velvet_crush_tree" Velvet.Std
  fi
  if is_true "$RUN_DUPER"; then
    if [[ -n "$VELVET_DUPER_TREE" ]]; then
      velvet_duper_tree="$(cd "$VELVET_DUPER_TREE" && pwd)"
    else
      add_worktree "$VELVET_REPO" "$VELVET_DUPER_REF" "velvet-duper"
      velvet_duper_tree="$ADDED_WORKTREE"
    fi
    [[ "$(git -C "$velvet_duper_tree" rev-parse HEAD)" == \
        "$(git -C "$velvet_duper_tree" rev-parse "${VELVET_DUPER_REF}^{commit}")" ]] ||
      die "VELVET_DUPER_TREE is not at $VELVET_DUPER_REF"
    prepare_tree "velvet-duper" "$velvet_duper_tree" Velvet.Std
  fi
  if is_true "$RUN_SMT"; then
    resolve_smt_tree "$VELVET_SMT_TREE" "$VELVET_REPO" "$VELVET_SMT_REF" \
      "velvet-smt"
    velvet_smt_tree="$RESOLVED_SMT_TREE"
    [[ "$(git -C "$velvet_smt_tree" rev-parse HEAD)" == \
        "$(git -C "$velvet_smt_tree" rev-parse "${VELVET_SMT_REF}^{commit}")" ]] ||
      die "the velvet-smt tree is not at $VELVET_SMT_REF"
    provision_smt_tree "velvet-smt" "$velvet_smt_tree" "velvet-smt"
    prepare_tree "velvet-smt" "$velvet_smt_tree" Velvet.Std Smt
    smt_dynlib_path "$velvet_smt_tree" >/dev/null ||
      die "the velvet-smt build produced no cvc5 bindings"
  fi
  if is_true "$RUN_AUTO"; then
    record_metadata "velvet" "auto" "$VELVET_AUTO_REF" "$velvet_auto_tree"
    run_files "velvet" "auto" "$VELVET_AUTO_REF" "$velvet_auto_tree" "${VELVET_FILES[@]}"
  fi
  if is_true "$RUN_CRUSH"; then
    for lane in "${CRUSH_LANES[@]}"; do
      record_metadata "velvet" "$lane" "$VELVET_CRUSH_REF" "$velvet_crush_tree"
      run_files "velvet" "$lane" "$VELVET_CRUSH_REF" "$velvet_crush_tree" "${VELVET_FILES[@]}"
    done
  fi
  if is_true "$RUN_GRIND"; then
    record_metadata "velvet" "grind" "$VELVET_CRUSH_REF" "$velvet_crush_tree"
    run_files "velvet" "grind" "$VELVET_CRUSH_REF" "$velvet_crush_tree" "${VELVET_FILES[@]}"
  fi
  if is_true "$RUN_DUPER"; then
    record_metadata "velvet" "duper" "$VELVET_DUPER_REF" "$velvet_duper_tree"
    run_files "velvet" "duper" "$VELVET_DUPER_REF" "$velvet_duper_tree" "${VELVET_FILES[@]}"
  fi
  if is_true "$RUN_SMT"; then
    record_metadata "velvet" "$SMT_LANE" "$VELVET_SMT_REF" "$velvet_smt_tree"
    run_files "velvet" "$SMT_LANE" "$VELVET_SMT_REF" "$velvet_smt_tree" \
      "${VELVET_FILES[@]}"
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

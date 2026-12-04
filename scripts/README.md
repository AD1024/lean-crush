# Benchmark Scripts

Everything the paper's figures and tables need comes from one script:

```sh
bash run-experiments.sh
```

It measures every lane on every case study into one dataset and draws every
figure from it. Nothing is recorded in the repository that it did not produce,
and there is no merge step afterwards -- which is the point. The lanes used to
be split across three overlapping runs, and because a `(suite, lane)` could
appear in more than one, the copies drifted: Velvet's Alethe rows were post-fix
in one and pre-fix in another, so a figure said 239 checked VCs while the prose
said 196. Measured once, a lane cannot disagree with itself.

| Script | Role |
|---|---|
| `../run-experiments.sh` | **Everything: measures all lanes, then draws all figures** |
| `benchmark-curated.sh` | One suite: the curated obligations, one backend per branch |
| `benchmark-corpora.sh` | One suite: Loom, Cashmere, Velvet |
| `benchmark-plean-shared.py` | PLean: shared scaffold for all eight lanes |
| `setup-plean-shared.py` | Automatically provision isolated, pinned PLean dependencies and compiler builds |
| `prepare-plean-shared.py` | Generate matching modern and Auto-compatible PLean sources |
| `benchmark-plean.sh` | Legacy PLean driver; its input-generation helper is reused by the shared runner |
| `render-paper-artifacts.sh` | Draws every figure from a dataset |
| `merge-runs.py` | Joins suites measured in separate runs |

The three per-suite harnesses are what `run-experiments.sh` calls. Run them
directly when iterating on one corpus; run the top-level script when you want
the dataset the paper uses.

## Prerequisites

```sh
git --version
elan --version
lake --version
z3 --version
cvc5 --version
python3 -c "import matplotlib"   # must succeed, or the curve figures are skipped
```

If that check fails, matplotlib is missing from whichever `python3` comes first
on `PATH`, and that is the interpreter the scripts use. A system or Homebrew
python will refuse `pip install` under PEP 668, so either use a virtualenv that
has it, or install for the user:

```sh
python3 -m pip install --user matplotlib
```

Do not reorder `PATH` to fix a solver, because that can change which python3 you
get. Pin the solvers by variable instead and leave `PATH` alone:

```sh
Z3_BIN=/opt/homebrew/bin/z3 CVC5_BIN=/path/to/cvc5 \
  bash run-experiments.sh
```

For Curated and the corpora, `find_solver` prefers those variables over `PATH`.
PLean setup downloads cvc5 1.3.4 or copies an explicitly supplied `CVC5_BIN`,
verifies its version (and its recorded binary checksum on macOS arm64), and
records the isolated solver path. Without matplotlib the runs still
complete and the bar charts and tables are unaffected, but
`coverage-over-time-<suite>.pdf` is not drawn; the renderer names the
interpreter it tried and lists what it skipped.

The Curated and corpora harnesses clone pinned revisions into
`BenchmarkResults/sources` and build downstream packages. Set
`BENCHMARK_SOURCE_CACHE` to clone elsewhere, or point `CURATED_REPO`,
`LOOM_REPO`, and `VELVET_REPO` at existing ones. PLean instead consumes a
shared environment provisioned automatically when PLean is reached, described
below; its measurement runner never resolves dependencies or modifies build trees.

If a virtualenv is active, check `which -a z3`: a shadowed older z3 changes
results. Pass `Z3_BIN` and `CVC5_BIN` to pin the binaries.

The lean-smt lane is the exception to all of this. It calls cvc5 through the
in-process bindings its Lake package links, so it uses neither the `cvc5` on
`PATH` nor `CVC5_BIN`, and it refuses to run under `SOLVER=z3`.

## Ubuntu Docker environment

The root [`Dockerfile`](../Dockerfile) prepares Ubuntu 24.04 for native
Linux amd64 or arm64 execution. It installs Lean 4.32.2 and 4.24.0 from the
repository's pins, cvc5 1.3.4, Z3 5.1.0, Matplotlib 3.11.2, and the native
build and PDF-rendering dependencies. In particular, lean-smt's C++ bindings
require Clang, libc++ and libc++abi. Its embedded cvc5 remains the separately
pinned 1.3.2 dependency.

The image makes Lean's bundled Clang find its own builtin headers for each
pinned toolchain. This fixes the `size_t`/libc++ errors encountered when building
lean-smt's C++ binding; installing system Clang alone is insufficient because
the PLean setup uses Lean's bundled compiler. Image construction checks both
toolchains' headers, then compiles the pinned lean-cvc5 C++ binding.
These checks do not run benchmark measurements.

Build on the Linux evaluation machine, from the `tacas-evals` checkout:

```sh
docker build \
  --build-arg EVAL_UID="$(id -u)" \
  --build-arg EVAL_GID="$(id -g)" \
  -t lean-crush-evals .

docker run --rm --init \
  --mount "type=bind,source=$(pwd),target=/workspace/lean-crush" \
  lean-crush-evals \
  bash run-experiments.sh --out BenchmarkResults/docker-eval
```

Use a fresh, standalone Git checkout for the container: do not mount an active
experiment directory, a linked worktree whose Git directory is elsewhere, or
a checkout containing macOS/other-architecture `.lake` builds. The UID/GID
arguments let the container write files with the host user's ownership.
The image contains only environment dependencies and pin metadata; source,
results and benchmark build trees live in the mounted checkout. Keep the same
container mount path when resuming, because environment files record absolute
paths. Rebuild the image when the toolchain or solver pins change.

Resume or regenerate reports and figures using the same mount:

```sh
docker run --rm --init \
  --mount "type=bind,source=$(pwd),target=/workspace/lean-crush" \
  lean-crush-evals \
  bash run-experiments.sh --resume BenchmarkResults/docker-eval

docker run --rm --init \
  --mount "type=bind,source=$(pwd),target=/workspace/lean-crush" \
  lean-crush-evals \
  bash run-experiments.sh --figures_only BenchmarkResults/docker-eval
```

Only resume once the previous evaluation process has stopped. Keep the original
dataset, dependency environment, mount path, and benchmark settings. Completed
checkpoints are skipped, and unfinished setup or measurements are resumed.
After a failure with the older image's Clang headers, rebuild `lean-crush-evals`
using the updated Dockerfile above before resuming in a new container; shell
exports in the old container are not required.

The implementation-effort tables, for Alethe and for CPC, are counted from the
source without measuring VCs. The figures step writes them; this prints them:

```sh
docker run --rm --init \
  --mount "type=bind,source=$(pwd),target=/workspace/lean-crush" \
  lean-crush-evals \
  python3 scripts/count_replay_effort.py --format latex
```

Both image construction and the first benchmark run need network access to
the pinned GitHub dependencies and build caches. Public GitHub SSH URLs are
rewritten to HTTPS inside the image; no credentials are copied into it.
All referenced repositories must be accessible from the container. If a corpus
is private, configure Git authentication at runtime rather than baking a token
or SSH key into the image.
Budget several hours and substantial disk space for a full run; 32 GB RAM and
roughly 100 GB free disk are a practical starting point, not a tested minimum.
Use native architecture for timing experiments rather than Docker emulation.
The image pins the compilers, solver releases and Matplotlib, but Ubuntu
packages and transitive Python dependencies can change between image builds;
retain the built image if those need to remain identical. Python package
versions are recorded at `/opt/lean-crush-env/python-packages.txt`.

A successful image build checks the compiler headers and C++ binding compilation;
it does not run the benchmarks. Evaluate Linux coverage and timing on the target
machine. No benchmark settings or scaffolding are changed by the container.

## 1. Run the experiments

```sh
bash run-experiments.sh
```

Writes `BenchmarkResults/experiments-<stamp>/` holding `curated/`, `corpora/`,
`plean/` and `figures/`. Every lane the paper reports is measured: Auto, Duper,
`grind`, lean-smt, and Crush's trusted, strict and portfolio lanes. The strict
lane counts certificate replay alone and the portfolio is Crush's default mode,
which adds core-guided reconstruction; the certificate is CPC (`crush-cpc`), and the strict Alethe lane
of the tagged version (`crush-alethe`) is measured only when `CRUSH_MODES` names
`alethe`. The LeanHammer lane (`hammer`) is measured too.

| Option | Meaning |
|---|---|
| `--out <dir>` | Write somewhere other than the timestamped default |
| `--resume <dir>` | Continue into an existing dataset, skipping finished cases |
| `--suites "<names>"` | Subset of `curated corpora plean` |
| `--plean-config <file>` | Optional prepared environment override; default setup is automatic |
| `--skip_figures` | Measure and generate report TSVs, without plotting |
| `--figures_only <dir>` | Regenerate reports and redraw a dataset, measuring nothing |
| `--update_archive` | Also refresh `scripts/benchmark-data/eval-data.zip` |

| Variable | Default | Effect |
|---|---|---|
| `REPEATS` | `1` | Repeats per VC; one for every case study |
| `SOLVER` | `cvc5` | lean-smt cannot run under z3, so the run refuses anything else |
| `TIMEOUT` | `5` | Per-query solver seconds |
| `PREPROCESS` | `none` | Preprocessing every Loom/Velvet lane gets: `none` or `loom` (Loom's simp set first) |
| `CRUSH_MODES` | `verify cpc portfolio` | Adjustable for Curated/corpora; shared PLean takes this set, with or without `alethe` |
| `CURATED_TREES` | `BenchmarkResults/curated-trees` | One Lake build per Curated branch |
| `SMT_TREE_ROOT` | `BenchmarkResults/trees` | lean-smt and LeanHammer worktrees, one per corpus |
| `Z3_BIN`, `CVC5_BIN` | from `PATH` | Pin the solver binaries |
| `PLEAN_SHARED_CONFIG` | unset | Environment-file alternative to `--plean-config` |

PLean fixes one repeat, a 5s solver timeout, 1,000,000 heartbeats and recursion
depth, 20 `grind` splits, and the three listed Crush modes. The top-level script
rejects incompatible overrides when PLean is selected. PLean's solver paths
come from its environment file. An explicit `--plean-config` retains those
recorded paths; automatic setup can copy a supplied `CVC5_BIN` as described above.

Both tree variables are worth pointing at a stable path. Each directory holds a
Lake build, and keeping them between runs is the difference between minutes and
hours; deleting one forces that build again.

A first run provisions Curated and the corpora and uses the prepared PLean
environment, so budget hours for it. `--resume` skips completed cases, and
`--suites` narrows the run to one corpus. A PLean-only run does not rebuild
Crush. Cleanup preserves any build tree referenced by the PLean environment.

## 2. Draw the figures

Step 1 already draws them. To redraw without measuring:

```sh
bash run-experiments.sh --figures_only BenchmarkResults/experiments-<stamp>
```

The renderer draws a figure when the lanes it needs are present and says what
it skipped otherwise, so a dataset measured with `--suites` still renders what
it covers.

Coverage figures: `coverage.pdf`, `coverage-table.pdf`, `outcomes.pdf`,
`coverage-over-time-<suite>.pdf`. Reconstruction figures: `reconstruction.pdf`,
`reconstruction-table.pdf`, `reconstruction-failures{,-table}.pdf`,
`reconstruction-over-time-<suite>.pdf`, `cpc-replay-scaling-<suite>.pdf` (and
`alethe-replay-scaling-<suite>.pdf` when the strict Alethe lane was measured),
`phase-breakdown.pdf`. Plus `tables.md`, from which the recorded tables in
[`BENCHMARKS.md`](../BENCHMARKS.md) are taken.

To draw from a dataset that is not a run directory -- the committed archive,
say -- point the renderer at it:

```sh
mkdir -p /tmp/eval && unzip -q scripts/benchmark-data/eval-data.zip -d /tmp/eval
MEASUREMENTS_ROOT=/tmp/eval bash scripts/render-paper-artifacts.sh out/
```

## 3. One suite at a time

`run-experiments.sh` calls these; use them directly when iterating.

```sh
PROFILES="crush-verify crush-cpc crush-portfolio smt-only grind-only duper-only auto-smt hammer" \
OUT_DIR=<dir>/curated bash scripts/benchmark-curated.sh

RUN_CURATED=false RUN_SMT=true RUN_HAMMER=true CRUSH_MODES="verify cpc portfolio" \
OUT_DIR=<dir>/corpora bash scripts/benchmark-corpora.sh

bash run-experiments.sh --suites plean --skip_figures --out <dir>
```

Each writes one directory holding `measurements.tsv`, `profile-events.tsv` and
the reports regenerated from them, including `failures.tsv`,
`failure-reasons.tsv` and `head-to-head-reasons.tsv`; `explain-wins.py`
summarizes the last two across suites. `leanhammer-plus-crush.tsv` counts, per
suite and Crush lane, the VCs Crush proves and LeanHammer does not, and
`leanhammer-plus-crush-vcs.tsv` lists them. A dataset is just those directories
side by side, which is why no merge step exists.

The curated suite keeps one backend per branch of
[Lean-SMT-Benchmarks](https://github.com/AD1024/Lean-SMT-Benchmarks), so that no
backend's dependencies reach another's environment:

| Branch | Lane | Pinned commit |
|---|---|---|
| `main` + [`curated-grind`](patches/curated-grind.patch.in) | `grind-only` (passes only global premises) | `cda392a8cac1bd700c6569e981a55c7bc6f6977f` |
| `main` + [`curated-hammer`](patches/curated-hammer.patch.in) | `hammer` (LeanHammer) | `cda392a8cac1bd700c6569e981a55c7bc6f6977f` |
| `auto` | `auto-smt` (lean-auto translating to SMT-LIB and querying cvc5) | `e4f8b0cade774a6d0e766fa51736ac3e0a61f3af` |
| `duper` | `duper-only` | `57b04df805a28fa985cc414de5d1e43c728865fc` |
| `lean-smt` | `smt-only` | `ecd10eb07e1c4bcc693c114882a20b7b0e0ff396` |
| `crush` | `crush-verify`, `crush-core`, `crush-alethe`, `crush-cpc`, `crush-portfolio` | `84227919d3bfdb5b6e840a5e810800b4cfa8b908` |

These are the revisions used in the experiments and recorded again in the
2026-10-15 reproduction log. The runner uses these commits even if the upstream
branches move. The `CURATED_REF_MAIN`, `CURATED_REF_AUTO`, `CURATED_REF_DUPER`,
`CURATED_REF_SMT`, and `CURATED_REF_CRUSH` environment variables allow explicit
overrides for other experiments; leave them unset when reproducing the paper.

Each branch needs its own Lake build, kept under `CURATED_TREES`. The harness
clones over SSH; set `CURATED_REPO_URL` to the `https://` form to clone
anonymously, or `CURATED_REPO` to a checkout you already have. The `lean-smt`
branch fixes its solver configuration in its own harness, because lean-smt takes
it as tactic syntax rather than as an option, so `SMT_TIMEOUT` and `SMT_MONO`
must be left at 5 and `true` or the run refuses to start.

Velvet and Cashmere use one corpus revision for every lane and two trees per
corpus: Crush's tree (the Crush modes and `grind`) and a baselines tree (lean-auto,
Duper, lean-smt and LeanHammer). The baselines tree applies a recorded patch from
[`patches`](patches) that adds `require Hammer`, whose closure brings the pinned
lean-auto, Duper and lean-smt, then verifies that resolving it moved nothing else
and that each backend resolved to its pinned revision.

LeanHammer is upstream's last Lean 4.32 commit (`c24da67`), fetched from
[AD1024/LeanHammer](https://github.com/AD1024/LeanHammer) and left unmodified.
Every suite's harness switches its premise selection from the cloud server to
LeanHammer's local Sine Qua Non selector with one `set_library_suggestions`
command. It pins the same Duper (`ca7c5862`) and lean-smt (`e5025665`) as those
lanes, and the corpora harness checks that they resolve to those revisions. Every
suite runs `hammer` with `hammer.solverTimeoutDefault=5` and
`hammer.wallclockTimeoutDefault=0`: five seconds per solver call and no cap on
the whole call, like the other lanes. LeanHammer runs its strategies in
parallel, so in PLean it is the one lane without `-j1`.

LeanHammer's Duper strategy takes premises from Zipperposition 2.1, which
lean-auto downloads into its build directory when a tree is built. The Linux
release is an x86-64 binary, so the lane needs an amd64 machine: on arm64 Linux
the download succeeds, the binary cannot run, and LeanHammer only warns and
drops the strategy. The corpora harness checks that the file exists, not that
it runs; the Docker image checks that it runs. On macOS lean-auto downloads the
macOS release.

### PLean shared scaffold

`run-experiments.sh` invokes `benchmark-plean-shared.py` for PLean, with no
fallback to the legacy per-backend harness. `prepare-plean-shared.py` generates
both build trees from P revision `9c098b4c5ad32faf2a022929b6726d2a182a9e1d`.
The proof scaffold and VC generator are byte-identical across backends, and
every lane, lean-auto included, runs in the Lean 4.32.2 tree. The Lean 4.24
tree is still generated and audited against it, but measures nothing. The runner checks source hashes and saves `scaffold-audit.json` before
measurement. All lanes consume the same generated example files.

WP generation, normalization, conjunction and conditional splits, the case
analysis in `default_inv`, and frame walking remain. Auxiliary `grind`, `omega`,
`tauto`, `solve_by_elim`, `assumption`, and `trivial` calls are replaced with the
selected backend. Backend-internal automation is unchanged. Deterministic
proof steps, including simplification and explicit lemma applications, remain.

`PLEAN_BENCH` records whether the final proof uses a backend proof or closes
through scaffolding alone. Backtracked attempts do not establish attribution.
New timing measures the whole obligation tactic, including failed attempts;
it is not directly comparable with the old phase-sum timings. Patched sources
are saved alongside each run. Use a fresh output directory; the harness rejects
resuming the older measurements under this policy. Existing published data is
not overwritten by changing the harness.

Automatic setup writes `<dataset>/plean-environment/run-config.json`. Its
inputs are pinned in `benchmark-data/plean-shared-lock.json`; Mathlib's
transitive dependencies use the exact commits in its pinned manifest. Setup
installs the two Lean toolchains through elan, checks out independent Git
repositories, obtains the Mathlib caches (or builds from source), builds the
native cvc5 binding, Auto with its native Lake plugins, and PLean imports,
and checks imports and the embedded solver
version through its native binding. It does
not build or execute the example obligations. Git, elan, Python 3.10+, a C/C++
toolchain, and network access are required; plotting additionally uses the
dependencies listed above. No existing developer checkout or temporary build
cache is required.
Mathlib and Lake caches are owned by the setup directory. On macOS, SDK discovery
supplies the C++ and compiler header paths needed by Lean's bundled clang.
Archive tools use the portable `C` locale. When an older Mathlib manifest pins
a ProofWidgets release tag, setup fetches the tag and verifies that it names
the same pinned commit before requesting the release cache.

The generated source bundle must match the hashes recorded for the measured
shared scaffold. Setup writes commands to `setup.log`, records dependency
revisions and compiler/solver hashes in `provisioning-manifest.json`, and refuses
to overwrite foreign environments or modified dependency sources. The
environment JSON records `modern` and `auto` build paths, compiler paths,
library paths and the native binding. These absolute paths belong to the
chosen output directory; reproduce in a new location through the same setup
command, rather than copying an old path manifest.

The runner reads the 192 VC identities directly from the shipped
`benchmark-data/eval-data.zip`; no extracted `BenchmarkResults/paper` directory
is required. Reports are regenerated from raw measurements before plotting,
including when using `--figures_only`. `--skip_figures` still writes report TSVs.

```sh
bash run-experiments.sh --suites plean --skip_figures \
  --out BenchmarkResults/shared-plean-new-run

bash run-experiments.sh --suites plean --skip_figures \
  --resume BenchmarkResults/shared-plean-new-run
```

Each completed file has a JSON checkpoint. Resume reuses the recorded
environment and skips those files; it rejects legacy PLean output directories
and a different environment file. The top-level script writes PLean results
under `<dir>/plean/`, as expected by the existing figure renderer.
To verify provisioning separately, without starting any measurements:

```sh
python3 scripts/setup-plean-shared.py --out BenchmarkResults/clean-plean-environment
```

Then optionally supply that directory's `run-config.json` with `--plean-config`.
Do not perform an expensive clean build concurrently with timing measurements.
Source-hash and import-only checks validate setup; they do not constitute an
independent repetition of the experiment.

Reports count final VC proofs consistently across backends. An intermediate
failed attempt does not invalidate a later final proof. Proof provenance is
reported separately, distinguishing backend proofs from scaffold proofs.
Use `run-experiments.sh --figures_only <dataset>` to regenerate reports and
figures without setup or measurement. One-off migration, audit, and pilot
tools are not part of the reproduction workflow.

## What reproduces

Timings depend on the machine, and VCs near the 5s cvc5 cap can change success
status even between runs on the same host. Compare per-VC times within one run.

To narrow a run before committing to a full one, `--suites` selects case
studies. For Curated and the corpora, `CRUSH_MODES` can also drop Crush lanes;
the shared PLean runner measures all eight lanes.

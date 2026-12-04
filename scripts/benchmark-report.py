#!/usr/bin/env python3

import argparse
import csv
import math
import statistics
import sys
from collections import Counter, defaultdict
from pathlib import Path
from typing import Optional


sys.path.insert(0, str(Path(__file__).resolve().parent))
from failure_reasons import closing_route, failure_reason  # noqa: E402


csv.field_size_limit(sys.maxsize)


RECONSTRUCTION_LANES = (
    "crush-core",
    "crush-alethe",
    "crush-cpc",
    "crush-portfolio",
)

# lean-smt's lane in the Curated harness. It translates the goal, calls
# cvc5, and replays the Alethe certificate in Lean, so it is comparable with
# Crush's strict Alethe lane and with the reconstruction portfolio.
SMT_LANE = "smt-only"

# LeanHammer runs under one lane name in every suite.
HAMMER_LANE = "hammer"

# Checked-reconstruction lanes compared across tools. Each one must return a
# Lean proof term, so a lane that only trusts the SMT verdict is excluded.
RECONSTRUCTION_COMPARISON_LANES = (
    SMT_LANE,
    "crush-alethe",
    "crush-cpc",
    "crush-portfolio",
)

# Profiler outcomes that count as a completed reconstruction for each lane.
RECONSTRUCTION_ACCEPTED_OUTCOMES = {
    "crush-core": {
        "selected-fact",
        "pre-reconstructed",
        "core-reconstructed",
    },
    "crush-alethe": {"alethe-reconstructed"},
    "crush-cpc": {"cpc-reconstructed"},
    "crush-portfolio": {
        "selected-fact",
        "pre-reconstructed",
        "cpc-reconstructed",
        "alethe-reconstructed",
        "core-reconstructed",
    },
    SMT_LANE: {"alethe-reconstructed"},
}

# Lanes with a single certificate-replay route and no core-directed fallback,
# so a replay failure is the whole failure.
STRICT_REPLAY_LANES = frozenset({"crush-alethe", "crush-cpc", SMT_LANE})

# The strict Crush lane of each certificate format, and the outcome its
# replayed certificates record. The replay-scaling reports are per format.
REPLAY_FORMATS = {
    "alethe": ("crush-alethe", "alethe-reconstructed"),
    "cpc": ("crush-cpc", "cpc-reconstructed"),
}

# One suite's comparison cohort: the compared lanes, their attempt rows keyed
# by lane and VC, and the VC identities every compared lane attempted.
ComparisonCohort = tuple[
    list[str], dict[str, dict[str, list[dict[str, str]]]], set[str]
]

HEADLINE_COLUMNS = [
    "suite",
    "backend",
    "lane",
    "total_vcs",
    "attempted_vcs",
    "solved_vcs",
    "failed_vcs",
    "missing_vcs",
    "pass_pct",
    "total_ms",
    "mean_ms",
    "min_ms",
    "max_ms",
]

HEADLINE_OUTCOME_COLUMNS = [
    "suite",
    "backend",
    "lane",
    "total_vcs",
    "success",
    "translation_error",
    "timeout",
    "failed_to_prove",
]


def read_tsv(path: Path) -> list[dict[str, str]]:
    if not path.exists():
        return []
    with path.open(newline="", encoding="utf-8") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def write_tsv(path: Path, columns: list[str], rows: list[list[object]]) -> None:
    with path.open("w", newline="", encoding="utf-8") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(columns)
        writer.writerows(rows)


def grouped_attempts(
    measurements: list[dict[str, str]],
) -> dict[tuple[str, str, str], list[dict[str, str]]]:
    grouped: dict[tuple[str, str, str], list[dict[str, str]]] = defaultdict(list)
    for row in measurements:
        grouped[(row["suite"], row["lane"], row["vc_key"])].append(row)
    return grouped


def all_pass(rows: list[dict[str, str]]) -> bool:
    return bool(rows) and all(row["status"] == "pass" for row in rows)


def standard_deviation(values: list[float]) -> float:
    """Sample standard deviation; zero when a single VC leaves none to speak of."""
    return statistics.stdev(values) if len(values) > 1 else 0.0


def mean_milliseconds(rows: list[dict[str, str]]) -> float:
    values = [
        float(row["milliseconds"]) for row in rows if row["milliseconds"]
    ]
    return sum(values) / len(values) if values else 0.0


def parse_numeric_map(value: str) -> dict[str, int]:
    parsed: dict[str, int] = {}
    for item in filter(None, value.split(",")):
        name, separator, raw_value = item.rpartition("=")
        if separator and raw_value.isdigit():
            parsed[name] = int(raw_value)
    return parsed


def profiles_by_vc(
    profiles: list[dict[str, str]],
) -> dict[tuple[str, str, str], list[dict[str, str]]]:
    grouped: dict[tuple[str, str, str], list[dict[str, str]]] = defaultdict(list)
    for profile in profiles:
        grouped[(profile["suite"], profile["lane"], profile["vc_key"])].append(
            profile
        )
    return grouped


def reconstruction_succeeded(
    rows: list[dict[str, str]],
    profiles: list[dict[str, str]],
    lane: str,
) -> bool:
    """Conservative call-level diagnostic, not the final-VC success metric.

    Profile events include backtracked calls. Without proof provenance for
    each event, their outcomes cannot identify which calls proved the VC.
    Final proof coverage is reported by checked_proof_succeeded instead.
    """
    if not all_pass(rows):
        return False
    if not profiles:
        return True
    accepted = RECONSTRUCTION_ACCEPTED_OUTCOMES[lane]
    return all(profile["outcome"] in accepted for profile in profiles)


def checked_proof_succeeded(
    rows: list[dict[str, str]], profiles: list[dict[str, str]]
) -> bool:
    """Final VC success in a proof-producing lane, across all repetitions.

    Failed intermediate calls may be backtracked before a successful proof.
    Their telemetry must not override the harness's final proof status.
    Backend-versus-scaffold provenance is reported separately by the harness.
    Callers exclude trusted SMT lanes from this comparison.
    """
    return all_pass(rows)


def verification_cohorts(
    attempts: dict[tuple[str, str, str], list[dict[str, str]]],
    profile_groups: dict[tuple[str, str, str], list[dict[str, str]]],
    suite: str,
) -> tuple[dict[str, list[dict[str, str]]], set[str], set[str]]:
    verify_vcs = {
        vc: rows
        for (row_suite, lane, vc), rows in attempts.items()
        if row_suite == suite and lane == "crush-verify"
    }
    verify_solved = {vc for vc, rows in verify_vcs.items() if all_pass(rows)}
    smt_verified = {
        vc
        for vc in verify_solved
        if any(
            profile["outcome"] == "verified"
            for profile in profile_groups.get((suite, "crush-verify", vc), [])
        )
    }
    return verify_vcs, verify_solved, smt_verified


def failure_mode(
    rows: list[dict[str, str]], profiles: list[dict[str, str]], lane: str
) -> str:
    candidates: list[str] = []
    for profile in profiles:
        outcome = profile["outcome"]
        replay = profile["replay"]
        if outcome == "reconstruction-failed":
            if lane == "crush-core" or replay == "not-attempted":
                candidates.append("core-failed")
            elif lane in STRICT_REPLAY_LANES:
                candidates.append(replay)
            else:
                candidates.append(f"{replay}+core-failed")
        elif outcome == "unknown":
            candidates.append("solver-unknown")
        elif outcome == "sat":
            candidates.append("solver-sat")
        elif outcome not in {
            "alethe-reconstructed",
            "cpc-reconstructed",
            "core-reconstructed",
            "pre-reconstructed",
            "selected-fact",
            "verified",
        }:
            candidates.append(outcome)
    if candidates:
        return Counter(candidates).most_common(1)[0][0]
    categories = [row["category"] for row in rows if row["category"] != "-"]
    return Counter(categories).most_common(1)[0][0] if categories else "unclassified"


def coverage_rows(
    attempts: dict[tuple[str, str, str], list[dict[str, str]]]
) -> list[list[object]]:
    by_lane: dict[tuple[str, str], list[list[dict[str, str]]]] = defaultdict(list)
    for (suite, lane, _), rows in attempts.items():
        by_lane[(suite, lane)].append(rows)
    suite_totals: dict[str, int] = defaultdict(int)
    for (suite, _), vcs in by_lane.items():
        suite_totals[suite] = max(suite_totals[suite], len(vcs))
    output: list[list[object]] = []
    for (suite, lane), vcs in sorted(by_lane.items()):
        solved = sum(all_pass(rows) for rows in vcs)
        attempted = len(vcs)
        total_vcs = suite_totals[suite]
        elapsed = [mean_milliseconds(rows) for rows in vcs]
        output.append(
            [
                suite,
                lane,
                total_vcs,
                attempted,
                solved,
                attempted - solved,
                total_vcs - attempted,
                f"{100.0 * solved / total_vcs:.1f}" if total_vcs else "0.0",
                f"{sum(elapsed):.3f}",
                f"{sum(elapsed) / attempted:.3f}" if attempted else "0.000",
                f"{min(elapsed):.3f}" if elapsed else "0.000",
                f"{max(elapsed):.3f}" if elapsed else "0.000",
            ]
        )
    return output


def canonical_crush_lane(lanes: set[str]) -> Optional[str]:
    return "crush-verify" if "crush-verify" in lanes else None


def head_to_head_crush_lane(lanes: set[str]) -> Optional[str]:
    """The Crush lane a baseline is compared against in `comparison.tsv`.

    The portfolio lane, which returns a kernel-checked proof. lean-auto trusts
    the solver instead, so `head-to-head-reasons.tsv` also records every
    baseline against the trusted lane, and `explain-wins.py` pairs lean-auto
    with it. Falls back to the trusted lane only when reconstruction was not
    measured.
    """
    for lane in ("crush-portfolio", "crush-verify"):
        if lane in lanes:
            return lane
    return None


def headline_lane_map(suite: str, lanes: set[str]) -> list[tuple[str, str]]:
    selected: list[tuple[str, str]] = []
    if suite == "curated":
        candidates = (
            ("auto", "auto-smt"),
            ("duper", "duper-only"),
        )
        grind_lane = "grind-only"
    else:
        candidates = (
            ("auto", "auto"),
            ("duper", "duper"),
        )
        grind_lane = "grind"
    for backend, lane in candidates:
        if lane in lanes:
            selected.append((backend, lane))
    if SMT_LANE in lanes:
        selected.append(("lean-smt", SMT_LANE))
    if HAMMER_LANE in lanes:
        selected.append(("leanhammer", HAMMER_LANE))
    crush_lane = canonical_crush_lane(lanes)
    if crush_lane is not None:
        selected.append(("crush", crush_lane))
    # The portfolio lane answers a different question from the trusted lane --
    # it returns a kernel-checked proof or nothing -- so it earns its own
    # headline series rather than being folded into `crush`. Emitted whenever
    # the run measured it, so a reconstruction run produces both series
    # without any post-processing.
    if "crush-portfolio" in lanes:
        selected.append(("crush-checked", "crush-portfolio"))
    if grind_lane in lanes:
        selected.append(("grind", grind_lane))
    return selected


def headline_rows(coverage: list[list[object]]) -> list[list[object]]:
    indexed = {(str(row[0]), str(row[1])): row for row in coverage}
    lanes_by_suite: dict[str, set[str]] = defaultdict(set)
    for suite, lane in indexed:
        lanes_by_suite[suite].add(lane)
    output: list[list[object]] = []
    for suite, lanes in sorted(lanes_by_suite.items()):
        for backend, lane in headline_lane_map(suite, lanes):
            row = indexed[(suite, lane)]
            output.append([suite, backend, lane, *row[2:]])
    return output


def diagnostic_outcome(value: str) -> Optional[str]:
    text = value.strip().lower()
    if not text or text == "-":
        return None
    if any(
        marker in text
        for marker in (
            "translation",
            "unsupported",
            "higher-order",
            "higher order input",
            "cannot translate",
            "cannot encode",
        )
    ):
        return "translation_error"
    if any(
        marker in text
        for marker in (
            "timed out",
            "timeout at",
            "deterministic) timeout",
            "solver exited without a verdict",
            "maximum number of heartbeats",
            "saturation time",
            "saturation limit",
        )
    ):
        return "timeout"
    return None


def category_outcome(value: str) -> Optional[str]:
    category = value.strip().lower().replace("_", "-")
    if "translation" in category or "unsupported" in category:
        return "translation_error"
    if "timeout" in category or "heartbeat" in category:
        return "timeout"
    return None


def normalized_outcome(
    rows: list[dict[str, str]], profiles: list[dict[str, str]]
) -> str:
    if all_pass(rows):
        return "success"
    outcomes: set[str] = set()
    for row in rows:
        if row["status"] == "pass":
            continue
        message = row.get("message", "")
        diagnostic = diagnostic_outcome(message)
        if diagnostic is not None:
            outcomes.add(diagnostic)
        elif not message.strip() or message.strip() == "-":
            category = category_outcome(row["category"])
            if category is not None:
                outcomes.add(category)
    for profile in profiles:
        if profile.get("outcome", "") in {
            "verified",
            "pre-reconstructed",
            "selected-fact",
            "alethe-reconstructed",
            "cpc-reconstructed",
            "core-reconstructed",
        }:
            continue
        diagnostic = diagnostic_outcome(profile.get("detail", ""))
        if diagnostic is not None:
            outcomes.add(diagnostic)
        profile_outcome = category_outcome(profile.get("outcome", ""))
        if profile_outcome is not None:
            outcomes.add(profile_outcome)
    if "translation_error" in outcomes:
        return "translation_error"
    if "timeout" in outcomes:
        return "timeout"
    return "failed_to_prove"


def headline_outcome_rows(
    attempts: dict[tuple[str, str, str], list[dict[str, str]]],
    profiles: list[dict[str, str]],
) -> list[list[object]]:
    profile_groups = profiles_by_vc(profiles)
    lanes_by_suite: dict[str, set[str]] = defaultdict(set)
    vcs_by_lane: dict[
        tuple[str, str], dict[str, list[dict[str, str]]]
    ] = defaultdict(dict)
    for (suite, lane, vc), rows in attempts.items():
        lanes_by_suite[suite].add(lane)
        vcs_by_lane[(suite, lane)][vc] = rows

    output: list[list[object]] = []
    for suite, lanes in sorted(lanes_by_suite.items()):
        selected = headline_lane_map(suite, lanes)
        if not selected:
            continue
        total_vcs = max(
            len(vcs_by_lane[(suite, lane)]) for _, lane in selected
        )
        for backend, lane in selected:
            counts = Counter(
                normalized_outcome(
                    rows, profile_groups.get((suite, lane, vc), [])
                )
                for vc, rows in vcs_by_lane[(suite, lane)].items()
            )
            output.append(
                [
                    suite,
                    backend,
                    lane,
                    total_vcs,
                    counts["success"],
                    counts["translation_error"],
                    counts["timeout"],
                    counts["failed_to_prove"],
                ]
            )
    return output


def comparison_rows(
    attempts: dict[tuple[str, str, str], list[dict[str, str]]]
) -> list[list[object]]:
    lanes_by_suite: dict[str, set[str]] = defaultdict(set)
    vcs_by_lane: dict[
        tuple[str, str], dict[str, list[dict[str, str]]]
    ] = defaultdict(dict)
    for (suite, lane, vc), rows in attempts.items():
        lanes_by_suite[suite].add(lane)
        vcs_by_lane[(suite, lane)][vc] = rows

    output: list[list[object]] = []
    for suite, lanes in sorted(lanes_by_suite.items()):
        crush_lane = head_to_head_crush_lane(lanes)
        if crush_lane is None:
            continue
        for backend, baseline_lane in headline_lane_map(suite, lanes):
            # Both Crush series are the subject of this table, not baselines
            # to compare against, so neither gets a row of its own.
            if backend.startswith("crush"):
                continue
            baseline = vcs_by_lane[(suite, baseline_lane)]
            crush = vcs_by_lane[(suite, crush_lane)]
            matched = sorted(set(baseline) & set(crush))
            baseline_only = 0
            crush_only = 0
            neither = 0
            # Per-VC times rather than a running sum: the spread is reported
            # beside the mean, and these distributions are skewed enough that
            # the mean alone hides it.
            baseline_samples: list[float] = []
            crush_samples: list[float] = []
            for vc in matched:
                baseline_solved = all_pass(baseline[vc])
                crush_solved = all_pass(crush[vc])
                if baseline_solved and crush_solved:
                    baseline_samples.append(mean_milliseconds(baseline[vc]))
                    crush_samples.append(mean_milliseconds(crush[vc]))
                elif baseline_solved:
                    baseline_only += 1
                elif crush_solved:
                    crush_only += 1
                else:
                    neither += 1
            both = len(baseline_samples)
            output.append(
                [
                    suite,
                    backend,
                    baseline_lane,
                    crush_lane,
                    len(matched),
                    baseline_only,
                    crush_only,
                    both,
                    neither,
                    f"{statistics.mean(baseline_samples):.3f}" if both else "0.000",
                    f"{standard_deviation(baseline_samples):.3f}",
                    f"{statistics.mean(crush_samples):.3f}" if both else "0.000",
                    f"{standard_deviation(crush_samples):.3f}",
                ]
            )
    return output


FAILURE_COLUMNS = ["suite", "lane", "vc_key", "reason", "message"]
FAILURE_REASON_COLUMNS = ["suite", "lane", "reason", "vcs"]
HEAD_TO_HEAD_REASON_COLUMNS = [
    "suite", "baseline", "baseline_lane", "crush_lane", "winner",
    "winner_route", "loser_reason", "vcs",
]


def failure_rows(
    attempts: dict[tuple[str, str, str], list[dict[str, str]]],
    profiles: list[dict[str, str]],
) -> list[list[object]]:
    """Every failed VC attempt with its classified reason."""
    profile_groups = profiles_by_vc(profiles)
    output: list[list[object]] = []
    for (suite, lane, vc), rows in sorted(attempts.items()):
        if all_pass(rows):
            continue
        message = next(
            (row["message"] for row in rows if row["status"] != "pass"), "-"
        )
        output.append([
            suite, lane, vc,
            failure_reason(rows, profile_groups.get((suite, lane, vc), [])),
            " ".join(message.split())[:2000],
        ])
    return output


def failure_reason_rows(failures: list[list[object]]) -> list[list[object]]:
    counts = Counter((row[0], row[1], row[3]) for row in failures)
    return [
        [suite, lane, why, n]
        for (suite, lane, why), n in sorted(
            counts.items(), key=lambda item: (item[0][0], item[0][1], -item[1])
        )
    ]


def head_to_head_reason_rows(
    attempts: dict[tuple[str, str, str], list[dict[str, str]]],
    profiles: list[dict[str, str]],
) -> list[list[object]]:
    """For VCs exactly one of a baseline and Crush proves: who, how, and why not.

    `winner_route` says how the winner closed the VC, so wins that came from
    shared preprocessing or the host are visible as such.
    """
    profile_groups = profiles_by_vc(profiles)
    lanes_by_suite: dict[str, set[str]] = defaultdict(set)
    for suite, lane, _ in attempts:
        lanes_by_suite[suite].add(lane)
    counts: Counter[tuple[str, ...]] = Counter()
    for suite, lanes in sorted(lanes_by_suite.items()):
        crush_lanes = [l for l in ("crush-portfolio", "crush-verify") if l in lanes]
        for backend, baseline_lane in headline_lane_map(suite, lanes):
            if backend.startswith("crush"):
                continue
            for crush_lane in crush_lanes:
                for (row_suite, lane, vc), rows in attempts.items():
                    if row_suite != suite or lane != baseline_lane:
                        continue
                    crush_rows = attempts.get((suite, crush_lane, vc))
                    if crush_rows is None:
                        continue
                    base_ok, crush_ok = all_pass(rows), all_pass(crush_rows)
                    if base_ok == crush_ok:
                        continue
                    win_lane, win_rows, lose_lane, lose_rows = (
                        (crush_lane, crush_rows, baseline_lane, rows) if crush_ok
                        else (baseline_lane, rows, crush_lane, crush_rows)
                    )
                    counts[(
                        suite, backend, baseline_lane, crush_lane,
                        "crush" if crush_ok else backend,
                        closing_route(win_rows, profile_groups.get((suite, win_lane, vc), [])),
                        failure_reason(lose_rows, profile_groups.get((suite, lose_lane, vc), [])),
                    )] += 1
    return [[*key, n] for key, n in sorted(counts.items(), key=lambda kv: (kv[0][:5], -kv[1]))]


LEANHAMMER_PLUS_CRUSH_COLUMNS = [
    "suite", "crush_lane", "matched_vcs", "leanhammer_solved", "crush_solved",
    "both_solved", "added_by_crush", "leanhammer_only_solved",
    "neither_solved", "combined_solved",
]
LEANHAMMER_PLUS_CRUSH_VC_COLUMNS = [
    "suite", "crush_lane", "vc_key", "leanhammer_reason", "leanhammer_ms",
    "crush_route", "crush_ms",
]


def leanhammer_plus_crush_rows(
    attempts: dict[tuple[str, str, str], list[dict[str, str]]],
    profiles: list[dict[str, str]],
) -> tuple[list[list[object]], list[list[object]]]:
    """What each Crush lane adds to LeanHammer, and the VCs it adds.

    Counted from the two lanes' own runs: `added_by_crush` is the VCs Crush
    proves and LeanHammer does not, and `combined_solved` is the VCs at least
    one of them proves. No run combines the two tools.
    """
    profile_groups = profiles_by_vc(profiles)
    vcs_by_lane: dict[
        tuple[str, str], dict[str, list[dict[str, str]]]
    ] = defaultdict(dict)
    for (suite, lane, vc), rows in attempts.items():
        vcs_by_lane[(suite, lane)][vc] = rows
    summary: list[list[object]] = []
    added_vcs: list[list[object]] = []
    for suite in sorted({suite for suite, _ in vcs_by_lane}):
        hammer = vcs_by_lane.get((suite, HAMMER_LANE))
        if hammer is None:
            continue
        for crush_lane in ("crush-portfolio", "crush-verify"):
            crush = vcs_by_lane.get((suite, crush_lane))
            if crush is None:
                continue
            matched = sorted(set(hammer) & set(crush))
            both = hammer_only = neither = 0
            added: list[str] = []
            for vc in matched:
                hammer_solved = all_pass(hammer[vc])
                crush_solved = all_pass(crush[vc])
                if hammer_solved and crush_solved:
                    both += 1
                elif hammer_solved:
                    hammer_only += 1
                elif crush_solved:
                    added.append(vc)
                else:
                    neither += 1
            summary.append([
                suite, crush_lane, len(matched), both + hammer_only,
                both + len(added), both, len(added), hammer_only, neither,
                both + hammer_only + len(added),
            ])
            for vc in added:
                added_vcs.append([
                    suite, crush_lane, vc,
                    failure_reason(
                        hammer[vc],
                        profile_groups.get((suite, HAMMER_LANE, vc), []),
                    ),
                    f"{mean_milliseconds(hammer[vc]):.3f}",
                    closing_route(
                        crush[vc],
                        profile_groups.get((suite, crush_lane, vc), []),
                    ),
                    f"{mean_milliseconds(crush[vc]):.3f}",
                ])
    return summary, added_vcs


def validate_uniform_headline(
    attempts: dict[tuple[str, str, str], list[dict[str, str]]]
) -> None:
    lanes_by_suite: dict[str, set[str]] = defaultdict(set)
    vcs_by_lane: dict[tuple[str, str], set[str]] = defaultdict(set)
    for suite, lane, vc in attempts:
        lanes_by_suite[suite].add(lane)
        vcs_by_lane[(suite, lane)].add(vc)

    for suite, lanes in sorted(lanes_by_suite.items()):
        selected = headline_lane_map(suite, lanes)
        if len(selected) < 2:
            continue
        reference_backend, reference_lane = selected[0]
        reference = vcs_by_lane[(suite, reference_lane)]
        for backend, lane in selected[1:]:
            current = vcs_by_lane[(suite, lane)]
            if current == reference:
                continue
            missing = len(reference - current)
            extra = len(current - reference)
            raise SystemExit(
                f"{suite}: headline workload mismatch between "
                f"{reference_backend} ({reference_lane}) and "
                f"{backend} ({lane}): {missing} missing, {extra} extra"
            )


def reconstruction_rows(
    attempts: dict[tuple[str, str, str], list[dict[str, str]]],
    profiles: list[dict[str, str]],
) -> list[list[object]]:
    profile_groups = profiles_by_vc(profiles)
    suites = sorted({suite for suite, lane, _ in attempts if lane == "crush-verify"})
    output: list[list[object]] = []
    for suite in suites:
        if not any(
            row_suite == suite and lane in RECONSTRUCTION_LANES
            for row_suite, lane, _ in attempts
        ):
            continue
        verify_vcs, verify_solved, smt_verified = verification_cohorts(
            attempts, profile_groups, suite
        )
        counts = []
        checked = []
        for lane in RECONSTRUCTION_LANES:
            # A lane the run never measured is absent, not zero. Emitting "-"
            # keeps a figure from drawing a 0% bar for work nobody did.
            if not any(
                (suite, lane, vc) in attempts for vc in verify_vcs
            ):
                counts.append("-")
                checked.append("-")
                continue
            counts.append(
                sum(
                    vc in smt_verified
                    and reconstruction_succeeded(
                        attempts.get((suite, lane, vc), []),
                        profile_groups.get((suite, lane, vc), []),
                        lane,
                    )
                    for vc in verify_vcs
                )
            )
            # Counted over every VC, not the SMT cohort: a goal closed by
            # checked pre-SMT reconstruction or a selected fact carries a
            # kernel-checked proof even though no certificate was replayed,
            # so gating this on `smt_verified` would undercount the proofs
            # the lane actually produced.
            checked.append(
                sum(
                    checked_proof_succeeded(
                        attempts.get((suite, lane, vc), []),
                        profile_groups.get((suite, lane, vc), []),
                    )
                    for vc in verify_vcs
                )
            )
        output.append(
            [
                suite,
                len(verify_vcs),
                len(verify_solved),
                len(smt_verified),
                *counts,
                *checked,
            ]
        )
    return output


def reconstruction_failure_rows(
    attempts: dict[tuple[str, str, str], list[dict[str, str]]],
    profiles: list[dict[str, str]],
) -> list[list[object]]:
    profile_groups = profiles_by_vc(profiles)
    counts: Counter[tuple[str, str, str]] = Counter()
    suites = {suite for suite, lane, _ in attempts if lane == "crush-verify"}
    for suite in suites:
        _, _, smt_verified = verification_cohorts(
            attempts, profile_groups, suite
        )
        for lane in RECONSTRUCTION_LANES:
            if not any(
                row_suite == suite and row_lane == lane
                for row_suite, row_lane, _ in attempts
            ):
                continue
            for vc in smt_verified:
                rows = attempts.get((suite, lane, vc), [])
                vc_profiles = profile_groups[(suite, lane, vc)]
                if checked_proof_succeeded(rows, vc_profiles):
                    continue
                mode = (
                    failure_mode(rows, vc_profiles, lane)
                    if rows
                    else "not-attempted"
                )
                counts[(suite, lane, mode)] += 1
    return [
        [suite, lane, mode, count]
        for (suite, lane, mode), count in sorted(counts.items())
    ]


def reconstruction_comparison_cohort(
    attempts: dict[tuple[str, str, str], list[dict[str, str]]],
) -> dict[str, ComparisonCohort]:
    """Group the compared reconstruction lanes and their shared VC identities.

    The denominator is the exact VC-identity intersection of every compared
    lane present in the suite, matching the convention already used by
    `comparison.tsv`. A lane that never attempted a VC cannot claim it, and a
    lane that attempted extra VCs cannot inflate its rate.
    """
    lanes_by_suite: dict[str, set[str]] = defaultdict(set)
    vcs_by_lane: dict[
        tuple[str, str], dict[str, list[dict[str, str]]]
    ] = defaultdict(dict)
    for (suite, lane, vc), rows in attempts.items():
        lanes_by_suite[suite].add(lane)
        vcs_by_lane[(suite, lane)][vc] = rows

    cohorts: dict[str, ComparisonCohort] = {}
    for suite, lanes in sorted(lanes_by_suite.items()):
        selected = [
            lane for lane in RECONSTRUCTION_COMPARISON_LANES if lane in lanes
        ]
        if len(selected) < 2:
            continue
        by_lane = {lane: vcs_by_lane[(suite, lane)] for lane in selected}
        matched = set(by_lane[selected[0]])
        for lane in selected[1:]:
            matched &= set(by_lane[lane])
        if not matched:
            continue
        cohorts[suite] = (selected, by_lane, matched)
    return cohorts


def reconstruction_comparison_rows(
    attempts: dict[tuple[str, str, str], list[dict[str, str]]],
    profiles: list[dict[str, str]],
) -> list[list[object]]:
    profile_groups = profiles_by_vc(profiles)
    output: list[list[object]] = []
    for suite, (selected, by_lane, matched) in sorted(
        reconstruction_comparison_cohort(attempts).items()
    ):
        succeeded = {
            lane: {
                vc
                for vc in matched
                if checked_proof_succeeded(
                    by_lane[lane][vc],
                    profile_groups.get((suite, lane, vc), []),
                )
            }
            for lane in selected
        }
        # The narrower per-lane accept sets, so these columns line up with
        # `reconstruction-summary.tsv` instead of restating the wider question.
        replayed = {
            lane: {
                vc
                for vc in matched
                if reconstruction_succeeded(
                    by_lane[lane][vc],
                    profile_groups.get((suite, lane, vc), []),
                    lane,
                )
            }
            for lane in selected
        }
        common = set(matched)
        for lane in selected:
            common &= succeeded[lane]
        _, _, smt_verified = verification_cohorts(
            attempts, profile_groups, suite
        )
        cohort = matched & smt_verified
        for lane in selected:
            solved = succeeded[lane]
            own = [mean_milliseconds(by_lane[lane][vc]) for vc in sorted(solved)]
            shared = [
                mean_milliseconds(by_lane[lane][vc]) for vc in sorted(common)
            ]
            output.append(
                [
                    suite,
                    lane,
                    len(matched),
                    len(solved),
                    len(matched) - len(solved),
                    f"{100.0 * len(solved) / len(matched):.1f}",
                    len(common),
                    f"{sum(own) / len(own):.3f}" if own else "0.000",
                    f"{sum(shared) / len(shared):.3f}" if shared else "0.000",
                    len(cohort),
                    len(replayed[lane] & cohort),
                ]
            )
    return output


def reconstruction_comparison_failure_rows(
    attempts: dict[tuple[str, str, str], list[dict[str, str]]],
    profiles: list[dict[str, str]],
) -> list[list[object]]:
    profile_groups = profiles_by_vc(profiles)
    counts: Counter[tuple[str, str, str]] = Counter()
    for suite, (selected, by_lane, matched) in reconstruction_comparison_cohort(
        attempts
    ).items():
        for lane in selected:
            for vc in matched:
                rows = by_lane[lane][vc]
                vc_profiles = profile_groups.get((suite, lane, vc), [])
                if checked_proof_succeeded(rows, vc_profiles):
                    continue
                counts[(suite, lane, failure_mode(rows, vc_profiles, lane))] += 1
    return [
        [suite, lane, mode, count]
        for (suite, lane, mode), count in sorted(counts.items())
    ]


def phase_rows(profiles: list[dict[str, str]]) -> list[list[object]]:
    phase_values: dict[tuple[str, str, str], list[int]] = defaultdict(list)
    lane_totals: Counter[tuple[str, str]] = Counter()
    for row in profiles:
        key = (row["suite"], row["lane"])
        for item in filter(None, row["phases"].split(",")):
            label, value = item.rsplit("=", 1)
            nanos = int(value)
            phase_values[(row["suite"], row["lane"], label)].append(nanos)
            lane_totals[key] += nanos
    output: list[list[object]] = []
    for (suite, lane, phase), values in sorted(phase_values.items()):
        total = sum(values)
        lane_total = lane_totals[(suite, lane)]
        output.append(
            [
                suite,
                lane,
                phase,
                len(values),
                f"{total / 1_000_000.0:.3f}",
                f"{total / len(values) / 1_000_000.0:.3f}",
                f"{min(values) / 1_000_000.0:.3f}",
                f"{max(values) / 1_000_000.0:.3f}",
                f"{100.0 * total / lane_total:.1f}" if lane_total else "0.0",
            ]
        )
    return output


def outcome_rows(profiles: list[dict[str, str]]) -> list[list[object]]:
    counts: Counter[tuple[str, str, str, str]] = Counter()
    for row in profiles:
        counts[(row["suite"], row["lane"], row["outcome"], row["replay"])] += 1
    return [
        [suite, lane, outcome, replay, events]
        for (suite, lane, outcome, replay), events in sorted(counts.items())
    ]


def replay_scaling_rows(
    profiles: list[dict[str, str]], outcome: str
) -> list[list[object]]:
    """One row per replayed certificate of the format that records `outcome`."""
    output: list[list[object]] = []
    for row in profiles:
        if row["outcome"] != outcome:
            continue
        metrics = parse_numeric_map(row.get("metrics", ""))
        phases = parse_numeric_map(row["phases"])
        commands = metrics.get("certificate_commands")
        replay_nanos = phases.get("replay")
        if commands is None or replay_nanos is None:
            continue
        steps = metrics.get("certificate_steps", 0)
        output.append(
            [
                row["suite"],
                row["lane"],
                row["repeat"],
                row["vc_key"],
                row["declaration"],
                row["goal_hash"],
                commands,
                metrics.get("certificate_assumes", 0),
                steps,
                metrics.get("certificate_anchors", 0),
                metrics.get("certificate_sexp_nodes", 0),
                metrics.get("certificate_bytes", 0),
                replay_nanos,
                f"{replay_nanos / 1_000_000.0:.3f}",
                f"{replay_nanos / commands:.1f}" if commands else "0.0",
                f"{replay_nanos / steps:.1f}" if steps else "0.0",
            ]
        )
    return output


def linear_fit(
    xs: list[float], ys: list[float]
) -> Optional[tuple[float, float, float]]:
    if len(xs) < 2 or len(xs) != len(ys):
        return None
    mean_x = sum(xs) / len(xs)
    mean_y = sum(ys) / len(ys)
    variance_x = sum((value - mean_x) ** 2 for value in xs)
    variance_y = sum((value - mean_y) ** 2 for value in ys)
    if variance_x == 0 or variance_y == 0:
        return None
    covariance = sum(
        (x_value - mean_x) * (y_value - mean_y)
        for x_value, y_value in zip(xs, ys)
    )
    slope = covariance / variance_x
    correlation = covariance / math.sqrt(variance_x * variance_y)
    intercept = mean_y - slope * mean_x
    return correlation, slope, intercept


def fit_columns(xs: list[float], ys: list[float], scale: float) -> list[str]:
    fit = linear_fit(xs, ys)
    if fit is None:
        return ["-", "-", "-"]
    correlation, slope, _ = fit
    return [
        f"{correlation:.4f}",
        f"{correlation * correlation:.4f}",
        f"{slope * scale:.6f}",
    ]


def replay_scaling_summary_rows(
    scaling: list[list[object]],
) -> list[list[object]]:
    grouped: dict[tuple[str, str], list[list[object]]] = defaultdict(list)
    for row in scaling:
        grouped[(str(row[0]), str(row[1]))].append(row)
    output: list[list[object]] = []
    for (suite, lane), rows in sorted(grouped.items()):
        by_vc: dict[str, list[list[object]]] = defaultdict(list)
        for row in rows:
            by_vc[str(row[3])].append(row)
        commands: list[float] = []
        certificate_bytes: list[float] = []
        replay_ms: list[float] = []
        for vc_rows in by_vc.values():
            commands.append(
                sum(float(row[6]) for row in vc_rows) / len(vc_rows)
            )
            certificate_bytes.append(
                sum(float(row[11]) for row in vc_rows) / len(vc_rows)
            )
            replay_ms.append(
                sum(float(row[12]) for row in vc_rows)
                / len(vc_rows)
                / 1_000_000.0
            )
        output.append(
            [
                suite,
                lane,
                len(by_vc),
                len(rows),
                int(min(commands)),
                int(max(commands)),
                f"{min(replay_ms):.3f}",
                f"{sum(replay_ms) / len(replay_ms):.3f}",
                f"{max(replay_ms):.3f}",
                *fit_columns(commands, replay_ms, 100.0),
                *fit_columns(certificate_bytes, replay_ms, 1024.0),
            ]
        )
    return output


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--measurements", required=True, type=Path)
    parser.add_argument("--profiles", required=True, type=Path)
    parser.add_argument("--out-dir", required=True, type=Path)
    parser.add_argument("--require-uniform-headline", action="store_true")
    args = parser.parse_args()

    measurements = read_tsv(args.measurements)
    profiles = read_tsv(args.profiles)
    attempts = grouped_attempts(measurements)
    args.out_dir.mkdir(parents=True, exist_ok=True)

    coverage = coverage_rows(attempts)
    write_tsv(
        args.out_dir / "coverage-summary.tsv",
        [
            "suite",
            "lane",
            "total_vcs",
            "attempted_vcs",
            "solved_vcs",
            "failed_vcs",
            "missing_vcs",
            "pass_pct",
            "total_ms",
            "mean_ms",
            "min_ms",
            "max_ms",
        ],
        coverage,
    )
    write_tsv(
        args.out_dir / "headline-summary.tsv",
        HEADLINE_COLUMNS,
        headline_rows(coverage),
    )
    write_tsv(
        args.out_dir / "headline-outcomes.tsv",
        HEADLINE_OUTCOME_COLUMNS,
        headline_outcome_rows(attempts, profiles),
    )
    write_tsv(
        args.out_dir / "comparison.tsv",
        [
            "suite",
            "baseline",
            "baseline_lane",
            "crush_lane",
            "matched_vcs",
            "baseline_only_solved",
            "crush_only_solved",
            "both_solved",
            "neither_solved",
            "baseline_mean_ms",
            "baseline_std_ms",
            "crush_mean_ms",
            "crush_std_ms",
        ],
        comparison_rows(attempts),
    )
    write_tsv(
        args.out_dir / "reconstruction-summary.tsv",
        [
            "suite",
            "total_vcs",
            "verify_solved_vcs",
            "smt_verified_vcs",
            # One pair of columns per lane of RECONSTRUCTION_LANES, in its order.
            "core_reconstructed",
            "alethe_reconstructed",
            "cpc_reconstructed",
            "portfolio_reconstructed",
            "core_checked",
            "alethe_checked",
            "cpc_checked",
            "portfolio_checked",
        ],
        reconstruction_rows(attempts, profiles),
    )
    write_tsv(
        args.out_dir / "reconstruction-failures.tsv",
        ["suite", "lane", "failure_mode", "vcs"],
        reconstruction_failure_rows(attempts, profiles),
    )
    write_tsv(
        args.out_dir / "reconstruction-comparison.tsv",
        [
            "suite",
            "lane",
            "matched_vcs",
            "checked_proof_vcs",
            "failed_vcs",
            "pass_pct",
            "common_checked_proof_vcs",
            "mean_ms",
            "common_mean_ms",
            "verify_smt_cohort_vcs",
            "cohort_reconstructed_vcs",
        ],
        reconstruction_comparison_rows(attempts, profiles),
    )
    write_tsv(
        args.out_dir / "reconstruction-comparison-failures.tsv",
        ["suite", "lane", "failure_mode", "vcs"],
        reconstruction_comparison_failure_rows(attempts, profiles),
    )
    write_tsv(
        args.out_dir / "phase-summary.tsv",
        [
            "suite",
            "lane",
            "phase",
            "events",
            "total_ms",
            "mean_ms",
            "min_ms",
            "max_ms",
            "phase_pct",
        ],
        phase_rows(profiles),
    )
    write_tsv(
        args.out_dir / "outcome-summary.tsv",
        ["suite", "lane", "outcome", "replay", "events"],
        outcome_rows(profiles),
    )
    # `alethe-replay-scaling*.tsv` and `cpc-replay-scaling*.tsv`.
    for name, (_, outcome) in REPLAY_FORMATS.items():
        scaling = replay_scaling_rows(profiles, outcome)
        write_tsv(
            args.out_dir / f"{name}-replay-scaling.tsv",
            [
                "suite",
                "lane",
                "repeat",
                "vc_key",
                "declaration",
                "goal_hash",
                "commands",
                "assumes",
                "steps",
                "anchors",
                "sexp_nodes",
                "certificate_bytes",
                "replay_nanos",
                "replay_ms",
                "nanos_per_command",
                "nanos_per_step",
            ],
            scaling,
        )
        write_tsv(
            args.out_dir / f"{name}-replay-scaling-summary.tsv",
            [
                "suite",
                "lane",
                "vcs",
                "samples",
                "min_commands",
                "max_commands",
                "min_replay_ms",
                "mean_replay_ms",
                "max_replay_ms",
                "commands_pearson_r",
                "commands_r_squared",
                "ms_per_100_commands",
                "bytes_pearson_r",
                "bytes_r_squared",
                "ms_per_kib",
            ],
            replay_scaling_summary_rows(scaling),
        )
    failures = failure_rows(attempts, profiles)
    write_tsv(args.out_dir / "failures.tsv", FAILURE_COLUMNS, failures)
    write_tsv(
        args.out_dir / "failure-reasons.tsv",
        FAILURE_REASON_COLUMNS,
        failure_reason_rows(failures),
    )
    write_tsv(
        args.out_dir / "head-to-head-reasons.tsv",
        HEAD_TO_HEAD_REASON_COLUMNS,
        head_to_head_reason_rows(attempts, profiles),
    )
    plus_crush, plus_crush_vcs = leanhammer_plus_crush_rows(attempts, profiles)
    write_tsv(
        args.out_dir / "leanhammer-plus-crush.tsv",
        LEANHAMMER_PLUS_CRUSH_COLUMNS,
        plus_crush,
    )
    write_tsv(
        args.out_dir / "leanhammer-plus-crush-vcs.tsv",
        LEANHAMMER_PLUS_CRUSH_VC_COLUMNS,
        plus_crush_vcs,
    )
    if args.require_uniform_headline:
        validate_uniform_headline(attempts)


if __name__ == "__main__":
    main()

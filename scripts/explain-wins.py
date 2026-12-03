#!/usr/bin/env python3
"""Summarize why Crush beats each baseline, from a measured dataset.

Reads every suite's `head-to-head-reasons.tsv` and `failure-reasons.tsv`
(written by benchmark-report.py) and prints Markdown: for each baseline, the
VCs only Crush proves (how Crush closed them, why the baseline failed), the VCs
only the baseline proves (why Crush failed), and each lane's failure reasons.

Each baseline is paired with the Crush lane of the same trust level: lean-auto
trusts the solver's verdict, so it is compared with trusted Crush
(`crush-verify`); every other baseline returns a proof term and is compared
with kernel-checked Crush (`crush-portfolio`).
"""
import argparse
import csv
from collections import Counter, defaultdict
from pathlib import Path

EXCLUDED_SUITES = {"loom"}  # four VCs; the paper leaves them out
TRUSTED_BASELINES = {"auto"}  # closed by trusting the solver, not a proof term
SUITE_ORDER = ["curated", "cashmere", "velvet", "plean"]


def read(root: Path, name: str) -> list[dict[str, str]]:
    rows = []
    for group in ["curated", "corpora", "plean"]:
        path = root / group / name
        if path.exists():
            with path.open(newline="") as stream:
                rows += [
                    r for r in csv.DictReader(stream, delimiter="\t")
                    if r["suite"] not in EXCLUDED_SUITES
                ]
    return rows


def table(header: list[str], rows: list[list[object]]) -> str:
    lines = ["| " + " | ".join(header) + " |",
             "|" + "|".join("---" if i == 0 else "---:" for i in range(len(header))) + "|"]
    lines += ["| " + " | ".join(str(c) for c in row) + " |" for row in rows]
    return "\n".join(lines)


def by_suite(rows: list[dict[str, str]], key: str) -> tuple[list[list[object]], list[str]]:
    counts: dict[str, Counter] = defaultdict(Counter)
    for row in rows:
        counts[row[key]][row["suite"]] += int(row["vcs"])
    suites = [s for s in SUITE_ORDER if any(c[s] for c in counts.values())]
    out = []
    for value, per in sorted(counts.items(), key=lambda kv: -sum(kv[1].values())):
        out.append([value, sum(per.values()), *(per[s] or "" for s in suites)])
    return out, suites


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dataset", type=Path)
    args = parser.parse_args()
    pairs = read(args.dataset, "head-to-head-reasons.tsv")
    failures = read(args.dataset, "failure-reasons.tsv")

    def crush_lane(baseline: str) -> str:
        return "crush-verify" if baseline in TRUSTED_BASELINES else "crush-portfolio"

    print("# Why Crush beats each baseline\n")
    print("Counts are VCs that exactly one of the two tools proves. The route says "
          "how the winner closed a VC; a VC the shared preprocessing closes is "
          "solved for every lane and never appears here. lean-auto is compared "
          "with trusted Crush, every proof-producing baseline with kernel-checked "
          "Crush.\n")
    for baseline in sorted({r["baseline"] for r in pairs}):
        mine = [r for r in pairs if r["baseline"] == baseline
                and r["crush_lane"] == crush_lane(baseline)]
        wins = [r for r in mine if r["winner"] == "crush"]
        losses = [r for r in mine if r["winner"] != "crush"]
        print(f"## {baseline} vs {crush_lane(baseline)}: "
              f"Crush only {sum(int(r['vcs']) for r in wins)}, "
              f"{baseline} only {sum(int(r['vcs']) for r in losses)}\n")
        if wins:
            rows, suites = by_suite(wins, "loser_reason")
            print(f"Why {baseline} failed where Crush succeeded:\n")
            print(table(["reason", "total", *suites], rows) + "\n")
            rows, suites = by_suite(wins, "winner_route")
            print("How Crush closed those VCs:\n")
            print(table(["route", "total", *suites], rows) + "\n")
        if losses:
            rows, suites = by_suite(losses, "loser_reason")
            print(f"Why Crush failed where {baseline} succeeded:\n")
            print(table(["reason", "total", *suites], rows) + "\n")

    print("## Every failure, by lane\n")
    for lane in sorted({r["lane"] for r in failures}):
        rows, suites = by_suite([r for r in failures if r["lane"] == lane], "reason")
        print(f"### {lane}\n")
        print(table(["reason", "total", *suites], rows) + "\n")


if __name__ == "__main__":
    main()

"""Why a VC attempt failed, and how a solved one was closed.

One vocabulary for every lane, so a report can say why one tool proved a VC
another did not. Reasons read "<class>: <detail>"; the class alone groups them.
Lanes that emit per-call records (Crush's CRUSH_PROFILE, lean-smt's
SMT_PROFILE) are classified from those, everything else from the recorded
message. Message rules run in order and the first match wins, so a
backend's own markers come before generic words that a goal dump or a joined
error list might also contain.
"""

from __future__ import annotations

from typing import Iterable, Mapping, Optional


def reason(cls: str, detail: str) -> str:
    return f"{cls}: {detail}"


# (class, detail, substrings of the lower-cased message). First match wins.
MESSAGE_RULES: tuple[tuple[str, str, tuple[str, ...]], ...] = (
    # The corpora harness's own check of the proof a backend left.
    ("proof", "rejected by the kernel", (
        "kernel check: the kernel rejects",
    )),
    ("proof", "incomplete proof term", (
        "kernel check: the backend left a metavariable",
    )),
    # The harness or the case called the backend wrongly.
    ("harness", "invalid invocation", (
        "redundant parameter", "unknown constant", "unknown identifier",
        "invalid -d parameter", "unsupported benchmark backend", "unknown tactic",
        "elaboration function for",
    )),
    ("harness", "hint or parameter rejected", (
        "invalid `grind` parameter", "failed to infer patterns",
    )),
    # Backend-specific outcomes.
    ("resource", "Duper time or heartbeat limit", ("duper encountered a (deterministic) timeout",)),
    ("search", "saturated without proof", ("duper failed to solve the goal",)),
    ("search", "limit reached", ("has been reached, threshold",)),
    ("search", "no contradiction found", ("`grind` failed",)),
    ("search", "no proof found", ("leanhammer found no proof",)),
    # lean-auto: the solver answered sat or unknown; it does not say which.
    ("solver", "sat or unknown", ("auto failed to find proof",)),
    # Generic resource limits.
    ("resource", "heartbeat limit", (
        "maximum number of heartbeats", "deterministic) timeout",
    )),
    ("resource", "recursion limit", ("maximum recursion depth",)),
    # Proof reconstruction after the solver said unsat.
    ("reconstruction", "no proof certificate", (
        "did not emit an alethe certificate", "did not return an alethe certificate",
        "failed to reconstruct proof for unsat result", "unexpected check-sat result",
    )),
    ("reconstruction", "replay gap", (
        "replay failed", "term-gap", "rule-gap", "open goal(s) remain after proof replay",
        "failed to reconstruct term", "failed to reconstruct sort",
    )),
    ("reconstruction", "core-guided search failed", (
        "no finishing tactic could replay it from the core", "reconstruction failed",
    )),
    # Encoding the goal for the solver.
    ("translation", "lambda term", ("does not support lambdas",)),
    ("translation", "function-typed sort or term", (
        "'->' not declared as a type", "lamsort", "lamterm", "higher order input",
        "higher-order",
    )),
    ("translation", "monomorphization", ("monomorphization failed",)),
    ("translation", "variable-width bitvector", ("has variable width",)),
    ("translation", "empty datatype", ("invalid datatype declaration",)),
    ("translation", "unsupported construct", (
        "no translator matched", "cannot translate", "cannot encode",
        "not declared as a type",
    )),
    # The solver's verdict.
    ("solver", "timeout", (
        "reason: timeout", "interrupted by timeout", "solver exited without a verdict",
        # lean-auto: cvc5 hit --tlimit and printed nothing.
        "getsexp :: incomplete input",
    )),
    ("solver", "unknown", (
        "reason: incomplete", "the goal is unknown", "solver returned `unknown`",
        "solver returned unknown",
    )),
    ("solver", "countermodel", (
        "either it is false", "found a model", "the goal is false", "counterexample",
        "goal is not provable",
    )),
    ("solver", "error", ("cvc5.error", "solver invocation failed")),
    # A tactic ran and left the goal open.
    ("search", "no proof found", (
        "hammer failed", "aesop: failed", "failed to prove", "unsolved goals",
        "did not close the goal", "backend returned without closing the goal",
    )),
    ("resource", "wall-clock limit", ("timed out",)),
    ("translation", "unsupported construct", ("translation",)),
)

# Harness categories, used only when the message says nothing.
CATEGORY_FALLBACK: tuple[tuple[str, str], ...] = (
    ("timeout", reason("resource", "limit reached (category only)")),
    ("translation", reason("translation", "unsupported construct")),
    ("sat", reason("solver", "countermodel")),
    ("unknown", reason("solver", "unknown")),
    ("reconstruction", reason("reconstruction", "core-guided search failed")),
)

# Profile outcomes that mean the call succeeded.
SUCCESS_OUTCOMES = frozenset({
    "verified", "pre-reconstructed", "selected-fact", "alethe-reconstructed",
    "cpc-reconstructed", "core-reconstructed",
})

# Crush lanes whose only route is certificate replay.
STRICT_REPLAY_LANES = frozenset({"crush-alethe", "crush-cpc"})


def classify_message(message: str) -> Optional[str]:
    text = message.lower()
    if not text.strip() or text.strip() == "-":
        return None
    # Joined error lists ("a | b"): the first error that matches decides.
    for part in text.split(" | "):
        for cls, detail, markers in MESSAGE_RULES:
            if any(marker in part for marker in markers):
                return reason(cls, detail)
    return None


def classify_profile(profile: Mapping[str, str], lane: str) -> Optional[str]:
    """Classify one failed Crush or lean-smt call from its machine record."""
    outcome = profile.get("outcome", "")
    replay = profile.get("replay", "")
    detail = profile.get("detail", "")
    if outcome in SUCCESS_OUTCOMES:
        return None
    if outcome == "translation-failed":
        return classify_message(detail) or reason("translation", "unsupported construct")
    if outcome == "unknown":
        found = classify_message(detail)
        return found if found and found.startswith("solver:") else reason("solver", "unknown")
    if outcome == "sat":
        return reason("solver", "countermodel")
    if outcome == "timeout":
        return classify_message(detail) or reason("resource", "heartbeat limit")
    if outcome == "solver-error":
        return reason("solver", "error")
    if outcome == "reconstruction-failed":
        if lane == "smt-only":
            # lean-smt's catch-all; its detail says what actually failed.
            if replay == "replay-exception":
                return classify_message(detail) or reason("reconstruction", "replay gap")
            if replay in {"no-certificate", "certificate-error"}:
                return reason("reconstruction", "no proof certificate")
            return reason("reconstruction", "replay gap")
        no_certificate = replay in {"certificate-error", "no-certificate"}
        if lane in STRICT_REPLAY_LANES:
            return reason("reconstruction", "no proof certificate" if no_certificate else "replay gap")
        # Portfolio: replay was declined or failed, then core-guided search failed.
        if no_certificate:
            return reason("reconstruction", "no certificate and core-guided search failed")
        if replay in {"term-gap", "rule-gap", "replay-exception"}:
            return reason("reconstruction", "replay gap and core-guided search failed")
        return reason("reconstruction", "core-guided search failed")
    return classify_message(detail)


def failure_reason(
    rows: Iterable[Mapping[str, str]], profiles: Iterable[Mapping[str, str]]
) -> str:
    """The reason a failed VC attempt failed.

    The last failing profiled call decides, because earlier failed calls may
    have been retried. Without one, the recorded message decides.
    """
    rows = list(rows)
    lane = rows[0].get("lane", "") if rows else ""
    found = None
    for profile in profiles:
        classified = classify_profile(profile, lane)
        if classified is not None:
            found = classified
    if found is not None:
        return found
    messages = [row.get("message", "") for row in rows if row.get("status") != "pass"]
    for message in messages:
        classified = classify_message(message)
        if classified is not None:
            return classified
    categories = {row.get("category", "") for row in rows if row.get("status") != "pass"}
    for category, fallback in CATEGORY_FALLBACK:
        if category in categories:
            return fallback
    text = " ".join(messages).lower()
    if "internal exception" in text:
        return reason("unrecorded", "aborted without a message")
    if "not-entered" in text:
        return reason("not reached", "host failed before the backend ran")
    if not text.strip() or text.strip() in {"-", "failed"}:
        return reason("unrecorded", "no message")
    return reason("other", "unclassified message")


def closing_route(
    rows: Iterable[Mapping[str, str]], profiles: Iterable[Mapping[str, str]]
) -> str:
    """How a solved VC was closed: shared preprocessing, host, or the backend."""
    rows = list(rows)
    lane = rows[0].get("lane", "") if rows else ""
    messages = {row.get("message", "") for row in rows}
    if "preprocess" in messages:
        return "shared preprocessing"
    if "scaffold" in messages:
        return "host scaffold"
    outcomes = {profile.get("outcome", "") for profile in profiles}
    if "core-reconstructed" in outcomes:
        return "SMT + core-guided reconstruction"
    if "cpc-reconstructed" in outcomes:
        return "SMT + CPC replay"
    if "alethe-reconstructed" in outcomes:
        return "SMT + Alethe replay"
    if outcomes & {"selected-fact", "pre-reconstructed"}:
        return "pre-solver proof"
    if "verified" in outcomes:
        return "SMT, trusted"
    # A Crush pass with no call record never reached Crush; in data from before
    # the shared preprocessing, Loom's own wrapper closed it.
    if lane.startswith("crush") and not outcomes:
        return "closed before the backend ran"
    return "backend"

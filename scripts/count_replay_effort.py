#!/usr/bin/env python3
"""Reproduce Table 4 from explicit Lean source fences (standard library only).

One table per certificate format, Alethe and CPC, and one for what both count.
Count nonblank, noncomment physical lines, including signatures and attributes.
One registration command or attributed declaration is one handler, even when it
matches several rules. The historical 'Lemma LoC' column includes helper code.
See scripts/replay-effort.md for the scope and fence format.
"""

import argparse
from dataclasses import asdict, dataclass
import json
from pathlib import Path
import re
import subprocess


CATEGORIES = {
    "assumptions": "Assumption normalization",
    "logic": "Logic and equality",
    "quantifiers": "Quantifiers",
    "arithmetic": "Arithmetic",
    "bitvectors": "Bitvectors",
    "strings": "Strings",
    "arrays": "Arrays",
    "datatypes": "Datatypes",
}
PROTOCOLS = {"alethe": "Alethe", "cpc": "CPC"}
# A table and the regions it counts: one per format, and the regions both count.
VIEWS = {
    "alethe": ("Alethe", lambda protocols: "alethe" in protocols),
    "cpc": ("CPC", lambda protocols: "cpc" in protocols),
    "shared": ("Counted for both", lambda protocols: len(protocols) == len(PROTOCOLS)),
}
REGISTRATION = re.compile(
    r"^\s*(?:register_replay_rule\b|register_crush_replay\s+rule\b|@\[crush_replay_rule\b)")
FENCE = re.compile(r"-- table4:(begin|end)((?: \S+)+)\s*$")
FORMAT = re.compile(r"\b(Alethe|CPC)\b")
ATTRIBUTE = re.compile(r"\bcrush_replay_rule\b(?:\s+(Alethe|CPC)\b)?")
CHAR = re.compile(r"'(?:[^'\\\n]|\\(?:u[0-9a-fA-F]{4}|x[0-9a-fA-F]{2}|.))'")


def lex(source):
    """Return comment-free code, string-masked code, and real line comments.

    Preserve physical lines. Lean block comments nest; comment delimiters in
    strings/character literals are not comments. Mask literals separately so
    strings that look like registrations cannot inflate handler counts.
    """
    code, tokens, comments = [], [], {}
    i, depth, line = 0, 0, 1
    while i < len(source):
        pair, char = source[i:i + 2], source[i]
        if depth:
            if pair in ("/-", "-/"):
                depth += 1 if pair == "/-" else -1
                code.append("  ")
                tokens.append("  ")
                i += 2
            else:
                code.append("\n" if char == "\n" else " ")
                tokens.append("\n" if char == "\n" else " ")
                line += char == "\n"
                i += 1
        elif pair == "/-":
            depth = 1
            code.append("  ")
            tokens.append("  ")
            i += 2
        elif pair == "--":
            end = source.find("\n", i)
            end = len(source) if end < 0 else end
            comments[line] = source[i:end]
            code.append(" " * (end - i))
            tokens.append(" " * (end - i))
            i = end
        elif char == '"':
            start = i
            i += 1
            while i < len(source):
                if source[i] == "\\":
                    i += 2
                elif source[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            else:
                raise ValueError("Unterminated string")
            literal = source[start:i]
            code.append(literal)
            tokens.append(re.sub(r"[^\n]", " ", literal))
            line += literal.count("\n")
        elif char == "'" and (match := CHAR.match(source, i)):
            literal = match[0]
            code.append(literal)
            tokens.append(" " * len(literal))
            i = match.end()
        else:
            code.append(char)
            tokens.append(char)
            line += char == "\n"
            i += 1
    if depth:
        raise ValueError("Unterminated block comment")
    return "".join(code), "".join(tokens), comments


def registered_protocols(token_lines, index):
    """The certificate formats named by the registration that starts at this line."""
    first = token_lines[index].lstrip()
    if first.startswith("register_crush_replay"):
        return {"alethe"}
    if first.startswith("register_replay_rule"):
        # The formats come before the pattern block.
        text = ""
        for line in token_lines[index:]:
            head, opened, _ = line.partition("<<")
            text += " " + head
            if opened:
                break
        return {name.lower() for name in FORMAT.findall(text)}
    # An attribute list, possibly over several lines. No format means Alethe.
    text, depth = "", 0
    for line in token_lines[index:]:
        text += " " + line
        depth += line.count("[") - line.count("]")
        if depth <= 0:
            break
    return {(name or "Alethe").lower() for name in ATTRIBUTE.findall(text)}


@dataclass
class Region:
    file: str
    name: str
    protocols: list
    category: str
    kind: str
    start: int
    end: int
    loc: int
    handlers: int


def parse_begin(fields, filename, number):
    """`[protocols] category kind name`; a fence without protocols is Alethe's."""
    if len(fields) == 3:
        fields = ["alethe", *fields]
    if len(fields) != 4:
        raise ValueError(f"{filename}:{number}: malformed fence")
    protocols, category, kind, name = fields
    protocols = protocols.split("+")
    if (set(protocols) - set(PROTOCOLS) or len(set(protocols)) != len(protocols)
            or category not in CATEGORIES or kind not in ("handler", "lemma")):
        raise ValueError(f"{filename}:{number}: unknown protocol, category, or kind")
    return sorted(protocols), category, kind, name


def inventory(source, filename):
    code, tokens, comments = lex(source)
    lines, token_lines = code.splitlines(), tokens.splitlines()
    regions, names, current = [], set(), None
    for number, (line, token_line) in enumerate(zip(lines, token_lines), 1):
        comment = comments.get(number, "")
        if comment.startswith("-- table4:"):
            if line.strip():
                raise ValueError(f"{filename}:{number}: fence must occupy its own line")
            fence = FENCE.fullmatch(comment)
            if not fence:
                raise ValueError(f"{filename}:{number}: malformed fence")
            fields = fence[2].split()
            if fence[1] == "begin":
                protocols, category, kind, name = parse_begin(fields, filename, number)
                if current or name in names:
                    raise ValueError(f"{filename}:{number}: nested or duplicate fence")
                names.add(name)
                current = Region(filename, name, protocols, category, kind, number + 1, 0, 0, 0)
            else:
                if not current or fields != [current.name]:
                    raise ValueError(f"{filename}:{number}: mismatched end fence")
                current.end = number - 1
                if not current.loc or (current.kind == "handler" and not current.handlers):
                    raise ValueError(f"{filename}:{number}: empty code/handler region")
                regions.append(current)
                current = None
            continue
        registered = bool(REGISTRATION.match(token_line))
        if registered and (current is None or current.kind != "handler"):
            raise ValueError(f"{filename}:{number}: replay registration outside handler fence")
        if registered:
            found = sorted(registered_protocols(token_lines, number - 1))
            if found != current.protocols:
                raise ValueError(
                    f"{filename}:{number}: registration for {'+'.join(found)} "
                    f"in a fence labeled {'+'.join(current.protocols)}")
        if current:
            current.loc += bool(line.strip())
            current.handlers += registered
    if current:
        raise ValueError(f"{filename}: unclosed fence {current.name}")
    return regions


def collect(root):
    regions = []
    # Scan every Lean module so newly added rule registrations cannot silently
    # escape the inventory. Term-decoder registrations are outside Table 4.
    for path in sorted((root / "Crush").rglob("*.lean")):
        regions.extend(inventory(path.read_text(), str(path.relative_to(root))))
    if not regions:
        raise ValueError("No Table 4 fences found")
    return regions


def totals(regions, view):
    """Handlers, handler LoC and lemma LoC per category with a region in this view."""
    selected = VIEWS[view][1]
    rows = {}
    for region in regions:
        if not selected(region.protocols):
            continue
        row = rows.setdefault(region.category, [0, 0, 0])
        row[0] += region.handlers
        row[1 if region.kind == "handler" else 2] += region.loc
    return {category: rows[category] for category in CATEGORIES if category in rows}


CAPTIONS = {
    "alethe": ("Implementation size of built-in Alethe replay extensions.",
               "tab:eval-replay-effort"),
    "cpc": ("Implementation size of built-in CPC replay extensions.",
            "tab:eval-replay-effort-cpc"),
    "shared": ("Implementation size of the replay extensions that the Alethe and "
               "CPC tables both count.", "tab:eval-replay-effort-shared"),
}


def render(rows, view, fmt):
    records = [(CATEGORIES[key], *values, values[1] + values[2]) for key, values in rows.items()]
    records.append(("Total", *(sum(row[i] for row in records) for i in range(1, 5))))
    headings = ("Category", "Handlers", "Handler LoC", "Lemma LoC", "Total")
    if fmt == "latex":
        caption, label = CAPTIONS[view]
        lines = [r"\begin{table}[t!]", r"\centering",
                 r"\caption{" + caption + "}",
                 r"\label{" + label + "}", r"\small",
                 r"\setlength{\tabcolsep}{5pt}", r"\renewcommand{\arraystretch}{1.1}",
                 r"\begin{tabular}{@{}lrrrr@{}}", r"\hline",
                 " & ".join(r"\textbf{" + h + "}" for h in headings) + r" \\", r"\hline"]
        for row in records:
            cells = [str(row[0]), *(f"{v:,}" for v in row[1:])]
            if row[0] == "Total":
                lines.append(r"\hline")
                cells = [r"\textbf{" + cell + "}" for cell in cells]
            lines.append(" & ".join(cells) + r" \\")
        return "\n".join(lines + [r"\hline", r"\end{tabular}", r"\end{table}"])
    lines = [f"### {VIEWS[view][0]}", "",
             "| " + " | ".join(headings) + " |", "|---|---:|---:|---:|---:|"]
    lines.extend("| " + " | ".join(map(str, row)) + " |" for row in records)
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--format", choices=("markdown", "latex", "json"), default="markdown")
    parser.add_argument("--protocol", choices=("all", *VIEWS), default="all",
                        help="one table; default: every table with a fenced region")
    args = parser.parse_args()
    try:
        regions = collect(args.source)
    except ValueError as error:
        parser.error(str(error))
    views = {view: totals(regions, view) for view in VIEWS}
    if args.protocol != "all":
        if not views[args.protocol]:
            parser.error(f"no fenced region for {args.protocol}")
        views = {args.protocol: views[args.protocol]}
    views = {view: rows for view, rows in views.items() if rows}
    if args.format == "json":
        revision = subprocess.run(["git", "-C", str(args.source), "rev-parse", "HEAD"],
                                  capture_output=True, text=True, check=True).stdout.strip()
        print(json.dumps({"revision": revision, "totals": views,
                          "regions": [asdict(region) for region in regions]}, indent=2))
    else:
        print("\n\n".join(render(rows, view, args.format) for view, rows in views.items()))


if __name__ == "__main__":
    main()

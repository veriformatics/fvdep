#!/usr/bin/env python3
"""The sentences beside the statements (sentences/<module>.toml), and the record of the statements that the page shows.

- records/statements.json = what `statements export` prints: per contract version the definitions that its statement and
  its simplest program use, and the proven examples that show why each part of a statement is there.
- sentences/<module>.toml: for a definition the pieces of its Lean text in their order, each with the sentence that says
  the same. The pieces together are the whole definition, so no part of a statement goes without a sentence. A person
  checks that a sentence says what its piece says.

Usage: python3 -I steps/sentences.py [--write]
  no option: the export made again + compared with the committed record, then the sentences checked against the sources
  (exit 1: a finding of either); --write: the record written, then the same check. Needs the built `statements`."""

from __future__ import annotations

import json
import re
import subprocess
import sys
import tomllib
from dataclasses import dataclass
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
RECORD = HERE / "records/statements.json"
EXPORT = (".lake/build/bin/statements", "export")
OPEN, CLOSE = "([{⟨", ")]}⟩"
JOINTS = "∧∨"


class Bad(Exception):
    """A definition or a file that does not have the form above."""


@dataclass(frozen=True)
class Sentence:
    lean: str
    says: str


@dataclass(frozen=True)
class Definition:
    name: str  # the full name
    module: str
    prop: bool  # it is a statement itself: a proposition about its arguments
    doc: str
    head: str  # its text up to the body
    body: str
    lead: str
    sentences: tuple[Sentence, ...]

    @property
    def short(self) -> str:
        return self.name.removeprefix(self.module + ".")


def flat(text: str) -> str:
    """The text with each run of white space as one space."""
    return " ".join(text.split())


def split(source: str) -> tuple[str, str, str]:
    """The docstring, the head and the body of one declaration. The body starts after the first `:=` or `where` outside
    brackets, or at the first case (a line that starts with `|`)."""
    doc = re.match(r"\s*/--(.*?)-/\s*", source, re.DOTALL)
    text = source[doc.end():] if doc else source
    depth = 0
    for i, c in enumerate(text):
        if c in OPEN:
            depth += 1
        elif c in CLOSE:
            depth -= 1
        elif depth == 0 and (m := re.compile(r":=|\bwhere\b").match(text, i)):
            return flat(doc[1]) if doc else "", text[:m.end()], text[m.end():]
        elif depth == 0 and c == "|" and not text[text.rfind("\n", 0, i) + 1:i].strip():
            return flat(doc[1]) if doc else "", text[:i], text[i:]
    raise Bad("a declaration without a body")


def source(place: dict[str, Any]) -> str:
    first, last = place["lines"]
    path = ROOT / (place["module"].replace(".", "/") + ".lean")
    return "\n".join(path.read_text(encoding="utf-8").splitlines()[first - 1:last])


def told(module: str) -> dict[str, tuple[str, tuple[Sentence, ...]]]:
    """The sentences file of a module: name -> (lead, sentences)."""
    path = HERE / "sentences" / f"{module}.toml"
    if not path.is_file():
        return {}
    table = tomllib.loads(path.read_text(encoding="utf-8"))
    if table.pop("schema", None) != 1:
        raise Bad(f"{path.name}: schema 1 is the only one")
    out: dict[str, tuple[str, tuple[Sentence, ...]]] = {}
    for name, row in table.items():
        rows = row.get("sentence", [])
        texts = [row.get("lead"), *(x for r in rows for x in r.values())]
        if row.keys() != {"lead", "sentence"} or not rows or any(r.keys() != {"lean", "says"} for r in rows) or \
                not all(isinstance(t, str) and t.strip() for t in texts):
            raise Bad(f"{path.name}: {name} = a lead + sentences with `lean` and `says`, no other member")
        out[name] = row["lead"], tuple(Sentence(**r) for r in rows)
    return out


def definitions(record: dict[str, Any]) -> dict[str, Definition]:
    """Every definition that a statement of the record uses, by its full name."""
    out: dict[str, Definition] = {}
    for operation in record["operations"]:
        for place in operation["statement"]:
            name, module = place["name"], place["module"]
            if name not in out:
                try:
                    doc, head, body = split(source(place))
                except Bad as bad:
                    raise Bad(f"{name}: {bad}") from None
                lead, sentences = told(module).get(name.removeprefix(module + "."), ("", ()))
                out[name] = Definition(name, module, place["prop"], doc, head, body, lead, sentences)
    return out


def joints(text: str) -> list[int]:
    """The places of the "and"s and "or"s that join the parts of a statement. An "exactly when" is one part, so the
    "and"s of its two sides join none: they are left out with the brackets around it, or all of them."""
    out: list[int] = []
    opened: list[int] = []  # per open bracket the number of joints before it
    whole = [False]  # per open bracket (+ the text itself): an "exactly when" stands in it
    for i, c in enumerate(text):
        if c in OPEN:
            opened.append(len(out))
            whole.append(False)
        elif c in CLOSE:
            before = opened.pop()
            if whole.pop():
                del out[before:]
        elif c == "↔":
            whole[-1] = True
        elif c in JOINTS:
            out.append(i)
    return [] if whole[0] else out


def bare(part: str) -> str:
    """A part without the "for all" and "there is" before it, and without brackets that enclose it or more than it."""
    part = re.sub(r"^(?:[∀∃][^,]*,\s*)+", "", part.strip())
    while part.startswith("(") and (part.count("(") > part.count(")") or closes(part) == len(part) - 1):
        part = part[1:-1].strip() if closes(part) == len(part) - 1 else part[1:].strip()
    while part.endswith(")") and part.count(")") > part.count("("):
        part = part[:-1].strip()
    return part


def closes(text: str) -> int:
    """The place of the bracket that closes the first one."""
    depth = 0
    for i, c in enumerate(text):
        depth += (c in OPEN) - (c in CLOSE)
        if depth == 0:
            return i
    return -1


def parts(definition: Definition) -> list[tuple[str, int, int]]:
    """The parts of a statement (its pieces between the joints, in the order of the text), each with the first and the
    last sentence that hold it."""
    text, ends = "", []  # the pieces one after the other, and where each one ends
    for s in definition.sentences:
        text += s.lean.rstrip()
        ends.append(len(text))
        text += " "
    cuts = joints(text)
    begins = [0, *(c + 1 for c in cuts)]
    out: list[tuple[str, int, int]] = []
    for first, last in zip(begins, [*cuts, len(text.rstrip())], strict=True):
        part = text[first:last]
        first += len(part) - len(part.lstrip())
        out.append((bare(part), next(i for i, end in enumerate(ends) if first < end),
                    next(i for i, end in enumerate(ends) if min(last, len(text.rstrip()) - 1) < end)))
    return out


def check(record: dict[str, Any]) -> list[str]:
    """The findings: a statement without sentences, pieces that are not the whole definition, a part that no sentence
    holds, a sentence for a definition that no statement uses."""
    out: list[str] = []
    known = definitions(record)
    counted: dict[str, int] = {}
    for need in record["needs"]:
        counted[need["statement"]] = max(counted.get(need["statement"], 1), need["part"])
    for d in known.values():
        if not d.sentences:
            if d.prop:
                out.append(f"{d.name}: a statement without sentences")
            continue
        pieces = flat(" ".join(s.lean for s in d.sentences))
        if pieces != flat(d.body):
            out.append(f"{d.name}: the pieces are not the definition\n  pieces:     {pieces}\n  definition: {flat(d.body)}")
        elif d.prop and len(parts(d)) != counted.get(d.name, 1):
            out.append(f"{d.name}: {counted.get(d.name, 1)} parts, {len(parts(d))} of them between its sentences")
    used = {(d.module, d.short) for d in known.values()}
    for path in sorted((HERE / "sentences").glob("*.toml")):
        out += [f"{path.name}: no statement uses {name}" for name in told(path.stem) if (path.stem, name) not in used]
    return out


def export() -> str:
    p = subprocess.run(EXPORT, cwd=HERE, capture_output=True, text=True, timeout=600, check=False)
    if p.returncode != 0:
        raise SystemExit(f"{p.stdout}{p.stderr}sentences: {' '.join(EXPORT)} exited {p.returncode}")
    return p.stdout


def main(argv: list[str]) -> int:
    if argv not in ([], ["--write"]):
        print("Usage: " + (__doc__ or "").split("Usage: ")[1], file=sys.stderr)
        return 2
    made = export()
    if argv:
        RECORD.parent.mkdir(exist_ok=True)
        RECORD.write_text(made, encoding="utf-8")
    findings = []
    if not RECORD.is_file() or RECORD.read_text(encoding="utf-8") != made:
        findings.append("records/statements.json is not the export of this tree: run bash tools/update-steps.sh statements")
    record = json.loads(made)
    try:
        findings += check(record)
    except Bad as bad:
        findings.append(str(bad))
    for f in findings:
        print(f"sentences: {f}", file=sys.stderr)
    if findings:
        return 1
    d = definitions(record).values()
    print(f"sentences: {sum(1 for x in d if x.sentences)} definitions, {sum(len(x.sentences) for x in d)} sentences")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

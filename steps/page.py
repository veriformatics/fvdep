#!/usr/bin/env python3
"""The data of the page (page/data.js) = a pure function of committed files: no Lean run, no clock, no network
(docs/contracts/U17-page.md P). What the page claims is decided here: which text is the statement, which step is proven
for it, which number shows. The scripts in page/ only draw.

Usage: python3 -I steps/page.py --write   page/data.js made again
       python3 -I steps/page.py --check   page/data.js compared, every sentence, need, proven row + number looked at:
                                          a finding on each line (exit 1); the hidden numbers listed"""

from __future__ import annotations

import base64
import json
import re
import sys
from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))  # -I leaves the script's directory out
import measure
import record
import sentences
import series
import speed

DATA = series.HERE / "page/data.js"
REPOSITORY = "https://github.com/veriformatics/fvdep"
UNPROVEN = "Not checked for this revision"
RETRACTED = "Version retracted"  # its proofs are history
UNMEASURED = "Not measured for this revision"  # more than one reason: each step gives its own

# What a person calls the cases of the measurement (docs/contracts/U16-measurement.md C): kind (measure.py) → what one call
# takes, then group → case → its label.
CASES: dict[str, tuple[str, dict[str, dict[str, str]]]] = {
    "base64.encode": ("one call", {"Input": {
        "32": "32 bytes", "3000": "3,000 bytes", "300001": "300,001 bytes", "12000000": "12,000,000 bytes"}}),
    "base64.decode": ("one call", {
        "Correct text": {"valid-44": "44 bytes", "valid-4000": "4,000 bytes", "valid-400004": "400,004 bytes",
                         "valid-16000000": "16,000,000 bytes"},
        "Refused: the last symbol is wrong": {"last-44": "44 bytes", "last-4000": "4,000 bytes",
                                              "last-400004": "400,004 bytes", "last-16000000": "16,000,000 bytes"},
        "Refused: the first symbol is wrong": {"first-4000": "4,000 bytes", "first-131072": "131,072 bytes"}}),
    "semver.parse": ("one text, the mean of a set of texts", {"Texts": {
        "releases": "Releases", "identifiers": "With identifiers", "long": "Long identifiers", "refused": "Refused"}}),
    "semver.compare": ("one pair, the mean of a set of pairs", {"Pairs": {
        "releases": "Releases", "identifiers": "With identifiers", "long": "Long identifiers"}}),
    "regexp.escape": ("one call", {
        "Mixed text": {"prose-32": "32 characters", "prose-3000": "3,000 characters", "prose-300000": "300,000 characters"},
        "Letters": {"letters-3000": "3,000 characters"}, "Signs": {"signs-3000": "3,000 characters"}}),
}
CASES["regexp.escape@2"] = ("one call", {  # the same characters, and the ones of a language without spaces
    "Mixed text": CASES["regexp.escape"][1]["Mixed text"], "Letters": {"letters-3000": "3,000 characters"},
    "Japanese": {"japanese-3000": "3,000 characters"}, "Signs": {"signs-3000": "3,000 characters"}})
# What these inputs are.
INPUTS = {
    "base64.encode": "Each call encodes one input of this size. Its bytes follow no pattern.",
    "base64.decode": "Each call decodes one text of this size: the base64 text of bytes without a pattern, or the same text "
                     "with one wrong symbol.",
    "semver.parse": "Releases: 8 texts, such as 4.17.21. With identifiers: 12 texts, such as 1.0.0-alpha.1. Long identifiers: "
                    "4 texts, each with an identifier of 96 letters. Refused: 8 texts that are not versions, such as v1.2.3.",
    "semver.compare": "Each set holds every pair of its versions. Releases: 8 versions, such as 4.17.21. With identifiers: 12, "
                      "such as 1.0.0-alpha.1. Long identifiers: 4, each with an identifier of 96 letters.",
    "regexp.escape": "Mixed text: one sentence, repeated, with a price, a web address, brackets, a line end and an emoji. "
                     "Letters: a to z, repeated. Signs: six characters, repeated; each of them needs an escape.",
}
INPUTS["regexp.escape@2"] = INPUTS["regexp.escape"] + " Japanese: two short sentences, repeated; none of their characters needs an escape."
# What the first call of a memory measurement takes: how much, and of which kind.
FIRST: dict[str, dict[str, tuple[str, str]]] = {
    "base64.encode": {"300001": ("300,001 bytes", ""), "12000000": ("12,000,000 bytes", "")},
    "base64.decode": {"valid-400004": ("400,004 bytes", "correct text"), "valid-16000000": ("16,000,000 bytes", "correct text")},
    "semver.parse": {"long": ("One text", "long identifiers")},
    "semver.compare": {"long": ("One pair", "long identifiers")},
    "regexp.escape": {"prose-300000": ("300,000 characters", "mixed text")},
}
FIRST["regexp.escape@2"] = FIRST["regexp.escape"]


# Lean text

HEADS = r"(?:(?:private|protected|noncomputable) )*(?:def|abbrev|theorem|structure|inductive)"
ITEM = re.compile(rf"(?P<doc>/--(?:(?!-/).)*-/\s*)?(?P<head>{HEADS}) (?P<name>[\w.'!?«»]+)"
                  r"|/-(?!-)(?:(?!-/).)*-/|--[^\n]*|(?:import|namespace|open|end|section|universe)\b[^\n]*", re.DOTALL)
NEXT = re.compile(rf"^(?=/-|--|{HEADS} |(?:import|namespace|open|end|section|universe)\b)", re.MULTILINE)


@dataclass(frozen=True)
class Declaration:
    name: str
    text: str  # with its docstring
    line: int  # its first one


def declarations(text: str) -> list[Declaration]:
    """The declarations of a module in their order. Imports, namespaces, "open" and the comments between them are none."""
    out: list[Declaration] = []
    at = 0
    while at < len(text):
        if text[at].isspace():
            at += 1
            continue
        item = ITEM.match(text, at)
        if item is None:
            raise series.Bad(f"line {text.count(chr(10), 0, at) + 1}: a form that the page does not know")
        end = item.end()
        if item["name"]:
            stop = NEXT.search(text, end)
            end = stop.start() if stop else len(text)
            out.append(Declaration(item["name"], text[at:end].rstrip(), text.count("\n", 0, at) + 1))
        at = end
    return out


def reached(all_: list[Declaration], constant: str) -> list[Declaration]:
    """What "constant" uses among the declarations of its module, itself included, in their order."""
    names = {d.name: set(re.findall(r"[\w'!?]+", d.text)) for d in all_}
    if constant not in names:
        raise series.Bad(f"no declaration {constant}")
    seen: set[str] = set()
    todo = [constant]
    while todo:
        name = todo.pop()
        if name not in seen:
            seen.add(name)
            todo += names[name] & names.keys()
    return [d for d in all_ if d.name in seen]


def size(code: str) -> int:
    """The lines that hold code: no comment, no blank line."""
    bare = re.sub(r"/-(?:(?!-/).)*-/", lambda m: "\n" * m[0].count("\n"), code, flags=re.DOTALL)
    return sum(1 for line in bare.splitlines() if re.sub(r"--.*", "", line).strip())


def text_of(path: str) -> str:
    return (series.ROOT / path).read_text(encoding="utf-8")


def file_of(module: str) -> str:
    mine = module.split(".")[0] in ("Steps", "StepsProof", "Statements")
    return ("steps/" if mine else "") + module.replace(".", "/") + ".lean"


def place(at: dict[str, Any]) -> dict[str, Any]:
    return {"file": file_of(at["module"]), "line": at["lines"][0]}


# Values as a person reads them

WORDS = {"lt": "lower", "eq": "equal", "gt": "higher"}  # the answers of a comparison, as the sentences call them


def version(v: dict[str, Any]) -> str:
    pre = ".".join(str(i["num"]) if "num" in i else i["alnum"] for i in v["pre"])
    return f"{v['major']}.{v['minor']}.{v['patch']}" + (f"-{pre}" if pre else "") + \
        ("+" + ".".join(v["build"]) if v["build"] else "")


def octets(data: bytes) -> dict[str, str]:
    letters = data.decode("latin-1")
    more = {"text": letters} if letters and letters.isascii() and letters.isprintable() else {}
    return {"kind": "bytes", "hex": data.hex(" ").upper(), **more}


def units(value: list[int]) -> str:
    """A JavaScript string from its 16-bit code units. Each surrogate without its partner stays one character of the text."""
    return b"".join(u.to_bytes(2, "little") for u in value).decode("utf-16-le", "surrogatepass")


def lone(text: str) -> bool:
    return any("\ud800" <= c <= "\udfff" for c in text)


def shown(type_: str, value: Any) -> dict[str, Any]:
    """A value of the oracle (docs/interface.md §8), by its Lean type."""
    match type_.strip("()").rsplit(".", 1)[-1]:
        case "List UInt8":
            return octets(bytes.fromhex(value))
        case "List Char":
            return {"kind": "text", "text": value}
        case "List UInt16":
            text = units(value)
            if not lone(text):
                return {"kind": "text", "text": text}
            return {"kind": "units", "parts": [{"unit": f"{ord(part):04X}"} if lone(part) else {"text": part}
                                               for part in re.split("([\ud800-\udfff])", text) if part]}
        case "Version":
            return {"kind": "text", "text": version(value)}
        case "Ordering":
            return {"kind": "word", "text": WORDS[value]}
    raise series.Bad(f"a value of the type {type_}: the page has no form for it")


def argument(at: Any) -> dict[str, str]:
    """An argument of a proven example, as "statements export" writes it."""
    if isinstance(at, str):
        return {"kind": "text", "text": at}
    if "bytes" in at:
        return octets(bytes(at["bytes"]))
    if "module" in at:
        lines = text_of(file_of(at["module"])).splitlines()[at["lines"][0] - 1:at["lines"][1]]
        return {"kind": "name", "text": at["name"].removeprefix(at["module"] + "."), "lean": "\n".join(lines)}
    return {"kind": "text", "text": version(at)}


# The statement


def binders(head: str) -> list[str]:
    """The names of the arguments of a definition."""
    return [name for group in re.findall(r"\(([\w ]+) :", head) for name in group.split()]


CHANGES = {
    ("weaker", "length"): "If `=` required only the same length",
    ("weaker", "true"): "Without this part",
    ("cut", "false"): "Without this part",
    ("free", "true"): "With this part always true",
}


def need(row: dict[str, Any], d: sentences.Definition, part: str) -> dict[str, Any]:
    """Why a statement needs this part: the statement with the part changed + the proven example where the two say
    different things (docs/contracts/U14-statements.md N)."""
    names = binders(d.head)
    if len(names) != len(row["at"]):
        raise series.Bad(f"{row['proof']}: {len(row['at'])} values for the arguments {names}")
    if (row["change"], row["becomes"]) == ("weaker", "le"):
        if part.count(" < ") != 1:
            raise series.Bad(f"{row['proof']}: no single < in {part}")
        change = f"With `{part.replace(' < ', ' ≤ ')}`"
    else:
        change = CHANGES[row["change"], row["becomes"]]
    at = [{"name": n, **argument(a)} for n, a in zip(names, row["at"], strict=True)]
    # A definition about a program says when it is correct; any other one is true or false of its values.
    then = "this program would count as correct" if len(at) == 1 and at[0]["kind"] == "name" else \
        "this would count as false" if row["change"] == "cut" else "this would count as true"
    return {"part": part, "if": change, "then": then, "at": at, "proof": row["proof"], "file": file_of(row["proof"].rsplit(".", 1)[0])}


def uses(d: sentences.Definition, among: dict[str, sentences.Definition]) -> list[str]:
    """The definitions that the text of d names, in the order of the text."""
    words = re.findall(r"[\w'!?]+", d.head + d.body)
    return list(dict.fromkeys(name for word in words for name, other in among.items() if other.short == word and other is not d))


def statement(contract: dict[str, Any], known: dict[str, sentences.Definition], needs: list[dict[str, Any]]) -> dict[str, Any]:
    mine = {p["name"]: known[p["name"]] for p in contract["statement"]}
    places = {p["name"]: place(p) for p in contract["statement"]}
    here = contract["spec"].rsplit(".", 1)[0]
    order: list[str] = []

    def visit(name: str) -> None:
        if name not in order:
            order.append(name)
            for other in uses(mine[name], mine):
                visit(other)

    visit(f"{here}.Correct")
    first = [name for name in order if mine[name].sentences]
    more = [f"{here}.CorrectBytes"] if f"{here}.CorrectBytes" in mine else []

    def block(name: str) -> dict[str, Any]:
        d = mine[name]
        rows = [{"says": s.says, "lean": s.lean, "needs": []} for s in d.sentences]
        parts = sentences.parts(d)
        for row in needs:
            if row["statement"] == name:
                text, _, last = parts[row["part"] - 1]
                rows[last]["needs"].append(need(row, d, text))
        return {"name": d.short, "lead": d.lead, "doc": d.doc, "head": d.head.strip(), **places[name], "rows": rows,
                "uses": [mine[n].short for n in uses(d, mine)]}

    words = [{"name": d.short, "doc": d.doc, "lean": (d.head + d.body).strip(), **places[n]}
             for n, d in mine.items() if not d.sentences]
    return {"blocks": [block(n) for n in first], "bytes": [block(n) for n in more], "words": words}


def about(contract: dict[str, Any]) -> list[str]:
    """What the contract says about itself, a paragraph each: the choices that it makes in the standard stand there."""
    out = []
    for module in dict.fromkeys(p["module"] for p in reversed(contract["statement"])):
        doc = re.search(r"/-!((?:(?!-/).)*)-/", text_of(file_of(module)), re.DOTALL)
        if doc and "Shared type" not in doc[1]:
            out += [sentences.flat(p) for p in doc[1].split("\n\n") if p.strip()]
    return out


def only(contract: dict[str, Any], entry: dict[str, Any], retracted: bool = False) -> list[dict[str, Any]]:
    """The theorems that the simplest program gives the only correct result."""
    module = contract["spec"].rsplit(".", 1)[0]
    stated = {d.name: d for d in declarations(text_of(file_of(module)))}
    proofs = "FvdepProofs." + module.removeprefix("Fvdep.")
    proven = {d.name: d for d in declarations(text_of(file_of(proofs)))}
    out = []
    for name in ("oneResult", "oneResultBytes") if contract["abi"] else ("oneResult",):
        if {o["name"]: o["status"] for o in entry["obligations"]}.get(name) != "proven":
            raise series.Bad(f"{entry['id']}@{entry['version']}: {name} is not proven")
        doc, _, body = sentences.split(stated[name].text)
        out.append({"name": name, "says": doc, "lean": sentences.flat(body), "file": file_of(module), "line": stated[name].line,
                    "proven": not retracted, "proof": {"file": file_of(proofs), "line": proven[name].line}})
    return out


# The examples


def examples(one: series.Series, contract: dict[str, Any], answers: list[dict[str, Any]]) -> list[dict[str, Any]]:
    *takes, gives = contract["type"].split(" → ")
    return [{"given": [shown(t, a) for t, a in zip(takes, row["args"], strict=True)],
             "answer": {"kind": "word", "text": "refused"} if "refused" in row else shown(gives.removeprefix("Option "), row["answer"]),
             "note": told["note"]} for told, row in zip(one.examples, answers, strict=True)]


# A picture of one example, from the answer of the contract: how the parts of the input + of the answer belong together


def bits(given: Any, answer: Any, back: bool, url: bool) -> dict[str, Any]:
    """Bytes, their bits, and the symbol of each group of six bits."""
    data, text = (bytes.fromhex(answer), given[0]) if back else (bytes.fromhex(given[0]), answer)
    if (base64.urlsafe_b64encode if url else base64.b64encode)(data).decode() != text:
        raise series.Bad(f"{text}: not the base64 text of {data.hex()}")
    row = "".join(f"{b:08b}" for b in data)
    symbols = text.rstrip("=")
    return {"kind": "bits", "back": back, "bytes": [octets(bytes([b])) for b in data], "bits": row,
            "zeros": 6 * len(symbols) - len(row), "symbols": symbols, "pads": len(text) - len(symbols)}


def pieces(v: dict[str, Any]) -> list[dict[str, str]]:
    """The text of a version in its parts, each with its name."""
    out = [{"text": str(v["major"]), "name": "major"}, {"text": "."}, {"text": str(v["minor"]), "name": "minor"}, {"text": "."},
           {"text": str(v["patch"]), "name": "patch"}]
    for sign, name, words in (("-", "pre-release", [str(i["num"]) if "num" in i else i["alnum"] for i in v["pre"]]),
                              ("+", "build", v["build"])):
        for n, word in enumerate(words):
            out += [{"text": "." if n else sign}, {"text": word, "name": name}]
    return out


def anatomy(given: Any, answer: Any) -> dict[str, Any]:
    out = pieces(answer)
    if "".join(p["text"] for p in out) != given[0]:
        raise series.Bad(f"{given[0]}: not the text of the version that the contract answers")
    return {"kind": "anatomy", "pieces": out}


def order(given: Any, answer: Any) -> dict[str, Any]:
    """Two versions + the first place where they differ: it decides."""
    a, b = map(pieces, given)
    at = next((n for n, (x, y) in enumerate(zip(a, b, strict=False)) if x != y), None)
    if at is None or not a[at].get("name") or a[at]["name"] != b[at].get("name") or answer == "eq":
        raise series.Bad(f"{version(given[0])}, {version(given[1])}: no single part decides")
    return {"kind": "order", "versions": [a, b], "decides": at, "answer": WORDS[answer]}


def characters(given: Any, answer: Any) -> dict[str, Any]:
    """Each character + what it becomes."""
    out, rest = [], answer
    for c in given[0]:
        told = re.match(r"\\x[0-9a-f]{2}|\\u[0-9a-f]{4}|\\.|.", rest, re.DOTALL)
        if told is None or len(told[0]) < 3 and told[0][-1] not in (c, "tnvfr"["\t\n\v\f\r".find(c)] if c in "\t\n\v\f\r" else c):
            raise series.Bad(f"{given[0]!r}: {c!r} does not become {rest!r}")
        out.append({"from": c, "to": told[0]})
        rest = rest[told.end():]
    if rest:
        raise series.Bad(f"{given[0]!r}: {rest!r} is left of the answer")
    return {"kind": "characters", "pieces": out}


FIGURES = {
    "base64.encode": lambda g, a: bits(g, a, back=False, url=False), "base64.encode_url": lambda g, a: bits(g, a, back=False, url=True),
    "base64.decode": lambda g, a: bits(g, a, back=True, url=False), "base64.decode_url": lambda g, a: bits(g, a, back=True, url=True),
    "semver.parse": anatomy, "semver.compare": order, "regexp.escape": characters, "regexp.escape@2": characters,
}


def figure(kind: str, answers: list[dict[str, Any]]) -> dict[str, Any] | None:
    """The picture of the longest input that the contract accepts."""
    if kind not in FIGURES:
        return None
    rows = [(r["args"], r["answer"]) for r in answers if "answer" in r]
    if kind == "regexp.escape@2":  # as the texts that they are
        rows = [([units(a) for a in args], units(answer)) for args, answer in rows if not any(lone(units(a)) for a in args)]
    return FIGURES[kind](*max(rows, key=lambda row: len(json.dumps(row[0], ensure_ascii=False))))


# The steps


def programs(one: series.Series, step: series.Step, contract: dict[str, Any]) -> dict[str, Any]:
    """The whole file of a program (what the reader copies) + its view: the declarations that the operation uses, without
    imports, namespaces, statements and proofs."""
    if step.module:
        path = file_of(step.module)
        view = [d.text for d in reached(declarations(text_of(path)), one.constant)]
    else:
        path = file_of(contract["spec"].rsplit(".", 1)[0])
        view = ["\n".join(text_of(file_of(p["module"])).splitlines()[p["lines"][0] - 1:p["lines"][1]]) for p in contract["program"]]
    code = "\n\n".join(view)
    return {"file": path, "text": text_of(path), "code": code, "lines": size(code)}


def proven(asked: record.Request, row: dict[str, Any] | None, profile: str, checks: str, contract: dict[str, Any]) -> tuple[dict[str, Any], str]:
    """The proof mark of a step: its row of proven.json, when it is a row for the files of this tree, made under the
    verification profile that this tree checks under; else why not."""
    if row is None:
        return {"why": UNPROVEN}, "no proven row"
    if profile != checks:
        return {"why": UNPROVEN}, f"its proven row is made under {profile}, this tree checks under {checks}"
    if row["request"] != asked.asked or any(row["digests"].get(k) != v for k, v in asked.sources.items()):
        return {"why": UNPROVEN}, "its proven row is not for the files of this tree"
    spec = contract["spec"] if asked.shape == "fn" else f"{contract['abi']} {contract['spec']}"
    return {"request": row["request"], "digests": row["digests"], "profile": profile, "equation": f"{asked.impl} = {spec}",
            "by": "oneResult" if asked.shape == "fn" else "oneResultBytes"}, ""


def use(asked: record.Request) -> dict[str, Any]:
    """What a project takes over to use this program: the files, by their paths in the project, + the entry that
    "fvdep check" judged. The program comes first, its proof last, each file after the ones that it needs."""
    return {"files": list(asked.files), "text": record.entry(asked)}


# The measured numbers, as speed.py tells them

UNITS = (("s", 10**9), ("ms", 10**6), ("µs", 1000), ("ns", 1))
SEVERAL = Fraction(12, 10)  # processor time past the elapsed time by this much: more than one processor worked


def unit(values: Iterable[Fraction]) -> tuple[str, int]:
    """One unit for a column: the largest one in which its smallest number is 0.1 or more."""
    low = min(values, default=Fraction(1))
    return next(((name, ns) for name, ns in UNITS if low >= Fraction(ns, 10)), UNITS[-1])


def place_of(value: Fraction) -> float:
    """Where a mark stands on an axis: four digits are enough."""
    return float(f"{float(value):.4g}")


def time_cell(t: speed.Time | str, ns: int) -> dict[str, Any]:
    if isinstance(t, str):
        return {"why": t}
    least, mid, most, used = (speed.significant(x / ns, 3) for x in (min(t.passes), t.middle, max(t.passes), t.used))
    marks = {"unsteady": not t.steady, "near": t.near, "best": t.best, "several": t.used > SEVERAL * t.middle}
    return {"text": mid, "least": least, "most": most, "used": used, "ns": place_of(t.middle), "each": [place_of(x) for x in t.passes],
            "change": t.change, **({"apart": t.apart} if t.apart else {}), **{k: True for k, v in marks.items() if v}}


def memory_cell(r: speed.Rise | str) -> dict[str, Any]:
    if isinstance(r, str):
        return {"why": r}
    if not r.resolved:
        return {"under": f"{speed.significant(r.floor, 3)} KiB"}
    return {"text": speed.significant(Fraction(r.middle, 1024), 3), "kib": r.middle, **({"less": True} if r.less else {})}


def numbers(rec: dict[str, Any] | None, one: series.Series, table: dict[str, dict[str, str]]) -> tuple[dict[str, Any], dict[str, str]]:
    """What the sheet shows of the measurement: the cases, each step's number in each one or why it has none. Beside it
    the steps without a number, with the reason."""
    reasons = {s.slug: speed.hidden(rec, table, f"{one.key}/{s.slug}") if rec else speed.NEW for s in one.steps}
    kind = measure.kind(one.key)
    if kind not in CASES or rec is None or all(reasons.values()):
        reasons = {slug: why or speed.NEW for slug, why in reasons.items()}
        whys = set(reasons.values())
        return {"why": whys.pop() if len(whys) == 1 else UNMEASURED, "steps": {slug: {"why": why} for slug, why in reasons.items()}}, reasons
    per, groups = CASES[kind]
    times: dict[str, dict[str, Any]] = {slug: {} for slug in reasons}
    cases = []
    for group, names in groups.items():
        for name, label in names.items():
            told = speed.times(rec, one, name, reasons)
            word, ns = unit(t.middle for t in told.values() if isinstance(t, speed.Time))
            loop = speed.loop(rec, one, name, told)
            cases.append({"name": name, "group": group, "label": label, "unit": word,
                          **({"loop": speed.significant(loop.middle / ns, 3)} if loop else {})})
            for slug, t in told.items():
                times[slug][name] = time_cell(t, ns) | ({"left": True} if t == rec["left_out"].get(f"{one.key}/{slug} {name}") else {})
    main, room = measure.MEMORY[kind], {}
    for name in dict.fromkeys([main, *(n for (of, _), n in measure.MORE_MEMORY.items() if of == kind)]):
        for slug, r in speed.memory(rec, one, name, reasons).items():
            room.setdefault(slug, {})[name] = memory_cell(r)
    first = {name: {"label": FIRST[kind][name][0], "of": FIRST[kind][name][1]} for m in room.values() for name in m}
    return {"per": per, "inputs": INPUTS[kind], "cases": cases, "memory": {"case": main, "first": first},
            "steps": {slug: {"times": times[slug], "memory": room.get(slug, {}), **({"why": why} if (why := reasons[slug]) else {})}
                      for slug in reasons}}, {k: v for k, v in reasons.items() if v}


def history(told: dict[str, Any]) -> dict[str, Any]:
    """The numbers of a version that the library retracted: they stay, and no mark ranks them."""
    def bare(row: dict[str, Any]) -> dict[str, Any]:
        cells = {case: {k: v for k, v in t.items() if k not in ("near", "best")} for case, t in row.get("times", {}).items()}
        return row | ({"times": cells} if cells else {})

    return told | {"steps": {slug: bare(row) for slug, row in told["steps"].items()}}


def run(rec: dict[str, Any]) -> dict[str, Any]:
    """The one job behind the numbers."""
    m = rec["machine"]
    return {"id": rec["run"]["id"], "url": rec["run"]["url"], "date": rec["run"]["start"][:10], "processor": m["processor"],
            "processors": m["processors"], "memory": f"{int(m['memory'].split()[0]) / 2**20:.1f} GiB", "system": m["system"],
            "void": [{"url": a["url"], "result": a["result"]} for a in rec["attempts"][:-1]]}


# The page


def newest(every: list[series.Series], retracted: set[tuple[str, str]]) -> dict[str, str]:
    """Operation → its current version: the greatest one that the library did not retract."""
    out: dict[str, str] = {}
    for one in every:
        if (one.id, one.version) not in retracted and (one.id not in out or series.number(one.version) > series.number(out[one.id])):
            out[one.id] = one.version
    return out


def made() -> tuple[dict[str, Any], list[str], list[str]]:
    """The data, what is wrong with it, and the numbers that it hides."""
    every = {one.key: one for one in series.load()}
    stated = json.loads((record.RECORDS / "statements.json").read_text(encoding="utf-8"))
    wrong = sentences.check(stated)
    if wrong:
        raise sentences.Bad("\n".join(wrong))
    known = sentences.definitions(stated)
    index = json.loads(text_of("index.json"))
    entries = {f"{e['id']}@{e['version']}": e for e in index["operations"]}
    notices = {(n["id"], n["version"]): n for n in index["notices"]}
    receipts, answers = record.recorded("proven"), record.recorded("examples").get("examples", {})
    checks = json.loads(text_of("docs/verification-profile.json"))["id"]
    rec = speed.load() if speed.RECORD.is_file() else None
    table = measure.programs()
    now = newest(list(every.values()), set(notices))
    hidden: list[str] = []
    sheets = []
    for contract in stated["operations"]:
        one = every[f"{contract['id']}@{contract['version']}"]
        notice = notices.get((one.id, one.version))
        told, without = numbers(rec, one, table)
        told = history(told) if notice else told
        hidden += [f"{one.key}/{slug}: {why}" for slug, why in without.items() if why != speed.ALPHABET]
        rows = []
        for step, asked in zip(one.steps, [record.request(one, s, contract["spec"]) for s in one.steps], strict=True):
            mark, why = proven(asked, receipts.get("steps", {}).get(asked.key), receipts.get("profile", ""), checks, contract)
            wrong += [f"{asked.key}: {why}"] if why else []
            mark = {"why": RETRACTED} if notice else mark
            proof = file_of("StepsProof." + step.module.removeprefix("Steps.")) if step.module else None
            rows.append({"slug": step.slug, "shape": step.shape, "title": step.title, "idea": step.idea, "why": step.why, "learn": step.learn,
                         "program": programs(one, step, contract), "proof": {"file": proof, "text": text_of(proof)} if proof else None,
                         "proven": mark, "use": use(asked) if step.module and "why" not in mark else None,
                         "measured": told["steps"].get(step.slug)})
        module = contract["spec"].rsplit(".", 1)[0]
        sheets.append({
            "id": one.id, "version": one.version, "current": now.get(one.id),
            "older": [e["version"] for e in index["operations"] if e["id"] == one.id and f"{e['id']}@{e['version']}" not in every], "title": one.title, "short": one.short,
            "standard": one.standard, "link": one.link, "type": re.sub(r"\bFvdep\.[\w.]+\.", "", contract["type"]),
            "module": module, "file": file_of(module), "bytesForm": contract["abi"],
            "notice": {"reason": notice["reason"], "replacement": notice["replacement"]} if notice else None,
            "statement": statement(contract, known, stated["needs"]), "about": about(contract),
            "only": only(contract, entries[one.key], bool(notice)), "examples": examples(one, contract, answers[one.key]),
            "figure": figure(measure.kind(one.key), answers[one.key]), "stepsOf": one.steps_of,
            "measured": {k: v for k, v in told.items() if k != "steps"}, "steps": rows, "retired": list(one.retired)})
    return {"schema": 1, "repository": REPOSITORY, "run": run(rec) if rec else None, "sheets": sheets}, wrong, hidden


def rendered(data: dict[str, Any]) -> str:
    return f"window.STEPS = {json.dumps(data, ensure_ascii=False, indent=1)};\n"


def main(argv: Sequence[str]) -> int:
    if argv not in (["--write"], ["--check"]):
        print("Usage: " + (__doc__ or "").split("Usage: ")[1], file=sys.stderr)
        return 2
    try:
        data, wrong, hidden = made()
        text = rendered(data)
        if argv == ["--write"]:
            DATA.write_text(text, encoding="utf-8")
        elif not DATA.is_file() or DATA.read_text(encoding="utf-8") != text:
            wrong.append("page/data.js is not made from the files of this tree: run python3 -I steps/page.py --write")
    except (series.Bad, sentences.Bad, LookupError, TypeError, ValueError, OSError) as bad:
        print("\n".join(f"FAIL page: {line}" for line in (str(bad) if isinstance(bad, series.Bad | sentences.Bad | OSError) else repr(bad)).splitlines()))
        return 1
    print("".join([*(f"hidden: {line}\n" for line in hidden), *(f"FAIL page: {line}\n" for line in wrong)]), end="")
    if wrong and argv == ["--check"]:
        return 1
    print(f"page: {len(data['sheets'])} sheets, {sum(len(s['steps']) for s in data['sheets'])} steps, {len(text.encode())} bytes")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

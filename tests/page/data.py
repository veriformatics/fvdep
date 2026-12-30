"""What steps/page.py decides (docs/contracts/U17-page.md P), over small made inputs: which version is the current one,
what stands in the view of a program, when a step has a proof mark, the words of a need, the numbers, the pictures; then
what holds in every sheet of the real data. The page as a whole = the blind cases (tests/statements/reader.py).
Usage: python3 -I tests/page/data.py"""

from __future__ import annotations

import contextlib
import io
import json
import re
import sys
import tempfile
import tomllib
from collections.abc import Callable
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "steps"))  # -I leaves the script's directory out
import measure  # noqa: E402 — the modules of steps/, from this tree under -I
import page  # noqa: E402
import sentences  # noqa: E402
import series  # noqa: E402
import speed  # noqa: E402

CASES: list[Callable[[], None]] = []


def case(f: Callable[[], None]) -> Callable[[], None]:
    CASES.append(f)
    return f


def fails(f: Callable[[], Any], says: str) -> None:
    try:
        f()
    except (series.Bad, sentences.Bad) as bad:
        assert says in str(bad), bad
        return
    raise AssertionError(f"no finding: {says}")


def one(version: str, id_: str = "a.b", steps: tuple[str, ...] = ()) -> series.Series:
    return series.Series(id_, version, "", "", "", "", "", None, tuple(series.Step(s, None, "fn", "", "", "", "") for s in steps), (), ())


@case
def the_current_version() -> None:
    every = [one("1.10.0"), one("1.2.0"), one("2.0.0", "a.c")]
    assert page.newest(every, set()) == {"a.b": "1.10.0", "a.c": "2.0.0"}
    assert page.newest(every, {("a.b", "1.10.0"), ("a.c", "2.0.0")}) == {"a.b": "1.2.0"}


MODULE = """import Fvdep.X

/-! A module doc: def none := 0 -/

namespace Steps.X

open Fvdep

/-- A helper
of two lines. -/
def helper (n : Nat) : Nat := -- a remark
  n + 1

/-- Not for this operation. -/
def other : Nat := helper 2

abbrev Small := { n : Nat // n < 4 }

private def run (s : Small) : Nat :=

  helper s.val

def main : Small → Nat := run

end Steps.X
"""


@case
def the_view_of_a_program() -> None:
    all_ = page.declarations(MODULE)
    assert [(d.name, d.line) for d in all_] == [("helper", 9), ("other", 14), ("Small", 17), ("run", 19), ("main", 23)], all_
    assert all_[0].text.startswith("/-- A helper") and all_[0].text.endswith("n + 1")
    assert [d.name for d in page.reached(all_, "main")] == ["helper", "Small", "run", "main"]
    fails(lambda: page.reached(all_, "gone"), "no declaration gone")
    fails(lambda: page.declarations("def a := 1\n\n#eval a\n\ndef b := 2\n#check b") and page.declarations("#eval 1"), "line 1: a form")
    assert [d.text for d in page.declarations("-- a\ndef a := 1\n/- b -/\n-- c\ndef b := 2\n\n-- d\n")] == ["def a := 1", "def b := 2"]
    assert page.size(all_[0].text) == 2 and page.size("/- a\nb -/ def x :=\n\n  -- y\n  1") == 2


@case
def the_mark_of_a_proof() -> None:
    contract = {"spec": "X.f", "abi": None}
    row = {"request": {"impl": "X.f"}, "digests": {"impl_sources": "1", "phase1_export": "2"}}

    class Asked:
        """A request of this tree: what it asks + the digests of its files."""
        asked, sources, impl, shape = {"impl": "X.f"}, {"impl_sources": "1"}, "X.f", "fn"

    good: Any = Asked()
    mark, why = page.proven(good, row, "p/1", "p/1", contract)
    assert not why and mark["equation"] == "X.f = X.f" and mark["by"] == "oneResult", mark
    for wrong in (None, row | {"request": {"impl": "X.g"}}, row | {"digests": {"impl_sources": "9"}}, row | {"digests": {}}):
        mark, why = page.proven(good, wrong, "p/1", "p/1", contract)
        assert mark == {"why": page.UNPROVEN} and why, wrong
    mark, why = page.proven(good, row, "p/1", "p/2", contract)  # the row of another verification profile (U15 R1b)
    assert mark == {"why": page.UNPROVEN} and "p/1" in why and "p/2" in why, (mark, why)
    good.shape = "abi"  # a program over byte arrays: the shape around the contract's program, the theorem about bytes
    mark, why = page.proven(good, row, "p/1", "p/1", {"spec": "X.f", "abi": "A.encoder"})
    assert (mark["equation"], mark["by"]) == ("X.f = A.encoder X.f", "oneResultBytes"), mark


@case
def the_sentences() -> None:
    """What steps/sentences.py finds in the pieces of a statement, and which sentences hold each of its parts."""
    stated = json.loads((page.record.RECORDS / "statements.json").read_text(encoding="utf-8"))
    read, base, full = sentences.told, "Fvdep.Base64.Rfc4648.V1_1_0", "Fvdep.Base64.Rfc4648.V1_1_0.IsBase64"
    lead, rows = read(base)["IsBase64"]

    def found(table: dict[str, Any], record: dict[str, Any] = stated) -> list[str]:
        def told(module: str) -> dict[str, Any]:
            return table if module == base else read(module)

        sentences.told = told
        try:
            return sentences.check(record)
        finally:
            sentences.told = read

    assert found({"IsBase64": (lead, rows)}) == []
    assert found({}) == [f"{full}: a statement without sentences"]
    for pieces in (rows[:-1], (*rows[:-1], sentences.Sentence("pads < 5", "x"))):
        [line] = found({"IsBase64": (lead, pieces)})
        assert line.startswith(f"{full}: the pieces are not the definition"), line
    assert found({"IsBase64": (lead, rows), "gone": (lead, rows)}) == [f"{base}.toml: no statement uses gone"]
    fewer = stated | {"needs": [n for n in stated["needs"] if (n["statement"], n["part"]) != (full, 5)]}
    assert found({"IsBase64": (lead, rows)}, fewer) == [f"{full}: 4 parts, 5 of them between its sentences"]

    known = sentences.definitions(stated)
    numbers = "[a.major, a.minor, a.patch] {} [b.major, b.minor, b.patch]"
    assert sentences.parts(known["Fvdep.Semver.Compare.V1_1_0.Precedes"]) == [
        (numbers.format("<"), 0, 0), (numbers.format("="), 1, 1), ("a.pre ≠ []", 1, 1), ("b.pre = []", 1, 1),
        ("List.Lex LowerIdent a.pre b.pre", 2, 2)]
    # An "exactly when" is one part: the "and" of its right side joins none.
    assert sentences.parts(known["Fvdep.Base64.Decode.V1_1_0.CorrectBytes"]) == [
        ("decode input = some output ↔ ∃ text : String, input = text.toUTF8 ∧ IsBase64 standard text.toList output.data.toList", 0, 0)]
    assert [p for p, *_ in sentences.parts(known["Fvdep.Semver.Compare.V1_1_0.Correct"])] == [
        "compare a b = .lt ↔ Precedes a b", "compare a b = .gt ↔ Precedes b a"]
    assert sentences.joints("(a ↔ b ∧ c) ∧ d ∨ e") == [12, 16] and sentences.joints("a ∧ (b ∨ c) ↔ d") == []
    assert sentences.split("/-- A\n  doc. -/\ndef f (n : Nat := 1) :\n    Nat :=\n  n") == ("A doc.", "def f (n : Nat := 1) :\n    Nat :=", "\n  n")
    assert sentences.split("def f : Nat → Nat\n  | 0 => 1\n  | n => n") == ("", "def f : Nat → Nat\n  ", "| 0 => 1\n  | n => n")
    assert sentences.split("structure X where\n  a : Nat")[1:] == ("structure X where", "\n  a : Nat")
    fails(lambda: sentences.split("def f : Nat"), "without a body")


@case
def the_files_of_the_sentences() -> None:
    good = 'schema = 1\n[A]\nlead = "l"\n[[A.sentence]]\nlean = "a"\nsays = "b"\n'
    home = sentences.HERE
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / "sentences").mkdir()
        sentences.HERE = Path(tmp)
        try:
            def told(text: str) -> dict[str, Any]:
                (Path(tmp) / "sentences/M.toml").write_text(text, encoding="utf-8")
                return sentences.told("M")

            assert told(good) == {"A": ("l", (sentences.Sentence("a", "b"),))} and sentences.told("N") == {}
            for text in (good.replace("schema = 1", "schema = 2"), good.replace("schema = 1\n", "")):
                fails(lambda text=text: told(text), "schema 1 is the only one")
            for text in (good.replace('says = "b"\n', ""), good + 'more = "c"\n', good.replace('lead = "l"\n', 'lead = "l"\nmore = "c"\n'), good.replace('"b"', '" "'), good.replace('lead = "l"\n', ""),
                         'schema = 1\n[A]\nlead = "l"\nsentence = []\n'):
                fails(lambda text=text: told(text), "a lead + sentences")
        finally:
            sentences.HERE = home


@case
def the_words_of_a_need() -> None:
    class Text:
        head = "def IsX (text : List Char) (n : Nat) : Prop :="

    text: Any = Text()
    row = {"change": "weaker", "becomes": "le", "at": ["ab", {"bytes": [77]}], "proof": "Statements.X.zeros"}
    told = page.need(row, text, "n < 6")
    assert (told["if"], told["then"]) == ("With `n ≤ 6`", "this would count as true"), told
    assert told["at"][1] == {"name": "n", "kind": "bytes", "hex": "4D", "text": "M"} and told["file"] == "steps/Statements/X.lean"
    told = page.need(row | {"change": "cut", "becomes": "false"}, text, "p")
    assert (told["if"], told["then"]) == ("Without this part", "this would count as false"), told
    assert page.need(row | {"becomes": "true"}, text, "p")["if"] == "Without this part"
    assert page.need(row | {"change": "free", "becomes": "true"}, text, "p")["if"] == "With this part always true"
    assert page.need(row | {"becomes": "length"}, text, "p")["if"] == "If `=` required only the same length"
    # An argument that is a program: the definition is about programs when it is the only one.
    named = {"module": "Fvdep.Base64.Rfc4648.V1_1_0", "name": "Fvdep.Base64.Rfc4648.V1_1_0.standard", "lines": [1, 1]}
    assert page.need(row | {"at": [named, "x"]}, text, "n < 6")["then"] == "this would count as true"
    text.head = "def IsX (f : Nat → Nat) : Prop :="
    told = page.need(row | {"at": [named]}, text, "n < 6")
    assert told["then"] == "this program would count as correct" and told["at"][0]["text"] == "standard", told
    text.head = Text.head
    fails(lambda: page.need(row, text, "n = 6"), "no single <")
    fails(lambda: page.need(row | {"at": ["ab"]}, text, "n < 6"), "1 values for the arguments")


V = {"major": 1, "minor": 0, "patch": 0, "pre": [{"alnum": "beta"}, {"num": 2}], "build": ["05"]}


@case
def the_pictures() -> None:
    drawn = page.bits(["4d"], "TQ==", back=False, url=False)
    assert (drawn["bits"], drawn["zeros"], drawn["symbols"], drawn["pads"]) == ("01001101", 4, "TQ", 2)
    fails(lambda: page.bits(["4d"], "TR==", back=False, url=False), "not the base64 text")
    assert page.bits(["-_8="], "fbff", back=True, url=True)["pads"] == 1
    assert page.version(V) == "1.0.0-beta.2+05"
    assert [p.get("name") for p in page.anatomy(["1.0.0-beta.2+05"], V)["pieces"]][5:] == [None, "pre-release", None, "pre-release", None, "build"]
    fails(lambda: page.anatomy(["1.0.0"], V), "not the text of the version")
    other = V | {"pre": [{"alnum": "beta"}, {"num": 11}]}
    drawn = page.order([V, other], "lt")
    assert drawn["versions"][0][drawn["decides"]]["text"] == "2" and drawn["answer"] == "lower"
    fails(lambda: page.order([V, V], "eq"), "no single part decides")
    fails(lambda: page.order([V, V | {"build": ["06"]}], "eq"), "no single part decides")
    fails(lambda: page.order([V | {"pre": [], "build": ["a"]}, V | {"pre": [{"alnum": "a"}], "build": []}], "gt"), "no single part decides")
    told = page.characters(["$a\n"], "\\$a\\n")
    assert [p["to"] for p in told["pieces"]] == ["\\$", "a", "\\n"]
    assert [p["to"] for p in page.characters(["-a"], "\\x2da")["pieces"]] == ["\\x2d", "a"]
    fails(lambda: page.characters(["ab"], "a"), "does not become")
    fails(lambda: page.characters(["a"], "ab"), "is left")
    drawn = page.figure("semver.parse", [{"args": ["1.0.0-beta.2+05"], "answer": V}, {"args": ["1.0.0"], "answer": V | {"pre": [], "build": []}},
                                         {"args": ["01.0.0-beta.2+05.06"], "refused": True}])
    assert drawn and len(drawn["pieces"]) == 11 and page.figure("a.b", []) is None, drawn
    # A string of code units: the longest one that is a text, whatever longer one is not.
    drawn = page.figure("regexp.escape@2", [{"args": [[0x24, 0xD83D, 0xDE00]], "answer": [0x5C, 0x24, 0xD83D, 0xDE00]}, {"args": [[0x24]], "answer": [0x5C, 0x24]},
                                            {"args": [[0x24, 0x24, 0x24, 0xD83D]], "answer": [*[0x5C, 0x24] * 3, *b"\\ud83d"]}])
    assert drawn == {"kind": "characters", "pieces": [{"from": "$", "to": "\\$"}, {"from": "\U0001f600", "to": "\U0001f600"}]}, drawn


@case
def a_string_of_code_units() -> None:
    assert page.shown("List UInt16", [0x61, 0xD83D, 0xDE00, 0x0A]) == {"kind": "text", "text": "a\U0001f600\n"}
    assert page.shown("(List UInt16)", []) == {"kind": "text", "text": ""}
    # A half without its other half: at the end, before another first half, in the wrong order.
    assert page.shown("List UInt16", [0x61, 0x62, 0xD83D]) == {"kind": "units", "parts": [{"text": "ab"}, {"unit": "D83D"}]}
    assert page.shown("List UInt16", [0xD83D, 0xD83D, 0xDE00])["parts"] == [{"unit": "D83D"}, {"text": "\U0001f600"}]
    assert page.shown("List UInt16", [0xDE00, 0xD83D])["parts"] == [{"unit": "DE00"}, {"unit": "D83D"}]


@case
def the_kind_of_a_program() -> None:
    kinds = {"regexp.escape@1.1.0/table": "regexp.escape", "regexp.escape@2.0.0": "regexp.escape@2", "regexp.escape@2.10.3/x": "regexp.escape@2",
             "regexp.escape@20.0.0": "regexp.escape", "base64.encode_url@2.0.0": "base64.encode_url"}
    assert {key: measure.kind(key) for key in kinds} == kinds
    assert measure.CASES.keys() == measure.KINDS.keys() == measure.MEMORY.keys() == page.CASES.keys() == page.INPUTS.keys() == page.FIRST.keys()


@case
def the_units_of_a_column() -> None:
    assert page.unit([page.Fraction(100)]) == ("µs", 1000) and page.unit([page.Fraction(99)]) == ("ns", 1)
    assert page.unit([page.Fraction(5), page.Fraction(10**9)]) == ("ns", 1)


def time(*passes: int, used: int = 0, **marks: Any) -> speed.Time:
    ordered = sorted(page.Fraction(p) for p in passes)
    middle = ordered[len(ordered) // 2]
    return speed.Time(middle, ordered[0], ordered[-1], tuple(ordered), marks.pop("steady", True), page.Fraction(used or middle), **marks)


@case
def the_number_of_a_time() -> None:
    told = page.time_cell(time(300, 100, 200, near=True, change="c"), 100)
    assert (told["least"], told["text"], told["most"], told["change"]) == ("1.00", "2.00", "3.00", "c"), told
    assert told["near"] and not told.keys() & {"best", "unsteady", "several", "apart"}, told
    assert page.time_cell(time(1, best=True, near=True), 1)["best"]
    told = page.time_cell(time(1, steady=False, apart="this"), 1)
    assert told["unsteady"] and told["apart"] == "this" and not told.keys() & {"near", "best"}, told
    # Processor time is told apart where more than one processor worked: past 1.2 times the time that passed.
    assert "several" not in page.time_cell(time(100, used=120), 1) and page.time_cell(time(100, used=121), 1)["several"]
    assert page.time_cell("why", 1) == {"why": "why"}


@case
def the_number_of_a_rise() -> None:
    assert page.memory_cell(speed.Rise(512, (512, 512, 512), page.Fraction(128))) == {"text": "0.500", "kib": 512}
    assert page.memory_cell(speed.Rise(512, (512, 512, 512), page.Fraction(128), True))["less"]
    assert page.memory_cell(speed.Rise(8, (8, 8, 8), page.Fraction(128))) == {"under": "128 KiB"}


@case
def a_series_without_a_number() -> None:
    new = one("1.0.0", steps=("one", "two"))
    told, hidden = page.numbers(None, new, {})
    assert told == {"why": speed.NEW, "steps": {"one": {"why": speed.NEW}, "two": {"why": speed.NEW}}}, told
    assert hidden == {"one": speed.NEW, "two": speed.NEW}
    told, _ = page.numbers({"programs": {"a.b@1.0.0/two": {"source": "1"}}}, new, {f"a.b@1.0.0/{s}": {"source": "2"} for s in ("one", "two")})
    assert told == {"why": page.UNMEASURED, "steps": {"one": {"why": speed.NEW}, "two": {"why": speed.CHANGED}}}, told
    # A record that holds the programs, and a page that has no words for their inputs yet.
    row = {f"a.b@1.0.0/{s}": {"source": "1"} for s in ("one", "two")}
    fresh = {"programs": row, "protocol": measure.PROTOCOL, "harness": measure.harness(), "toolchain": page.text_of("lean-toolchain").strip()}
    assert speed.hidden(fresh, row, "a.b@1.0.0/one") is None and page.numbers(fresh, new, row)[0]["why"] == speed.NEW


@case
def the_theorems() -> None:
    stated = page.json.loads((page.record.RECORDS / "statements.json").read_text(encoding="utf-8"))
    contract = next(c for c in stated["operations"] if c["abi"])
    entry = next(e for e in page.json.loads(page.text_of("index.json"))["operations"] if (e["id"], e["version"]) == (contract["id"], contract["version"]))
    assert [o["name"] for o in page.only(contract, entry)] == ["oneResult", "oneResultBytes"]
    still_open = entry | {"obligations": [o | {"status": "open"} for o in entry["obligations"]]}
    fails(lambda: page.only(contract, still_open), "oneResult is not proven")


def made_with(path: str, change: Callable[[Any], Any]) -> tuple[dict[str, Any], list[str], list[str]]:
    """The page's data where one JSON file of the tree says something else."""
    read, changed = page.text_of, path

    def text_of(path: str) -> str:
        return json.dumps(change(json.loads(read(path)))) if path == changed else read(path)

    page.text_of = text_of
    try:
        return page.made()
    finally:
        page.text_of = read


@case
def another_verification_profile() -> None:
    """This tree checks under a new profile, the record is made under the old one: no step has a mark."""
    data, wrong, _ = made_with("docs/verification-profile.json", lambda p: p | {"id": "x/9"})
    steps = [s for sheet in data["sheets"] for s in sheet["steps"]]
    assert len(wrong) == len(steps) and all("x/9" in line for line in wrong), wrong[:2]
    assert {s["proven"].get("why") for s in steps} == {page.UNPROVEN} and not any(s["use"] for s in steps)


@case
def a_missing_file() -> None:
    """The finding names the file, not the fault alone."""
    real, told = page.text_of, io.StringIO()

    def gone(path: str) -> str:
        return real("docs/nowhere.json" if path == "docs/verification-profile.json" else path)

    page.text_of = gone
    try:
        with contextlib.redirect_stdout(told):
            rc = page.main(["--check"])
    finally:
        page.text_of = real
    assert rc == 1 and "docs/nowhere.json" in told.getvalue(), (rc, told.getvalue())


@case
def a_retracted_version() -> None:
    """Its sheet = history: no proof mark, no mark on a number, no way to use a program (V9), and never the current one."""
    key = ("base64.encode", "1.1.0")
    notice = {"id": key[0], "version": key[1], "reason": "r", "replacement": None}
    before, *_ = page.made()
    data, wrong, _ = made_with("index.json", lambda index: index | {"notices": [*index["notices"], notice]})
    assert not wrong, wrong
    [(old, new)] = [(a, b) for a, b in zip(before["sheets"], data["sheets"], strict=True) if a != b]
    assert (new["id"], new["version"], new["current"]) == (*key, None) and new["notice"]["reason"] == "r", new["current"]
    marks = [cell.keys() & {"near", "best"} for sheet in (old, new) for s in sheet["steps"] for cell in s["measured"]["times"].values()]
    assert any(marks[:len(marks) // 2]) and not any(marks[len(marks) // 2:]), marks
    assert {s["proven"]["why"] for s in new["steps"]} == {page.RETRACTED} and not any(s["use"] for s in new["steps"])
    assert all(o["proven"] for o in old["only"]) and not any(o["proven"] for o in new["only"])
    assert [s["program"] for s in new["steps"]] == [s["program"] for s in old["steps"]]


@case
def the_use_of_a_program() -> None:
    """A step's files + entry = all that a project needs: each import that is not the library's is a file of the list,
    each file is a module of the entry, in one of its two lists. The program comes first, its own proof last."""
    data, *_ = page.made()
    used = [(sheet, step) for sheet in data["sheets"] for step in sheet["steps"]]
    for sheet, step in used:
        told = step["use"]
        assert (told is None) == (step["proof"] is None), step["slug"]  # step 1 = the library's own program
        if not told:
            continue
        [(name, entry)] = tomllib.loads(told["text"])["modules"].items()
        files = {f.removesuffix(".lean").replace("/", "."): (ROOT / "steps" / f).read_text(encoding="utf-8") for f in told["files"]}
        assert name == sheet["id"] and {k: entry[k] for k in ("version", "shape", "impl", "proof")} == \
            {k: v for k, v in step["proven"]["request"].items() if k != "module"}, told
        assert sorted(entry["impl_modules"] + entry["proof_modules"]) == sorted(files), told
        assert ("steps/" + told["files"][0], "steps/" + told["files"][-1]) == (step["program"]["file"], step["proof"]["file"]), told
        seen: set[str] = set()
        for name, text in files.items():  # each file after the ones that it imports
            for module in re.findall(r"^import (\S+)", text, re.MULTILINE):
                assert module in seen or module.split(".")[0] in ("Fvdep", "FvdepProofs"), (step["slug"], name, module)
            seen.add(name)


@case
def the_guide() -> None:
    """The example of docs/implementing.md = a program with the files + the entry that the page gives for it."""
    text = page.text_of("docs/implementing.md").split("## Start from a proven program\n")[1].split("\n## ")[0]
    blocks = {kind: re.sub("^   ", "", body, flags=re.MULTILINE) for kind, body in re.findall(r"^   ```(\w+)\n(.*?)^   ```$", text, re.DOTALL | re.MULTILINE)}
    assert blocks.keys() == {"sh", "toml"}, blocks
    data, *_ = page.made()
    [use] = [step["use"] for sheet in data["sheets"] for step in sheet["steps"] if step["use"] and step["use"]["text"] == blocks["toml"]]
    assert use["files"] == re.findall(r"\S+\.lean", blocks["sh"]), (use, blocks)


@case
def every_sheet() -> None:
    data, wrong, hidden = page.made()
    assert not wrong and not [line for line in hidden if speed.ALPHABET in line], (wrong, hidden)
    for sheet in data["sheets"]:
        linked = sorted(set(re.findall(r'"file": "([^"]+)"', json.dumps(sheet))))  # each one a link of the page
        assert not (gone := [path for path in linked if not (ROOT / path).is_file()]), gone
        names = [o["name"] for o in sheet["only"]]
        assert names == ["oneResult", "oneResultBytes"][:2 if sheet["bytesForm"] else 1], names
        blocks = sheet["statement"]["blocks"] + sheet["statement"]["bytes"]
        for row in (r for b in blocks for r in b["rows"]):
            for need in row["needs"]:  # it stands beside the sentence in which its part ends
                assert need["part"][-6:] in sentences.flat(row["lean"]), need
        for step in sheet["steps"]:
            for cell in step["measured"].get("times", {}).values():
                assert cell.get("left", False) == (cell.get("why") == measure.LEFT_OUT), cell


if __name__ == "__main__":
    failed = 0
    for one_case in CASES:
        try:
            one_case()
        except AssertionError as bad:
            failed += 1
            print(f"FAIL {one_case.__name__}: {bad!r}")
    print(f"page: {len(CASES)} cases, {failed} failed")
    raise SystemExit(1 if failed else 0)

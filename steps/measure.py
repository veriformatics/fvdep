#!/usr/bin/env python3
"""The speed + the memory of the steps, measured by the exe `bench` (Bench.lean) in one process after the other
(docs/contracts/U16-measurement.md C, M, H, R): the inputs, the order, the record of one attempt.

Usage: python3 -I steps/measure.py arms [--write]    Bench/Arms.lean = the programs of the series files
       python3 -I steps/measure.py check <dir>       every program once on each of its cases, unscored (M8)
       python3 -I steps/measure.py run <dir>         one attempt → <dir>/attempt.json (exit 3: void, 1: no record)
       python3 -I steps/measure.py record <file>…    the attempts of one tree in their order → records/measured.json
<dir> = the inputs' place. `check` + `run` need the built steps/.lake/build/bin/bench; the desktop's way to a
runner = tools/measure-steps.sh. What a number may say = speed.py, outside the harness: a word there changes no key."""

from __future__ import annotations

import base64
import ctypes
import hashlib
import json
import os
import platform
import subprocess
import sys
from collections.abc import Iterable
from datetime import UTC, datetime
from pathlib import Path
from statistics import median
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))  # -I leaves the script's directory out
import series

PROTOCOL = "steps-bench/1"
HARNESS = ("Bench.lean", "measure.py", "lakefile.lean")
BENCH = series.HERE / ".lake/build/bin/bench"
PASSES, VISITS, ATTEMPTS = 8, 3, 3
DRIFT = 1.20  # the control program's largest / smallest median past it: the machine changed too much
BLOCK = 8 << 20
LIMIT = 60  # seconds for one process

# Kind → its cases. A kind = an operation, or a major version of one whose programs take other values (`kind`). A case =
# <kind>/<name>; its sweep = every input once.
CASES = {
    "base64.encode": ("32", "3000", "300001", "12000000"),
    "base64.decode": ("valid-44", "valid-4000", "valid-400004", "valid-16000000", "last-44", "last-4000", "last-400004",
                      "last-16000000", "first-4000", "first-131072"),
    "semver.parse": ("releases", "identifiers", "long", "refused"),
    "semver.compare": ("releases", "identifiers", "long"),
    "regexp.escape": ("prose-32", "prose-3000", "prose-300000", "letters-3000", "signs-3000"),
    "regexp.escape@2": ("prose-32", "prose-3000", "prose-300000", "letters-3000", "japanese-3000", "signs-3000"),
}
MEMORY = {"base64.encode": "300001", "base64.decode": "valid-400004", "semver.parse": "long", "semver.compare": "long",
          "regexp.escape": "prose-300000", "regexp.escape@2": "prose-300000"}
# Where a step that only asks for its memory once can show it (M5).
MORE_MEMORY = {("base64.encode", "arrays"): "12000000", ("base64.encode", "reserve"): "12000000",
               ("base64.decode", "arrays"): "valid-16000000", ("base64.decode", "reserve"): "valid-16000000"}
LONG = {"12000000", "valid-16000000", "last-16000000"}  # for programs over byte arrays alone (LEFT_OUT)
LEFT_OUT = "At this size, a program over lists is very slow or runs out of stack memory."
CONTROL = ("semver.compare", "releases")  # its contract's program = the control of M7

TEXTS = {
    "releases": ("0.0.0", "1.0.0", "1.0.1", "1.1.0", "2.0.0", "4.17.21", "7.7.3", "18.3.1"),
    "identifiers": ("1.0.0-alpha", "1.0.0-alpha.1", "1.0.0-alpha.beta", "1.0.0-beta", "1.0.0-beta.2", "1.0.0-beta.11",
                    "1.0.0-rc.1", "1.0.0+exp.001", "1.0.0+exp.002", "1.0.0", "1.0.0-00a", "1.0.0-a-b-"),
    "long": tuple(f"1.0.0-{'a' * 96}.{last}" for last in ("1", "10", "z", "9" * 64)),
    "refused": ("", "v1.2.3", "01.2.3", "1.2", "1.2.3-01", "1.2.3-a_b", "1.2.3+bad..id", f"1.2.3-{'a' * 96}."),
}
CHARACTERS = {
    "prose": "The price is $5.00 (or 4,50 €) - see https://example.com/a?b=c#d [note 1]: *new*, + tax\n\u00a0\U0001f600",
    "letters": "abcdefghijklmnopqrstuvwxyz",
    "japanese": "吾輩は猫である。名前はまだ無い。",
    "signs": "$[\n- \u2028",
}


class Stop(Exception):
    """No record comes from this run: a cause to find."""


# The programs


def programs() -> dict[str, dict[str, str]]:
    """Each program that has a case, by <operation>@<version>/<slug>: its constant, shape + source (R2: nothing else
    reaches it)."""
    spec = {f"{row['id']}@{row['version']}": row["spec"] for row in
            json.loads((series.HERE / "records/statements.json").read_text(encoding="utf-8"))["operations"]}
    entries = {f"{row['id']}@{row['version']}": row["digest"] for row in
               json.loads((series.ROOT / "index.json").read_text(encoding="utf-8"))["operations"]}
    out = {}
    for one in series.load():
        for step in one.steps if kind(one.key) in CASES else ():
            constant = f"{step.module}.{one.constant}" if step.module else spec[one.key]
            files = {"constant": constant.encode(), "shape": step.shape.encode(), "contract": entries[one.key].encode()}
            if step.module:
                files["program"] = (series.HERE / (step.module.replace(".", "/") + ".lean")).read_bytes()
            out[f"{one.key}/{step.slug}"] = {"constant": constant, "shape": step.shape,
                                             "source": series.digest("fvdep/steps-program/1", files)}
    return dict(sorted(out.items()))


def harness() -> str:
    return series.digest("fvdep/steps-harness/1", {name: (series.HERE / name).read_bytes() for name in HARNESS})


def kind(key: str) -> str:
    """The kind of a series or a program, by its key: regexp.escape@1.1.0/table → regexp.escape, the same operation from
    2.0.0 on → regexp.escape@2."""
    op, version = key.split("/")[0].split("@")
    own = f"{op}@{version.split('.')[0]}"
    return own if own in KINDS else op


KINDS = {  # kind → its table in Bench/Arms.lean: name, type of a program, the program as this type
    "base64.encode": ("encode", "ByteArray → ByteArray", "Fvdep.Abi.V1_0_0.encoder {}"),
    "base64.decode": ("decode", "ByteArray → Option ByteArray", "Fvdep.Abi.V1_0_0.decoder {}"),
    "semver.parse": ("parse", "List Char → Option Version", "{}"),
    "semver.compare": ("compare", "Version × Version → Ordering", "fun pair => {} pair.1 pair.2"),
    "regexp.escape": ("escape", "List Char → List Char", "{}"),
    "regexp.escape@2": ("escapeUnits", "ByteArray → Option ByteArray", "Fvdep.Abi.V1_1_0.utf16le {}"),
}


def arms(table: dict[str, dict[str, str]]) -> str:
    """Bench/Arms.lean: a pure function of the keys, constants + shapes."""
    def body(of: str, row: dict[str, str]) -> str:
        return row["constant"] if row["shape"] == "abi" else KINDS[of][2].format(row["constant"])

    imports = {row["constant"].rsplit(".", 1)[0] for row in table.values()} | {"Fvdep.Abi.V1_0_0", "Fvdep.Abi.V1_1_0"}
    out = [f"import {module}\n" for module in sorted(imports)]
    out.append("\n/-! The programs that the measuring program holds, by their keys. This file comes from the series\n"
               "files: `python3 -I steps/measure.py arms --write`. -/\n\nnamespace Bench.Arms\n\n"
               "open Fvdep.Semver.Version.V1_0_0\n")
    for of, (name, type_, _) in KINDS.items():
        rows: list[str] = []
        for key, row in table.items():
            if kind(key) == of:
                line = f'{"    " if rows else "  ["}("{key}", {body(of, row)})'
                rows.append(line if len(line) < 100 else line.replace(", ", ",\n      ", 1))
        out.append(f"\ndef {name} : List (String × ({type_})) :=\n" + ",\n".join(rows) + "]\n")
    return "".join(out) + "\nend Bench.Arms\n"


# The inputs


def stream(size: int) -> bytes:
    """The first bytes of the one stream (xorshift64)."""
    x, mask, out = 88172645463325252, (1 << 64) - 1, bytearray(size)
    for i in range(size):
        x ^= x << 13 & mask
        x ^= x >> 7
        x ^= x << 17 & mask
        out[i] = x >> 24 & 255
    return bytes(out)


def encoded(name: str, data: bytes) -> tuple[bytes, bytes]:
    """The text of a decoder's case + its expected answer."""
    place, size = name.split("-")
    text = bytearray(base64.b64encode(data[:int(size) // 4 * 3]) if place == "first" else
                     base64.b64encode(data[:{44: 32, 4000: 3000, 400004: 300001, 16000000: 12000000}[int(size)]]))
    if place != "valid":
        text[0 if place == "first" else len(text.rstrip(b"=")) - 1] = ord("!")
    try:
        answer = b"answer " + base64.b64decode(bytes(text), validate=True)
    except ValueError:
        answer = b"refused"
    if len(text) != int(size) or (answer == b"refused") != (place != "valid"):
        raise Stop(f"{name}: an input of another size or kind")
    return bytes(text), answer


def inputs(at: Path) -> dict[str, dict[str, Any]]:
    """Every case's file of inputs + of expected answers, and what the record keeps of them: the answers of base64 are
    Python's, the others the contract's own program's (C2)."""
    data = stream(12_000_000)
    if base64.b64encode(data[:32]) != b"+64nQycYS9jEQsX43oIEecSoSYH7+nG2f6PLfaCoLIA=":
        raise Stop("another stream of bytes")
    out = {}
    for of, names in CASES.items():
        (at / of).mkdir(parents=True, exist_ok=True)
        for name in names:
            calls, answer = 1, None
            if of == "base64.encode":
                given = data[:int(name)]
                answer = base64.b64encode(given)
            elif of == "base64.decode":
                given, answer = encoded(name, data)
            elif of in ("regexp.escape", "regexp.escape@2"):  # the same characters in UTF-8 | in UTF-16, low byte first
                text, size = name.split("-")
                part = CHARACTERS[text]
                given = (part * (int(size) // len(part) + 1))[:int(size)].encode("utf-8" if of == "regexp.escape" else "utf-16-le")
            else:
                given = "\n".join(TEXTS[name]).encode()
                calls = len(TEXTS[name]) ** (2 if of == "semver.compare" else 1)
            (at / of / f"{name}.in").write_bytes(given)
            told = bench("answers", f"{of}/{name}", str(at)) if answer is None else answer + b"\n"
            if of == "semver.parse" and told.splitlines().count(b"none") != (calls if name == "refused" else 0):
                raise Stop(f"{of}/{name}: texts of another kind")
            (at / of / f"{name}.out").write_bytes(told)
            out[f"{of}/{name}"] = {"calls": calls, "input": hashlib.sha256(given).hexdigest(),
                                   "answers": hashlib.sha256(told).hexdigest()}
    return out


# The processes


def small_pages() -> None:
    """The process takes its memory in pages of 4 KiB (PR_SET_THP_DISABLE): with huge pages every rise is a multiple of
    2 MiB."""
    if ctypes.CDLL(None).prctl(41, 1, 0, 0, 0) != 0:
        raise OSError("the kernel keeps huge pages on")


def bench(*args: str) -> bytes:
    try:
        p = subprocess.run([str(BENCH), *args], capture_output=True, timeout=LIMIT, check=False,
                           env={"PATH": os.environ["PATH"], "LEAN_NUM_THREADS": "4"},
                           preexec_fn=small_pages if args[0] == "memory" else None)
    except subprocess.TimeoutExpired:
        raise Stop(f"bench {' '.join(args[:3])}: not done after {LIMIT} s") from None
    if p.returncode != 0:
        raise Stop(f"bench {' '.join(args[:3])}: exit {p.returncode}, {p.stderr.decode(errors='replace')[-400:].strip()}")
    return p.stdout


def numbers(mode: str, program: str, case: str, at: Path, cases: dict[str, Any], *more: str) -> list[int]:
    """The numbers of one process; its last line says how many inputs it held."""
    first, *rest = bench(mode, program, case, str(at), *more).decode().splitlines()
    if not rest or not rest[-1].startswith(f"inputs {cases[case]['calls']} "):
        raise Stop(f"{program} {case}: another number of inputs ({rest})")
    return [int(part) for part in first.split()]


def panels(table: dict[str, dict[str, str]]) -> dict[str, list[str]]:
    """Panel (<operation>@<version> <name>) → its programs, `null` among them."""
    out: dict[str, list[str]] = {}
    for key, row in table.items():
        for name in CASES[kind(key)]:
            mine = out.setdefault(f"{key.split('/')[0]} {name}", ["null"])
            if row["shape"] == "abi" or name not in LONG:
                mine.append(key.split("/")[1])
    return out


def first_calls(table: dict[str, dict[str, str]]) -> dict[str, tuple[str, str]]:
    """M5: cell → program + case; in each panel also no call at all + one that writes 8 MiB."""
    out = {}
    for key in table:
        of, slug = kind(key), key.split("/")[1]
        for name in filter(None, (MEMORY[of], MORE_MEMORY.get((of, slug)))):
            out[f"{key} {name}"] = key, f"{of}/{name}"
            for extra in ("empty", f"block-{BLOCK}"):
                out[f"{key.split('/')[0]}/{extra} {name}"] = extra, f"{of}/{name}"
    return out


def left_out(table: dict[str, dict[str, str]]) -> dict[str, str]:
    return {f"{key} {name}": LEFT_OUT for key, row in table.items() for name in CASES[kind(key)]
            if row["shape"] == "fn" and name in LONG}


def mixed(names: Iterable[str], *label: Any) -> list[str]:
    """An order that follows from the protocol's name alone."""
    return sorted(names, key=lambda name: hashlib.sha256(json.dumps([PROTOCOL, *label, name]).encode()).digest())


def order(of: dict[str, list[str]], n: int) -> list[tuple[str, list[str]]]:
    """Pass n (from 1): the panels mixed; the programs of a panel mixed in an odd pass, turned round in the next one."""
    out = []
    for panel in mixed(of, n):
        inside = mixed(of[panel], n - 1 + n % 2, panel)
        out.append((panel, inside if n % 2 else inside[::-1]))
    return out


def split(panel: str) -> tuple[str, str]:
    """Panel → its series + its case."""
    key, name = panel.split(" ")
    return key, f"{kind(key)}/{name}"


def program(key: str, slug: str) -> str:
    return slug if slug == "null" else f"{key}/{slug}"


# One attempt


def machine() -> dict[str, Any]:
    """What the machine shows of itself; no host name."""
    def field(path: str, name: str) -> str:
        return next(line.split(":", 1)[1].strip() for line in Path(path).read_text().splitlines() if line.startswith(name))

    release = dict(line.split("=", 1) for line in Path("/etc/os-release").read_text().splitlines() if "=" in line)
    image = " ".join(filter(None, (os.environ.get("ImageOS"), os.environ.get("ImageVersion"))))
    return {"processor": field("/proc/cpuinfo", "model name"), "processors": os.cpu_count(),
            "memory": field("/proc/meminfo", "MemTotal"), "system": release["PRETTY_NAME"].strip('"'),
            "kernel": platform.release(), "image": image}


def job() -> dict[str, str]:
    env = os.environ
    where = f"{env.get('GITHUB_SERVER_URL', '')}/{env.get('GITHUB_REPOSITORY', '')}/actions/runs/{env.get('GITHUB_RUN_ID', '')}"
    return {"id": env.get("GITHUB_RUN_ID", ""), "url": where if env.get("GITHUB_RUN_ID") else ""}


def now() -> str:
    return datetime.now(UTC).strftime("%Y-%m-%dT%H:%M:%SZ")


def attempt(at: Path) -> tuple[dict[str, Any], str]:
    """The raw record of one attempt + why it is void (nothing: it counts)."""
    table = programs()
    if bench("list").decode().split() != [key for of in KINDS for key in table if kind(key) == of]:
        raise Stop("bench holds other programs than the series files name")
    started, cases, of = now(), inputs(at), panels(table)
    control = (next(key for key in table if kind(key) == CONTROL[0] and key.endswith("/contract")), "/".join(CONTROL))

    sweeps = 1
    while min(numbers("time", *control, at, cases, str(sweeps))[1:4]) < 100_000_000:  # M7: a batch of 100 ms
        sweeps *= 2
    screen: list[list[int]] = []
    times: dict[str, list[list[int]]] = {}
    ran, void = [], ""
    for n in range(1, PASSES + 1):
        screen.append(numbers("time", *control, at, cases, str(sweeps))[1:4])
        for panel, inside in order(of, n):
            key, case = split(panel)
            for slug in inside:
                times.setdefault(f"{key}/{slug} {panel.split(' ')[1]}", []).append(
                    numbers("time", program(key, slug), case, at, cases))
        ran.append(order(of, n))
        screen.append(numbers("time", *control, at, cases, str(sweeps))[1:4])
        seen = [median(batches) for batches in screen]
        print(f"{now()} pass {n}: the control's largest / smallest = {max(seen) / min(seen):.3f}", file=sys.stderr, flush=True)
        if max(seen) > DRIFT * min(seen):
            void = f"the control program's times differ by a factor of {max(seen) / min(seen):.2f} (limit {DRIFT:.2f})"
            break
    memory: dict[str, list[list[int]]] = {}
    if not void:
        cells = first_calls(table)
        for n in range(1, VISITS + 1):
            for cell in mixed(cells, "memory", n):
                memory.setdefault(cell, []).append(numbers("memory", *cells[cell], at, cases))
        print(f"{now()} memory done", file=sys.stderr, flush=True)
    controls = {cell: memory.pop(cell) for cell in sorted(memory) if cell.split(" ")[0] not in table}
    return {"schema": 1, "protocol": PROTOCOL, "harness": harness(),
            "toolchain": (series.ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
            "binary": hashlib.sha256(BENCH.read_bytes()).hexdigest(), "run": job() | {"start": started, "end": now()},
            "attempts": [], "machine": machine(), "cases": cases, "programs": table,
            "order": [[[panel, inside] for panel, inside in one] for one in ran],
            "times": {cell: times[cell] for cell in sorted(times)},
            "memory": {cell: memory[cell] for cell in sorted(memory)},
            "controls": {"screen": {"program": control[0], "case": control[1], "sweeps": sweeps, "times": screen},
                         "memory": controls},
            "left_out": left_out(table)}, void


def check(at: Path) -> list[str]:
    """M8: every program once on each of its cases + in its memory case; the program that counts its calls, one whose
    answers are wrong."""
    table = programs()
    cases, wrong = inputs(at), []

    def tried(mode: str, name: str, case: str) -> str:
        try:
            return bench(mode, name, case, str(at)).decode()
        except Stop as stop:
            return f"FAIL {stop}"

    for panel, inside in panels(table).items():
        key, case = split(panel)
        for slug in inside:
            told = tried("time", program(key, slug), case)
            print(f"{key}/{slug} {case}: {told.splitlines()[0]}", flush=True)
            wrong += [told] if told.startswith("FAIL") else []
        told = tried("time", "count", case).splitlines()
        counted = [line.split() for line in told if line.startswith("calls ")]
        if len(counted) != 1 or counted[0][1] != counted[0][3]:
            wrong.append(f"FAIL count {case}: {told}")
        for mode in ("time", "memory"):
            if not (told_ := tried(mode, "wrong", case)).startswith("FAIL") or "a wrong answer" not in told_:
                wrong.append(f"FAIL wrong {mode} {case}: not refused ({told_.strip()})")
    for cell, (name, case) in first_calls(table).items():
        told = tried("memory", name, case)
        print(f"memory {cell}: {told.splitlines()[0]}", flush=True)
        wrong += [told] if told.startswith("FAIL") else []
    return wrong


# The record


def rendered(record: dict[str, Any]) -> str:
    """One line for each cell, pass, case + program."""
    def short(value: Any) -> str:
        return json.dumps(value, ensure_ascii=False, separators=(",", ":"))

    parts = []
    for name, value in record.items():
        if isinstance(value, dict) and value and isinstance(next(iter(value.values())), dict | list):
            rows = ",\n".join(f"  {short(key)}: {short(row)}" for key, row in value.items())
            parts.append(f" {short(name)}: {{\n{rows}\n }}")
        elif isinstance(value, list) and value:
            parts.append(f" {short(name)}: [\n" + ",\n".join(f"  {short(row)}" for row in value) + "\n ]")
        else:
            parts.append(f" {short(name)}: {short(value)}")
    return "{\n" + ",\n".join(parts) + "\n}\n"


def main(argv: list[str]) -> int:
    match argv:
        case ["arms", *write] if write in ([], ["--write"]):
            where, text = series.HERE / "Bench/Arms.lean", arms(programs())
            if write:
                where.write_text(text, encoding="utf-8")
            elif not where.is_file() or where.read_text(encoding="utf-8") != text:
                print("FAIL Bench/Arms.lean: not the programs of the series files: python3 -I steps/measure.py arms --write")
                return 1
            return 0
        case ["check", at]:
            wrong = check(Path(at))
            print("\n".join(wrong) or "measure: every program answers right on each of its cases")
            return 1 if wrong else 0
        case ["run", at]:
            try:
                record, void = attempt(Path(at))
            except Stop as stop:
                print(f"measure: no record: {stop}")
                return 1
            result = f"void: {void}" if void else "recorded"
            (Path(at) / "attempt.json").write_text(rendered({"result": result, **record}), encoding="utf-8")
            print(f"measure: {result}")
            return 3 if void else 0
        case ["record", *files] if 0 < len(files) <= ATTEMPTS:
            tried = [json.loads(Path(name).read_text(encoding="utf-8")) for name in files]
            last = tried[-1]
            if last.get("result") != "recorded" or any(t.get("result") == "recorded" for t in tried[:-1]):
                print("measure: the first attempt that counts is the last one of the list")
                return 1
            del last["result"]
            last["attempts"] = [
                {**t["run"], "result": t.get("result", "recorded"),
                 **({"processor": t["machine"]["processor"],
                     "control": [median(batches) for batches in t["controls"]["screen"]["times"]]} if "machine" in t else {})}
                for t in tried]
            (series.HERE / "records/measured.json").write_text(rendered(last), encoding="utf-8")
            return 0
        case _:
            print("Usage: " + (__doc__ or "").split("Usage: ")[1], file=sys.stderr)
            return 2


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

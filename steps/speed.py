#!/usr/bin/env python3
"""What the measurement says (docs/contracts/U16-measurement.md R, S, W): each number, group, mark + sentence about
speed + memory that the page shows, from records/measured.json alone, in exact numbers that are rounded once.

A number shows only while its program, the harness, the Lean version + the protocol are those of this tree; else the
reason stands in its place. Nothing here runs a program, and nothing here is proven.

Usage: python3 -I steps/speed.py --check   the record's form, Bench/Arms.lean = the series files, what is hidden"""

from __future__ import annotations

import json
import re
import sys
from collections.abc import Sequence
from dataclasses import dataclass, replace
from fractions import Fraction
from pathlib import Path
from statistics import median
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))  # -I leaves the script's directory out
import measure
import series

RECORD = series.HERE / "records/measured.json"
FIELDS = {"schema", "protocol", "harness", "toolchain", "binary", "run", "attempts", "machine", "cases", "programs",
          "order", "times", "memory", "controls", "left_out"}
NEAR = Fraction(11, 10)  # two times within it count as near each other
SPREAD = Fraction(12, 10)  # the upper / the lower quartile of a steady cell
NULL = Fraction(2, 10)  # the null program's part of the smallest time of a panel

NEW = "Not measured yet"
CHANGED = "The program changed after the measurement"
HARNESS = "The measuring program changed"
TOOLCHAIN = "The Lean version changed"
ALPHABET = "Not measured for this alphabet"
OTHER_ALPHABET = {"base64.encode_url", "base64.decode_url"}  # C1: the standard alphabet's sheet has the numbers
CONTROL = "The controls of this measurement failed"


@dataclass(frozen=True)
class Time:
    """One step in one case: nanoseconds for a call."""
    middle: Fraction  # the median of the 8 processes
    low: Fraction  # the middle half
    high: Fraction
    passes: tuple[Fraction, ...]
    steady: bool
    used: Fraction  # the processor time of all its threads, the median likewise
    near: bool = False  # within 10% of the lowest time of a panel that counts
    best: bool = False  # the only one there
    change: str = ""  # against the step before it
    apart: str = ""  # why there is no such comparison: "this" | "before" = that time is unsteady, "null" = the null program's


@dataclass(frozen=True)
class Rise:
    """One step's first call: KiB by which it raised the peak memory of its process."""
    middle: int
    visits: tuple[int, ...]
    floor: Fraction
    less: bool = False  # than the step before it needs

    @property
    def resolved(self) -> bool:
        return min(self.visits) >= self.floor


def middle(values: Sequence[Fraction | int]) -> Fraction:
    return Fraction(median(map(Fraction, values)))


def time(passes: list[list[int]], calls: int) -> Time:
    """S1 + S2 of one cell."""
    def values(half: int) -> list[Fraction]:
        out = []
        for sweeps, *numbers in passes:
            n = len(numbers) // 2
            out.append(middle(numbers[half * n:half * n + n]) / (sweeps * calls))
        return out

    wall, used = values(0), values(1)
    order, n = sorted(wall), len(wall) // 2
    low, high = middle(order[:n]), middle(order[-n:])
    first, second = middle(wall[:n]), middle(wall[n:])
    return Time(middle(wall), low, high, tuple(wall), high <= SPREAD * low and max(first, second) <= NEAR * min(first, second),
                middle(used))


def clear(slow: Time, fast: Time) -> bool:
    """`slow` is past 1.10 times `fast` in each pass, so in the medians too."""
    return all(a > NEAR * b for a, b in zip(slow.passes, fast.passes, strict=True))


def significant(value: Fraction, digits: int) -> str:
    """`value` with so many digits that count, half up: 2.4, 17, 130."""
    power = 0
    while value >= Fraction(10) ** (power + 1):
        power += 1
    while value < Fraction(10) ** power:
        power -= 1
    unit = Fraction(10) ** (power + 1 - digits)
    whole = int(value / unit + Fraction(1, 2))
    if whole == 10 ** digits:  # 9.96 → 10
        return significant(whole * unit, digits)
    places = max(0, digits - 1 - power)
    return f"{whole * unit:,.{places}f}" if places else f"{int(whole * unit):,}"


def change(before: Time, this: Time) -> str:
    """S4: this step against the one before it, both steady."""
    if clear(before, this):
        return f"about {significant(before.middle / this.middle, 2)} times as fast as the step before"
    if clear(this, before):
        return f"about {significant(this.middle / before.middle, 2)} times as long as the step before"
    return "no clear difference from the step before"


def panel(times: Sequence[Time | None], null: Time | None) -> list[Time | None]:
    """S3 + S4 over the steps of one case in their order; None = no number that shows."""
    out = list(times)
    shown = [t for t in times if t is not None]
    counts = len(shown) == len(times) >= 2 and all(t.steady for t in shown) and null is not None and null.steady \
        and null.middle <= NULL * min(t.middle for t in shown)
    for n, this in enumerate(times):
        if this is None:
            continue
        near = counts and this.middle <= NEAR * min(t.middle for t in shown)
        best = counts and all(t is this or clear(t, this) for t in shown)
        before, told, apart = times[n - 1] if n else None, "", ""
        if before is not None:
            apart = "this" if not this.steady else "before" if not before.steady else \
                "null" if null is None or not null.steady or null.middle > NULL * min(before.middle, this.middle) else ""
            told = "" if apart else change(before, this)
        out[n] = replace(this, near=near, best=best, change=told, apart=apart)
    return out


def rises(cells: Sequence[list[list[int]] | None], empty: list[list[int]], block: list[list[int]]) -> \
        list[Rise | None] | str:
    """S5 over the steps of one case in their order; or why the case has no number."""
    given = [visit for cell in (*cells, empty, block) if cell is not None for visit in cell]
    errors = [after - peak - measure.BLOCK // 1024 for _, peak, after in block]
    nothing = [after - peak for _, peak, after in empty]
    if any(abs(peak - now) > 128 or after < peak for now, peak, after in given) or max(nothing) > 1024 or \
            any(abs(e) > 1024 for e in errors):
        return CONTROL
    floor = Fraction(max(128, 4 * max(nothing), 4 * max(map(abs, errors))))
    out: list[Rise | None] = []
    for cell in cells:
        if cell is None:
            out.append(None)
            continue
        visits = tuple(after - peak for _, peak, after in cell)
        before = out[-1] if out else None
        out.append(Rise(int(median(visits)), visits, floor,
                        before is not None and max(visits) + floor <= min(before.visits)))
    return out


# The record against this tree


def form(record: dict[str, Any]) -> list[str]:
    """R1 + R3: what a record lacks of one complete run, against its own programs + cases."""
    if record.keys() != FIELDS or record["schema"] != 1:
        return [f"measured.json: other members than one run's: {sorted(record.keys() ^ FIELDS)}"]
    out = []
    digest = re.compile("[0-9a-f]{64}")
    if not all(map(digest.fullmatch, (record["harness"], record["binary"]))):
        out.append("measured.json: harness or binary is no SHA-256")
    attempts = record["attempts"]
    if not 1 <= len(attempts) <= measure.ATTEMPTS or attempts[-1]["id"] != record["run"]["id"] or \
            [a["result"] == "recorded" for a in attempts] != [False] * (len(attempts) - 1) + [True]:
        out.append("measured.json: its attempts do not end with this run, the first one that counts")
    for key, row in record["programs"].items():
        if row.keys() != {"constant", "shape", "source"} or not digest.fullmatch(row["source"]):
            out.append(f"{key}: a program without constant, shape + source")
    programs = {}
    for key in record["programs"]:
        programs.setdefault(key.split("/")[0], []).append(key)
    wanted = {}
    for one, keys in programs.items():
        for case in record["cases"]:
            op, name = case.rsplit("/", 1)
            if op == measure.operation(one):
                wanted |= {f"{key} {name}": case for key in (*keys, f"{one}/null")}
    times, left = record["times"], record["left_out"]
    out += [f"{cell}: measured and left out" for cell in sorted(times.keys() & left.keys())]
    out += [f"{cell}: neither measured nor left out" for cell in sorted(wanted.keys() - times.keys() - left.keys())]
    out += [f"{cell}: no program or no case of this record" for cell in sorted((times.keys() | left.keys()) - wanted.keys())]
    for cell, passes in times.items():
        if len(passes) != measure.PASSES:
            out.append(f"{cell}: {len(passes)} passes, not {measure.PASSES}")
        for n, (sweeps, *numbers) in enumerate(passes):
            batches = len(numbers) // 2
            if sweeps < 1 or sweeps & (sweeps - 1) or len(numbers) % 2 or batches not in (1, 3) or \
                    (batches == 1 and sweeps != 1) or min(numbers[:batches], default=0) <= 0 or min(numbers, default=0) < 0:
                out.append(f"{cell} pass {n + 1}: other numbers than sweeps + one or three batches")
    ran = {cell: 0 for cell in times}
    for inside in record["order"]:
        for name, slugs in inside:
            for slug in slugs:
                one, case = name.split(" ")
                ran[f"{one}/{slug} {case}"] = ran.get(f"{one}/{slug} {case}", 0) + 1
    out += [f"{cell}: ran {n} times in the order, not {measure.PASSES}" for cell, n in sorted(ran.items()) if n != measure.PASSES]
    screen, memory = record["controls"]["screen"]["times"], record["controls"]["memory"]
    seen = [middle(batches) for batches in screen]
    if len(screen) != 2 * measure.PASSES or max(seen) > Fraction(str(measure.DRIFT)) * min(seen):
        out.append("measured.json: the control program's times are not those of a run that counts")
    out += [f"{key}: no memory" for key in record["programs"] if not any(c.split(" ")[0] == key for c in record["memory"])]
    for cell, visits in (record["memory"] | memory).items():
        key, name = cell.split(" ")
        if len(visits) != measure.VISITS or any(len(visit) != 3 for visit in visits):
            out.append(f"{cell}: other numbers than three visits")
        if any(f"{key.split('/')[0]}/{extra} {name}" not in memory for extra in ("empty", f"block-{measure.BLOCK}")):
            out.append(f"{cell}: no controls beside it")
    return out


def hidden(record: dict[str, Any], table: dict[str, dict[str, str]], key: str) -> str | None:
    """S6: why the numbers of this step do not show (None: they do)."""
    op = measure.operation(key)
    if op in OTHER_ALPHABET:
        return ALPHABET
    if key not in record["programs"] or key not in table:
        return NEW
    if record["programs"][key] != table[key]:
        return CHANGED
    if record["protocol"] != measure.PROTOCOL or record["harness"] != measure.harness():
        return HARNESS
    if record["toolchain"] != (series.ROOT / "lean-toolchain").read_text(encoding="utf-8").strip():
        return TOOLCHAIN
    return None


def load() -> dict[str, Any]:
    record = json.loads(RECORD.read_text(encoding="utf-8"))
    if wrong := form(record):
        raise series.Bad("\n".join(wrong))
    return record


def cell(record: dict[str, Any], one: series.Series, slug: str, name: str) -> Time:
    return time(record["times"][f"{one.key}/{slug} {name}"], record["cases"][f"{one.id}/{name}"]["calls"])


def times(record: dict[str, Any], one: series.Series, name: str, reasons: dict[str, str | None]) -> dict[str, Time | str]:
    """Slug → its number in this case, or why there is none. `reasons` = `hidden` of each step."""
    out: dict[str, Time | str] = {}
    for step in one.steps:
        why = reasons[step.slug] or record["left_out"].get(f"{one.key}/{step.slug} {name}")
        out[step.slug] = why or cell(record, one, step.slug, name)
    # A step that C leaves out here is no part of the panel; one whose number is hidden is, and stops its marks.
    mine = [slug for slug in out if f"{one.key}/{slug} {name}" not in record["left_out"]]
    told = panel([t if isinstance(t := out[slug], Time) else None for slug in mine],
                 cell(record, one, "null", name) if any(isinstance(out[slug], Time) for slug in mine) else None)
    return out | {slug: t for slug, t in zip(mine, told, strict=True) if t is not None}


def loop(record: dict[str, Any], one: series.Series, name: str, told: dict[str, Time | str]) -> Time | None:
    """S3 + S4: the null program's time, where it is so much of the smallest number here that marks + a comparison are
    left out: the page says so with this time."""
    shown = [t.middle for t in told.values() if isinstance(t, Time)]
    null = cell(record, one, "null", name) if shown else None
    return null if null and null.middle > NULL * min(shown) else None


def memory(record: dict[str, Any], one: series.Series, name: str, reasons: dict[str, str | None]) -> dict[str, Rise | str]:
    """Slug → the rise of its first call in this case, or why there is none."""
    mine = [step.slug for step in one.steps if reasons[step.slug] or f"{one.key}/{step.slug} {name}" in record["memory"]]
    controls = [record["controls"]["memory"].get(f"{one.key}/{extra} {name}") for extra in ("empty", f"block-{measure.BLOCK}")]
    out: dict[str, Rise | str] = {slug: reasons[slug] or CONTROL for slug in mine}
    if None in controls or all(reasons[slug] for slug in mine):
        return out
    told = rises([None if reasons[slug] else record["memory"][f"{one.key}/{slug} {name}"] for slug in mine], *controls)
    if isinstance(told, str):
        return out
    return out | {slug: r for slug, r in zip(mine, told, strict=True) if r is not None}


def main(argv: list[str]) -> int:
    if argv != ["--check"]:
        print("Usage: " + (__doc__ or "").split("Usage: ")[1], file=sys.stderr)
        return 2
    table = measure.programs()
    where = series.HERE / "Bench/Arms.lean"
    if where.read_text(encoding="utf-8") != measure.arms(table):
        print("FAIL Bench/Arms.lean: not the programs of the series files: python3 -I steps/measure.py arms --write")
        return 1
    try:
        record = load()
    except (series.Bad, KeyError, TypeError, ValueError) as bad:
        print("\n".join(f"FAIL measured: {line}" for line in str(bad).splitlines()))
        return 1
    if RECORD.read_text(encoding="utf-8") != measure.rendered(record):
        print("FAIL measured.json: the same record in another layout")
        return 1
    old = {f"{one.key}/{step.slug}": why for one in series.load() for step in one.steps
           if (why := hidden(record, table, f"{one.key}/{step.slug}")) not in (None, ALPHABET)}
    print("".join(f"hidden: {key}: {why}\n" for key, why in old.items()) +
          f"speed: {len(record['times'])} cells of run {record['run']['id']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

"""The statistics of steps/speed.py (docs/contracts/U16-measurement.md S) over small records whose answers are worked out
by hand: thresholds met exactly, one pass turned round, no step before, one step alone, a changed program. Usage:
python3 -I tests/page/measured.py"""

from __future__ import annotations

import sys
from collections.abc import Callable
from fractions import Fraction
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "steps"))  # -I leaves the script's directory out
import measure  # noqa: E402 — the modules of steps/, from this tree under -I
import series  # noqa: E402
import speed  # noqa: E402

CASES: list[Callable[[], None]] = []


def case(f: Callable[[], None]) -> Callable[[], None]:
    CASES.append(f)
    return f


def cell(*walls: int, sweeps: int = 1, used: int = 1) -> list[list[int]]:
    """Eight passes of three equal batches each: these times for a sweep, the last one repeated."""
    walls = walls + (walls[-1],) * (8 - len(walls))
    return [[sweeps, *(w * sweeps,) * 3, *(w * sweeps * used,) * 3] for w in walls]


def times(*cells: list[list[int]] | None, null: list[list[int]] | int = 1) -> list[Any]:
    """The steps of a panel in their order; None = one whose number does not show."""
    return speed.panel([speed.time(c, 1) if c else None for c in cells], speed.time(cell(null) if isinstance(null, int) else null, 1))


def rises(cells: list[list[list[int]]], empty: list[list[int]], block: list[list[int]]) -> Any:
    return speed.rises(cells, empty, block)


@case
def middle_and_quartiles() -> None:
    t = speed.time(cell(8, 1, 7, 2, 6, 3, 5, 4), 1)
    assert (t.middle, t.low, t.high) == (Fraction(9, 2), Fraction(5, 2), Fraction(13, 2))
    assert not t.steady


@case
def a_process_is_its_middle_batch() -> None:
    passes = [[4, 80, 400, 40, 160, 160, 160]] * 8  # 4 sweeps of 2 calls: 80 / 8 = 10, twice the processor time
    t = speed.time(passes, 2)
    assert (t.middle, t.used) == (10, 20)


@case
def steady_at_the_limits() -> None:
    assert speed.time(cell(100, 100, 120, 120, 100, 100, 120, 120), 1).steady  # quartiles 100 + 120
    assert not speed.time(cell(100, 100, 121, 121, 100, 100, 121, 121), 1).steady
    assert speed.time(cell(100, 100, 100, 100, 110, 110, 110, 110), 1).steady  # halves 100 + 110
    assert not speed.time(cell(100, 100, 100, 100, 111, 111, 111, 111), 1).steady


@case
def groups_and_marks() -> None:
    first, second, third = times(cell(200), cell(110), cell(100))
    assert (first.near, second.near, third.near) == (False, True, True)
    assert not (first.best or second.best or third.best)  # 110 is not past 1.10 x 100
    first, second = times(cell(111), cell(100))
    assert (first.near, second.near, second.best) == (False, True, True)
    [alone] = times(cell(100))
    assert not (alone.near or alone.best) and alone.change == alone.apart == ""


@case
def one_pass_turned_round() -> None:
    first, second = times(cell(130, 130, 130, 130, 130, 130, 130, 110), cell(100))
    assert second.change == "no clear difference from the step before"
    assert second.near and not second.best and not first.near


@case
def the_null_program() -> None:
    assert times(cell(200), cell(100), null=20)[1].best
    first, second, third = times(cell(1000), cell(500), cell(100), null=20)
    assert third.best and third.change == "about 5.0 times as fast as the step before"
    first, second, third = times(cell(1000), cell(500), cell(100), null=21)
    assert not (third.near or third.best) and (third.change, third.apart) == ("", "null")  # 21 of 100: no comparison
    assert (second.change, second.apart) == ("about 2.0 times as fast as the step before", "")
    # The step before was the faster one: 21 of its 100 stop the comparison too, though 21 is little of 1000.
    assert times(cell(100), cell(1000), null=21)[1].apart == "null"
    second = times(cell(200), cell(100), null=cell(1, 1, 1, 1, 2, 2, 2, 2))[1]
    assert (second.change, second.apart) == ("", "null")


@case
def an_unsteady_step() -> None:
    first, second, third = times(cell(400), cell(100, 100, 100, 100, 200), cell(50))
    assert not second.steady and second.change == third.change == "" and not third.best
    assert (first.apart, second.apart, third.apart) == ("", "this", "before")
    shaky = cell(100, 100, 100, 100, 200)
    assert times(cell(400), shaky, null=99)[1].apart == times(shaky, shaky)[1].apart == "this"  # its own times say it first


@case
def a_hidden_step() -> None:
    first, second, third = times(cell(400), None, cell(50))
    assert second is None and third.change == third.apart == "" and not (third.near or third.best)


@case
def words() -> None:
    assert times(cell(1240), cell(100))[1].change == "about 12 times as fast as the step before"
    assert times(cell(100), cell(125))[1].change == "about 1.3 times as long as the step before"
    assert times(cell(100), cell(110))[1].change == "no clear difference from the step before"
    told = [speed.significant(Fraction(n), 2) for n in ("2.449", "2.45", "9.96", "17.5", "124", "125", "1249")]
    assert told == ["2.4", "2.5", "10", "18", "120", "130", "1,200"], told
    assert [speed.significant(Fraction(n), 3) for n in ("0.0123456", "1", "99.95")] == ["0.0123", "1.00", "100"]


@case
def memory() -> None:
    empty, block = [[100, 100, 100]] * 3, [[100, 100, 8292]] * 3
    big, small, none = [[100, 100, 1100]] * 3, [[100, 100, 972]] * 3, [[100, 100, 227]] * 3
    told = rises([big, small, none], empty, block)
    assert [r.middle for r in told] == [1000, 872, 127] and [r.resolved for r in told] == [True, True, False]
    assert [r.less for r in told] == [False, True, True]  # 872 + 128 <= 1000
    assert not rises([big, [[100, 100, 973]] * 3], empty, block)[1].less
    assert rises([big], [[100, 100, 150]] * 3, block)[0].floor == 200
    assert rises([big], empty, [[100, 100, 8392]] * 3)[0].floor == 400
    for bad in (([[100, 100, 1125]] * 3, block), (empty, [[100, 100, 7267]] * 3), ([[100, 229, 229]] * 3, block)):
        assert rises([big], *bad) == speed.CONTROL


KEYS = ("semver.compare@9.9.9/contract", "semver.compare@9.9.9/other")
ATTEMPTS = "measured.json: its attempts do not end with this run, the first one that counts"


def record() -> tuple[dict[str, Any], series.Series]:
    """A small complete record of two programs + one case."""
    table = {key: {"constant": key, "shape": "fn", "source": "0" * 64} for key in KEYS}
    run = {"id": "7", "url": "", "start": "", "end": ""}
    cells = {f"semver.compare@9.9.9/{slug} releases": cell(wall) for slug, wall in (("null", 64), ("contract", 6400), ("other", 640))}
    first = {f"{key} long": [[100, 100, 1100]] * 3 for key in KEYS}
    controls = {"semver.compare@9.9.9/empty long": [[100, 100, 100]] * 3,
                f"semver.compare@9.9.9/block-{measure.BLOCK} long": [[100, 100, 8292]] * 3}
    out = {"schema": 1, "protocol": measure.PROTOCOL, "harness": measure.harness(),
           "toolchain": (ROOT / "lean-toolchain").read_text().strip(), "binary": "0" * 64, "run": run,
           "attempts": [{"id": "6", "result": "void"}, {"id": "7", "result": "recorded"}], "machine": {},
           "cases": {"semver.compare/releases": {"calls": 64}}, "programs": table,
           "order": [[["semver.compare@9.9.9 releases", ["null", "contract", "other"]]]] * 8, "times": cells,
           "memory": first, "controls": {"screen": {"times": [[5, 5, 5], [6, 6, 6]] * 8}, "memory": controls}, "left_out": {}}
    step = {"module": None, "shape": "fn", "title": "", "idea": "", "why": "", "learn": ""}
    one = series.Series("semver.compare", "9.9.9", "", "", "", "", "", None,
                        tuple(series.Step(slug=key.split("/")[1], **step) for key in KEYS), (), ())
    return out, one


@case
def a_whole_record() -> None:
    given, one = record()
    assert speed.form(given) == []
    reasons = {step.slug: speed.hidden(given, given["programs"], f"{one.key}/{step.slug}") for step in one.steps}
    told: Any = speed.times(given, one, "releases", reasons)
    assert told["contract"].middle == 100 and told["other"].best
    assert told["other"].change == "about 10 times as fast as the step before"
    assert speed.loop(given, one, "releases", told) is None  # 1 of 10 nanoseconds
    slow = given | {"times": given["times"] | {"semver.compare@9.9.9/null releases": cell(129)}}
    idle = speed.loop(slow, one, "releases", told)
    assert idle and idle.middle == Fraction(129, 64)
    assert speed.loop(given | {"times": given["times"] | {"semver.compare@9.9.9/null releases": cell(128)}}, one, "releases", told) is None
    first: Any = speed.memory(given, one, "long", reasons)["other"]
    assert first.middle == 1000


@case
def a_number_of_something_else_is_hidden() -> None:
    given, one = record()
    table = {key: dict(row) for key, row in given["programs"].items()}
    key = KEYS[1]
    assert speed.hidden(given, table, key) is None
    for change, reason in (({"protocol": "steps-bench/0"}, speed.HARNESS), ({"harness": "1" * 64}, speed.HARNESS),
                           ({"toolchain": "another"}, speed.TOOLCHAIN), ({"programs": {}}, speed.NEW)):
        assert speed.hidden(given | change, table, key) == reason, change
    for field in table[key]:
        assert speed.hidden(given, table | {key: table[key] | {field: "x"}}, key) == speed.CHANGED
    assert speed.hidden(given, table, "base64.encode_url@9.9.9/contract") == speed.ALPHABET
    reasons = {"contract": None, "other": speed.CHANGED}
    told: Any = speed.times(given, one, "releases", reasons)
    assert told["other"] == speed.CHANGED and not (told["contract"].near or told["contract"].best)
    assert speed.memory(given, one, "long", reasons) | {"contract": None} == {"contract": None, "other": speed.CHANGED}


@case
def a_record_with_a_gap() -> None:
    def gone(change: Callable[[dict[str, Any]], Any]) -> list[str]:
        given, _ = record()
        given["times"] = {k: [list(p) for p in v] for k, v in given["times"].items()}
        change(given)
        return speed.form(given)

    cell_ = f"{KEYS[1]} releases"
    for change, wanted in (
            (lambda r: r["times"].pop(cell_), f"{cell_}: neither measured nor left out"),
            (lambda r: r["times"][cell_].pop(), f"{cell_}: 7 passes, not 8"),
            (lambda r: r["times"][cell_][3].pop(), f"{cell_} pass 4: other numbers than sweeps + one or three batches"),
            (lambda r: r["left_out"].update({cell_: "why"}), f"{cell_}: measured and left out"),
            (lambda r: r["times"].update({"semver.compare@9.9.9/third releases": cell(1)}),
             "semver.compare@9.9.9/third releases: no program or no case of this record"),
            (lambda r: r["attempts"].pop(), ATTEMPTS),
            (lambda r: r["attempts"][0].update(result="recorded"), ATTEMPTS),
            (lambda r: r["run"].update(id="8"), ATTEMPTS),
            (lambda r: r.update(attempts=r["attempts"][:1] * 3 + r["attempts"][1:]), ATTEMPTS),
            (lambda r: r.update(order=r["order"][1:]), f"{cell_}: ran 7 times in the order, not 8"),
            (lambda r: r["controls"]["screen"]["times"].__setitem__(0, [7, 7, 7]) or
             r["controls"]["screen"]["times"].__setitem__(1, [5, 5, 5]),
             "measured.json: the control program's times are not those of a run that counts"),
            (lambda r: r["memory"].pop(f"{KEYS[1]} long"), f"{KEYS[1]}: no memory"),
            (lambda r: r["controls"]["memory"].pop("semver.compare@9.9.9/empty long"), f"{KEYS[0]} long: no controls beside it"),
            (lambda r: r.pop("machine"), "measured.json: other members than one run's: ['machine']")):
        assert wanted in gone(change), (wanted, gone(change))


if __name__ == "__main__":
    failed = 0
    for one_case in CASES:
        try:
            one_case()
        except AssertionError as bad:
            failed += 1
            print(f"FAIL {one_case.__name__}: {bad!r}")
    print(f"speed: {len(CASES)} cases, {failed} failed")
    raise SystemExit(1 if failed else 0)

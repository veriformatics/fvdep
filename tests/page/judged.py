"""What steps/record.py makes of an answer of `fvdep check` (docs/contracts/U15-steps.md G1), over a stand-in for fvdep:
no Lean. Usage: python3 -I tests/page/judged.py"""

from __future__ import annotations

import contextlib
import io
import json
import sys
import tempfile
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "steps"))  # -I leaves the script's directory out
import record  # noqa: E402 — the modules of steps/, from this tree under -I
import series  # noqa: E402

# Writes down each call; answers `check --json` with the next reply of the list, `check` with a text.
STAND_IN = """#!{python} -I
import json, sys
from pathlib import Path
here = Path(__file__).parent
with (here / "calls").open("a") as out:
    out.write(" ".join(sys.argv[1:]) + "\\n")
if "--json" not in sys.argv:
    print("  detail: the judge's own words")
    raise SystemExit(1)
first, *rest = json.loads((here / "replies").read_text())
(here / "replies").write_text(json.dumps(rest))
print(json.dumps(first, separators=(",", ":")))
raise SystemExit(first["exit"])
"""
STEP = next(r for r in record.requests(series.load(past=False)) if r.key == "semver.compare@1.1.0/fields")
MADE = {"phase1_export": "a" * 64, "solution_export": "b" * 64}


def proven(verdict: str = "proven", **changed: Any) -> dict[str, Any]:
    receipt = {"request": {**STEP.asked, "adapter": None}, "digests": {**STEP.sources, **MADE, "adapter": None},
               "evidence": "proof", "policy": "required", "verification_profile": "v"} | changed
    return {"exit": 0, "result": {"modules": [
        {"verdict": verdict, "policy_met": True, "retracted": None, "reasons": [], "receipt": receipt}]}}


def refused(*codes: str) -> dict[str, Any]:
    reasons = [{"code": code, "detail": f"kernel nanoda: {code} \"kernel_timeout\""} for code in codes]
    return {"exit": 1, "result": {"modules": [
        {"verdict": "not_proven", "policy_met": False, "retracted": None, "reasons": reasons, "receipt": None}]}}


def answer(*replies: dict[str, Any], last: bool = False) -> tuple[Any, list[str]]:
    """What the script makes of these replies + its calls; a line on its output counts as one."""
    with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()) as shown:
        at = Path(tmp)
        record.FVDEP = at / "fvdep"
        record.FVDEP.write_text(STAND_IN.replace("{python}", sys.executable), encoding="utf-8")
        record.FVDEP.chmod(0o755)
        (at / "replies").write_text(json.dumps(replies), encoding="utf-8")
        said = record.judge(at, STEP, {}, retracted=False, last=last)
        calls = (at / "calls").read_text(encoding="utf-8").splitlines()
        return said, calls[:1] + [line.split()[0] for line in shown.getvalue().splitlines()] + calls[1:]


def settled(*rounds: list[str | None]) -> tuple[Any, list[str]]:
    """What becomes of steps whose checks answer these, one after the other + the checks after the first round:
    <step>, ! = its answer stands."""
    asked = []

    def ask(n: int, last: bool) -> str | None:
        asked.append(f"{n}{'!' if last else ''}")
        return rounds[n][sum(a.startswith(str(n)) for a in asked)]

    return record.settled([answers[0] for answers in rounds], ask), asked


ROW = ("v", {"request": STEP.asked, "digests": {**STEP.sources, **MADE}})
SLOW, WRONG, ONCE, TEXT = refused("kernel_timeout"), refused("kernel_reject"), "check --json", "check"
CASES: dict[str, tuple[tuple[Any, list[str]], Any, list[str]]] = {
    "a proof": (answer(proven()), ROW, [ONCE]),
    "a kernel past its time is no answer": (answer(SLOW, proven()), None, [ONCE, "AGAIN"]),
    "but in the last check": (answer(SLOW, last=True), "exit 1, not_proven (kernel nanoda: kernel_timeout", [ONCE, TEXT]),
    "a refusal in the last check": (answer(WRONG, last=True), "exit 1, not_proven (kernel nanoda: kernel_reject", [ONCE, TEXT]),
    "every step answered": (settled(["p"], ["q"]), ["p", "q"], []),
    "two steps without an answer, after the others": (settled([None, "p"], ["q"], [None, None, "r"]), ["p", "q", "r"], ["0", "2", "2"]),
    "a step that never answers in time": (settled([None, None, None, "slow", "p"]), ["slow"], ["0", "0", "0!"]),
    "a refusal is not asked again": (answer(WRONG, proven()), "exit 1, not_proven (kernel nanoda: kernel_reject", [ONCE, TEXT]),
    "a receipt for other sources": (answer(proven(digests={**STEP.sources, **MADE, "impl_sources": "c" * 64})), "a receipt for something else", [ONCE]),
    "another verdict with a receipt": (answer(proven("matched")), "exit 0, matched ()", [ONCE, TEXT]),
    "test evidence is no proof": (answer(proven(evidence="differential")), "a receipt for something else", [ONCE]),
}

if __name__ == "__main__":
    failed = 0
    for name, ((said, calls), wanted, asked) in CASES.items():
        fine = isinstance(said, str) and said.startswith(wanted) if isinstance(wanted, str) else said == wanted
        if not fine or calls != asked or (TEXT in asked) != ("the judge's own words" in str(said)):
            failed += 1
            print(f"FAIL {name}: {said!r}, calls {calls}")
    print(f"judged: {len(CASES)} cases, {failed} failed")
    raise SystemExit(1 if failed else 0)

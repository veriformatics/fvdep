"""What steps/record.py makes of the answers of `fvdep check` (docs/contracts/U15-steps.md G1), over a stand-in for fvdep:
no Lean. Usage: python3 -I tests/page/judged.py"""

from __future__ import annotations

import contextlib
import io
import json
import subprocess
import sys
import tempfile
from collections.abc import Callable
from pathlib import Path
from typing import Any
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "steps"))  # -I leaves the script's directory out
import record  # noqa: E402 — the modules of steps/, from this tree under -I
import series  # noqa: E402

EVERY = {r.key: r for r in record.requests(series.load(past=False))}
# Not in the order of their names: an answer in another step's place shows.
STEPS = {"A": EVERY["semver.compare@1.1.0/fields"], "B": EVERY["base64.encode@1.1.0/table"],
         "C": EVERY["base64.decode@1.1.0/arrays"]}
MADE = {"phase1_export": "a" * 64, "solution_export": "b" * 64}
KERNELS = ("lean", "con-leche", "nanoda")
NOTICE = {"reason": "kernel_timeout", "replacement": None}  # a notice's reason = any text
type Reply = Callable[[record.Request], dict[str, Any]] | None  # what `check --json` says; None = no end in time


def answer(module: dict[str, Any], code: int) -> dict[str, Any]:
    return {"exit": code, "result": {"modules": [module]}}


def proven(verdict: str = "proven", code: int = 0, met: bool = True, notice: dict[str, Any] | None = None,
           asked: dict[str, str] | None = None, digests: dict[str, str] | None = None, **changed: Any) -> Reply:
    def reply(r: record.Request) -> dict[str, Any]:
        receipt = {"request": {**r.asked, "adapter": None} | (asked or {}),
                   "digests": {**r.sources, **MADE, "adapter": None} | (digests or {}),
                   "evidence": "proof", "policy": "required", "verification_profile": "v"} | changed
        return answer({"verdict": verdict, "policy_met": met, "retracted": notice, "reasons": [], "receipt": receipt}, code)

    return reply


def refused(*codes: str) -> Reply:
    reasons = [{"code": code, "detail": f'{kernel}: {code} "kernel_timeout"'}
               for kernel, code in zip(KERNELS, codes, strict=False)]
    return lambda _: answer({"verdict": "not_proven", "policy_met": False, "retracted": None, "reasons": reasons,
                             "receipt": None}, 1)


def judged(replies: dict[str, list[Reply]], retracted: str = "", jobs: int = 1) -> tuple[list[Any], list[str]]:
    """The answers for these steps, each checked with these replies in turn + what happened: each check, each line."""
    log: list[str] = []
    left = {name: list(mine) for name, mine in replies.items()}

    def fvdep(argv: list[str], *, cwd: Path, **_: Any) -> subprocess.CompletedProcess[str]:
        [name] = [n for n in left if (cwd / "fvdep.toml").read_text("utf-8") == f"head\n{record.entry(STEPS[n])}"]
        log.append(f"{name} {' '.join(argv[2:]) or 'text'}")
        if "--json" not in argv and left[name][:1] != [None]:
            return subprocess.CompletedProcess(argv, 1, "  detail: the judge's own words\n", "")
        reply = left[name].pop(0)
        if reply is None:
            raise subprocess.TimeoutExpired(argv, record.WAIT)
        said = reply(STEPS[name])
        return subprocess.CompletedProcess(argv, said["exit"], json.dumps(said, separators=(",", ":")), "")

    class Shown(io.StringIO):
        def write(self, text: str) -> int:
            if text.strip():
                word, key = text.split()[:2]
                log.append(f"{word} {next((n for n in STEPS if STEPS[n].key == key.removesuffix(':')), key)}")
            return len(text)

    with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(Shown()), \
            mock.patch.object(subprocess, "run", fvdep):
        out = {(STEPS[n].id, STEPS[n].version) for n in retracted}
        return record.judged([STEPS[n] for n in replies], Path(tmp), "head", {}, out, jobs), log


def row(name: str) -> tuple[str, dict[str, Any]]:
    return "v", {"request": STEPS[name].asked, "digests": {**STEPS[name].sources, **MADE}}


OK, SLOW, WRONG = proven(), refused("kernel_timeout"), refused("kernel_reject")
REJECTED, OTHER = "exit 1, not_proven (lean: kernel_reject", "a receipt for something else"
FIRST, SECOND, REFUSED = ["A --json", "PROVEN A"], ["A --json", "AGAIN A"], ["A --json", "A text", "FAIL A"]
CASES: dict[str, tuple[tuple[list[Any], list[str]], list[Any], list[str]]] = {
    "a proof": (judged({"A": [OK]}), [row("A")], FIRST),
    "a kernel past its time, then a proof": (judged({"A": [SLOW, OK]}), [row("A")], SECOND + FIRST),
    "every kernel past its time, then a proof": (
        judged({"A": [refused(*["kernel_timeout"] * 3), OK]}), [row("A")], SECOND + FIRST),
    "two steps asked again, after the others, one after the other": (
        judged({"A": [SLOW, SLOW, OK], "B": [OK], "C": [SLOW, WRONG]}), [row("A"), row("B"), REJECTED],
        ["A --json", "AGAIN A", "B --json", "PROVEN B", "C --json", "AGAIN C", *SECOND, *FIRST, "C --json", "C text", "FAIL C"]),
    "the last check's proof": (judged({"A": [SLOW, SLOW, SLOW, OK]}), [row("A")], SECOND * 3 + FIRST),
    "the last check's refusal": (judged({"A": [SLOW, SLOW, SLOW, WRONG, OK]}), [REJECTED], SECOND * 3 + REFUSED),
    "a step that never answers in time": (
        judged({"B": [OK], "A": [SLOW, SLOW, SLOW, SLOW, OK]}), [row("B"), "exit 1, not_proven (lean: kernel_timeout"],
        ["B --json", "PROVEN B", *SECOND * 3, *REFUSED]),
    "each answer in its step's place": (judged({"A": [OK], "B": [OK], "C": [OK]}, jobs=3), [row("A"), row("B"), row("C")], []),
    "a refusal is not asked again": (judged({"A": [WRONG, OK]}), [REJECTED], REFUSED),
    "a crash is not asked again": (judged({"A": [refused("kernel_crash"), OK]}), ["exit 1, not_proven (lean: kernel_crash"], REFUSED),
    "a refusal beside a kernel past its time": (
        judged({"A": [refused("kernel_timeout", "kernel_reject"), OK]}),
        ['exit 1, not_proven (lean: kernel_timeout "kernel_timeout"; con-leche: kernel_reject'], REFUSED),
    "a retracted version's proof": (judged({"A": [proven(code=1, met=False, notice=NOTICE)]}, retracted="A"), [row("A")], FIRST),
    "a retracted version without its notice": (judged({"A": [OK]}, retracted="A"), ["exit 0, proven ()"], REFUSED),
    "a notice that the library does not have": (judged({"A": [proven(notice=NOTICE)]}), ["exit 0, proven ()"], REFUSED),
    "a proof with another exit code": (judged({"A": [proven(code=1)]}), ["exit 1, proven ()"], REFUSED),
    "a proof that fails the policy": (judged({"A": [proven(met=False)]}), ["exit 0, proven ()"], REFUSED),
    "another verdict with a receipt": (judged({"A": [proven("matched")]}), ["exit 0, matched ()"], REFUSED),
    "a receipt for other sources": (judged({"A": [proven(digests={"impl_sources": "c" * 64})]}), [OTHER], ["A --json", "FAIL A"]),
    "a receipt for another request": (judged({"A": [proven(asked={"proof": "Other.proof"})]}), [OTHER], ["A --json", "FAIL A"]),
    "test evidence is no proof": (judged({"A": [proven(evidence="differential")]}), [OTHER], ["A --json", "FAIL A"]),
    "a receipt under the development policy": (judged({"A": [proven(policy="development")]}), [OTHER], ["A --json", "FAIL A"]),
    "a check without an end, the next step goes on": (
        judged({"A": [None], "B": [OK]}), ["exit 124, ", row("B")], ["A --json", "FAIL A", "B --json", "PROVEN B"]),
    "the judge's own words without an end": (judged({"A": [WRONG, None]}), [REJECTED], REFUSED),
}

if __name__ == "__main__":
    failed = 0
    for case, ((said, log), wanted, asked) in CASES.items():
        fine = len(said) == len(wanted) and all(
            isinstance(s, str) and s.startswith(w) and ("); another run says:\n" in s) == (w.startswith("exit") and "124" not in w)
            if isinstance(w, str) else s == w for s, w in zip(said, wanted, strict=True))
        if not fine or asked and log != asked:
            failed += 1
            print(f"FAIL {case}: {said!r}, log {log}")
    print(f"judged: {len(CASES)} cases, {failed} failed")
    raise SystemExit(1 if failed else 0)

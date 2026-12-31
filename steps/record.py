#!/usr/bin/env python3
"""The records of the steps, made by the shipped tools from this tree:

- records/proven.json: each step of each series judged by `fvdep check` against its contract version, in a project of
  its own over a library repository made from this tree (one commit = FVDEP_LIBRARY_URL's head). The first step, the
  contract's own program, goes through the same check as a program that calls it. A row = what the receipt binds: the
  request + the digests. The time of the check + the library commit are left out, so equal sources give equal bytes.
- records/examples.json: the contract's answers to the examples of each series (`fvdep oracle`).

Usage: python3 -I steps/record.py [--write [<step>…] | --only <step>…]
  <step> = <operation>@<version>/<slug>. No option: the series files checked, both records made again + compared with
  the committed ones (exit 1: a finding of a series, a step without a proof, or a row that is missing, too many or
  different). --only: these steps judged + their rows compared. --write: the records written; with steps, these alone
  are judged + their rows written beside the others (a new or changed program; the gate judges all of them again).
FVDEP_STEPS_JOBS = checks at once (default 3). Needs the built `fvdep` (tool/)."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))  # -I leaves the script's directory out
import series

FVDEP = series.ROOT / "tool/.lake/build/bin/fvdep"
RECORDS = series.HERE / "records"
LIBRARY = ("Fvdep", "FvdepPreview", "FvdepProofs")
FILES = ("lakefile.lean", "lake-manifest.json", "lean-toolchain", "index.json", "lifecycle-v1.json",
         *(f"{name}.lean" for name in LIBRARY))
MADE = ("phase1_export", "solution_export")  # digests of what the check built; the others = digests of source files
AGAIN = 3  # checks more of a step whose kernels passed their time limits
WAIT = 3600  # seconds for one check
type Answer = tuple[str, dict[str, Any]] | str  # what `judge` returns


@dataclass(frozen=True)
class Request:
    """One step as the module of a consumer's project: what the project asks for + its files."""
    key: str
    id: str
    version: str
    shape: str
    impl: str
    proof: str
    impl_modules: tuple[str, ...]
    proof_modules: tuple[str, ...]
    files: dict[str, bytes]

    @property
    def asked(self) -> dict[str, str]:
        return {"module": self.id, "version": self.version, "shape": self.shape, "impl": self.impl, "proof": self.proof}

    @property
    def sources(self) -> dict[str, str]:
        """The digests of a receipt that rest on committed files alone: no Lean run is needed to know them."""
        def of(modules: tuple[str, ...]) -> dict[str, bytes]:
            return {path(m): self.files[path(m)] for m in modules}

        library = series.closure(series.entry(self.id, self.version))
        return {"spec_closure": series.digest("fvdep/spec-closure/1",
                                              {p: (series.ROOT / p).read_bytes() for p in library}),
                "impl_sources": series.digest("fvdep/impl-sources/1", of(self.impl_modules)),
                "proof_sources": series.digest("fvdep/proof-sources/1", of(self.proof_modules))}


def path(module: str) -> str:
    return module.replace(".", "/") + ".lean"


def contracts() -> dict[str, dict[str, Any]]:
    """The contract versions with a statement (records/statements.json), by <operation>@<version>."""
    rows = json.loads((RECORDS / "statements.json").read_text(encoding="utf-8"))["operations"]
    return {f"{row['id']}@{row['version']}": row for row in rows}


def request(one: series.Series, step: series.Step, spec: str) -> Request:
    if step.module:
        impl, proof = step.module, "StepsProof." + step.module.removeprefix("Steps.")
        mine = series.mine(impl)
        rest = [m for m in series.mine(proof) if m not in mine]
        files = {path(m): (series.HERE / path(m)).read_bytes() for m in (*mine, *rest)}
    else:  # a program that calls the contract's own one: Simplest.Base64.Encode for Fvdep.Base64.Encode.V1_1_0
        contract = spec.rsplit(".", 1)[0]
        impl = "Simplest." + spec.rsplit(".", 2)[0].removeprefix("Fvdep.")
        proof = impl + "Proof"
        mine, rest = [impl], [proof]
        files = {
            path(impl): f"import {contract}\n\ndef {impl}.{one.constant} := {spec}\n".encode(),
            path(proof): (f"import {contract}\nimport {impl}\n\n"
                          f"theorem {proof}.{one.constant} : {impl}.{one.constant} = {spec} := rfl\n").encode()}
    return Request(f"{one.key}/{step.slug}", one.id, one.version, step.shape, f"{impl}.{one.constant}",
                   f"{proof}.{one.constant}", tuple(mine), tuple(rest), files)


def requests(every: list[series.Series]) -> list[Request]:
    spec = contracts()
    return [request(s, step, spec[s.key]["spec"]) for s in every for step in s.steps]


def must(argv: list[str], cwd: Path, env: dict[str, str] | None = None, given: str | None = None) -> str:
    p = subprocess.run(argv, cwd=cwd, env=env, input=given, capture_output=True, text=True, timeout=3600, check=False)
    if p.returncode != 0:
        raise SystemExit(f"steps: {' '.join(argv)} exited {p.returncode}\n{p.stdout}{p.stderr}")
    return p.stdout


def library(at: Path) -> None:
    """The library of this tree as one commit."""
    for name in LIBRARY:
        shutil.copytree(series.ROOT / name, at / name)
    for name in FILES:
        shutil.copy2(series.ROOT / name, at / name)
    must(["git", "init", "-q", "--initial-branch=main"], at)
    must(["git", "add", "-A"], at)
    must(["git", "-c", "maintenance.auto=false", "-c", "user.name=steps", "-c", "user.email=steps@invalid", "commit",
          "-qm", "library"], at)


def entry(r: Request) -> str:
    """What this module adds to the fvdep.toml of a project. The page shows the same text (steps/page.py)."""
    def names(modules: tuple[str, ...]) -> str:
        return json.dumps(modules) if len(modules) < 2 else "[\n" + "".join(f"  {json.dumps(m)},\n" for m in modules) + "]"

    return "\n".join([f'[modules."{r.id}"]', f'version = "{r.version}"', f'shape = "{r.shape}"',
                      f"impl_modules = {names(r.impl_modules)}", f"proof_modules = {names(r.proof_modules)}",
                      f'impl = "{r.impl}"', f'proof = "{r.proof}"', ""])


def project(at: Path, head: str, r: Request) -> None:
    """The project of a consumer with this one module."""
    at.mkdir()
    (at / "fvdep.toml").write_text(f"{head}\n{entry(r)}", encoding="utf-8")
    for name, data in r.files.items():
        (at / name).parent.mkdir(parents=True, exist_ok=True)
        (at / name).write_bytes(data)


def check(at: Path, env: dict[str, str], *form: str) -> subprocess.CompletedProcess[str]:
    """One run of `fvdep check`; without an end in time = an exit code of its own, never an exception: a refusal that
    this script already holds stands, the other steps go on."""
    argv = [str(FVDEP), "check", *form]
    try:
        return subprocess.run(argv, cwd=at, env=env, capture_output=True, text=True, timeout=WAIT, check=False)
    except subprocess.TimeoutExpired:
        return subprocess.CompletedProcess(argv, 124, "", f"steps: no end after {WAIT} s: fvdep {' '.join(argv[1:])}\n")


def judge(at: Path, r: Request, env: dict[str, str], retracted: bool, last: bool) -> Answer | None:
    """The verification profile + the lasting part of the receipt, or why there is none. A version that the library
    retracted fails the policy of a project for that reason alone: its proof still stands, as history. Kernels past
    their time limits say nothing about the proof (a loaded host runs them more than ten times slower): a refusal for
    this reason alone -> None, but in the `last` check, whose answer stands."""
    p = check(at, env, "--json")
    try:
        module = json.loads(p.stdout)["result"]["modules"][0]
        if not last and {reason["code"] for reason in module["reasons"]} == {"kernel_timeout"}:
            return None
        receipt = module["receipt"]
        wanted = (1, False, True) if retracted else (0, True, False)
        fine = (p.returncode, module["policy_met"], module["retracted"] is not None) == wanted
        if module["verdict"] != "proven" or receipt is None or not fine:
            why = "; ".join(reason["detail"] for reason in module["reasons"])
            text = check(at, env)  # the text output names the judge's own cause (`detail:`), the JSON does not
            return f"exit {p.returncode}, {module['verdict']} ({why}); another run says:\n{text.stdout}{text.stderr}"
        digests = {k: v for k, v in receipt["digests"].items() if k != "adapter"}
        if {k: receipt["request"][k] for k in r.asked} != r.asked or receipt["evidence"] != "proof" or \
                receipt["policy"] != "required" or r.sources.items() != {k: digests[k] for k in r.sources}.items():
            return f"a receipt for something else: {json.dumps(receipt)}"
        return receipt["verification_profile"], {"request": r.asked, "digests": digests}
    except (ValueError, KeyError, IndexError, TypeError) as error:
        return f"exit {p.returncode}, {error!r}\n{p.stdout}{p.stderr}"


def judged(chosen: list[Request], base: Path, head: str, env: dict[str, str], retracted: set[tuple[str, str]],
           jobs: int) -> list[Answer]:
    """One answer for each step, in their order, each in a project of its own: `jobs` checks at once; a step without
    an answer = asked again once that round is over, alone, at most AGAIN times: right after its first check the host
    is as loaded as it was."""
    def one(n: int, last: bool = False) -> Answer | None:
        r, at = chosen[n], base / f"p{n}"
        project(at, head, r)
        answer = judge(at, r, env, (r.id, r.version) in retracted, last)
        shutil.rmtree(at)
        print(f"AGAIN {r.key}: a kernel passed its time limit" if answer is None else
              f"FAIL {r.key}: {answer}" if isinstance(answer, str) else f"PROVEN {r.key}", flush=True)
        return answer

    with ThreadPoolExecutor(jobs) as pool:
        said = list(pool.map(one, range(len(chosen))))
    for n in range(len(chosen)):
        for left in reversed(range(AGAIN)):
            if said[n] is None:
                said[n] = one(n, last=left == 0)
    return [answer for answer in said if answer is not None]


def answers(target: str, spec: str, args: list[list[Any]], at: Path, env: dict[str, str]) -> list[dict[str, Any]]:
    """What the contract answers: `fvdep oracle` (docs/interface.md §8), a refusal without its text."""
    lines = "".join(json.dumps({"op": spec.rsplit(".", 1)[1], "args": a}) + "\n" for a in args)
    replies = [json.loads(line) for line in must([str(FVDEP), "oracle", target], at, env, lines).splitlines()]
    if len(replies) != len(args) or any(r.keys() not in ({"ok"}, {"err"}) for r in replies):
        raise SystemExit(f"steps: {target} answered {json.dumps(args)} with {json.dumps(replies)}")
    return [{"args": a, "answer": r["ok"]} if "ok" in r else {"args": a, "refused": True}
            for a, r in zip(args, replies, strict=True)]


def examples(one: series.Series, spec: dict[str, dict[str, Any]], at: Path, env: dict[str, str]) -> list[dict[str, Any]]:
    def args(row: dict[str, Any]) -> list[Any]:
        [form] = row.keys() - {"note"}
        given = row[form]
        if form == "versions":
            parser = f"semver.parse@{one.version}"
            return [r["answer"] for r in answers(parser, spec[parser]["spec"], [[t] for t in given], at, env)]
        if form == "args":
            return given
        if form == "utf16":
            units = given.encode("utf-16-le")
            return [[int.from_bytes(units[i:i + 2], "little") for i in range(0, len(units), 2)]]
        return [given.encode().hex() if form == "utf8" else given]

    rows = answers(one.key, spec[one.key]["spec"], [args(e) for e in one.examples], at, env)
    refuses = spec[one.key]["type"].rsplit("→ ", 1)[-1].startswith("Option ")
    if not any("answer" in r for r in rows) or refuses != any("refused" in r for r in rows):
        raise SystemExit(f"steps: {one.key}: an example that is accepted, + one that is refused where it can be")
    return rows


def rendered(member: str, rows: dict[str, Any], more: dict[str, Any]) -> str:
    return json.dumps({"schema": 1, **more, member: rows}, ensure_ascii=False, indent=1, sort_keys=True) + "\n"


def recorded(name: str) -> dict[str, Any]:
    where = RECORDS / f"{name}.json"
    return json.loads(where.read_text(encoding="utf-8")) if where.is_file() else {}


def differences(name: str, rows: dict[str, Any], old: dict[str, Any]) -> list[str]:
    def what(key: str) -> str:
        if key not in rows or key not in old:
            return "a row that this tree does not have" if key in old else "no row"
        if not isinstance(rows[key], dict):
            return "other rows"
        return "another " + ", ".join(f"{m}.{k}" for m, new in rows[key].items() for k in new
                                      if new[k] != old[key].get(m, {}).get(k))

    return [f"FAIL {name}.json {key}: {what(key)}" for key in sorted(old.keys() | rows.keys())
            if old.get(key) != rows.get(key)]


def main(argv: list[str]) -> int:
    write, only = argv[:1] == ["--write"], argv[1:]
    if argv and not write and (argv[0] != "--only" or not only):
        print("Usage: " + (__doc__ or "").split("Usage: ")[1], file=sys.stderr)
        return 2
    try:
        every = series.load(past=write or not only)
    except series.Bad as bad:
        print("\n".join(f"FAIL series: {line}" for line in str(bad).splitlines()))
        return 1
    steps = requests(every)
    chosen = [r for r in steps if not only or r.key in only]
    if len(chosen) != len(only or chosen):
        print(f"steps: no step {' or '.join(sorted(set(only) - {r.key for r in chosen}))}", file=sys.stderr)
        return 2
    old = recorded("proven")
    before = {k: row for k, row in old.get("steps", {}).items() if not only or k in only}
    if not write:  # a row for another request, or none, is a finding before a minute is spent on proofs
        wrong = differences("proven", {r.key: {"request": r.asked} for r in chosen},
                            {k: {"request": row.get("request")} for k, row in before.items()})
        if wrong:
            print("\n".join([*wrong, "steps: nothing judged: run bash tools/update-steps.sh"]))
            return 1
    must(["bash", "tools/pidns-check.sh"], series.ROOT)  # the checks run fvdep-step
    notices = json.loads((series.ROOT / "index.json").read_text(encoding="utf-8"))["notices"]
    retracted = {(n["id"], n["version"]) for n in notices}
    with tempfile.TemporaryDirectory(prefix="steps-") as tmp:
        base = Path(tmp)
        for name in ("library", "cache", "project"):
            (base / name).mkdir()
        library(base / "library")
        env = dict(os.environ, FVDEP_LIBRARY_URL=str(base / "library"), FVDEP_CACHE=str(base / "cache"))
        here = base / "project"
        must([str(FVDEP), "init"], here, env)
        head = (here / "fvdep.toml").read_text(encoding="utf-8")
        spec = contracts()
        mine = {f"{r.id}@{r.version}" for r in chosen} if write or not only else set()
        told = {s.key: examples(s, spec, here, env) for s in every if s.key in mine}
        said = judged(chosen, base, head, env, retracted, int(os.environ.get("FVDEP_STEPS_JOBS", "3")))
    proven = {r.key: a[1] for r, a in zip(chosen, said, strict=True) if not isinstance(a, str)}
    profiles = {a[0] for a in said if not isinstance(a, str)}
    if len(proven) != len(chosen) or len(profiles) != 1:
        return 1
    [profile] = profiles
    if write and only:  # beside the rows of the other steps
        if old.get("profile") != profile:
            print(f"steps: the other rows are made under {old.get('profile')}, this tree checks under {profile}: "
                  "write all of them")
            return 1
        proven = {r.key: old["steps"][r.key] for r in steps if r.key in old["steps"]} | proven
        kept = recorded("examples")["examples"]
        told = {s.key: kept[s.key] for s in every if s.key in kept} | told
    made = {"proven": rendered("steps", proven, {"profile": profile}), "examples": rendered("examples", told, {})}
    if write:
        RECORDS.mkdir(exist_ok=True)
        for name, text in made.items():
            (RECORDS / f"{name}.json").write_text(text, encoding="utf-8")
    else:
        wrong = differences("proven", proven, before)
        if old.get("profile") != profile:
            wrong.append(f"FAIL proven.json: made under {old.get('profile')}, this tree checks under {profile}")
        if not only:
            wrong += differences("examples", told, recorded("examples").get("examples", {}))
            wrong += [f"FAIL {name}.json: the same rows in another layout" for name, text in made.items()
                      if not wrong and (RECORDS / f"{name}.json").read_text(encoding="utf-8") != text]
        if wrong:
            print("\n".join([*wrong, "steps: run bash tools/update-steps.sh"]))
            return 1
    print(f"steps: {len(proven)} steps proven")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))

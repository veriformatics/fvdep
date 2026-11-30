"""U8-B3 (contract docs/contracts/U8-workflow.md C1-C8, C11, W1): `fvdep check` end to end.

MAIN's cases over the shipped CLI: the launch examples PROVEN (fn + abi), a subset, an absent id, a
barrier refusal that launches nothing after the parse step (+ its accepted control), R's proof
regressions (`tests/judge/r`) through the CLI. One library repository built from this tree (its
library paths, one commit = the pin) + one shared FVDEP_CACHE (the library fills once). Run on
vflab in the job's own PID namespace (`tests/workflow/suite.sh`).
"""

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = Path(__file__).resolve().parents[2]
BIN = Path(os.environ.get("FVDEP_BIN", ROOT / "tool/.lake/build/bin/fvdep"))
SKIP = {".scratch", ".git", "prototype", "tests", "tool", "examples"}
TRUST_PREFIX = "Trusted base: "


def run(argv: list[str], cwd: Path, env: dict[str, str], timeout: float = 1800) -> subprocess.CompletedProcess[str]:
    return subprocess.run(argv, cwd=cwd, env=env, text=True, capture_output=True, timeout=timeout, check=False)


def git(*args: str, cwd: Path) -> str:
    env = dict(os.environ, GIT_AUTHOR_NAME="w", GIT_AUTHOR_EMAIL="w@example.invalid",
               GIT_COMMITTER_NAME="w", GIT_COMMITTER_EMAIL="w@example.invalid")
    res = subprocess.run(["git", "-c", "core.hooksPath=/dev/null", *args], cwd=cwd, env=env, text=True,
                         capture_output=True, check=True)
    return res.stdout.strip()


def library(base: Path) -> tuple[Path, str]:
    """The tree's library paths as one commit (its hash = the pin)."""
    lib = base / "library"
    names = git("ls-files", "-z", "--cached", "--others", "--exclude-standard", cwd=ROOT).split("\0")
    for name in names:
        if not name or name.split("/", 1)[0] in SKIP:
            continue
        src = ROOT / name
        if not src.exists():
            continue
        dst = lib / name
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)
    git("init", "-q", "--initial-branch=main", cwd=lib)
    git("add", "-A", cwd=lib)
    git("commit", "-qm", "library", cwd=lib)
    return lib, git("rev-parse", "HEAD", cwd=lib)


def project(base: Path, name: str, pin: str, manifest: str = "fvdep.toml") -> Path:
    """examples/launch as a project: `manifest` as its fvdep.toml, pinned to `pin`."""
    proj = base / name
    shutil.copytree(ROOT / "examples/launch", proj)
    text = (proj / manifest).read_text()
    lines = [f'commit = "{pin}"' if line.startswith("commit = ") else line for line in text.splitlines()]
    (proj / "fvdep.toml").write_text("\n".join(lines) + "\n")
    (proj / "fvdep-abi.toml").unlink()
    return proj


def snapshot(proj: Path) -> dict[str, bytes]:
    return {str(p.relative_to(proj)): p.read_bytes() for p in sorted(proj.rglob("*")) if p.is_file()}


def bwrap_logger(base: Path, name: str) -> tuple[dict[str, str], Path]:
    """A PATH whose `bwrap` logs each launch's argv (one line) + runs the real one."""
    real = shutil.which("bwrap")
    assert real, "bwrap is not on PATH"
    shim = base / f"shim-{name}"
    shim.mkdir()
    log = base / f"bwrap-{name}.log"
    (shim / "bwrap").write_text(f'#!/bin/sh\nprintf "%s\\n" "$*" >> "{log}"\nexec "{real}" "$@"\n')
    (shim / "bwrap").chmod(0o755)
    return {"PATH": f"{shim}{os.pathsep}{os.environ['PATH']}"}, log


class Ctx:
    def __init__(self, base: Path, lib: Path, pin: str):
        self.base, self.lib, self.pin = base, lib, pin
        self.env = dict(os.environ, FVDEP_LIBRARY_URL=str(lib), FVDEP_CACHE=str(base / "cache"))

    def check(self, proj: Path, *args: str, env: dict[str, str] | None = None) -> subprocess.CompletedProcess[str]:
        return run([str(BIN), "check", *args], proj, self.env | (env or {}))


def blocks(out: str) -> list[str]:
    return [line for line in out.splitlines() if not line.startswith(("  ", TRUST_PREFIX, "Status as of"))]


def launch(ctx: Ctx, manifest: str, impls: list[str]) -> None:
    proj = project(ctx.base, f"launch-{manifest}", ctx.pin, manifest)
    before = snapshot(proj)
    res = ctx.check(proj)
    assert res.returncode == 0, (res.returncode, res.stdout, res.stderr)
    assert blocks(res.stdout) == [f"PROVEN {i}" for i in impls], res.stdout
    lines = res.stdout.splitlines()
    assert lines[-2].startswith(TRUST_PREFIX) and "workflow-io" in lines[-2], lines[-2:]
    assert lines[-1] == f"Status as of library commit {ctx.pin} (never fetched)", lines[-1]
    assert snapshot(proj) == before, "check changed the project"


FN = ["base64.decode@1.0.0 Launch.Base64.decode", "base64.decode_url@1.0.0 Launch.Base64.decodeUrl",
      "base64.encode@1.0.0 Launch.Base64.encode", "base64.encode_url@1.0.0 Launch.Base64.encodeUrl",
      "semver.compare@1.0.0 Launch.Semver.compare", "semver.parse@1.0.0 Launch.Semver.parse"]
ABI = ["base64.decode@1.0.0 Launch.Base64Abi.decode", "base64.decode_url@1.0.0 Launch.Base64Abi.decodeUrl",
       "base64.encode@1.0.0 Launch.Base64Abi.encode", "base64.encode_url@1.0.0 Launch.Base64Abi.encodeUrl"]


def case_fn(ctx: Ctx) -> None:
    launch(ctx, "fvdep.toml", FN)


def case_abi(ctx: Ctx) -> None:
    launch(ctx, "fvdep-abi.toml", ABI)


def case_subset(ctx: Ctx) -> None:
    proj = project(ctx.base, "subset", ctx.pin)
    res = ctx.check(proj, "semver.parse", "base64.decode", "semver.parse")
    assert res.returncode == 0, (res.returncode, res.stderr)
    assert blocks(res.stdout) == [f"PROVEN {FN[0]}", f"PROVEN {FN[5]}"], res.stdout


def case_absent(ctx: Ctx) -> None:
    proj = project(ctx.base, "absent", ctx.pin)
    res = ctx.check(proj, "base64.nosuch")
    assert res.returncode == 2 and res.stdout == "", (res.returncode, res.stdout)
    assert res.stderr == "base64.nosuch is not a module of fvdep.toml\n", res.stderr


def one_module(ctx: Ctx, name: str, module: str) -> Path:
    """A project holding `module` alone (examples/launch's entry)."""
    proj = project(ctx.base, name, ctx.pin)
    text = (proj / "fvdep.toml").read_text()
    head, *entries = text.split("\n[modules.")
    keep = [e for e in entries if e.startswith(f'"{module}"]')]
    (proj / "fvdep.toml").write_text(head + "".join("\n[modules." + e for e in keep))
    return proj


def launches(log: Path) -> list[str]:
    return [line for line in log.read_text().splitlines() if line != "--version"] if log.exists() else []


def case_barrier(ctx: Ctx) -> None:
    """C4: a refused implementation = NOT PROVEN + no launch after the parse step (fresh cache)."""
    proj = one_module(ctx, "barrier", "base64.encode")
    impl = proj / "Launch/Base64.lean"
    lines = impl.read_text().splitlines()
    impl.write_text("\n".join(lines + ["unsafe def leak : Nat := 0"]) + "\n")
    path, log = bwrap_logger(ctx.base, "barrier")
    env = {**path, "FVDEP_CACHE": str(ctx.base / "cache-barrier")}
    res = ctx.check(proj, env=env)
    assert res.returncode == 1, (res.returncode, res.stdout, res.stderr)
    first = res.stdout.splitlines()[0]
    want = f"NOT PROVEN base64.encode@1.0.0: implementation uses unsafe (Launch/Base64.lean:{len(lines) + 1})"
    assert first == want, first
    seen = launches(log)
    assert len(seen) == 1 and "/fvdep/step/fvdep-parse" in seen[0], seen
    # Control: the honest module on the same setup launches its fills + phases after the parse step.
    proj2 = one_module(ctx, "barrier-control", "base64.encode")
    path2, log2 = bwrap_logger(ctx.base, "barrier-control")
    res2 = ctx.check(proj2, env={**path2, "FVDEP_CACHE": str(ctx.base / "cache-barrier-control")})
    assert res2.returncode == 0, (res2.returncode, res2.stderr)
    later = launches(log2)
    assert len(later) > 1 and "/fvdep/step/fvdep-parse" in later[0], later[:2]


def regression(ctx: Ctx, name: str, proof: str, first: str, detail: str | None) -> None:
    """R (contract U7 R) through the CLI: launch's base64.encode with `tests/judge/r`'s proof."""
    proj = one_module(ctx, name, "base64.encode")
    (proj / "R").mkdir()
    shutil.copy2(ROOT / f"tests/judge/r/{proof}.lean", proj / "R" / f"{proof}.lean")
    text = (proj / "fvdep.toml").read_text()
    text = text.replace('proof_modules = ["Launch.Proof.Base64"]', f'proof_modules = ["R.{proof}"]')
    text = text.replace('proof = "Launch.Proof.Base64.encode_eq"', f'proof = "R.{proof}.encode_eq"')
    (proj / "fvdep.toml").write_text(text)
    res = ctx.check(proj)
    assert res.returncode == 1, (res.returncode, res.stdout, res.stderr)
    lines = res.stdout.splitlines()
    assert lines[0] == first, lines
    if detail is not None:
        assert detail in lines, lines


def case_sorry(ctx: Ctx) -> None:
    regression(ctx, "sorry", "Sorry", "NOT PROVEN base64.encode@1.0.0: the proof depends on axiom «sorryAx»",
               "  detail: «sorryAx»")


def case_forged(ctx: Ctx) -> None:
    regression(ctx, "forged", "Forged", "NOT PROVEN base64.encode@1.0.0: kernel lean rejected the proof", None)


CASES = {"W.fn": case_fn, "W.abi": case_abi, "W.subset": case_subset, "W.absent": case_absent,
         "W.barrier": case_barrier, "W.sorry": case_sorry, "W.forged": case_forged}


def main() -> int:
    only = os.environ.get("FVDEP_WORKFLOW_MAIN", "")
    names = [n for n in CASES if n.startswith(only)]
    jobs = int(os.environ.get("FVDEP_WORKFLOW_JOBS", "2"))
    with tempfile.TemporaryDirectory(prefix="fvdep-workflow-") as tmp:
        base = Path(tmp)
        lib, pin = library(base)
        ctx = Ctx(base, lib, pin)

        def one(name: str) -> tuple[str, str | None]:
            try:
                CASES[name](ctx)
                return name, None
            except Exception as exc:  # noqa: BLE001 - a case's failure is its verdict line
                return name, f"{type(exc).__name__}: {exc}"

        with ThreadPoolExecutor(jobs) as pool:
            results = list(pool.map(one, names))
    fails = 0
    for name, err in results:
        print(f"PASS {name}" if err is None else f"FAIL {name}: {err}")
        fails += err is not None
    print(f"workflow: {len(results) - fails} passed, {fails} failed")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())

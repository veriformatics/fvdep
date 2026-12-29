"""U8-B3 + B4b + C + D3 + E (contract docs/contracts/U8-workflow.md C1-C11, K, S, R3, R4, J1, J2, W1): the workflow end to end.

MAIN's cases over the shipped CLI: the launch examples PROVEN (fn + abi), a subset, an absent id, a
barrier refusal that launches nothing after the parse step (+ its accepted control), R's proof
regressions (`tests/judge/r`) through the CLI, `--json`'s envelope (a PROVEN module: J2's fields,
never the layout check's internal fallback; a usage stop), the adapter step's own fault (C10: `sandbox_setup`). One
library repository built from this tree (its
library paths, one commit = the pin) + one shared FVDEP_CACHE (the library fills once). Run on
vflab in the job's own PID namespace (`tests/workflow/suite.sh`).
"""

import calendar
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import tomllib
from concurrent.futures import ThreadPoolExecutor

ROOT = Path(__file__).resolve().parents[2]
BIN = Path(os.environ.get("FVDEP_BIN", ROOT / "tool/.lake/build/bin/fvdep"))
DEV = ROOT / "tool/.lake/build/bin/fvdep-dev"
SKIP = {".scratch", ".git", "tests", "tool", "examples"}
TRUST_PREFIX = "Trusted base: "


def run(argv: list[str], cwd: Path, env: dict[str, str], timeout: float = 1800) -> subprocess.CompletedProcess[str]:
    return subprocess.run(argv, cwd=cwd, env=env, text=True, capture_output=True, timeout=timeout, check=False)


def git(*args: str, cwd: Path) -> str:
    env = dict(os.environ, GIT_AUTHOR_NAME="w", GIT_AUTHOR_EMAIL="w@example.invalid",
               GIT_COMMITTER_NAME="w", GIT_COMMITTER_EMAIL="w@example.invalid")
    res = subprocess.run(["git", "-c", "core.hooksPath=/dev/null", "-c", "maintenance.auto=false", *args], cwd=cwd, env=env, text=True,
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


def executable(path: Path, text: str) -> None:
    """A program a case runs: a child writes it (ETXTBSY otherwise: `.claude/rules/tests.md`)."""
    subprocess.run(["tee", str(path)], input=text.encode(), stdout=subprocess.DEVNULL, check=True)
    path.chmod(0o755)


def bwrap_logger(base: Path, name: str) -> tuple[dict[str, str], Path]:
    """A PATH whose `bwrap` logs each launch's argv (one line) + runs the real one."""
    real = shutil.which("bwrap")
    assert real, "bwrap is not on PATH"
    shim = base / f"shim-{name}"
    shim.mkdir()
    log = base / f"bwrap-{name}.log"
    executable(shim / "bwrap", f'#!/bin/sh\nprintf "%s\\n" "$*" >> "{log}"\nexec "{real}" "$@"\n')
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


def envelope(res: subprocess.CompletedProcess[str], code: int) -> dict:
    """J1: exactly one canonical envelope line on stdout (keys sorted + unique at every level)."""
    def unique(pairs: list[tuple[str, object]]) -> dict:
        keys = [k for k, _ in pairs]
        assert keys == sorted(set(keys)), keys
        return dict(pairs)
    assert res.returncode == code, (res.returncode, res.stdout, res.stderr)
    assert res.stdout.endswith("\n") and res.stdout.count("\n") == 1, res.stdout
    doc = json.loads(res.stdout, object_pairs_hook=unique)
    assert json.dumps(doc, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n" == res.stdout
    assert doc["schema"] == 1 and doc["command"] == "check" and doc["exit"] == code, doc
    return doc


def case_json_proven(ctx: Ctx) -> None:
    proj = one_module(ctx, "json-proven", "base64.encode")
    before = snapshot(proj)
    res = ctx.check(proj, "--json")
    doc = envelope(res, 0)
    assert res.stderr == "", res.stderr
    assert doc["error"] is None, doc["error"]
    assert doc["result"]["library"] is None and doc["result"]["wrote"] == [], doc["result"]
    assert doc["status"] == {"commit": ctx.pin, "fetch_error": None, "fetched": None}, doc["status"]
    assert "workflow-io" in doc["trusted"], doc["trusted"]
    [m] = doc["result"]["modules"]
    want = {"evidence": "proof", "impl": "Launch.Base64.encode", "lock": None, "module": "base64.encode",
            "policy_met": True, "reasons": [], "retracted": None, "verdict": "proven", "version": "1.0.0"}
    assert {k: v for k, v in m.items() if k != "receipt"} == want, m
    r = m["receipt"]
    assert r["evidence"] == "proof" and r["library"] == ctx.pin and r["policy"] == "required", r
    assert r["request"] == {"adapter": None, "impl": "Launch.Base64.encode", "module": "base64.encode",
                            "proof": "Launch.Proof.Base64.encode_eq", "shape": "fn", "version": "1.0.0"}, r
    digests = r["digests"]
    assert digests["adapter"] is None and all(len(digests[k]) == 64 for k in digests if k != "adapter"), r
    assert snapshot(proj) == before, "check changed the project"


def case_json_absent(ctx: Ctx) -> None:
    proj = project(ctx.base, "json-absent", ctx.pin)
    res = ctx.check(proj, "base64.nosuch", "--json")
    doc = envelope(res, 2)
    assert res.stderr == "base64.nosuch is not a module of fvdep.toml\n", res.stderr
    assert doc["error"] == {"code": "usage", "detail": "base64.nosuch is not a module of fvdep.toml"}, doc
    assert doc["result"] == {"library": None, "modules": [], "wrote": []}, doc
    assert doc["status"]["commit"] is None and doc["trusted"] == [], doc


def case_lock_commit(ctx: Ctx) -> None:
    """K1 + K2 + C8: a one-module project locks (canonical bytes, the receipt `check` derives, the writer lock
    left empty); `check` then reads the lock as current, and as out of date once a source changes."""
    proj = one_module(ctx, "lock-commit", "base64.encode")
    started = int(time.time())
    res = run([str(BIN), "lock"], proj, ctx.env)
    assert res.returncode == 0, (res.returncode, res.stdout, res.stderr)
    lines = res.stdout.splitlines()
    assert blocks(res.stdout) == ["PROVEN base64.encode@1.0.0 Launch.Base64.encode", "Wrote fvdep.lock (1 modules)"], res.stdout
    assert lines[-1] == "Wrote fvdep.lock (1 modules)" and not any(x.startswith("  fvdep.lock:") for x in lines), lines
    raw = (proj / "fvdep.lock").read_bytes()
    lock = json.loads(raw)
    assert json.dumps(lock, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode() == raw, "not canonical"
    assert lock["schema"] == 1 and lock["library"] == ctx.pin and len(lock["modules"]) == 1, lock
    # The receipt's check time = the clock read at the decision (UTC, within this run).
    checked = calendar.timegm(time.strptime(lock["modules"][0]["checked"], "%Y-%m-%dT%H:%M:%SZ"))
    assert started - 2 <= checked <= int(time.time()) + 2, (lock["modules"][0]["checked"], started)
    guard = proj / ".fvdep-writer.lock"
    assert guard.is_file() and not guard.is_symlink() and guard.read_bytes() == b"", "the writer lock is not an empty file"
    doc = json.loads(ctx.check(proj, "--json").stdout)
    [m] = doc["result"]["modules"]
    assert m["lock"] == "current", m
    fresh, entry = dict(m["receipt"]), dict(lock["modules"][0])
    fresh.pop("checked")
    entry.pop("checked")
    assert fresh == entry, (fresh, entry)
    assert "  fvdep.lock: current" in ctx.check(proj).stdout.splitlines()
    impl = proj / "Launch/Base64.lean"
    impl.write_text(impl.read_text() + "\n-- touched\n")
    stale = ctx.check(proj)
    assert stale.returncode == 0, (stale.returncode, stale.stdout, stale.stderr)
    assert any(x.startswith("  fvdep.lock: out of date (the implementation sources") for x in stale.stdout.splitlines()), stale.stdout
    assert (proj / "fvdep.lock").read_bytes() == raw, "check changed the lock"


def case_lock_guard(ctx: Ctx) -> None:
    """K1: a node at the writer lock's path that is no regular file is refused by its kind, before any open — a
    link is never followed (its referent stays absent), a directory is no regular file; exit 2, that line alone,
    nothing read (the planted fvdep.lock would stop the preflight), nothing written."""
    for kind in ("link", "dir"):
        proj = ctx.base / f"lock-guard-{kind}"
        proj.mkdir()
        (proj / "fvdep.toml").write_text(f'schema = 1\n\n[library]\ncommit = "{ctx.pin}"\n')
        (proj / "fvdep.lock").write_bytes(b"not a lock: the preflight would refuse it")
        guard = proj / ".fvdep-writer.lock"
        referent = ctx.base / f"referent-{kind}"
        if kind == "link":
            guard.symlink_to(referent)
            want = "/.fvdep-writer.lock is a link (never followed)"
        else:
            guard.mkdir()
            want = "/.fvdep-writer.lock is not a regular file"
        before = snapshot(proj)
        res = run([str(BIN), "lock"], proj, ctx.env)
        lines = res.stderr.splitlines()
        assert res.returncode == 2 and res.stdout == "" and len(lines) == 1, (res.returncode, res.stdout, res.stderr)
        assert lines[0].startswith("infra io: ") and lines[0].endswith(want) and proj.name in lines[0], lines
        assert snapshot(proj) == before and not referent.exists(), "the refusal touched the project or the referent"
        assert guard.is_symlink() if kind == "link" else guard.is_dir(), "the node at the lock path changed"


def case_status(ctx: Ctx) -> None:
    """S1 + S2 + J2: `status` judges the lock's receipts without a rebuild — no lock: `no lock entry`; after
    `lock`: DELIVERED + the trusted base with `lock-receipts` (`--json`: delivered, no reason); a changed
    implementation: stale; an older verification profile: its reason before any source read (the
    implementation deleted, still that reason); a manifest the lock disagrees with: the disagreement first."""
    proj = one_module(ctx, "status", "base64.encode")
    ref = "base64.encode@1.0.0"
    status_line = f"Status as of library commit {ctx.pin} (never fetched)"

    def st(*args: str) -> subprocess.CompletedProcess[str]:
        return run([str(BIN), "status", *args], proj, ctx.env)

    none = st()
    assert none.returncode == 1, (none.returncode, none.stdout, none.stderr)
    assert none.stdout.splitlines() == [f"NOT DELIVERED {ref}: no lock entry", status_line], none.stdout
    res = run([str(BIN), "lock"], proj, ctx.env)
    assert res.returncode == 0, (res.returncode, res.stdout, res.stderr)
    ok = st()
    lines = ok.stdout.splitlines()
    assert ok.returncode == 0, (ok.returncode, ok.stdout, ok.stderr)
    assert lines[0] == f"DELIVERED {ref} Launch.Base64.encode" and lines[-1] == status_line, lines
    trust = [x for x in lines if x.startswith(TRUST_PREFIX)]
    assert len(trust) == 1 and trust[0].endswith(", lock-receipts"), trust
    doc = json.loads(st("--json").stdout)
    assert doc["exit"] == 0 and doc["error"] is None and doc["result"]["disagreement"] is None, doc
    assert doc["result"]["modules"] == [{"delivered": True, "impl": "Launch.Base64.encode",
                                          "module": "base64.encode", "reason": None, "version": "1.0.0"}], doc
    assert doc["trusted"][-1] == "lock-receipts" and doc["status"]["commit"] == ctx.pin, doc
    impl = proj / "Launch/Base64.lean"
    original = impl.read_text()
    impl.write_text(original + "\n-- touched\n")
    stale = st()
    assert stale.returncode == 1, (stale.returncode, stale.stdout, stale.stderr)
    assert stale.stdout.splitlines()[0] == f"NOT DELIVERED {ref}: lock entry is stale (the implementation sources)", stale.stdout
    sj = json.loads(st("--json").stdout)
    assert sj["result"]["modules"][0]["reason"]["code"] == "stale_receipt" and sj["trusted"] == [], sj
    impl.write_text(original)
    lock_path = proj / "fvdep.lock"
    raw = lock_path.read_bytes()
    lock = json.loads(raw)
    lock["modules"][0]["verification_profile"] = "fvdep/verification/0"
    lock_path.write_text(json.dumps(lock, sort_keys=True, separators=(",", ":")) + "\n")
    impl.unlink()  # P6 reads the older profile before any source: a missing source changes nothing
    older = st()
    assert older.returncode == 1, (older.returncode, older.stdout, older.stderr)
    want = f"NOT DELIVERED {ref}: the proof was checked under an older verification profile"
    assert older.stdout.splitlines()[0] == want, older.stdout
    impl.write_text(original)
    lock_path.write_bytes(raw)
    again = st()
    assert again.returncode == 0 and again.stdout.splitlines()[0] == f"DELIVERED {ref} Launch.Base64.encode", again.stdout
    manifest = proj / "fvdep.toml"
    text = manifest.read_text()
    assert '"Launch.Base64.encode"' in text, text
    manifest.write_text(text.replace('"Launch.Base64.encode"', '"Launch.Base64.encode2"'))
    dis = st()
    assert dis.returncode == 1, (dis.returncode, dis.stdout, dis.stderr)
    assert dis.stdout.splitlines()[0] == (f"NOT DELIVERED {ref}: fvdep.lock and fvdep.toml disagree "
                                          "(the declaration of base64.encode changed)"), dis.stdout
    assert lock_path.read_bytes() == raw, "status changed the lock"


SHOW_ENCODE = ["base64.encode@1.0.0",
               "spec: Fvdep.Base64.Encode.V1_0_0.encode : List UInt8 → List Char",
               "abi: Fvdep.Abi.V1_0_0.encoder : (List UInt8 → List Char) → ByteArray → ByteArray",
               "versions: 1.0.0, 1.1.0", "obligation bits: proven", "obligation length: proven"]
SHOW_COMPARE = ["semver.compare@1.1.0",
                "spec: Fvdep.Semver.Compare.V1_1_0.compare : Fvdep.Semver.Version.V1_0_0.Version → "
                "Fvdep.Semver.Version.V1_0_0.Version → Ordering",
                "versions: 1.0.0, 1.1.0", "obligation oneResult: proven",
                "compat: equals 1.0.0 (proven)"]


def case_show(ctx: Ctx) -> None:
    """R1 + R3: `show` = the spec + its type (docs/library.md's launch table + ABI shapes), the ABI shape when
    present, the versions + each obligation's status (index.json; Decisions U4's obligation order); outside a
    project the source's head, inside one its pin (one commit here); no `@<ver>` = the latest; an absent
    version = exit 2 + R3's line alone; the project untouched."""
    outside = ctx.base / "show-outside"
    outside.mkdir()
    res = run([str(BIN), "show", "base64.encode@1.0.0"], outside, ctx.env)
    assert res.returncode == 0 and res.stderr == "", (res.returncode, res.stdout, res.stderr)
    assert res.stdout.splitlines() == SHOW_ENCODE and res.stdout.endswith("\n"), res.stdout
    proj = one_module(ctx, "show", "base64.encode")
    before = snapshot(proj)
    res = run([str(BIN), "show", "semver.compare"], proj, ctx.env)
    assert res.returncode == 0 and res.stderr == "", (res.returncode, res.stdout, res.stderr)
    assert res.stdout.splitlines() == SHOW_COMPARE, res.stdout
    res = run([str(BIN), "show", "base64.encode@9.9.9"], proj, ctx.env)
    assert res.returncode == 2 and res.stdout == "", (res.returncode, res.stdout, res.stderr)
    assert res.stderr == f"base64.encode@9.9.9 is no operation of library commit {ctx.pin}\n", res.stderr
    assert snapshot(proj) == before, "show changed the project"


EXAMPLES = ROOT / "examples/launch/Launch"
LABEL = re.compile(r"^Shape (fn|abi) \(.*\): (Proof\.lean|fvdep\.toml)$")


def brief_blocks(out: str) -> dict[tuple[str, str], list[str]]:
    """brief's labelled blocks: (shape, file) → its lines up to the next label (trailing blanks dropped)."""
    found: dict[tuple[str, str], list[str]] = {}
    cur = None
    for line in out.splitlines():
        m = LABEL.match(line)
        if m:
            cur = (m.group(1), m.group(2))
            found[cur] = []
        elif cur is not None:
            found[cur].append(line)
    for lines in found.values():
        while lines and lines[-1] == "":
            lines.pop()
    return found


def proof_file(template: list[str], example: str, proof: str) -> str:
    """brief's Proof.lean template, its sorry replaced by `proof`, after the example's proof module (its
    imports merged with the template's; the template's theorem last)."""
    imports = [x for x in template if x.startswith("import ")]
    body = example.splitlines()
    for x in body:
        if x.startswith("import ") and x not in imports:
            imports.append(x)
    rest = [x for x in body if not x.startswith("import ")]
    theorem = template[template.index(next(x for x in template if x.startswith("theorem "))):]
    assert theorem[-1] == "  sorry", theorem
    return "\n".join(imports + rest + [""] + theorem[:-1] + [f"  {proof}"]) + "\n"


def brief_trip(ctx: Ctx, name: str, op: str, shape: str, impl: str, example: str, proof: str) -> None:
    """R4's round trip: fvdep init, then brief's template + entry for `shape` + an implementation →
    fvdep check PROVEN (the template's statement = the judge's)."""
    proj = ctx.base / f"brief-{name}"
    proj.mkdir()
    res = run([str(BIN), "init"], proj, ctx.env)
    assert res.returncode == 0, (res.returncode, res.stdout, res.stderr)
    res = run([str(BIN), "brief", f"{op}@1.0.0"], proj, ctx.env)
    assert res.returncode == 0 and res.stderr == "", (res.returncode, res.stdout, res.stderr)
    found = brief_blocks(res.stdout)
    assert ("fn", "Proof.lean") in found and ("fn", "fvdep.toml") in found, sorted(found)
    assert (("abi", "Proof.lean") in found) == (op.startswith("base64.")), sorted(found)
    (proj / "Impl.lean").write_text(impl)
    (proj / "Proof.lean").write_text(proof_file(found[(shape, "Proof.lean")], example, proof))
    with (proj / "fvdep.toml").open("a") as f:
        f.write("\n" + "\n".join(found[(shape, "fvdep.toml")]) + "\n")
    res = ctx.check(proj, op)
    assert res.returncode == 0, (res.returncode, res.stdout, res.stderr)
    name_ = found[(shape, "fvdep.toml")][-2].split('"')[1]
    assert blocks(res.stdout) == [f"PROVEN {op}@1.0.0 {name_}"], res.stdout


def case_brief(ctx: Ctx) -> None:
    """R4 end to end: semver.compare (no ABI shape: fn alone) + base64.encode in shape abi, each from
    brief's own template + entry, proved with examples/launch's proofs over a renamed implementation; without a
    version = the latest one's (U14 C3)."""
    latest, named = (run([str(BIN), "brief", target], ctx.base, ctx.env) for target in ("semver.compare", "semver.compare@1.1.0"))
    assert latest.returncode == 0 and "Fvdep.Semver.Compare.V1_1_0.compare" in latest.stdout, (latest.stdout, latest.stderr)
    assert latest.stdout == named.stdout, (latest.stdout, named.stdout)
    sem = (EXAMPLES / "Semver.lean").read_text().replace("Launch.Semver", "Impl")
    sem_proof = (EXAMPLES / "Proof/Semver.lean").read_text().replace("Launch.Semver", "Impl")
    brief_trip(ctx, "semver", "semver.compare", "fn", sem, sem_proof, "exact Launch.Proof.Semver.compare_eq")
    b64 = (EXAMPLES / "Base64.lean").read_text()
    b64 = b64.replace("namespace Launch.Base64", "namespace Impl.Core").replace("end Launch.Base64", "end Impl.Core")
    b64 = ("import Fvdep.Abi.V1_0_0\n" + b64.replace("Launch.Base64.", "Impl.Core.") +
           "\ndef Impl.encode : ByteArray → ByteArray := Fvdep.Abi.V1_0_0.encoder Impl.Core.encode\n")
    b64_proof = (EXAMPLES / "Proof/Base64.lean").read_text().replace("import Launch.Base64\n", "import Impl\n")
    b64_proof = b64_proof.replace("Launch.Base64.", "Impl.Core.")
    brief_trip(ctx, "abi", "base64.encode", "abi", b64, b64_proof,
               "simp only [Impl.encode, Launch.Proof.Base64.encode_eq]")


def guide_blocks(guide: str) -> dict[str, list[str]]:
    """A guide's fenced blocks by language, in order (a list item's indent stripped)."""
    found: dict[str, list[str]] = {}
    text = (ROOT / "docs" / guide).read_text()
    for m in re.finditer(r"^( *)~~~(\w+)\n(.*?)^\1~~~$".replace("~", chr(96)), text, re.M | re.S):
        pad = m.group(1)
        lines = [x.removeprefix(pad) for x in m.group(3).splitlines()]
        found.setdefault(m.group(2), []).append("\n".join(lines) + "\n")
    return found


def case_guide(ctx: Ctx) -> None:
    """The guide for implementers as a reader follows it: its first program + proof + entry PROVEN; its second one,
    whose proof is of the contract's statement alone (U14 C4: `oneResult` turns it into the equation), PROVEN; the
    program that it takes over from steps/ (tests/page/data.py: its files + entry = the ones the page gives), PROVEN;
    then its Python adapter + entry = MISMATCH, exit 1 (the text beside each says so)."""
    found = guide_blocks("implementing.md")
    encode, escape, parse, adapter = (next(x for x in found["toml"] if f'[modules."{op}"]' in x)
                                      for op in ("base64.encode", "regexp.escape", "semver.parse", "base64.decode"))
    [copy] = found["sh"]
    proj = ctx.base / "my-project"  # the name in the guide's command
    proj.mkdir()
    res = run(["bash", "-euo", "pipefail", "-c", copy], ROOT / "steps", ctx.env | {"HOME": str(ctx.base)})
    assert res.returncode == 0, (res.returncode, res.stdout, res.stderr)
    res = run([str(BIN), "init"], proj, ctx.env)
    assert res.returncode == 0, (res.returncode, res.stdout, res.stderr)
    for name, text in zip(("Impl", "Proof", "Escape", "EscapeProof"), found["lean"], strict=True):
        (proj / f"{name}.lean").write_text(text)
    (proj / "decode.py").write_text(found["python"][0])
    with (proj / "fvdep.toml").open("a") as f:
        f.write("\n" + encode + "\n" + escape + "\n" + parse + "\n" + adapter)
    res = ctx.check(proj, "base64.encode", "regexp.escape", "semver.parse")
    assert res.returncode == 0, (res.returncode, res.stdout, res.stderr)
    assert blocks(res.stdout) == ["PROVEN base64.encode@1.1.0 Impl.encode", "PROVEN regexp.escape@1.1.0 Escape.escape",
                                  "PROVEN semver.parse@1.1.0 Steps.Semver.Parse.Fused.parse"], res.stdout
    res = ctx.check(proj, "base64.decode")
    assert res.returncode == 1, (res.returncode, res.stdout, res.stderr)
    assert res.stdout.startswith("MISMATCH base64.decode@1.1.0 "), res.stdout


def case_upgrade_form(ctx: Ctx) -> None:
    """U14 C1 + C2: a project at 1.0.0 (semver.compare in shape fn, base64.encode in shape abi) → `outdated` names 1.1.0
    with the same behaviour proven; `upgrade` proves both at 1.1.0 from the proofs of 1.0.0: the sources keep their
    bytes, the manifest + the lock take the new version, `status` = delivered."""
    proj = project(ctx.base, "upgrade-form", ctx.pin)
    kept = {}
    for manifest, module in (("fvdep.toml", "semver.compare"), ("fvdep-abi.toml", "base64.encode")):
        head, *entries = (ROOT / "examples/launch" / manifest).read_text().split("\n[modules.")
        kept[module] = next(e for e in entries if e.startswith(f'"{module}"]'))
    pinned = (proj / "fvdep.toml").read_text().split("\n[modules.")[0]
    (proj / "fvdep.toml").write_text(pinned + "".join("\n[modules." + e for e in kept.values()))
    sources = {k: v for k, v in snapshot(proj).items() if k.endswith(".lean")}
    res = run([str(BIN), "outdated"], proj, ctx.env)
    assert res.returncode == 0, (res.returncode, res.stdout, res.stderr)
    assert res.stdout.splitlines()[:2] == [f"{m}  1.0.0 → 1.1.0  same behaviour (proven)" for m in sorted(kept)], res.stdout
    res = run([str(BIN), "upgrade", *kept], proj, ctx.env)
    assert res.returncode == 0, (res.returncode, res.stdout, res.stderr)
    proven = ["PROVEN base64.encode@1.1.0 Launch.Base64Abi.encode", "PROVEN semver.compare@1.1.0 Launch.Semver.compare"]
    assert blocks(res.stdout)[:2] == proven, res.stdout
    assert {k: v for k, v in snapshot(proj).items() if k.endswith(".lean")} == sources, "upgrade changed a source"
    modules_ = tomllib.loads((proj / "fvdep.toml").read_text())["modules"]
    assert {m: (e["version"], e["proof_for"]) for m, e in modules_.items()} == {m: ("1.1.0", "1.0.0") for m in kept}, modules_
    res = run([str(BIN), "status"], proj, ctx.env)
    assert res.returncode == 0, (res.returncode, res.stdout, res.stderr)
    assert blocks(res.stdout) == [p.replace("PROVEN", "DELIVERED") for p in proven], res.stdout


def case_adopt(ctx: Ctx) -> None:
    """The guide for a repository's own checks as a reader follows it: the recorded list of covered
    dependencies holds until one moves to a version without a profile (`diff` → 1); a copied
    specification holds until its bytes change; a retracted version → 1. The commands that fetch +
    build fvdep itself are read by the shell alone; `check`, `outdated` = the other cases'."""
    get, record, show, compare, *_, copy, verify, notices = guide_blocks("adopting.md")["sh"]
    env = ctx.env | {"PATH": f"{BIN.parent}{os.pathsep}{os.environ['PATH']}"}
    proj = ctx.base / "adopt"
    proj.mkdir()

    def sh(block: str, want: int, *flags: str) -> str:
        res = run(["bash", "-euo", "pipefail", *flags, "-c", block], proj, env)
        assert res.returncode == want, (block, res.returncode, res.stdout, res.stderr)
        return res.stdout

    def locked(version: str) -> None:
        name = "node_modules/base64-js"
        (proj / "package-lock.json").write_text(json.dumps({
            "name": "adopt", "version": "1.0.0", "lockfileVersion": 3, "requires": True,
            "packages": {"": {"name": "adopt", "version": "1.0.0", "dependencies": {"base64-js": version}},
                         name: {"version": version,
                                "resolved": f"https://registry.npmjs.org/base64-js/-/base64-js-{version}.tgz"}}}))

    sh(get, 0, "-n")
    locked("1.5.1")
    sh(record, 0)
    covered = (proj / "fvdep-covered.txt").read_text()
    assert re.fullmatch(r"npm:base64-js@1\.5\.1 conditional \d/\d\n", covered), covered
    assert "npm:base64-js@1.5.1" in sh(show, 0)
    assert sh(compare, 0) == ""
    locked("1.5.0")
    assert "-npm:base64-js@1.5.1 " in sh(compare, 1)

    for name in ("Encode", "Rfc4648"):
        (proj / "Fvdep/Base64" / name).mkdir(parents=True)
        shutil.copy2(ctx.lib / f"Fvdep/Base64/{name}/V1_0_0.lean", proj / f"Fvdep/Base64/{name}")
    sh(copy, 0)
    sh(verify, 0)
    with (proj / "Fvdep/Base64/Encode/V1_0_0.lean").open("a") as f:
        f.write("\n")
    sh(verify, 1)

    url = "https://raw.githubusercontent.com/veriformatics/fvdep/main/lifecycle-v1.json"
    assert url in notices
    feed = ctx.base / "adopt-feed.json"
    here = notices.replace(url, feed.as_uri())
    doc = json.loads((ctx.lib / "lifecycle-v1.json").read_text())
    feed.write_text(json.dumps(doc))
    sh(here, 0)
    doc["notices"].append({"id": "base64.encode", "version": "1.0.0", "reason": "planted", "replacement": None})
    feed.write_text(json.dumps(doc))
    sh(here, 1)
    feed.write_text("{}")
    sh(here, 1)


def case_adapter_setup(ctx: Ctx) -> None:
    """C10: the adapter step's sandbox refused at its start = `sandbox_setup` (U5's class, as every
    step's; fvdep's, never `adapter`): a `bwrap` refusing the adapter step's launch alone (the
    helper's `--stdin` binding) + running every other step."""
    proj = one_module(ctx, "adapter-setup", "base64.encode")
    text = (proj / "fvdep.toml").read_text()
    head = text.split("\n[modules.", 1)[0]
    (proj / "fvdep.toml").write_text(
        head + '\n[modules."base64.encode"]\nversion = "1.0.0"\nevidence = "differential"\n'
        'adapter = ["python3", "-I", "adapter.py"]\n')
    real = shutil.which("bwrap")
    assert real, "bwrap is not on PATH"
    shim = ctx.base / "shim-adapter-setup"
    shim.mkdir()
    executable(shim / "bwrap",
               '#!/bin/sh\nfor a in "$@"; do\n  if [ "$a" = --stdin ]; then\n'
               '    echo "bwrap: planted refusal" >&2\n    exit 1\n  fi\ndone\n'
               f'exec "{real}" "$@"\n')
    before = snapshot(proj)
    res = ctx.check(proj, "--json", env={"PATH": f"{shim}{os.pathsep}{os.environ['PATH']}"})
    doc = envelope(res, 2)
    want = "base64.encode@1.0.0: the adapter step could not start: bwrap: planted refusal"
    assert doc["error"] == {"code": "sandbox_setup", "detail": want}, doc["error"]
    assert res.stderr == f"infra sandbox_setup: {want}\n", res.stderr
    assert snapshot(proj) == before, "check changed the project"


def modules(ctx: Ctx, name: str, ids: list[str], policy: str | None = None) -> Path:
    """A project holding examples/launch's entries of `ids` alone (in its order), with `policy`."""
    proj = project(ctx.base, name, ctx.pin)
    head, *entries = (proj / "fvdep.toml").read_text().split("\n[modules.")
    keep = [e for e in entries if any(e.startswith(f'"{m}"]') for m in ids)]
    if policy is not None:
        head = head.rstrip("\n") + f'\n\n[policy]\nproof = "{policy}"\n'
    (proj / "fvdep.toml").write_text(head + "".join("\n[modules." + e for e in keep))
    return proj


def repair(ctx: Ctx, name: str, first: str, damage) -> None:
    """The repair fixtures (contract U8, controls beside the blind suite): a failing input refused
    read-only (exit 1, NOT PROVEN, the project byte-identical, no fvdep.lock), then the repaired
    input → a fresh PROVEN. `damage` breaks the project + returns its repair."""
    proj = one_module(ctx, f"repair-{name}", "base64.encode")
    pristine = snapshot(proj)
    undo = damage(proj)
    broken = snapshot(proj)
    res = ctx.check(proj)
    assert res.returncode == 1, (res.returncode, res.stdout, res.stderr)
    assert res.stdout.splitlines()[0].startswith(first), res.stdout
    assert snapshot(proj) == broken and not (proj / "fvdep.lock").exists(), "a refused check wrote the project"
    undo()
    assert snapshot(proj) == pristine, "the repair did not restore the project"
    ok = ctx.check(proj)
    assert ok.returncode == 0, (ok.returncode, ok.stdout, ok.stderr)
    assert ok.stdout.splitlines()[0] == "PROVEN base64.encode@1.0.0 Launch.Base64.encode", ok.stdout


def appended(path: Path, text: str):
    original = path.read_text()
    path.write_text(original + text)
    return lambda: path.write_text(original)


def case_repair_parse(ctx: Ctx) -> None:
    repair(ctx, "parse", "NOT PROVEN base64.encode@1.0.0: implementation uses",
           lambda p: appended(p / "Launch/Base64.lean", "\ndef broken : Nat := (\n"))


def case_repair_elaboration(ctx: Ctx) -> None:
    repair(ctx, "elaboration", "NOT PROVEN base64.encode@1.0.0: proof build failed",
           lambda p: appended(p / "Launch/Proof/Base64.lean", "\ntheorem broken : (1 : Nat) = 2 := rfl\n"))


def case_repair_profile(ctx: Ctx) -> None:
    repair(ctx, "profile", "NOT PROVEN base64.encode@1.0.0: implementation uses",
           lambda p: appended(p / "Launch/Base64.lean", "\nunsafe def leak : Nat := 0\n"))


def case_repair_kernel(ctx: Ctx) -> None:
    def forge(proj: Path):
        manifest = proj / "fvdep.toml"
        original = manifest.read_text()
        (proj / "R").mkdir()
        shutil.copy2(ROOT / "tests/judge/r/Forged.lean", proj / "R/Forged.lean")
        manifest.write_text(original.replace('proof_modules = ["Launch.Proof.Base64"]', 'proof_modules = ["R.Forged"]')
                            .replace('proof = "Launch.Proof.Base64.encode_eq"', 'proof = "R.Forged.encode_eq"'))

        def undo() -> None:
            manifest.write_text(original)
            shutil.rmtree(proj / "R")
        return undo
    repair(ctx, "kernel", "NOT PROVEN base64.encode@1.0.0: kernel lean rejected the proof", forge)


def case_matrix(ctx: Ctx) -> None:
    """The lock state matrix beside the blind suite (contract U8; `W.status` holds absent, current,
    stale, an older profile + a changed declaration): a subset lock, an extra lock entry, an empty
    lock, an empty manifest + an empty lock, a misattributed receipt (another module's digests) —
    each judged by `status` without a rebuild; `status` never writes the lock."""
    proj = modules(ctx, "matrix", ["base64.encode", "base64.decode"])
    res = run([str(BIN), "lock"], proj, ctx.env)
    assert res.returncode == 0, (res.returncode, res.stdout, res.stderr)
    refs = ["base64.decode@1.0.0", "base64.encode@1.0.0"]  # the manifest's order: by module id
    tail = f"Status as of library commit {ctx.pin} (never fetched)"
    lock_path, manifest = proj / "fvdep.lock", proj / "fvdep.toml"
    raw, text = lock_path.read_bytes(), manifest.read_text()
    full = json.loads(raw)

    def st(code: int) -> list[str]:
        r = run([str(BIN), "status"], proj, ctx.env)
        assert r.returncode == code, (r.returncode, r.stdout, r.stderr)
        assert r.stdout.splitlines()[-1] == tail, r.stdout
        return r.stdout.splitlines()[:-1]

    def put(doc: dict) -> bytes:
        b = (json.dumps(doc, sort_keys=True, separators=(",", ":")) + "\n").encode()
        lock_path.write_bytes(b)
        return b

    def disagree(what: str) -> list[str]:
        return [f"NOT DELIVERED {r}: fvdep.lock and fvdep.toml disagree ({what})" for r in refs]

    current = st(0)
    assert current[:2] == ["DELIVERED base64.decode@1.0.0 Launch.Base64.decode",
                           "DELIVERED base64.encode@1.0.0 Launch.Base64.encode"], current
    by_id = {m["request"]["module"]: m for m in full["modules"]}
    subset = put(dict(full, modules=[by_id["base64.encode"]]))
    assert st(1) == disagree("base64.decode has no lock entry")
    assert lock_path.read_bytes() == subset, "status wrote the lock"
    empty = put(dict(full, modules=[]))
    lines = st(1)
    assert lines in (disagree("base64.decode has no lock entry"), disagree("base64.encode has no lock entry")), lines
    assert lock_path.read_bytes() == empty, "status wrote the lock"
    lock_path.write_bytes(raw)
    manifest.write_text(text.split("\n[modules.")[0] + "".join(
        "\n[modules." + e for e in text.split("\n[modules.")[1:] if e.startswith('"base64.encode"]')))
    refs = ["base64.encode@1.0.0"]
    assert st(1) == disagree("fvdep.lock lists base64.decode, which fvdep.toml does not")
    manifest.write_text(text.split("\n[modules.")[0])
    put(dict(full, modules=[]))
    assert st(0) == [], "an empty manifest + an empty lock agree"
    manifest.write_text(text)
    swapped = json.loads(raw)
    enc, dec = (m for m in sorted(swapped["modules"], key=lambda m: m["request"]["module"] != "base64.encode"))
    enc["digests"], dec["digests"] = dec["digests"], enc["digests"]
    put(swapped)
    lines = st(1)
    for line, ref in zip(lines, ["base64.decode@1.0.0", "base64.encode@1.0.0"], strict=True):
        assert line.startswith(f"NOT DELIVERED {ref}: lock entry is stale (") and "the spec closure" in line, lines
    lock_path.write_bytes(raw)
    assert st(0)[:2] == current[:2]


def case_mixed(ctx: Ctx) -> None:
    """Cross-slice (contract U8 C7, K, S): one project holding a proof module + a differential one —
    under `development`, `lock` records both (exit 0) + `status` delivers the proof module alone
    (`test evidence only` for the other, exit 0); under `required`, `lock` refuses (exit 1, no
    fvdep.lock) + `status` reads no lock entry."""
    entry = ('\n[modules."base64.encode"]\nversion = "1.0.0"\nevidence = "differential"\n'
             'adapter = ["/usr/bin/python3", "-I", "adapter.py", "digest"]\n')
    for policy, lock_code, lines in (
            ("development", 0, ["DELIVERED base64.decode@1.0.0 Launch.Base64.decode",
                                "NOT DELIVERED base64.encode@1.0.0: test evidence only"]),
            ("required", 1, ["NOT DELIVERED base64.decode@1.0.0: no lock entry",
                             "NOT DELIVERED base64.encode@1.0.0: no lock entry"])):
        proj = modules(ctx, f"mixed-{policy}", ["base64.decode"], policy)
        shutil.copy2(ROOT / "tests/workflow/adapter.py", proj / "adapter.py")
        with (proj / "fvdep.toml").open("a") as f:
            f.write(entry)
        res = run([str(BIN), "lock"], proj, ctx.env)
        assert res.returncode == lock_code, (policy, res.returncode, res.stdout, res.stderr)
        assert (proj / "fvdep.lock").exists() == (lock_code == 0), policy
        st = run([str(BIN), "status"], proj, ctx.env)
        assert st.returncode == (0 if policy == "development" else 1), (policy, st.returncode, st.stdout, st.stderr)
        assert st.stdout.splitlines()[:2] == lines, (policy, st.stdout)


def case_mismatch_line(ctx: Ctx) -> None:
    """C8 + interface §4: a MISMATCH block's first line = `MISMATCH <id>@<ver> <impl>: input <x>:
    implementation <got>, spec <want>` (`<impl>` = the adapter's argv joined by spaces)."""
    proj = modules(ctx, "mismatch-line", [], "development")
    (proj / "wrong.py").write_text("import sys\nfor _ in sys.stdin:\n    print('{\"ok\":\"x\"}')\n")
    with (proj / "fvdep.toml").open("a") as f:
        f.write('\n[modules."base64.encode"]\nversion = "1.0.0"\nevidence = "differential"\n'
                'adapter = ["/usr/bin/python3", "-I", "wrong.py"]\n')
    res = ctx.check(proj)
    assert res.returncode == 1, (res.returncode, res.stdout, res.stderr)
    want = 'MISMATCH base64.encode@1.0.0 /usr/bin/python3 -I wrong.py: input [""]: implementation "x", spec ""'
    assert res.stdout.splitlines()[0] == want, res.stdout


def case_init_cache(ctx: Ctx) -> None:
    """I1 + W1 narrowed (Decisions U8-D1): a cache rooted at the manifest's or the lock's path =
    `io` before the fetch, nothing left at that path; a cache elsewhere in the directory = the
    created manifest."""
    proj = ctx.base / "init-cache"
    proj.mkdir()
    real = proj.resolve()
    res = run([str(BIN), "init"], proj, ctx.env | {"FVDEP_CACHE": str(proj / "fvdep.toml")})
    assert res.returncode == 2, (res.returncode, res.stdout, res.stderr)
    want = f"infra io: the cache directory {real}/fvdep.toml lies at the path of {real}/fvdep.toml\n"
    assert res.stdout == "" and res.stderr == want, (res.stdout, res.stderr)
    assert not (proj / "fvdep.toml").exists(), "init left an entry at the manifest's path"
    lock = run([str(BIN), "init"], proj, ctx.env | {"FVDEP_CACHE": str(proj / "fvdep.lock")})
    assert lock.returncode == 2, (lock.returncode, lock.stdout, lock.stderr)
    want = f"infra io: the cache directory {real}/fvdep.lock lies at the path of {real}/fvdep.lock\n"
    assert lock.stdout == "" and lock.stderr == want, (lock.stdout, lock.stderr)
    assert not (proj / "fvdep.lock").exists(), "init left an entry at the lock's path"
    assert not (proj / "fvdep.toml").exists(), "init wrote a manifest beside a cache at the lock"
    ok = run([str(BIN), "init"], proj, ctx.env | {"FVDEP_CACHE": str(proj / "cache")})
    assert ok.returncode == 0 and ok.stdout == "Created fvdep.toml (proof required)\n", (ok.returncode, ok.stdout, ok.stderr)
    assert (proj / "fvdep.toml").is_file(), "no manifest after the second init"


def case_clib_out(ctx: Ctx) -> None:
    """U9 O1: a fault examining `--out` (its parent unsearchable) = exit 2 `io` naming `--out` as
    given + the fault's reason, before any write (the IO answers the raw reason, the plan formats
    the line: `buildLibOrder`)."""
    assert os.geteuid() != 0, "W.clib.out needs a user that file modes bind"
    proj = project(ctx.base, "clib-out", ctx.pin, "fvdep-abi.toml")
    shut = ctx.base / "clib-out-shut"
    shut.mkdir()
    out = str(shut / "x")
    shut.chmod(0)
    try:
        res = run([str(BIN), "build-lib", "base64.encode", "--out", out], proj, ctx.env)
    finally:
        shut.chmod(0o755)
    assert res.returncode == 2 and res.stdout == "", (res.returncode, res.stdout, res.stderr)
    want = f"infra io: the output directory {out} could not be examined: "
    assert res.stderr.startswith(want) and res.stderr.count("\n") == 1, res.stderr
    assert not os.listdir(shut), "build-lib wrote under --out's parent"


# U9-D1's seams end to end on the launch abi closure (contract U9 S1-S6, C2, C4, N): one base per
# run, shared by the W.clib.* cases.
CLIB_LOCK = threading.Lock()
CLIB: dict[str, Path] = {}
CLIB_FAILED: list[str] = []
CLIB_OPS = {"encode": ("Launch.Base64Abi.encode", "Fvdep.Abi.V1_0_0.encoder"),
            "decode": ("Launch.Base64Abi.decode", "Fvdep.Abi.V1_0_0.decoder")}
# C4: the shared helper's bytes depend on what the shim id names alone (its sources + the recipe +
# P2's pinned toolchain files) ⇒ every host reproduces them (qualified on vflab at U9-D1).
HELPER_SHA256 = "0c74759858e37d95b8c2cc0749bc45b5db68cbe6e244998c809cd35fef0c0ba5"
GLIBC = {"libc.so.6", "libm.so.6", "libpthread.so.0", "libdl.so.2", "librt.so.1", "ld-linux-x86-64.so.2"}


def clib_build(cache: Path, root: Path, op: str, out: Path, *extra: str) -> list[str]:
    """`fvdep-dev clib build` of base64.<op> over the closure C at `root` into `out`: its stdout lines."""
    impl, abi = CLIB_OPS[op]
    argv = [str(DEV), "clib", "build", "--impl", impl, "--abi", abi, "--id", f"base64.{op}", "--out", str(out),
            *extra, str(root)]
    res = run(argv, ROOT, dict(os.environ, FVDEP_CACHE=str(cache)))
    assert res.returncode == 0, (op, res.returncode, res.stdout, res.stderr)
    return res.stdout.splitlines()


def clib_helper(cache: Path, out: Path, *args: str) -> None:
    res = run([str(DEV), "clib", "helper", *args, str(out)], ROOT, dict(os.environ, FVDEP_CACHE=str(cache)))
    assert res.returncode == 0, (args, res.returncode, res.stdout, res.stderr)


def clib_base(ctx: Ctx) -> dict[str, Path]:
    """Once per run: the closure C (tools/clib-root.sh on a fresh cache), the encode + decode
    libraries (each directory = its library + a helper copy), the test helper, a test helper of
    another shim id, the C host linked against both libraries + the toolchain's runtime dir."""
    with CLIB_LOCK:
        if CLIB:
            return CLIB
        assert not CLIB_FAILED, f"the W.clib base failed: {CLIB_FAILED[0]}"
        try:
            return clib_make(ctx)
        except Exception as exc:
            CLIB_FAILED.append(f"{type(exc).__name__}: {exc}")
            raise


def clib_make(ctx: Ctx) -> dict[str, Path]:
    """The base's build (`clib_base` runs it once, under its lock)."""
    base = ctx.base / "clib"
    base.mkdir()
    cache = base / "cache-a"
    res = run(["bash", "tools/clib-root.sh", str(base / "root")], ROOT, dict(os.environ, FVDEP_CACHE=str(cache)))
    assert res.returncode == 0, ("clib-root", res.returncode, res.stdout, res.stderr)
    root = base / "root" / "c"
    b = {"cache": cache, "root": root, "enc": base / "enc", "dec": base / "dec", "test": base / "test",
         "skew": base / "skew"}
    (base / "enc.out").write_text("\n".join(clib_build(cache, root, "encode", b["enc"])) + "\n")
    clib_build(cache, root, "decode", b["dec"])
    clib_helper(cache, b["test"], "--test")
    clib_helper(cache, b["skew"], "--test", "--id", "fvdep/c-shim/skew")
    prefix = run(["lean", "--print-prefix"], ROOT / "tool", dict(os.environ))
    assert prefix.returncode == 0, prefix.stderr
    b["runtime"] = Path(prefix.stdout.strip()) / "lib" / "lean"
    b["host"] = base / "host"
    cc = run(["gcc", "-std=gnu11", "-O1", "-Wall", "-Wextra", "-Werror", "-pthread", "-o", str(b["host"]),
              str(ROOT / "tests/workflow/clib/host.c"), f"-L{b['enc']}", "-lfvdep_base64_encode",
              f"-L{b['dec']}", "-lfvdep_base64_decode", f"-Wl,-rpath,{b['enc']}:{b['dec']}",
              f"-Wl,-rpath-link,{b['enc']}:{b['runtime']}", "-ldl"], ROOT, dict(os.environ))
    assert cc.returncode == 0, ("host", cc.stdout, cc.stderr)
    CLIB.update(b)
    return CLIB


def files(d: Path) -> dict[str, bytes]:
    return {p.name: p.read_bytes() for p in sorted(d.iterdir())}


def case_clib_c4(ctx: Ctx) -> None:
    """C4: equal inputs → equal bytes. The encode build on a second fresh cache (its own T1 record +
    view) + again on the first (warm) = the first build's bytes + lines; the decode build's helper =
    the encode build's; the helper = its qualified digest (`HELPER_SHA256`)."""
    b = clib_base(ctx)
    first = files(b["enc"])
    assert sorted(first) == ["libfvdep_base64_encode.so", "libfvdep_shim.so.1"], sorted(first)
    lines = (b["enc"].parent / "enc.out").read_text().splitlines()
    assert lines[0].startswith("binding ") and lines[1:] == [
        f"{n} {hashlib.sha256(first[n]).hexdigest()}" for n in sorted(first)], lines
    cold = clib_build(b["enc"].parent / "cache-b", b["root"], "encode", b["enc"].parent / "enc-b")
    warm = clib_build(b["cache"], b["root"], "encode", b["enc"].parent / "enc-warm")
    assert cold == lines and warm == lines, (lines, cold, warm)
    assert files(b["enc"].parent / "enc-b") == first and files(b["enc"].parent / "enc-warm") == first
    assert files(b["dec"])["libfvdep_shim.so.1"] == first["libfvdep_shim.so.1"], "the decode build's helper differs"
    got = hashlib.sha256(first["libfvdep_shim.so.1"]).hexdigest()
    assert got == HELPER_SHA256, f"helper {got}, qualified {HELPER_SHA256}"


def readelf(*args: str) -> str:
    res = subprocess.run(["readelf", "-W", *args], text=True, capture_output=True, check=False)
    assert res.returncode == 0, (args, res.stderr)
    return res.stdout


def dynamic(lib: Path) -> dict[str, list[str]]:
    """The dynamic section: tag → values (a bracketed value unwrapped)."""
    tags: dict[str, list[str]] = {}
    for line in readelf("-d", str(lib)).splitlines():
        m = re.match(r"\s*0x[0-9a-f]+\s+\((\w+)\)\s+(.*)$", line)
        if m:
            v = re.search(r"\[(.*)\]", m.group(2))
            tags.setdefault(m.group(1), []).append(v.group(1) if v else m.group(2).strip())
    return tags


def exports(lib: Path) -> set[str]:
    """S6: the defined global + weak dynamic symbols of default visibility."""
    names: set[str] = set()
    for line in readelf("--dyn-syms", str(lib)).splitlines():
        f = line.split()
        if len(f) >= 8 and f[0].endswith(":") and f[6] != "UND" and f[4] in ("GLOBAL", "WEAK") and f[5] == "DEFAULT":
            names.add(f[7].split("@")[0])
    return names


def case_clib_elf(ctx: Ctx) -> None:
    """S1, S5, S6 + C2's qualified layout: each library's SONAME, RUNPATH `$ORIGIN` (no RPATH),
    `DT_NEEDED` = the helper (module) + the runtime + glibc's alone, FLAGS SYMBOLIC + NODELETE, the
    defined exports exactly, no build-id note."""
    b = clib_base(ctx)
    libs = [(b["enc"] / "libfvdep_base64_encode.so", "base64_encode", {"libfvdep_shim.so.1", "libleanshared.so"}),
            (b["dec"] / "libfvdep_base64_decode.so", "base64_decode", {"libfvdep_shim.so.1", "libleanshared.so"}),
            (b["enc"] / "libfvdep_shim.so.1", "shim", {"libleanshared.so"})]
    for lib, m, own in libs:
        d = dynamic(lib)
        assert d.get("SONAME") == [lib.name], (lib.name, d.get("SONAME"))
        assert d.get("RUNPATH") == ["$ORIGIN"] and "RPATH" not in d, (lib.name, d.get("RUNPATH"), d.get("RPATH"))
        needed = set(d.get("NEEDED", []))
        assert needed - GLIBC == own, (lib.name, sorted(needed))
        assert "SYMBOLIC" in " ".join(d.get("FLAGS", [])), (lib.name, d.get("FLAGS"))
        assert "NODELETE" in " ".join(d.get("FLAGS_1", [])), (lib.name, d.get("FLAGS_1"))
        roles = ["call", "init", "free"]
        want = {f"fvdep_shim_{r}" for r in roles} if m == "shim" else {f"fvdep_{r}_{m}" for r in roles}
        assert exports(lib) == want | {"_init", "_fini"}, (lib.name, sorted(exports(lib)))
        assert "NT_GNU_BUILD_ID" not in readelf("-n", str(lib)), (lib.name, "build-id note")


def host(b: dict[str, Path], mode: str, helper: Path | None = None) -> None:
    path = f"{helper}:{b['runtime']}" if helper else str(b["runtime"])
    res = run([str(b["host"]), mode], ROOT, dict(os.environ, LD_LIBRARY_PATH=path), timeout=300)
    assert res.returncode == 0, (mode, res.returncode, res.stdout, res.stderr)


def case_clib_host(ctx: Ctx) -> None:
    """S1-S4 through a C host over both libraries (two directories, the shipped helper): RFC 4648's
    vectors both ways, decoder rejections + `some []`, S3's argument rule, one helper + one
    runtime mapped, two threads × 200 round trips, a fork child (ERR_ARG before ERR_FORKED), S2's
    signal controls (a SIGPIPE handler kept across initialization, the caller's mask kept, one
    dispatcher thread blocking every blockable signal but the synchronous faults)."""
    b = clib_base(ctx)
    for mode in ("vectors", "threads", "fork", "signals"):
        host(b, mode)


def case_clib_hooks(ctx: Ctx) -> None:
    """N's test helper first on the loader path: its counts, a failed start + a failed initializer
    poisoning every module, one failed buffer allocation (a rejection allocates none), a helper of
    another shim id refusing the module before the dispatcher."""
    b = clib_base(ctx)
    for mode in ("counts", "fail-start", "fail-init", "nomem"):
        host(b, mode, b["test"])
    host(b, "skew", b["skew"])


def canon(doc: dict) -> bytes:
    return (json.dumps(doc, sort_keys=True, separators=(",", ":"), ensure_ascii=False) + "\n").encode()


def lib_clone(ctx: Ctx, name: str) -> tuple[Path, dict[str, str]]:
    """A clone of the library repository (its own source, so its own store); HEAD = the pin."""
    dst = ctx.base / name
    git("clone", "-q", str(ctx.lib), str(dst), cwd=ctx.base)
    return dst, ctx.env | {"FVDEP_LIBRARY_URL": str(dst)}


def entry_digest(lib: Path, module: str) -> str:
    """U4 C4: the digest of a registry entry = SHA-256 over H3's fvdep/entry/1 frame of its closure's files."""
    closure: set[str] = set()
    todo = [module]
    while todo:
        path = todo.pop().replace(".", "/") + ".lean"
        if path not in closure:
            closure.add(path)
            todo += re.findall(r"^import (Fvdep\.\S+)$", (lib / path).read_text(), re.M)

    def sized(data: bytes) -> bytes:
        return len(data).to_bytes(8, "big") + data

    body = b"".join(sized(p.encode()) + sized((lib / p).read_bytes()) for p in sorted(closure))
    return hashlib.sha256(sized(b"fvdep/entry/1") + len(closure).to_bytes(8, "big") + body).hexdigest()


def with_notice(lib: Path, name: str, reason: str) -> str:
    """A commit on `lib` whose `name` (index.json or the feed) adds a retraction of base64.encode@1.0.0."""
    doc = json.loads((lib / name).read_text())
    doc["notices"] = doc["notices"] + [{"id": "base64.encode", "reason": reason, "replacement": None,
                                        "version": "1.0.0"}]
    (lib / name).write_bytes(canon(doc))
    git("add", name, cwd=lib)
    git("commit", "-qm", "retract base64.encode@1.0.0", cwd=lib)
    return git("rev-parse", "HEAD", cwd=lib)


def abi_module(ctx: Ctx, name: str, pin: str) -> Path:
    """A project holding examples/launch's abi entry of base64.encode alone, pinned to `pin`."""
    proj = project(ctx.base, name, pin, "fvdep-abi.toml")
    head, *entries = (proj / "fvdep.toml").read_text().split("\n[modules.")
    keep = [e for e in entries if e.startswith('"base64.encode"]')]
    (proj / "fvdep.toml").write_text(head + "".join("\n[modules." + e for e in keep))
    return proj


def set_policy(proj: Path, policy: str) -> None:
    head, *entries = (proj / "fvdep.toml").read_text().split("\n[modules.")
    head = re.sub(r'\n*\[policy\]\nproof = "[a-z]+"\n', "\n", head).rstrip("\n")
    head += f'\n\n[policy]\nproof = "{policy}"\n'
    (proj / "fvdep.toml").write_text(head + "".join("\n[modules." + e for e in entries))


RETRACT_REF = "base64.encode@1.0.0"


def build_refused(ctx: Ctx, proj: Path, env: dict[str, str], name: str, want: str) -> None:
    """`build-lib` refuses the retracted module (D2: not delivered), nothing built at `--out`."""
    out = ctx.base / name
    res = run([str(BIN), "build-lib", "base64.encode", "--out", str(out)], proj, env)
    assert res.returncode == 1, (name, res.returncode, res.stdout, res.stderr)
    assert res.stdout.splitlines() == [f"NOT BUILT {RETRACT_REF}: not delivered ({want})"], (name, res.stdout)
    assert not out.exists(), "build-lib wrote its output"


def case_retract_pin(ctx: Ctx) -> None:
    """M3 through the pinned snapshot's notices (never fetched; U11 S1 + S4): `lock` under development
    accepts the PROVEN module beside its retraction; `status` = not delivered + the retracted reason
    + the pin's line (required: exit 1, development: exit 0); `build-lib` refuses under both
    policies; the lock byte-identical."""
    lib, env = lib_clone(ctx, "retract-pin-lib")
    reason = "pinned retraction"
    pin = with_notice(lib, "index.json", reason)
    proj = abi_module(ctx, "retract-pin", pin)
    want = f"retracted ({reason}); no replacement"
    line = f"Status as of library commit {pin} (never fetched)"
    set_policy(proj, "development")
    res = run([str(BIN), "lock"], proj, env)
    assert res.returncode == 0, (res.returncode, res.stdout, res.stderr)
    assert f"  not delivered: {want}" in res.stdout.splitlines(), res.stdout
    lock = (proj / "fvdep.lock").read_bytes()
    for policy, code in (("development", 0), ("required", 1)):
        set_policy(proj, policy)
        st = run([str(BIN), "status"], proj, env)
        assert st.returncode == code, (policy, st.returncode, st.stdout, st.stderr)
        assert st.stdout.splitlines() == [f"NOT DELIVERED {RETRACT_REF}: {want}", line], (policy, st.stdout)
        doc = json.loads(run([str(BIN), "status", "--json"], proj, env).stdout)
        assert doc["exit"] == code and doc["status"] == {"commit": pin, "fetched": None, "fetch_error": None}, doc
        assert doc["result"]["modules"][0]["reason"] == {"code": "retracted", "detail": want}, doc
        build_refused(ctx, proj, env, f"retract-pin-out-{policy}", want)
    assert (proj / "fvdep.lock").read_bytes() == lock, "status or build-lib changed the lock"


def case_retract_fetched(ctx: Ctx) -> None:
    """M3 through a fetched record (U11 S1 + S2 + L4): a delivered module; `fvdep fetch` records the head
    feed's retraction → `status` not delivered (required: exit 1) with the fetch's time + head on its
    line + in the envelope; `check` PROVEN + `not delivered` (required: exit 1; development: exit 0,
    the policy met); `build-lib` refuses under both policies; a feed rollback keeps the recorded
    notice (still retracted); the project byte-identical."""
    lib, env = lib_clone(ctx, "retract-fetched-lib")
    proj = abi_module(ctx, "retract-fetched", ctx.pin)
    res = run([str(BIN), "lock"], proj, env)
    assert res.returncode == 0, (res.returncode, res.stdout, res.stderr)
    ok = run([str(BIN), "status"], proj, env)
    assert ok.returncode == 0, (ok.returncode, ok.stdout, ok.stderr)
    assert ok.stdout.splitlines()[0] == f"DELIVERED {RETRACT_REF} Launch.Base64Abi.encode", ok.stdout
    reason = "fetched retraction"
    want = f"retracted ({reason}); no replacement"
    head = with_notice(lib, "lifecycle-v1.json", reason)
    fe = run([str(BIN), "fetch"], proj, env)
    prefix = f"Fetched library status at {head} ("
    assert fe.returncode == 0 and fe.stdout.startswith(prefix), (fe.returncode, fe.stdout, fe.stderr)
    fetched = fe.stdout.strip()[len(prefix):-1]
    line = f"Status as of {fetched} ({head})"
    manifest = (proj / "fvdep.toml").read_bytes()
    before = snapshot(proj)
    st = run([str(BIN), "status"], proj, env)
    assert st.returncode == 1, (st.returncode, st.stdout, st.stderr)
    assert st.stdout.splitlines() == [f"NOT DELIVERED {RETRACT_REF}: {want}", line], st.stdout
    doc = json.loads(run([str(BIN), "status", "--json"], proj, env).stdout)
    assert doc["status"] == {"commit": head, "fetched": fetched, "fetch_error": None}, doc
    assert doc["result"]["modules"][0]["reason"] == {"code": "retracted", "detail": want}, doc
    ck = run([str(BIN), "check"], proj, env)
    lines = ck.stdout.splitlines()
    assert ck.returncode == 1, (ck.returncode, ck.stdout, ck.stderr)
    assert lines[:2] == [f"PROVEN {RETRACT_REF} Launch.Base64Abi.encode", f"  not delivered: {want}"], lines
    assert lines[-1] == line, lines
    build_refused(ctx, proj, env, "retract-fetched-out-required", want)
    set_policy(proj, "development")
    dv = json.loads(run([str(BIN), "check", "--json"], proj, env).stdout)
    [m] = dv["result"]["modules"]
    assert dv["exit"] == 0 and m["verdict"] == "proven" and m["policy_met"], dv
    assert m["retracted"] == {"reason": reason, "replacement": None}, m
    assert dv["status"] == {"commit": head, "fetched": fetched, "fetch_error": None}, dv
    dst = run([str(BIN), "status"], proj, env)
    assert dst.returncode == 0 and dst.stdout.splitlines() == [f"NOT DELIVERED {RETRACT_REF}: {want}", line], dst.stdout
    build_refused(ctx, proj, env, "retract-fetched-out-development", want)
    (proj / "fvdep.toml").write_bytes(manifest)
    git("reset", "-q", "--hard", ctx.pin, cwd=lib)
    back = run([str(BIN), "fetch"], proj, env)
    assert back.returncode == 0 and back.stdout.startswith(f"Fetched library status at {ctx.pin} ("), back.stdout
    rb = run([str(BIN), "status"], proj, env)
    assert rb.returncode == 1 and rb.stdout.splitlines()[0] == f"NOT DELIVERED {RETRACT_REF}: {want}", rb.stdout
    assert snapshot(proj) == before, "a judging command changed the project"


def case_pin_main(ctx: Ctx) -> None:
    """U5b L3: a pin = a commit that main published. The source also holds, on a branch beside main, a commit whose
    base64.encode@1.0.0 is the constant [] (its index row's digest in step: nothing but the pin tells the two
    apart). A project pinned there with a constant encoder + its proof → exit 2, stdout empty, the one line, no
    tree stored; the same once main merged that branch (a merge's second parent). Control: the pin main held
    before that merge is served."""
    lib, env = lib_clone(ctx, "pin-main-lib")
    spec, entry = lib / "Fvdep/Base64/Encode/V1_0_0.lean", "Fvdep.Registry.Base64.Encode.V1_0_0"
    index = json.loads((lib / "index.json").read_text())
    [row] = [o for o in index["operations"] if (o["id"], o["version"]) == ("base64.encode", "1.0.0")]
    assert entry_digest(lib, entry) == row["digest"], "the digest recipe is not the library's"
    git("checkout", "-q", "-b", "side", cwd=lib)
    text, honest = spec.read_text(), "def encode : List UInt8 → List Char := encodeWith standard\n"
    assert text.count(honest) == 1, text
    spec.write_text(text.replace(honest, "def encode : List UInt8 → List Char := fun _ => []\n"))
    row["digest"] = entry_digest(lib, entry)
    (lib / "index.json").write_bytes(canon(index))
    git("commit", "-qam", "another contract under the same name", cwd=lib)
    side = git("rev-parse", "HEAD", cwd=lib)
    git("checkout", "-q", "main", cwd=lib)
    proj = ctx.base / "pin-main"
    proj.mkdir()
    (proj / "Weak.lean").write_text("def Weak.encode : List UInt8 → List Char := fun _ => []\n")
    (proj / "WeakProof.lean").write_text(
        "import Fvdep.Base64.Encode.V1_0_0\nimport Weak\n\n"
        "theorem WeakProof.encode_eq : Weak.encode = Fvdep.Base64.Encode.V1_0_0.encode := rfl\n")
    manifest = (f'schema = 1\n\n[library]\ncommit = "{side}"\n\n[modules."base64.encode"]\nversion = "1.0.0"\n'
                'shape = "fn"\nimpl_modules = ["Weak"]\nproof_modules = ["WeakProof"]\nimpl = "Weak.encode"\n'
                'proof = "WeakProof.encode_eq"\n')
    (proj / "fvdep.toml").write_text(manifest)
    want = f"Fetch failed: commit {side} is not on the library's main branch: change the library pin.\n"
    for merged in (False, True):
        if merged:
            git("merge", "-q", "--no-ff", "-s", "ours", "-m", "merge side", "side", cwd=lib)
        res = run([str(BIN), "check"], proj, env)
        assert (res.returncode, res.stdout, res.stderr) == (2, "", want), (merged, res.returncode, res.stdout, res.stderr)
        assert not list((ctx.base / "cache/library").glob(f"*/*/trees/{side}")), "the refused snapshot was stored"
    (proj / "fvdep.toml").write_text(manifest.replace(side, ctx.pin))
    ok = run([str(BIN), "list"], proj, env)
    assert ok.returncode == 0 and ok.stderr == "" and "base64.encode" in ok.stdout, (ok.returncode, ok.stderr)


OLD_TOOLCHAIN = "leanprover/lean4:v4.34.0"


def abi_modules(ctx: Ctx, name: str, pin: str, ids: list[str]) -> Path:
    """A project holding examples/launch's abi entries of `ids` alone, pinned to `pin`; base64.decode at 1.1.0, its
    latest version (its proof is of 1.0.0's: for the commands that check nothing)."""
    proj = project(ctx.base, name, pin, "fvdep-abi.toml")
    head, *entries = (proj / "fvdep.toml").read_text().split("\n[modules.")
    keep = [e.replace('"1.0.0"', '"1.1.0"') if e.startswith('"base64.decode"') else e
            for e in entries if e.split("]", 1)[0].strip('"') in ids]
    (proj / "fvdep.toml").write_text(head + "".join("\n[modules." + e for e in keep))
    return proj


def old_client_head(lib: Path, reason: str) -> str:
    """M1's newer head on `lib`: index.json outside this fvdep's schemas ("schema":3), another
    toolchain release, no Fvdep/Registry.lean (L4's root policy broken) + a valid feed retracting every
    version of base64.encode (the feed's toolchain the other release too)."""
    feed = json.loads((lib / "lifecycle-v1.json").read_text())
    feed["notices"] = feed["notices"] + [{"id": "base64.encode", "reason": reason, "replacement": None,
                                          "version": row["version"]}
                                         for row in feed["operations"] if row["id"] == "base64.encode"]
    feed["toolchain"] = OLD_TOOLCHAIN
    (lib / "lifecycle-v1.json").write_bytes(canon(feed))
    (lib / "index.json").write_bytes(canon({"schema": 3}))
    (lib / "lean-toolchain").write_text(OLD_TOOLCHAIN + "\n")
    (lib / "Fvdep/Registry.lean").unlink()
    git("add", "-A", cwd=lib)
    git("commit", "-qm", "a head another client wrote", cwd=lib)
    return git("rev-parse", "HEAD", cwd=lib)


def record_of(env: dict[str, str], commit: str) -> dict:
    """The store record (lifecycle.json) under env's cache whose head is `commit`."""
    found = [json.loads(p.read_text()) for p in (Path(env["FVDEP_CACHE"]) / "library/v2").glob("*/lifecycle.json")]
    hits = [r for r in found if r["commit"] == commit]
    assert len(hits) == 1, (commit, len(hits))
    return hits[0]


def case_fetch(ctx: Ctx) -> None:
    """M1's fetch (U11 F1, L4): a newer head another client wrote (index.json "schema":3, another
    toolchain, no registry module) + a valid feed → `fvdep fetch` exit 0 outside any project, no step
    launched; the record = that head + the feed + its retraction observed."""
    lib, env = lib_clone(ctx, "fetch-lib")
    reason = "fetched from another client's head"
    head = old_client_head(lib, reason)
    benv, log = bwrap_logger(ctx.base, "fetch")
    away = ctx.base / "fetch-away"
    away.mkdir()
    res = run([str(BIN), "fetch"], away, env | benv)
    prefix = f"Fetched library status at {head} ("
    assert res.returncode == 0 and res.stdout.startswith(prefix), (res.returncode, res.stdout, res.stderr)
    assert not log.exists(), "fetch launched a step"
    rec = record_of(env, head)
    assert res.stdout == f"{prefix}{rec['fetched']})\n", (res.stdout, rec["fetched"])
    assert rec["document"]["toolchain"] == OLD_TOOLCHAIN, rec["document"]["toolchain"]
    want = {"id": "base64.encode", "reason": reason, "replacement": None, "version": "1.0.0"}
    assert want in rec["observed"] and want in rec["document"]["notices"], rec


def outdated_lines(decode: str, want: str, status: str) -> list[str]:
    return [f"base64.decode  1.1.0  {decode}", "base64.encode  1.0.0  no unretracted version",
            f"  not delivered: {want}", status]


def case_outdated(ctx: Ctx) -> None:
    """M1 (U11 O1-O6, S1): a module locked at the old pin; a newer head another client wrote + a valid
    feed retracting every base64.encode → `fetch` 0; `outdated` (no step launched): base64.decode up
    to date, base64.encode no unretracted version + its retraction line, the refresh's head; `status`
    + `check` at the old pin report the retraction; the source unreachable → `outdated` keeps the
    recorded time + the retraction, base64.decode `cached_equal` (never up to date), exit 2, the
    record untouched; the projects byte-identical."""
    lib, env = lib_clone(ctx, "outdated-lib")
    locked = abi_module(ctx, "outdated-locked", ctx.pin)
    res = run([str(BIN), "lock"], locked, env)
    assert res.returncode == 0, (res.returncode, res.stdout, res.stderr)
    reason = "retired by a newer client"
    want = f"retracted ({reason}); no replacement"
    head = old_client_head(lib, reason)
    fe = run([str(BIN), "fetch"], ctx.base, env)
    assert fe.returncode == 0 and fe.stdout.startswith(f"Fetched library status at {head} ("), fe.stdout
    proj = abi_modules(ctx, "outdated", ctx.pin, ["base64.decode", "base64.encode"])
    before, locked_before = snapshot(proj), snapshot(locked)
    benv, log = bwrap_logger(ctx.base, "outdated")
    out = run([str(BIN), "outdated"], proj, env | benv)
    rec = record_of(env, head)
    line = f"Status as of {rec['fetched']} ({head})"
    assert out.returncode == 0, (out.returncode, out.stdout, out.stderr)
    assert out.stdout.splitlines() == outdated_lines("up to date", want, line), out.stdout
    js = run([str(BIN), "outdated", "--json"], proj, env | benv)
    doc = json.loads(js.stdout)
    rec = record_of(env, head)
    rows = [{"compat": "up_to_date", "latest": "1.1.0", "module": "base64.decode", "pinned": "1.1.0", "retracted": None},
            {"compat": "none", "latest": None, "module": "base64.encode", "pinned": "1.0.0",
             "retracted": {"reason": reason, "replacement": None}}]
    assert js.returncode == 0 and doc["exit"] == 0 and doc["error"] is None, doc
    assert doc["result"] == {"modules": rows}, doc
    assert doc["status"] == {"commit": head, "fetched": rec["fetched"], "fetch_error": None}, doc
    line = f"Status as of {rec['fetched']} ({head})"
    st = run([str(BIN), "status"], locked, env)
    assert st.returncode == 1, (st.returncode, st.stdout, st.stderr)
    assert st.stdout.splitlines() == [f"NOT DELIVERED {RETRACT_REF}: {want}", line], st.stdout
    ck = run([str(BIN), "check"], locked, env)
    lines = ck.stdout.splitlines()
    assert ck.returncode == 1, (ck.returncode, ck.stdout, ck.stderr)
    assert lines[:2] == [f"PROVEN {RETRACT_REF} Launch.Base64Abi.encode", f"  not delivered: {want}"], lines
    assert lines[-1] == line, lines
    raw = [p.read_bytes() for p in (Path(env["FVDEP_CACHE"]) / "library/v2").glob("*/lifecycle.json")
           if json.loads(p.read_text())["commit"] == head]
    lib.rename(ctx.base / "outdated-lib-gone")
    off = run([str(BIN), "outdated"], proj, env | benv)
    assert off.returncode == 2, (off.returncode, off.stdout, off.stderr)
    assert off.stderr.startswith("Fetch failed: "), off.stderr
    assert off.stderr.endswith(f". Last successful fetch: {rec['fetched']}.\n"), off.stderr
    cached = "no newer version in the last recorded status (fetch failed)"
    assert off.stdout.splitlines() == outdated_lines(cached, want, line), off.stdout
    jo = run([str(BIN), "outdated", "--json"], proj, env | benv)
    doc = json.loads(jo.stdout)
    rows[0]["compat"] = "cached_equal"
    assert jo.returncode == 2 and doc["exit"] == 2 and doc["error"]["code"] == "fetch_failed", doc
    assert doc["result"] == {"modules": rows}, doc
    assert doc["status"]["commit"] == head and doc["status"]["fetched"] == rec["fetched"], doc
    assert doc["status"]["fetch_error"], doc
    after = [p.read_bytes() for p in (Path(env["FVDEP_CACHE"]) / "library/v2").glob("*/lifecycle.json")
             if json.loads(p.read_text())["commit"] == head]
    assert after == raw and len(raw) == 1, "a failed refresh changed the record"
    assert not log.exists(), "outdated launched a step"
    assert snapshot(proj) == before and snapshot(locked) == locked_before, "a command changed a project"


def case_outdated_legacy(ctx: Ctx) -> None:
    """M1's projection (U11 O1, O5): a pre-U11 pin (no lifecycle-v1.json), never fetched, its source
    unreachable once `list` published the pin → `outdated` reads the pin's index.json: base64.decode
    `cached_equal`, fetch_failed, the pin never fetched, exit 2."""
    lib, env = lib_clone(ctx, "legacy-lib")
    (lib / "lifecycle-v1.json").unlink()
    git("add", "-A", cwd=lib)
    git("commit", "-qm", "a library before U11", cwd=lib)
    pin = git("rev-parse", "HEAD", cwd=lib)
    proj = abi_modules(ctx, "legacy", pin, ["base64.decode"])
    ls = run([str(BIN), "list"], proj, env)
    assert ls.returncode == 0, (ls.returncode, ls.stdout, ls.stderr)
    lib.rename(ctx.base / "legacy-lib-gone")
    js = run([str(BIN), "outdated", "--json"], proj, env)
    doc = json.loads(js.stdout)
    assert js.returncode == 2 and doc["exit"] == 2 and doc["error"]["code"] == "fetch_failed", (js.stderr, doc)
    assert doc["status"]["commit"] == pin and doc["status"]["fetched"] is None and doc["status"]["fetch_error"], doc
    row = {"compat": "cached_equal", "latest": "1.1.0", "module": "base64.decode", "pinned": "1.1.0", "retracted": None}
    assert doc["result"] == {"modules": [row]}, doc
    text = run([str(BIN), "outdated"], proj, env)
    assert text.returncode == 2 and text.stderr.endswith("Last successful fetch: never.\n"), text.stderr
    assert text.stdout.splitlines() == [
        "base64.decode  1.1.0  no newer version in the last recorded status (fetch failed)",
        f"Status as of library commit {pin} (never fetched)"], text.stdout


def case_schema3(ctx: Ctx) -> None:
    """M1's same-toolchain schema stop (U8 Q5): a pin whose index.json says "schema":3 under this
    toolchain with a valid code root → `check` exit 2 `schema` (no toolchain or root refusal), text
    + --json, the project byte-identical."""
    lib, env = lib_clone(ctx, "schema3-lib")
    (lib / "index.json").write_bytes(canon({"schema": 3}))
    git("add", "-A", cwd=lib)
    git("commit", "-qm", "an index outside this fvdep's schemas", cwd=lib)
    pin = git("rev-parse", "HEAD", cwd=lib)
    proj = abi_module(ctx, "schema3", pin)
    before = snapshot(proj)
    res = run([str(BIN), "check"], proj, env)
    want = f"infra schema: the library snapshot {pin} holds an index.json outside schemas 1 and 2: "
    assert res.returncode == 2 and res.stderr.startswith(want), (res.returncode, res.stdout, res.stderr)
    doc = json.loads(run([str(BIN), "check", "--json"], proj, env).stdout)
    assert doc["exit"] == 2 and doc["error"]["code"] == "schema", doc
    assert snapshot(proj) == before, "check changed the project"


def case_oracle_long(ctx: Ctx) -> None:
    """The oracle answers a long request line (U5b W: each Wire reader + joiner loops with an
    accumulator — the step's interpreter stops non-tail recursion between 1 M + 4 M levels):
    toByteArray over 2^20 UTF-16 code units "A" (a 3 MiB request line, 4 Mi hex digits on the wire)
    → exit 0, one reply = 3 · 2^18 zero bytes; outside any project (the library source's head)."""
    away = ctx.base / "oracle-long"
    away.mkdir()
    n = 1 << 20
    req = '{"op":"toByteArray","args":[[' + ",".join(["65"] * n) + "]]}\n"
    res = subprocess.run([str(BIN), "oracle", "npm:base64-js@1.5.1@1.1.0"], cwd=away, env=ctx.env, input=req,
                         text=True, capture_output=True, timeout=1800, check=False)
    want = '{"ok":"' + "00" * (3 * n // 4) + '"}\n'
    assert res.returncode == 0 and res.stdout == want, (res.returncode, len(res.stdout), res.stderr[:400])


CASES = {"W.fn": case_fn, "W.abi": case_abi, "W.subset": case_subset, "W.absent": case_absent,
         "W.barrier": case_barrier, "W.sorry": case_sorry, "W.forged": case_forged,
         "W.json.proven": case_json_proven, "W.json.absent": case_json_absent,
         "W.lock.commit": case_lock_commit, "W.lock.guard": case_lock_guard, "W.status": case_status,
         "W.show": case_show, "W.brief": case_brief, "W.guide": case_guide, "W.adopt": case_adopt,
         "W.adapter.setup": case_adapter_setup, "W.repair.parse": case_repair_parse,
         "W.repair.elaboration": case_repair_elaboration, "W.repair.profile": case_repair_profile,
         "W.repair.kernel": case_repair_kernel, "W.matrix": case_matrix, "W.mixed": case_mixed,
         "W.mismatch.line": case_mismatch_line, "W.init.cache": case_init_cache,
         "W.clib.c4": case_clib_c4, "W.clib.elf": case_clib_elf, "W.clib.host": case_clib_host,
         "W.clib.hooks": case_clib_hooks, "W.clib.out": case_clib_out,
         "W.retract.pin": case_retract_pin, "W.retract.fetched": case_retract_fetched,
         "W.fetch": case_fetch, "W.outdated": case_outdated, "W.outdated.legacy": case_outdated_legacy,
         "W.schema3": case_schema3, "W.oracle.long": case_oracle_long, "W.pin.main": case_pin_main,
         "W.upgrade.form": case_upgrade_form}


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

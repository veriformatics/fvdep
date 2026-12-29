"""U14 C1: behavior of a 1.0.0 client against the *whole* library.

At the repo root, after (cd tool && lake build «fvdep-cli» «fvdep-step» «fvdep-parse»):
  python3 -I tests/unchanged/run.py               # compare with the frozen bytes
  python3 -I tests/unchanged/run.py -k oracle.    # substring; no gate credit
Regenerate only on the pre-U14 product (1786777a; copy this driver into that tree):
  python3 -I tests/unchanged/run.py --record
Run inside tools/vflab-run or the hosted runner. Git, bwrap and the pinned toolchain
are required. One local git snapshot + private cache per run; FVDEP_BIN overrides the CLI.

expected.sha256: one hash per named byte string, including the oracle requests. The
exit codes are fixed below. Mask only checked variable fields (see each case); check
canonical JSON bytes *before* substitution. Never follow the latest operation or
project a first-version library here. The other suites test upgrade, real-package
matches, independent semantics, proofs of alternate programs and the C bindings.
"""

import argparse
import calendar
from collections.abc import Callable
from functools import cached_property, partial
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
EXPECTED = HERE / "expected.sha256"
BIN = Path(os.environ.get("FVDEP_BIN", ROOT / "tool/.lake/build/bin/fvdep")).absolute()
OPS = {
    "base64.decode": "decode", "base64.decode_url": "decodeUrl",
    "base64.encode": "encode", "base64.encode_url": "encodeUrl",
    "regexp.escape": "escape", "semver.compare": "compare", "semver.parse": "parse",
}
PROFILES = (
    "cpython:base64@3.14@1.0.0", "crates:base64@0.22.1@1.0.0", "crates:semver@1.0.28@1.0.0",
    "npm:base64-js@1.5.1@1.0.0", "npm:base64-js@1.5.1@1.1.0", "npm:base64-js@1.5.1@1.2.0",
    "npm:base64-js@1.5.1@1.3.0", "npm:escape-string-regexp@5.0.0@1.0.0",
    "npm:semver@7.7.3@1.0.0", "npm:semver@7.8.6@1.0.0", "pypi:pyjwt@2.15.1@1.0.0",
)
OUTPUT = dict[str, bytes]


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def canonical(value: Any) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode()


def document(raw: bytes, ending: bytes = b"\n") -> dict[str, Any]:
    value = json.loads(raw)
    assert canonical(value) + ending == raw, f"noncanonical JSON: {raw[:200]!r}"
    return value


def library(base: Path) -> tuple[Path, str]:
    lib = base / "library"
    lib.mkdir()
    for name in ("Fvdep", "FvdepPreview", "FvdepProofs"):
        shutil.copytree(ROOT / name, lib / name)
        shutil.copyfile(ROOT / f"{name}.lean", lib / f"{name}.lean")
    for name in ("lakefile.lean", "lean-toolchain", "index.json", "lifecycle-v1.json"):
        shutil.copyfile(ROOT / name, lib / name)

    def git(*args: str) -> str:
        return subprocess.check_output(["git", "-c", "maintenance.auto=false", "-c", "user.name=fixture",
                                        "-c", "user.email=fixture@example.invalid", *args], cwd=lib, text=True).strip()

    git("init", "-q", "-b", "main")
    git("add", "-A")
    git("commit", "-qm", "pinned library")
    return lib, git("rev-parse", "HEAD")


def project(path: Path, pin: str) -> None:
    """One fixed consumer, independent of later edits to examples/launch. Use the public
    definitions themselves (docs/adopting.md); rfl proves each old fn or ABI statement."""
    path.mkdir()
    manifest = [f'schema = 1\n[library]\ncommit = "{pin}"\n']
    imports = ["import Fvdep.Abi.V1_0_0"]
    impls, proofs = [], ["import Legacy"]
    for op, fn in OPS.items():
        dep, _ = op.split(".")
        module = f"Fvdep.{dep.capitalize()}.{fn[0].upper() + fn[1:]}.V1_0_0"
        imports.append(f"import {module}")
        spec = f"{module}.{fn}"
        abi = dep == "base64"
        if abi:
            shape = "encoder" if fn.startswith("encode") else "decoder"
            spec = f"Fvdep.Abi.V1_0_0.{shape} {spec}"
        impls.append(f"def Legacy.{fn} := {spec}")
        proofs.append(f"theorem Proof.{fn} : Legacy.{fn} = {spec} := rfl")
        manifest.append(f'''[modules."{op}"]
version = "1.0.0"
shape = "{'abi' if abi else 'fn'}"
impl_modules = ["Legacy"]
proof_modules = ["Proof"]
impl = "Legacy.{fn}"
proof = "Proof.{fn}"
''')
    (path / "fvdep.toml").write_text("\n".join(manifest))
    (path / "Legacy.lean").write_text("\n".join(imports + impls) + "\n")
    (path / "Proof.lean").write_text("\n".join(proofs) + "\n")


def batch(op: str) -> bytes:
    """Generated boundary classes, not random samples. A malformed line and another
    good call end every batch: the wire refusal must not swallow the following reply."""
    fn = OPS[op]
    values: list[Any] = []
    pairs: list[list[Any]] = []
    if op.startswith("base64."):
        if "encode" in op:
            values = ["", "00", "00ff", "fbffff", bytes(range(256)).hex() * 128, "0", "FF", "xz", None]
            values += [f"{i:02x}" for i in range(256)]
        else:
            large = "A" * 43690 + "=="  # decoded hex = 65,536 bytes (the string cap)
            values = ["", "A", "AA", "AAA", "AAAA", "+///", "-___", "Zg==", "Zm8=", "Zm9v", "Zm9=",
                      "AA=A", "A===", "====", "AA==AAAA", "AA==\n", " AA==", "\0AAA", "éAAA", "🦊AAA",
                      large, large[:-3] + "B==", "A" * 65535 + "!", None]
            values += ["A" + chr(i) + "==" for i in range(128)]
    elif op == "regexp.escape":
        values = ["", "0a1", "ab", "A.[]^${}/\\", "_", "\0", "\x85", "\xa0", "\u1680", "\u2000\u200a",
                  "\u2028\u2029\u202f\u205f\u3000\ufeff", "\ud7ff\ue000\uffff\U00010000\U0010ffff",
                  "é🦊", "-" * 16384, "_" * 65536, None]
        values += [prefix + chr(i) for i in range(128) for prefix in ("", "_")]
    elif op == "semver.parse":
        values = ["", "0.0.0", "1.0.0", "1.1.0", "1.2.3-0.a-b+001.X", "1.2.3--", "1.2.3-001a",
                  "9007199254740991.9007199254740992.0-9007199254740992", "9" * 256 + ".0.0",
                  "1.2.3-" + "a" * 65530, "v1.0.0", "1", "1.2", "1.2.3.4", "1.2.3 ", "1.2.3\n",
                  "01.2.3", "1.02.3", "1.2.03", "1.2.3-01", "1.2.3-", "1.2.3+", "1.2.3-α", "1.2.3+a..b", None]
    else:
        # Compare accepts the whole Version type, not just values in parse's image.
        zero = dict(major=0, minor=0, patch=0, pre=[], build=[])
        versions = [zero | {field: n} for field in ("major", "minor", "patch")
                    for n in (1, 2**53 - 1, str(2**53), "9" * 256)]
        versions += [zero | {"pre": pre} for pre in (
            [{"num": 0}], [{"num": 0}, {"num": 1}], [{"num": str(2**53)}], [{"alnum": ""}],
            [{"alnum": "0"}], [{"alnum": "a" * 65536}], [{"alnum": "🦊"}], [],
        )]
        pairs = [[v, w] for i, v in enumerate(versions) for w in (v, versions[i - 1], versions[(i + 1) % len(versions)])]
        pairs += [[zero, zero | {"build": ["", "0", "🦊"]}], [zero, zero | {"major": 2**53}],
                  [zero, zero | {"patch": "0"}], [zero, zero | {"pre": [{"num": -1}]}]]
    if op != "semver.compare":
        pairs = [[v] for v in values]
    requests = [canonical({"op": fn, "args": args}) for args in pairs]
    requests += [canonical({"op": fn, "args": []}), b'{"op":"wrong","args":[]}',
                 b'{"op":"escape","args":["\\ud800"]}', b"{", requests[0]]
    return b"\n".join(requests) + b"\n"


def lockfiles(path: Path) -> None:
    """Every package identity representable in the lock formats (not a stdlib module)."""
    path.mkdir()
    (path / "pnpm-lock.yaml").write_text("""lockfileVersion: '9.0'
importers:
  .:
    dependencies:
      semver:
        specifier: ^7.8.0
        version: 7.8.6
packages:
  semver@7.8.6:
    resolution: {tarball: https://registry.npmjs.org/semver/-/semver-7.8.6.tgz}
snapshots:
  semver@7.8.6: {}
""")
    (path / "package-lock.json").write_bytes(canonical({"lockfileVersion": 3, "packages": {
        "": {"dependencies": {"base64-js": "^1.5.0", "escape-string-regexp": "5.0.0"}},
        "node_modules/base64-js": {"version": "1.5.1", "dependencies": {"semver": "7.7.3"}},
        "node_modules/escape-string-regexp": {"version": "5.0.0"},
        "node_modules/semver": {"version": "7.7.3"},
    }}))
    (path / "Cargo.lock").write_text('''version = 4
[[package]]
name = "consumer"
version = "0.1.0"
dependencies = ["base64"]
[[package]]
name = "base64"
version = "0.22.1"
source = "registry+https://github.com/rust-lang/crates.io-index"
dependencies = ["semver"]
[[package]]
name = "semver"
version = "1.0.28"
source = "registry+https://github.com/rust-lang/crates.io-index"
''')
    (path / "uv.lock").write_text('''version = 1
revision = 3
requires-python = ">=3.14"
[[package]]
name = "consumer"
version = "0.1.0"
source = { virtual = "." }
dependencies = [{ name = "pyjwt" }]
[[package]]
name = "pyjwt"
version = "2.15.1"
source = { registry = "https://pypi.org/simple" }
''')


def files(path: Path) -> OUTPUT:
    return {str(p.relative_to(path)): p.read_bytes() for p in path.rglob("*") if p.is_file()}


def timestamp(value: str, start: float) -> None:
    fmt = "%Y-%m-%dT%H:%M:%SZ"
    parsed = time.strptime(value, fmt)
    assert time.strftime(fmt, parsed) == value and start - 2 <= calendar.timegm(parsed) <= time.time() + 2, value


class Client:
    def __init__(self, base: Path):
        self.lib, self.pin = library(base)
        self.env = dict(os.environ, FVDEP_LIBRARY_URL=str(self.lib), FVDEP_CACHE=str(base / "cache"))
        self.path = base / "client"
        project(self.path, self.pin)
        self.lock = self.path / "fvdep.lock"
        self.lock_attempted = False

    def cli(self, *args: str, rc: int = 0, data: bytes = b"") -> tuple[bytes, bytes]:
        before = files(self.path)
        p = subprocess.run([BIN, *args], cwd=self.path, env=self.env, input=data, capture_output=True,
                           timeout=1800, check=False)
        assert p.returncode == rc, (args, p.returncode, p.stdout[:400], p.stderr[:600])
        after = files(self.path)
        if args[0] == "lock":
            assert after.pop(".fvdep-writer.lock") == b""
            after.pop("fvdep.lock")
        assert before == after, f"{args} changed the project"
        return p.stdout, p.stderr

    def quiet(self, *args: str, rc: int = 0) -> bytes:
        out, err = self.cli(*args, rc=rc)
        assert err == b"", err[:600]
        return out

    def status_line(self, text: bytes) -> bytes:
        # Only the full SHA in this exact line varies. Keep the surrounding status and line break.
        line = f"Status as of library commit {self.pin} (never fetched)\n".encode()
        assert text.splitlines(keepends=True).count(line) == 1, text[:500]
        return text.replace(line, line.replace(self.pin.encode(), b"<pin>"))

    def envelope(self, raw: bytes) -> dict[str, Any]:
        # Every JSON report here names this one snapshot, never a fetched status.
        doc = document(raw)
        assert doc["status"]["commit"] == self.pin, doc["status"]
        doc["status"]["commit"] = "<pin>"
        return doc

    def index(self, name: str) -> OUTPUT:
        # Only these exact rows, including the historical previews. No mask within a row.
        doc = document((self.lib / name).read_bytes())
        rows = {"schema": canonical(doc["schema"]), "toolchain": canonical(doc["toolchain"])}
        keys = [op + "@1.0.0" for op in OPS] + list(PROFILES)
        for section in ("operations", "profiles", "notices", "removed"):
            selected = [row for row in doc[section] if f'{row["id"]}@{row["version"]}' in keys]
            rows[section] = canonical(selected)
        return rows

    def show(self, target: str) -> OUTPUT:
        text = self.quiet("show", target)
        doc = self.envelope(self.quiet("show", target, "--json"))
        if ":" not in target:
            # Other versions are added by design. Keep the 1.0.0 row and all its details.
            versions = doc["result"]["versions"]
            assert {"version": "1.0.0", "removed": False} in versions, versions
            doc["result"]["versions"] = "<versions>"
            text, count = re.subn(rb"(?m)^versions: \d+\.\d+\.\d+(?:,? \d+\.\d+\.\d+)*$",
                                  b"versions: <versions>", text)
            assert count == 1, text[:600]
        return {"text": text, "json": canonical(doc)}

    def brief(self, target: str) -> OUTPUT:
        # No commit, clock or versions list.
        return {"text": self.quiet("brief", target)}

    def oracle(self, op: str) -> OUTPUT:
        # No masks: compare every reply, including exact refusal and wire error text.
        data = batch(op)
        out, err = self.cli("oracle", op + "@1.0.0", data=data)
        replies = out.split(b"\n")
        assert replies[-1] == b"" and len(replies) == data.count(b"\n") + 1, (len(out), len(data))
        assert replies[0] == replies[-2], "wire refusal changed the next answer"
        return {"requests": data, "replies": out, "stderr": err}

    def scan(self) -> OUTPUT:
        # Just the never-fetched commit (stderr + JSON envelope). The input path is relative.
        lockfiles(self.path / "deps")
        text, err = self.cli("scan", "deps")
        out, err2 = self.cli("scan", "deps", "--json")
        assert err2 == err, (err, err2)
        doc = self.envelope(out)
        deps = doc["result"]["dependencies"]
        subjects = {p.rsplit("@", 1)[0] for p in PROFILES if not p.startswith("cpython:")}
        assert {f'{d["ecosystem"]}:{d["package"]}@{d["resolved"]}' for d in deps} == subjects, text
        return {"text": text, "json": canonical(doc), "stderr": self.status_line(err)}

    def profile(self, target: str) -> OUTPUT:
        # profile-check already pins successful comparisons with real packages. Force
        # one visible discrepancy per operation here: no operation returns a boolean.
        # Mask only the envelope commit; keep counts, inputs, both answers and diagnostics.
        if target == "npm:base64-js@1.5.1@1.3.0":
            out, err = self.cli("profile", target, "--check", rc=2)
            return {"stdout": out, "stderr": err}
        adapter = "import sys\nfor line in sys.stdin: print('{\"ok\":false}')"
        out, err = self.cli("profile", target, "--check", "--json", "--", "python3", "-I", "-c", adapter, rc=1)
        doc = self.envelope(out)
        return {"json": canonical(doc), "stderr": err}

    @cached_property
    def locked(self) -> OUTPUT:
        # Validate the exact file encoding. Substitute the commit and UTC checked time
        # only; all request, evidence and digest bytes remain part of the expectation.
        if self.lock_attempted:
            raise RuntimeError("the shared lock setup failed")
        self.lock_attempted = True
        start = time.time()
        out = self.quiet("lock")
        doc = document(self.lock.read_bytes(), b"")
        assert doc["library"] == self.pin and len(doc["modules"]) == len(OPS)
        doc["library"] = "<pin>"
        for receipt in doc["modules"]:
            self.normalize_receipt(receipt, start)
        return {"text": self.status_line(out), "fvdep.lock": canonical(doc)}

    def normalize_receipt(self, receipt: dict[str, Any], start: float) -> None:
        assert receipt["library"] == self.pin and receipt["request"]["version"] == "1.0.0"
        timestamp(receipt["checked"], start)
        receipt.update(library="<pin>", checked="<checked>")

    def check(self) -> OUTPUT:
        # Exactly the lock masks above, plus the envelope commit. Check fresh receipts
        # against the frozen bytes as well as comparing with the lock written this run.
        saved = json.loads(self.locked["fvdep.lock"])
        start = time.time()
        doc = self.envelope(self.quiet("check", "--json"))
        for module, old in zip(doc["result"]["modules"], saved["modules"], strict=True):
            self.normalize_receipt(module["receipt"], start)
            assert module["lock"] == "current" and module["receipt"] == old, module
        return {"json": canonical(doc)}

    def status(self, state: str) -> OUTPUT:
        # Only the never-fetched commit in each format; include refusal reasons.
        if state != "absent":
            _ = self.locked
        if state == "stale":
            with (self.path / "Legacy.lean").open("a") as f:
                f.write("-- program changed\n")
        rc = 0 if state == "delivered" else 1
        return {"text": self.status_line(self.quiet("status", rc=rc)),
                "json": canonical(self.envelope(self.quiet("status", "--json", rc=rc)))}

    def build(self, op: str) -> OUTPUT:
        _ = self.locked
        output = "../out-" + op
        path = self.path / output
        if not op.startswith("base64."):
            # Shape fn has no C form. Its refusal carries no volatile fields.
            out = self.quiet("build-lib", op, "--out", output, rc=1)
            assert not path.exists()
            return {"text": out}
        start = time.time()
        text = self.status_line(self.quiet("build-lib", op, "--out", output))
        # Keep the runtime filename and relative location. The toolchain install prefix
        # is host-specific and has to be precisely this runner's pinned Lean prefix.
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT).strip()
        location = b"Loading needs the Lean runtime " + prefix + b"/lib/lean/libleanshared.so"
        assert text.count(location) == 1, text[:850]
        text = text.replace(location, location.replace(prefix, b"<lean>"))
        artifacts = files(path)
        doc = document(artifacts.pop("fvdep-build.json"))
        stem = "fvdep_" + op.replace(".", "_")
        assert doc["header"] == sha(artifacts[stem + ".h"])
        assert doc["library"] == sha(artifacts["lib" + stem + ".so"])
        [receipt] = [r for r in json.loads(self.lock.read_bytes())["modules"] if r["request"]["module"] == op]
        # The record's receipt hash binds the exact, unmasked library commit + time.
        # Validate that link before replacing it and the build's own UTC time.
        assert doc["receipt"] == sha(canonical(receipt))
        timestamp(doc["built"], start)
        doc.update(receipt="<receipt>", built="<built>")
        return {"text": text, "record": canonical(doc), **artifacts}

    def cases(self) -> dict[str, Callable[[], OUTPUT]]:
        cases: dict[str, Callable[[], OUTPUT]] = {}
        for name in ("index.json", "lifecycle-v1.json"):
            cases[name] = partial(self.index, name)
        for op in OPS:
            cases["show." + op] = partial(self.show, op + "@1.0.0")
            cases["brief." + op] = partial(self.brief, op + "@1.0.0")
            cases["oracle." + op] = partial(self.oracle, op)
        for target in PROFILES:
            cases["show." + target] = partial(self.show, target)
            cases["profile." + target] = partial(self.profile, target)
        cases["scan"] = self.scan
        cases["status.absent"] = partial(self.status, "absent")
        cases["lock"] = lambda: self.locked
        cases["check"] = self.check
        cases["status.delivered"] = partial(self.status, "delivered")
        for op in OPS:
            cases["build-lib." + op] = partial(self.build, op)
        cases["status.stale"] = partial(self.status, "stale")
        return cases


def expected() -> dict[str, dict[str, str]]:
    table: dict[str, dict[str, str]] = {}
    for line in EXPECTED.read_text().splitlines():
        digest, key = line.split("  ")
        name, label = key.split("/", 1)
        row = table.setdefault(name, {})
        assert label not in row and re.fullmatch(r"[a-f0-9]{64}", digest), line
        row[label] = digest
    return table


def compare(want: dict[str, str], data: OUTPUT) -> None:
    if want.keys() != data.keys():
        raise AssertionError(f"output names differ: {want.keys() ^ data.keys()}")
    for key, value in data.items():
        digest = sha(value)
        if want[key] != digest:
            raise AssertionError(f"{key}: expected {want[key]}, got {digest}; starts {value[:180]!r}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("-k", default=os.environ.get("FVDEP_UNCHANGED_CASE", ""))
    mode.add_argument("--record", action="store_true")
    args = parser.parse_args()
    start = time.monotonic()
    subprocess.run(["bash", "tools/pidns-check.sh"], cwd=ROOT, check=True)
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    with tempfile.TemporaryDirectory(prefix="unchanged-") as tmp:
        client = Client(Path(tmp))
        cases = client.cases()
        baseline = {} if args.record else expected()
        if args.record:
            entries = document((client.lib / "index.json").read_bytes())["operations"]
            if args.k or {(e["id"], e["version"]) for e in entries} != {(op, "1.0.0") for op in OPS}:
                raise ValueError("record the full suite only on the pre-U14 product")
        elif baseline.keys() != cases.keys():
            raise ValueError(f"case names differ: {baseline.keys() ^ cases.keys()}")
        lines, count, failures = [], 0, 0
        for name, case in cases.items():
            if args.k not in name:
                continue
            count += 1
            t = time.monotonic()
            try:
                data = case()
                if args.record:
                    lines.extend(f"{sha(value)}  {name}/{key}\n" for key, value in sorted(data.items()))
                else:
                    compare(baseline[name], data)
            except Exception as e:
                failures += 1
                print(f"FAIL {name} {time.monotonic() - t:.2f}s: {e!r}", flush=True)
            else:
                print(f"{'RECORD' if args.record else 'PASS'} {name} {time.monotonic() - t:.2f}s", flush=True)
        if not count:
            raise ValueError(f"no case matches {args.k!r}")
        if args.record and not failures:
            EXPECTED.write_text("".join(lines))
    print(f"unchanged: {count} cases, {failures} failed, {time.monotonic() - start:.2f}s")
    return int(failures != 0)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(f"FAIL unchanged.setup: {exc!r}", file=sys.stderr)
        sys.exit(1)

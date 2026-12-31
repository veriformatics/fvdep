#!/usr/bin/env python3
"""Make the tarball of one npm package (contract docs/contracts/U28-packages.md B + K).

Usage: python3 -I packages/pack.py <directory> --fvdep <program> --npm <program> --out <folder> [--write]
  <directory> = a package beside this file. The programs + proofs that its proof/fvdep.toml names = files of steps/.
  --write: `fvdep lock` first, then the new lock + the new record put into the tree (a deliberate change).
Prints the tarball's SHA-256 + name. Exit 1 = a difference, its cause on stderr, no tarball."""

from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
import tomllib
from pathlib import Path
from typing import Any, NoReturn

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
COMMENT = re.compile(r"\A(?://[^\n]*\n|\n)+")  # what the loader says of files that a package does not hold


def stop(why: str) -> NoReturn:
    raise SystemExit(f"pack: {why}")


def run(argv: list[str], cwd: Path, env: dict[str, str] | None = None) -> str:
    done = subprocess.run(argv, cwd=cwd, env=env, capture_output=True, text=True, timeout=7200, check=False)
    if done.returncode != 0:
        stop(f"{' '.join([Path(argv[0]).name, *argv[1:]])} exited {done.returncode}\n{done.stdout}{done.stderr}".rstrip())
    return done.stdout


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def contents(archive: Path) -> str:
    """What a tarball holds, whatever npm made of its order + its compression: one digest over each path + its bytes."""
    with tarfile.open(archive) as tar:
        held = {member.name: sha256(data.read()) for member in tar if (data := tar.extractfile(member))}
    return sha256(json.dumps(held, sort_keys=True).encode())


def once(text: str, old: str, new: str) -> str:
    if text.count(old) != 1:
        stop(f"{text.count(old)} times {old!r} where one was expected")
    return text.replace(old, new)


def sources(manifest: dict[str, Any]) -> dict[str, bytes]:
    """The Lean files that a project's modules name, by their path in the project."""
    modules = manifest["modules"].values()
    names = {name for one in modules for name in (*one["impl_modules"], *one["proof_modules"])}
    files = {name.replace(".", "/") + ".lean" for name in names}
    return {path: (ROOT / "steps" / path).read_bytes() for path in sorted(files)}


def lasting(record: bytes) -> dict[str, Any]:
    return {key: value for key, value in json.loads(record).items() if key != "built"}


def build(fvdep: str, name: str, project: Path, ids: list[str], out: Path) -> dict[str, bytes]:
    """What `build-wasm` writes: the record + the three files that it is about, each held against its digest."""
    run([fvdep, "build-wasm", *ids, "--name", name, "--out", str(out)], project)
    made = {part: (out / f"{name}.{part}").read_bytes() for part in ("wasm", "mjs", "d.mts", "wasm.json")}
    record = json.loads(made["wasm.json"])
    for part, key in (("wasm", "wasm"), ("mjs", "loader"), ("d.mts", "types")):
        if sha256(made[part]) != record[key]:
            stop(f"{name}.{part} is not the file of its record")
    return made


def entry(head: str, loader: str, wasm: bytes, glue: str, common: bool) -> bytes:
    """B2: one whole file. The two forms differ in "use strict" + in their last statement."""
    code = once(COMMENT.sub("", loader), "export function instantiate(", "function instantiate(")
    if common:
        glue, changed = re.subn(r"^export (?:default )?(.+;)\n\Z", r"module.exports = \1\n", glue, flags=re.M)
        if changed != 1:
            stop("the glue does not end in its export")
    call = (HERE / "call.js").read_text(encoding="utf-8")
    text = base64.b64encode(wasm).decode()
    strict = '"use strict";\n\n' if common else ""
    return f'{head}\n\n{strict}{code}\nconst wasm =\n  "{text}";\n\n{call}\n{glue}'.encode()


def members(package: Path, name: str, built: dict[str, bytes], lock: bytes, record: bytes) -> dict[str, bytes]:
    """B1: every file of the tarball."""
    about = json.loads((package / "package.json").read_text(encoding="utf-8"))
    head = (f"// {about['name']} {about['version']}: {about['description']}\n"
            "// README.md says what is proven and what is trusted. NOTICE.md names what this file holds.")
    glue = (package / "glue.mjs").read_text(encoding="utf-8")
    loader = built["mjs"].decode()
    types = (package / "index.d.mts").read_text(encoding="utf-8")
    manifest = (package / "proof/fvdep.toml").read_bytes()
    return {
        **{file: (package / file).read_bytes() for file in ("package.json", "README.md")},
        "LICENSE": (ROOT / "LICENSE").read_bytes(),
        "NOTICE.md": (HERE / "NOTICE.md").read_bytes(),
        "index.mjs": entry(head, loader, built["wasm"], glue, common=False),
        "index.cjs": entry(head, loader, built["wasm"], glue, common=True),
        "index.d.mts": types.encode(),
        "index.d.cts": re.sub(r"^export default (.+;)$", r"export = \1", types, flags=re.M).encode(),
        f"{name}.wasm.json": record,
        "proof/fvdep.toml": manifest,
        "proof/fvdep.lock": lock,
        **{f"proof/{path}": data for path, data in sources(tomllib.loads(manifest.decode())).items()}}


def put(at: Path, files: dict[str, bytes]) -> None:
    for path, data in files.items():
        (at / path).parent.mkdir(parents=True, exist_ok=True)
        (at / path).write_bytes(data)
        (at / path).chmod(0o644)


def pack(npm: str, folder: Path, files: dict[str, bytes], tmp: Path) -> Path:
    """npm's archive of these files, read back member by member (K3)."""
    put(folder, files)
    for private in ("home", "tar"):
        (tmp / private).mkdir()
    kept = {key: value for key, value in os.environ.items() if not key.lower().startswith(("npm_", "node_"))}
    env = kept | {"PATH": f"{Path(npm).resolve().parent}{os.pathsep}{os.environ['PATH']}", "HOME": str(tmp / "home"),
                  "npm_config_userconfig": os.devnull, "npm_config_globalconfig": str(tmp / "none"),
                  "npm_config_cache": str(tmp / "cache"), "npm_config_update_notifier": "false"}
    run([npm, "pack", "--offline", "--ignore-scripts", "--pack-destination", str(tmp / "tar")], folder, env)
    [archive] = (tmp / "tar").iterdir()
    left = {f"package/{path}": data for path, data in files.items()}
    with tarfile.open(archive) as tar:
        for member in tar:
            wanted = left.pop(member.name, None)
            if wanted is None:
                stop(f"the tarball holds {member.name}")
            if not member.isreg() or stat.S_IMODE(member.mode) != 0o644:
                stop(f"{member.name} is no regular file of mode 0644")
            held = tar.extractfile(member)
            if held is None or held.read() != wanted:
                stop(f"{member.name} differs from what was packed")
    if left:
        stop(f"the tarball lacks {', '.join(left)}")
    return archive


def main() -> int:
    ask = argparse.ArgumentParser(prog="pack.py", description="Make the tarball of one npm package.")
    ask.add_argument("directory", choices=sorted(p.parent.name for p in HERE.glob("*/package.json")))
    ask.add_argument("--fvdep", required=True)
    ask.add_argument("--npm", required=True)
    ask.add_argument("--out", required=True, type=Path)
    ask.add_argument("--write", action="store_true")
    asked = ask.parse_args()
    name = asked.directory
    package = HERE / name
    manifest = (package / "proof/fvdep.toml").read_bytes()
    kept = package / f"{name}.wasm.json"
    fvdep = shutil.which(asked.fvdep) or stop(f"no program {asked.fvdep}")
    npm = shutil.which(asked.npm) or stop(f"no program {asked.npm}")
    with tempfile.TemporaryDirectory() as made:
        tmp = Path(made)
        project = tmp / "project"
        files = {"fvdep.toml": manifest, **sources(tomllib.loads(manifest.decode()))}
        if (package / "proof/fvdep.lock").exists():
            files["fvdep.lock"] = (package / "proof/fvdep.lock").read_bytes()
        put(project, files)
        if asked.write:
            run([os.path.abspath(fvdep), "lock"], project)
        built = build(os.path.abspath(fvdep), name, project, sorted(tomllib.loads(manifest.decode())["modules"]), tmp / "build")
        lock = (project / "fvdep.lock").read_bytes()
        if asked.write:
            put(package, {"proof/fvdep.lock": lock, kept.name: built["wasm.json"]})
        elif not kept.exists() or lasting(kept.read_bytes()) != lasting(built["wasm.json"]):
            stop(f"the build differs from packages/{name}/{kept.name}: {built['wasm.json'].decode().rstrip()}")
        archive = pack(os.path.abspath(npm), tmp / "package", members(package, name, built, lock, kept.read_bytes()), tmp)
        asked.out.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(archive, asked.out / archive.name)
        print(f"{sha256(archive.read_bytes())}  {archive.name}")
    return 0


if __name__ == "__main__":
    sys.exit(main())

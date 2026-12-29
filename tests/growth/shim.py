"""Executable fixture copied to case-local PATH; dispatch by executable name."""
from __future__ import annotations

import json
import os
from pathlib import Path
import sys
import time
from typing import Any


def append(log: Path, row: dict[str, Any]) -> None:
    fd = os.open(log, os.O_APPEND | os.O_CREAT | os.O_WRONLY, 0o600)
    try:
        data = (json.dumps(row, ensure_ascii=True) + "\n").encode()
        assert os.write(fd, data) == len(data)
    finally:
        os.close(fd)


def block(gate: Path) -> None:
    gate.with_suffix(".ready").write_text(str(os.getpid()), encoding="ascii")
    # Ends a shim whose case died; a live one holds it for as long as its own commands take.
    deadline = time.monotonic() + 1800
    while not gate.with_suffix(".release").exists() and not gate.with_suffix(".cancel").exists():
        if time.monotonic() >= deadline:
            raise TimeoutError(f"fixture rendezvous not released: {gate.name}")
        time.sleep(0.01)
    gate.with_suffix(".done").touch()
    if gate.with_suffix(".cancel").exists():
        raise SystemExit(96)


def process_env() -> dict[str, str]:
    # Raw exec environment: CPython can coerce the C locale by setting LC_CTYPE on startup.
    raw = Path("/proc/self/environ").read_bytes().split(b"\0")
    return {key.decode(errors="replace"): value.decode(errors="replace")
            for item in raw if b"=" in item for key, value in [item.split(b"=", 1)]}


def curl(root: Path, args: list[str]) -> int:
    url = args[-1] if args else ""
    routes = json.loads((root / "routes.json").read_bytes())
    route = routes.get(url)
    batch_file = root / "counts.json"
    if route is None and batch_file.is_file():
        batch = json.loads(batch_file.read_bytes())
        if url.startswith(batch["prefix"]):
            names = url.removeprefix(batch["prefix"]).split(",")
            if all(name in batch["counts"] for name in names):
                rows = {name: batch["counts"][name] for name in names}
                single = len(names) == 1
                response = rows[names[0]] if single else rows
                route = {"status": 404 if single and response is None else 200, "rc": 0, "err": "",
                         "size": None, "gate": None, "body": response}
    env = process_env()
    append(root / "calls.jsonl", {"args": args, "url": url, "env_keys": sorted(env),
                                  "lang": env.get("LANG"), "own_group": os.getpgrp() == os.getpid(),
                                  "mapped": route is not None})
    if route is None:
        print("test fixture has no HTTPS answer for this URL", file=sys.stderr)
        return 97
    if route["gate"] is not None:
        block(root / route["gate"])
    dest = Path(args[args.index("--output") + 1])
    assert dest.is_absolute() and dest.resolve().is_relative_to(root.parent), dest
    if route["size"] is not None:
        with dest.open("wb") as output:
            output.truncate(route["size"])
    elif "body" in route:
        dest.write_bytes(json.dumps(route["body"], separators=(",", ":")).encode())
    else:
        dest.write_bytes((root / route["file"]).read_bytes())
    if route["err"]:
        sys.stderr.write(route["err"])
    sys.stdout.write(str(route["status"]))
    return int(route["rc"])


def wrapper(root: Path, args: list[str], name: str) -> int:
    plan = json.loads((root / (name + ".json")).read_bytes())
    env = process_env()
    matches = all(arg in args for arg in plan["match"])
    append(root / (name + ".jsonl"), {"args": args, "matches": matches,
        "own_group": os.getpgrp() == os.getpid(),
        "global": env.get("GIT_CONFIG_GLOBAL"), "nosystem": env.get("GIT_CONFIG_NOSYSTEM"),
        "selector": "GIT_WORK_TREE" in env})
    if matches:
        log = (root / (name + ".jsonl")).read_bytes().splitlines()
        count = sum(json.loads(line)["matches"] for line in log)
        if count == plan["nth"]:
            if plan["gate"] is not None:
                block(root / plan["gate"])
            if plan["rc"] is not None:
                print("fixture: refused child start", file=sys.stderr)
                return int(plan["rc"])
    # Never runs a build outside the real sandbox. This shim observes or refuses a launch.
    os.execv(plan["real"], [plan["real"], *args])


if __name__ == "__main__":
    source = Path(__file__).resolve()
    action = curl(source.parent, sys.argv[1:]) if source.name == "curl" else wrapper(
        source.parent, sys.argv[1:], source.name)
    sys.exit(action)
#!/usr/bin/env python3
"""No personal label of the maintainer reaches the public repository (gate stage `privacy`;
tools/ci-gate.sh before it pushes): the labels = the denylist outside the tree, one per line (plain
text, compared without case; blank lines + `#` comments skipped), FVDEP_PRIVATE_LABELS or
~/.config/fvdep/private-labels. Scanned: every tracked + untracked-unignored file (its path, its
bytes or its link target) and every commit HEAD reaches (message, author + committer). Prints
`privacy: <file>:<line>` | `privacy: commit <id>` per hit, never the label or the line: CI logs are
public. rc 0 = clean, or no denylist on this host (`privacy: SKIP: …`, a CI runner), 1 = a hit, 2 = an
unreadable or empty denylist, or git failed. Usage: python3 -I tools/check-privacy.py (cwd = the tree)."""
from __future__ import annotations

import os
from pathlib import Path
import subprocess
import sys


def git(*args: str) -> bytes:
    return subprocess.run(["git", *args], capture_output=True, check=True).stdout


def labels(path: Path) -> list[bytes]:
    lines = (raw.strip().lower() for raw in path.read_bytes().splitlines())
    return [x for x in lines if x and not x.startswith(b"#")]


def hit(data: bytes, deny: list[bytes]) -> bool:
    low = data.lower()
    return any(x in low for x in deny)


def files(deny: list[bytes]) -> list[str]:
    """Per file: its path holding a label (the path itself then stays unprinted), else its lines."""
    found = []
    listed = git("ls-files", "-co", "--exclude-standard", "--deduplicate", "-z").split(b"\0")
    for i, raw in enumerate(sorted(filter(None, listed))):
        if hit(raw, deny):
            found.append(f"path {i + 1} of the sorted file list")
            continue
        path = Path(os.fsdecode(raw))
        name = raw.decode("utf-8", "backslashreplace")
        if path.is_symlink():
            data = os.fsencode(os.readlink(path))
        elif path.is_file():
            data = path.read_bytes()
        else:
            continue  # deleted in the working tree, or a submodule directory
        if hit(data, deny):
            found += [f"{name}:{n}" for n, line in enumerate(data.split(b"\n"), 1) if hit(line, deny)]
    return found


def commits(deny: list[bytes]) -> list[str]:
    out = git("log", "--format=%H%x01%an%x01%ae%x01%cn%x01%ce%x01%B%x00", "HEAD")
    return [f"commit {rec.strip()[:12].decode()}" for rec in out.split(b"\0")
            if rec.strip() and hit(rec.strip()[40:], deny)]


def main() -> int:
    env = os.environ.get("FVDEP_PRIVATE_LABELS")
    source = Path(env) if env else Path.home() / ".config/fvdep/private-labels"
    named = "FVDEP_PRIVATE_LABELS" if env else "~/.config/fvdep/private-labels"
    if not os.path.lexists(source):
        print(f"privacy: SKIP: no denylist on this host ({named})")
        return 0
    try:
        deny = labels(source)
    except OSError as e:
        print(f"privacy: the denylist ({named}) is unreadable: {e.strerror}", file=sys.stderr)
        return 2
    if not deny:
        print(f"privacy: the denylist ({named}) holds no label", file=sys.stderr)
        return 2
    try:
        found = files(deny) + commits(deny)
    except subprocess.CalledProcessError as e:
        print(f"privacy: git {e.cmd[1]} failed (exit {e.returncode})", file=sys.stderr)
        return 2
    for where in found:
        print(f"privacy: {where}")
    if not found:
        print(f"privacy: {len(deny)} labels, no hit")
    return 1 if found else 0


if __name__ == "__main__":
    sys.exit(main())

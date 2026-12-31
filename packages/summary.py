#!/usr/bin/env python3
"""What a release run made (contract docs/contracts/U29-release.md R5, P4).

Usage: python3 -I packages/summary.py <folder>                  the run's summary (Markdown), for the person who approves
       python3 -I packages/summary.py --row <tarball> <commit>  the tarball's row of packages/released.tsv"""

from __future__ import annotations

import base64
import hashlib
import json
import os
import sys
import tarfile
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parent))
import pack  # noqa: E402 — beside this file: -I leaves its directory out

TEXT = """## {count} for npm

| Package | Version | SHASUM | Size |
| --- | --- | --- | --- |
{rows}

This run built them from commit `{commit}`, checked the proofs and ran all package tests on exactly
these files.

{next}

<details><summary>Digests</summary>

{digests}

</details>
"""
STAGED = """The run puts these into npm's waiting area: {asked}. A maintainer must approve each of them:

1. Sign in to [npmjs.com](https://www.npmjs.com/) and open **Staged Packages** in the account settings.
2. Compare the version and the SHASUM with this table.
3. Click **Approve** and confirm with your security key.

To stop a version, click **Reject**. Nothing is public before the approval."""


def about(archive: Path) -> dict[str, Any]:
    with tarfile.open(archive) as tar:
        inside = tar.extractfile("package/package.json")
        assert inside is not None, archive.name
        return json.load(inside)


def integrity(data: bytes) -> str:
    return "sha512-" + base64.b64encode(hashlib.sha512(data).digest()).decode()


def summary(folder: Path) -> str:
    rows, digests = [], []
    for archive in sorted(folder.glob("*.tgz")):
        data, package = archive.read_bytes(), about(archive)
        rows.append(f"| `{package['name']}` | {package['version']} | `{hashlib.sha1(data).hexdigest()}` | {len(data) / 1000:.1f} kB |")
        digests += [f"- `{archive.name}`", f"  - SHA-256 `{pack.sha256(data)}`", f"  - integrity `{integrity(data)}`"]
    asked = os.environ.get("STAGED")
    then = STAGED.format(asked=asked) if asked else "This run puts nothing into npm's waiting area."
    count = "One package" if len(rows) == 1 else f"{len(rows)} packages"
    return TEXT.format(count=count, rows="\n".join(rows), next=then, commit=os.environ.get("GITHUB_SHA", "(no commit)"),
                       digests="\n".join(digests))


def row(archive: Path, commit: str) -> str:
    package = about(archive)
    return "\t".join([package["name"], package["version"], pack.contents(archive), integrity(archive.read_bytes()), commit])


def main() -> int:
    match sys.argv[1:]:
        case ["--row", archive, commit]:
            print(row(Path(archive), commit))
        case [folder] if Path(folder).is_dir():
            print(summary(Path(folder)))
        case _:
            print(__doc__, file=sys.stderr)
            return 2
    return 0


if __name__ == "__main__":
    sys.exit(main())

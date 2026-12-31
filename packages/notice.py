#!/usr/bin/env python3
"""packages/NOTICE.md from the pinned Lean toolchain (contract docs/contracts/U28-packages.md B5): whose code the modules
hold beside fvdep's own. Usage: python3 -I packages/notice.py [--write]; without it: exit 1 when the file differs."""

from __future__ import annotations

import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LINE = re.compile(r"^ *(Copyright .*?) *$", re.M)
TEXT = """# Notices

The files `index.mjs` and `index.cjs` of this package hold a WebAssembly module and the JavaScript
that calls it. Their code comes from two sources.

## fvdep

The programs and their proofs, the WebAssembly runtime, the JavaScript and the types are parts of
[fvdep](https://github.com/veriformatics/fvdep). Their licence is Apache-2.0 with the LLVM exceptions.
The file `LICENSE` holds its text.

## Lean

The module also holds code that is compiled from the library of
[Lean](https://github.com/leanprover/lean4) {version} (its parts `Init` and `Std`) and from Lean's header
file `lean.h`. fvdep changed none of these sources. Lean's compiler and clang turned them into
WebAssembly. Their licence is Apache-2.0. The LLVM exceptions of fvdep's licence do not cover them.

These are the copyright lines of the sources of `Init`, `Std` and `lean.h`. A module holds code from some
of these files.

```text
{lines}
```

The text of Lean's licence:

```text
{licence}
```
"""


def notice(lean: Path, version: str) -> str:
    library = lean / "src/lean"
    files = [lean / "include/lean/lean.h", *(library / "Init").rglob("*.lean"), *(library / "Std").rglob("*.lean")]
    lines = sorted({line for f in files for line in LINE.findall(f.read_text(encoding="utf-8"))})
    return TEXT.format(version=version, lines="\n".join(lines),
                       licence=(lean / "LICENSE").read_text(encoding="utf-8").rstrip())


def main() -> int:
    pinned = (HERE.parent / "lean-toolchain").read_text(encoding="utf-8").strip()
    prefix = subprocess.run(["lean", "--print-prefix"], cwd=HERE.parent, capture_output=True, text=True, check=True).stdout.strip()
    made = notice(Path(prefix), pinned.rsplit(":v", 1)[1])
    kept = HERE / "NOTICE.md"
    if sys.argv[1:] == ["--write"]:
        kept.write_text(made, encoding="utf-8")
    elif not kept.exists() or kept.read_text(encoding="utf-8") != made:
        print("notice: packages/NOTICE.md differs from what the toolchain says: python3 -I packages/notice.py --write", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())

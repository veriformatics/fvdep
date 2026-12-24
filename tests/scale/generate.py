#!/usr/bin/env python3
"""A synthetic library at growth scale (contract docs/contracts/U4-library.md C1; campaign tier).

The library of a checkout + N copies of every versioned entry, each copy one patch version up:
`Fvdep.Base64.Encode.V1_0_0` -> `…V1_0_k` with its shared modules, registry entry, proofs + proof
registry, so a copy costs what its original costs (declarations, build + kernel work). The version
is the only thing a copy changes: ids, statements + package measurements stay.

Usage: generate.py <copies> <new directory> [<checkout>]"""
from pathlib import Path
import re
import shutil
import sys

TREES = ("Fvdep", "FvdepPreview", "FvdepProofs")
#: Modules every copy shares: the ABI shapes, the profile combinators + the one structure type the
#: protocol's signature table names (`FvdepCore.Protocol.tyOf`: a copy of it is not encodable).
SHARED = ("Fvdep/Abi/", "Fvdep/Profile/", "Fvdep/Semver/Version/")
MODULE = re.compile(r"(?<!Fvdep\.Abi\.)(?<!Fvdep\.Profile\.)(?<!Fvdep\.Semver\.Version\.)\bV(\d+)_(\d+)_0\b")
#: A registry entry's own version + the contract versions its operations name.
ENTRY = re.compile(r'(version := "|contract := "[^"@]+@)(\d+)\.(\d+)\.0"')
LISTS = re.compile(r"(def (?:modules|profiles) : [^\n]*:=\n)(.*?)(?=\n\n)", re.S)


def copies(count: int, out: Path, repo: Path) -> dict[str, int]:
    out.mkdir(parents=True)
    for name in TREES:
        shutil.copytree(repo / name, out / name)
        shutil.copy2(repo / (name + ".lean"), out / (name + ".lean"))
    for name in ("lean-toolchain", "lakefile.lean"):
        shutil.copy2(repo / name, out / name)
    versioned = [path.relative_to(repo).as_posix() for name in TREES
                 for path in sorted((repo / name).rglob("V*_0.lean"))]
    versioned = [path for path in versioned if not path.startswith(SHARED)]
    for path in versioned:
        text = (repo / path).read_text()
        for k in range(1, count + 1):
            body = MODULE.sub(rf"V\1_\2_{k}", text)
            if "/Registry/" in path:
                body = ENTRY.sub(rf'\g<1>\2.\3.{k}"', body)
            (out / MODULE.sub(rf"V\1_\2_{k}", path)).write_text(body)
    for path in ("Fvdep/Registry.lean", "FvdepPreview/Registry.lean", "FvdepProofs.lean"):
        text = (repo / path).read_text()
        lines = [line for line in text.splitlines() if line.startswith("import ")]
        extra = {MODULE.sub(rf"V\1_\2_{k}", line) for line in lines for k in range(1, count + 1)}
        text = "".join(line + "\n" for line in sorted(extra - set(lines))) + text
        text = LISTS.sub(lambda m: m[1] + "\n    ++ ".join(
            [m[2]] + [MODULE.sub(rf"V\1_\2_{k}", m[2].strip()) for k in range(1, count + 1)]), text)
        (out / path).write_text(text)
    return {"files": sum(1 for name in TREES for _ in (out / name).rglob("*.lean")),
            "entries": sum((out / path).read_text().count(".entry")
                           for path in ("Fvdep/Registry.lean", "FvdepPreview/Registry.lean"))}


if __name__ == "__main__":
    if len(sys.argv) not in (3, 4):
        sys.exit("usage: generate.py <copies> <new directory> [<checkout>]")
    made = copies(int(sys.argv[1]), Path(sys.argv[2]),
                  Path(sys.argv[3] if len(sys.argv) == 4 else Path(__file__).resolve().parents[2]))
    print(" ".join(f"{key}={value}" for key, value in made.items()))

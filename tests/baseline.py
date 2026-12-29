"""The library with the first version of each operation alone, for a suite that adds versions of its own (`1.1.0`, …):
the versions that the library gains later never meet the suite's."""

import json
import re
from pathlib import Path

ENTRY = re.compile(r"Fvdep\.Registry\.([\w.]+)\.V(\d+)_(\d+)_(\d+)\.entry\b")


def path(root: Path, module: str) -> Path:
    return root / (module.replace(".", "/") + ".lean")


def first_versions(root: Path) -> None:
    """Drops each later version of an operation from the library copy `root`: its place in the registry, its modules,
    its rows in `index.json` + the feed. The result = what `fvdep index` writes for the smaller library."""
    registry = path(root, "Fvdep.Registry")
    text = registry.read_text(encoding="utf-8")
    [listed] = re.findall(r"^def modules .*?\n\n", text, re.MULTILINE | re.DOTALL)
    versions: dict[str, list[tuple[int, ...]]] = {}
    for op, *version in ENTRY.findall(listed):
        versions.setdefault(op, []).append(tuple(map(int, version)))
    late = {f"{op}.V" + "_".join(map(str, v)): ".".join(map(str, v))
            for op, all_ in versions.items() for v in all_ if v != min(all_)}
    kept = [e.group(0) for e in ENTRY.finditer(listed) if e.group(0)[len("Fvdep.Registry."):-len(".entry")] not in late]
    head = listed[:listed.index(":=")]
    registry.write_text(text.replace(listed, f"{head}:=\n  [" + ",\n    ".join(kept) + "]\n\n"), encoding="utf-8")
    ids = set()
    gone = set()
    for name, version in late.items():
        entry = path(root, f"Fvdep.Registry.{name}")
        [id_] = re.findall(r'\bid := "([^"]+)"', entry.read_text(encoding="utf-8"))
        ids.add((id_, version))
        for module in (f"Fvdep.Registry.{name}", f"Fvdep.{name}", f"FvdepProofs.Registry.{name}", f"FvdepProofs.{name}"):
            path(root, module).unlink()
            gone.add(f"import {module}")
    for name in ("Fvdep.Registry", "Fvdep", "FvdepProofs"):
        file = path(root, name)
        lines = file.read_text(encoding="utf-8").splitlines(keepends=True)
        file.write_text("".join(line for line in lines if line.strip() not in gone), encoding="utf-8")
    for name in ("index.json", "lifecycle-v1.json"):
        file = root / name
        if file.exists():
            value = json.loads(file.read_bytes())
            value["operations"] = [row for row in value["operations"] if (row["id"], row["version"]) not in ids]
            file.write_text(json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n",
                            encoding="utf-8")

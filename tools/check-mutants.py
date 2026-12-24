#!/usr/bin/env python3
"""Each credit script's mutants still apply (gate stage `mutants`): the gate never runs those scripts, so
an edit whose anchor drifted would mutate nothing + the credit it once gave would stand unseen. Every
`tests/**/mutants.py` holds a table `MUTANTS` = rows (label, edits, …), edits = (path, old, new); over the
tree, in memory, each row's edits apply in order, each anchor exactly once + changing the file. No build,
no write. Prints `mutants: <script>: <key>: <path>: <why>` per finding. rc 0 = every edit applies, 1 = a
finding, a script without such a table, or no script. Usage: python3 -I tools/check-mutants.py"""
from __future__ import annotations

from pathlib import Path
import runpy
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent


def drift(row: tuple) -> list[str]:
    key, edits = row[0].split()[0], row[1]
    texts: dict[str, str] = {}
    out = []
    for path, old, new in edits:
        if path not in texts:
            file = ROOT / path
            if not file.is_file():
                out.append(f"{key}: {path}: no such file")
                continue
            texts[path] = file.read_text(encoding="utf-8")
        n = texts[path].count(old)
        if n != 1:
            out.append(f"{key}: {path}: anchor found {n} times: {old.strip().splitlines()[0][:80]}")
        elif old == new:
            out.append(f"{key}: {path}: the edit changes nothing")
        texts[path] = texts[path].replace(old, new, 1)
    return out


def main() -> int:
    listed = subprocess.run(["git", "ls-files", "-co", "--exclude-standard", "--", "tests/**/mutants.py"],
                            cwd=ROOT, capture_output=True, text=True, check=True).stdout.split()
    scripts = [s for s in listed if (ROOT / s).is_file()]
    findings = [] if scripts else ["no tests/**/mutants.py"]
    rows = 0
    for script in scripts:
        table = runpy.run_path(str(ROOT / script), run_name="mutants").get("MUTANTS")
        if not isinstance(table, list) or not table:
            findings.append(f"{script}: no table MUTANTS to check")
            continue
        rows += len(table)
        findings += [f"{script}: {x}" for row in table for x in drift(row)]
    for x in findings:
        print(f"mutants: {x}", file=sys.stderr)
    if not findings:
        print(f"mutants: {rows} mutants of {len(scripts)} scripts apply")
    return 1 if findings else 0


if __name__ == "__main__":
    sys.exit(main())

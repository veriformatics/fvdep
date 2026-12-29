#!/usr/bin/env python3
"""Assemble web/data.js for the viewers: Lean sources + content.json + the two records that
measure.sh writes (measured.tsv: speed + memory; audit.jsonl: statements + axioms).
Usage: python3 build.py   (from any directory; standard library alone)"""

import difflib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent


def body(path: Path) -> str:
    """The module without its imports, namespace lines + module comments."""
    text = path.read_text()
    text = re.sub(r"/-!.*?-/\n", "", text, flags=re.S)
    lines = [
        line
        for line in text.split("\n")
        if not re.match(r"(import|namespace|end|open)\b", line)
    ]
    return re.sub(r"\n{3,}", "\n\n", "\n".join(lines)).strip()


def bare(code: str) -> str:
    """Code without comments + blank lines."""
    code = re.sub(r"/--.*?-/\n?", "", code, flags=re.S)
    return "\n".join(line for line in code.split("\n") if line.strip())


def tokens(code: str) -> int:
    return len(re.findall(r"[\w.!?']+|[^\w\s]+", bare(code)))


def definitions(code: str) -> list[str]:
    return re.findall(r"^(?:def|theorem|inductive|structure) (\S+)", code, flags=re.M)


def declaration(code: str, name: str) -> str:
    """One declaration with its comment."""
    for block in re.split(r"\n\n", code):
        if re.search(rf"^def {re.escape(name)}\b", block, flags=re.M):
            return block.strip()
    raise SystemExit(f"no declaration {name}")


def difference(old: str, new: str) -> list[dict]:
    """Line difference: kind = same | removed | added."""
    rows = []
    a, b = old.split("\n"), new.split("\n")
    for op, i1, i2, j1, j2 in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
        if op == "equal":
            rows += [{"kind": "same", "text": t} for t in a[i1:i2]]
        else:
            rows += [{"kind": "removed", "text": t} for t in a[i1:i2]]
            rows += [{"kind": "added", "text": t} for t in b[j1:j2]]
    return rows


def main() -> None:
    content = json.loads((HERE / "content.json").read_text())
    measured, host = {}, {}
    for line in (HERE / "measured.tsv").read_text().splitlines():
        cells = line.split("\t")
        if cells[0].startswith("#"):
            host[cells[0][1:]] = cells[1]
        else:
            measured.setdefault(cells[0], {})[int(cells[1])] = {
                "nanoseconds": int(cells[2]),
                "memoryKiB": int(cells[3]),
            }
    audit = {}
    for line in (HERE / "audit.jsonl").read_text().splitlines():
        row = json.loads(line)
        audit[row["name"]] = row
    standard_axioms = {"propext", "Classical.choice", "Quot.sound"}

    def proof(theorem: str, lines: int | None = None) -> dict:
        row = audit.get(theorem)
        good = row is not None and set(row["axioms"]) <= standard_axioms
        out = {
            "status": "proven" if good else "not proven",
            "theorem": theorem,
            "statement": row["statement"] if row else None,
        }
        if lines is not None:
            out["lines"] = lines
        return out

    for operation in content["operations"]:
        area, name = operation["module"].split("/")
        page = body(HERE / "Steps" / area / "Statement.lean")
        statement = operation["statement"]
        statement["lean"] = declaration(page, statement["relation"])
        statement["correctLean"] = declaration(page, statement["correct"])
        if "bytes" in statement:
            statement["bytes"]["lean"] = declaration(page, statement["bytes"]["correct"])
        statement["helpers"] = [
            {"name": n, "lean": declaration(page, n)} for n in statement["helpers"]
        ]
        statement["library"] = {
            "id": f"{operation['id']}@1.0.0",
            "plain": f"Step 1 gives the same result as the library's {operation['id']}@1.0.0 for every input.",
            **proof(f"Steps.Proof.Library.{name.lower()}"),
        }
        statement["only"].update(proof(statement["only"]["theorem"]))
        previous, first = None, None
        for number, step in enumerate(operation["steps"], 1):
            path = HERE / "Steps" / area / name / f"S{number}.lean"
            proofs = HERE / "Steps" / "Proof" / name / f"S{number}.lean"
            code = body(path)
            step["number"] = number
            step["code"] = code
            step["lines"] = len(bare(code).split("\n"))
            step["tokens"] = tokens(code)
            step["definitions"] = definitions(code)
            step["data"] = "byte arrays" if "ByteArray" in code else "lists"
            step["proof"] = proof(
                f"Steps.Proof.{name}.S{number}.correct",
                len(bare(body(proofs)).split("\n")) if proofs.exists() else 0,
            )
            step["change"] = None if previous is None else difference(previous, code)
            rows = measured.get(f"{name.lower()}/{number}", {})
            step["speed"] = {
                str(size): {
                    "megabytesPerSecond": round(size / row["nanoseconds"] * 1000, 2),
                    "milliseconds": round(row["nanoseconds"] / 1e6, 3),
                    "memoryMiB": round(row["memoryKiB"] / 1024, 1),
                }
                for size, row in rows.items()
            }
            now = step["speed"].get("1000000", {}).get("megabytesPerSecond")
            if now:
                before = operation["steps"][number - 2] if number > 1 else None
                first = first or now
                step["timesFirst"] = round(now / first, 1)
                step["timesPrevious"] = (
                    round(now / before["speed"]["1000000"]["megabytesPerSecond"], 1)
                    if before
                    else None
                )
            previous = code
    content["measured"] = host
    out = HERE / "web" / "data.js"
    out.parent.mkdir(exist_ok=True)
    out.write_text("window.STEPS = " + json.dumps(content, ensure_ascii=False, indent=1) + ";\n")
    for operation in content["operations"]:
        for step in operation["steps"]:
            print(
                operation["id"], step["number"], step["lines"], step["tokens"],
                step["proof"]["status"], step["proof"]["lines"],
                step["speed"].get("1000000", {}).get("megabytesPerSecond"), step.get("timesPrevious"),
            )


if __name__ == "__main__":
    main()

"""U7 Part B B·Q2 + U10 B3 (contracts docs/contracts/U7-judge.md, U10-profiles.md): admission's
qualification measurement, the launch profiles' targets included.
`fvdep-dev admit <lib> --measure <file>` (`fvdep admit`'s shipped plan + interpreter, its own
writes) ×N, one run at a time, each on a fresh FVDEP_CACHE outside the library, over two libraries:
`launch` = the checkout's library sources; `compat` = a positive compat fixture (that library +
`base64.encode@1.0.1`: 1.0.0's text again, `compat := some "1.0.0"`, its obligations + `new = old`
proved). Around each run: the shared slice's CPU (fvapi's share = the slice's minus this run's own)
+ the load average. Prints each run, then the maxima Q1's rule reads + the values it gives over the
union with Q1's E maxima. Exit 1 = a run whose exit code or stdout is not its expected ADMITTED
lines (or a kernel not accepting, a statement whose kernels did not run, another count of measured
statements, another set of deliberately open claims); 2 = usage.
Usage: python3 -I tests/admit/measure.py <fvdep-dev> [--runs N] [--keep DIR]."""
from __future__ import annotations

import math
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile
import time

REPO = Path(__file__).resolve().parents[2]
OPS = [f"ADMITTED {x}@1.0.0" for x in ("base64.encode", "base64.decode", "base64.encode_url",
                                      "base64.decode_url", "semver.parse", "semver.compare",
                                      "regexp.escape")]
# The profiles' lines (U10 B2: the published entries, then the previews, registry order each).
PROFILES = ["ADMITTED crates:base64@0.22.1@1.0.0", "ADMITTED cpython:base64@3.14@1.0.0",
            "ADMITTED npm:base64-js@1.5.1@1.0.0", "ADMITTED npm:base64-js@1.5.1@1.2.0",
            "ADMITTED npm:semver@7.7.3@1.0.0", "ADMITTED npm:semver@7.8.6@1.0.0",
            "ADMITTED npm:escape-string-regexp@5.0.0@1.0.0", "ADMITTED pypi:pyjwt@2.15.1@1.0.0",
            "ADMITTED crates:semver@1.0.28@1.0.0",
            "PREVIEW npm:base64-js@1.5.1@1.1.0: every claim proven",
            "PREVIEW npm:base64-js@1.5.1@1.3.0: no operations"]
LAUNCH = OPS + PROFILES
COMPAT = OPS[:1] + ["ADMITTED base64.encode@1.0.1"] + OPS[1:] + PROFILES
# Statements measured per run (`work` records: the contracts' obligations + the profiles' mapped
# claims = 82; compat + its 2 obligations + its compat) + the deliberately open claims (`open` records: an
# unmapped preview claim).
STATEMENTS = {"launch": 82, "compat": 85}
OPEN: set[tuple[str, str]] = set()
# Q4 (contract U7 Q): the E cases' maxima on the current toolchain — the judge suite ×3 (each kernel's
# wall, ms; S + G work, `E.abi.decode`'s) — the union below = these + admission's.
E_MS = {"lean": 9598, "con-leche": 4021, "nanoda": 2863}
E_WORK = 2219548
DECODE_NODES = 1000000  # B5's per-walk budget (U5b T's default)
SLICE = "fvapi_gate.slice"

SPEC = """import Fvdep.Base64.Rfc4648.V1_0_0

/-! `base64.encode@1.0.1` (B·Q2's compat fixture): 1.0.0's text again. -/

namespace Fvdep.Base64.Encode.V1_0_1

open Fvdep.Base64.Rfc4648.V1_0_0

def encode : List UInt8 → List Char := encodeWith standard

def bits : Prop := ∀ b : List UInt8, encode b = encodeBits standard b

def length : Prop := ∀ b : List UInt8, (encode b).length = 4 * ((b.length + 2) / 3)

end Fvdep.Base64.Encode.V1_0_1
"""
ENTRY = """import Fvdep.Abi.V1_0_0
import Fvdep.Base64.Encode.V1_0_1
import Fvdep.Registry.Types.V1

namespace Fvdep.Registry.Base64.Encode.V1_0_1

def entry : Fvdep.Registry.Types.V1.Module where
  id := "base64.encode"
  version := "1.0.1"
  spec := ``Fvdep.Base64.Encode.V1_0_1.encode
  obligations := [``Fvdep.Base64.Encode.V1_0_1.bits, ``Fvdep.Base64.Encode.V1_0_1.length]
  abi := some ``Fvdep.Abi.V1_0_0.encoder
  compat := some "1.0.0"

end Fvdep.Registry.Base64.Encode.V1_0_1
"""
PROOF = """import Fvdep.Base64.Encode.V1_0_0
import Fvdep.Base64.Encode.V1_0_1
import FvdepProofs.Base64.Rfc4648.V1_0_0

namespace FvdepProofs.Base64.Encode.V1_0_1

open Fvdep.Base64.Rfc4648.V1_0_0 FvdepProofs.Base64.Rfc4648.V1_0_0

theorem bits : Fvdep.Base64.Encode.V1_0_1.bits := by
  intro b
  exact encodeWith_encodeBits standard b

theorem length : Fvdep.Base64.Encode.V1_0_1.length := by
  intro b
  exact encodeWith_length standard b

theorem compat : Fvdep.Base64.Encode.V1_0_1.encode = Fvdep.Base64.Encode.V1_0_0.encode := rfl

end FvdepProofs.Base64.Encode.V1_0_1
"""
PROOFS = """import Fvdep.Registry.Base64.Encode.V1_0_1
import FvdepProofs.Base64.Encode.V1_0_1

namespace FvdepProofs.Registry.Base64.Encode.V1_0_1

def proofs : Fvdep.Registry.Types.V1.Proofs where
  obligations :=
    [(``Fvdep.Base64.Encode.V1_0_1.bits, ``FvdepProofs.Base64.Encode.V1_0_1.bits),
      (``Fvdep.Base64.Encode.V1_0_1.length, ``FvdepProofs.Base64.Encode.V1_0_1.length)]
  compat := some ``FvdepProofs.Base64.Encode.V1_0_1.compat

end FvdepProofs.Registry.Base64.Encode.V1_0_1
"""


def copy_library(dest: Path) -> None:
    """The checkout's library sources (stage `admit`'s copy: tracked + untracked, unignored)."""
    out = subprocess.run(["git", "ls-files", "-z", "-co", "--exclude-standard", "--",
                          "lean-toolchain", "Fvdep*"], cwd=REPO, capture_output=True, check=True)
    for rel in filter(None, out.stdout.decode().split("\0")):
        (dest / rel).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(REPO / rel, dest / rel)


def replace_once(path: Path, old: str, new: str) -> None:
    text = path.read_text(encoding="utf-8")
    if text.count(old) != 1:
        raise SystemExit(f"measure: {path.name}: the anchor {old!r} is not unique")
    path.write_text(text.replace(old, new), encoding="utf-8")


def compat_library(dest: Path) -> None:
    copy_library(dest)
    for rel, text in (("Fvdep/Base64/Encode/V1_0_1.lean", SPEC),
                      ("Fvdep/Registry/Base64/Encode/V1_0_1.lean", ENTRY),
                      ("FvdepProofs/Base64/Encode/V1_0_1.lean", PROOF),
                      ("FvdepProofs/Registry/Base64/Encode/V1_0_1.lean", PROOFS)):
        (dest / rel).write_text(text, encoding="utf-8")
    replace_once(dest / "Fvdep/Registry.lean", "import Fvdep.Registry.Base64.Encode.V1_0_0\n",
                 "import Fvdep.Registry.Base64.Encode.V1_0_0\n"
                 "import Fvdep.Registry.Base64.Encode.V1_0_1\n")
    replace_once(dest / "Fvdep/Registry.lean", "Fvdep.Registry.Base64.Encode.V1_0_0.entry,",
                 "Fvdep.Registry.Base64.Encode.V1_0_0.entry,\n"
                 "    Fvdep.Registry.Base64.Encode.V1_0_1.entry,")
    replace_once(dest / "FvdepProofs.lean", "import FvdepProofs.Registry.Base64.Encode.V1_0_0\n",
                 "import FvdepProofs.Registry.Base64.Encode.V1_0_0\n"
                 "import FvdepProofs.Registry.Base64.Encode.V1_0_1\n")


def slice_cpu() -> int | None:
    """The shared slice's CPU so far (ns), or None where systemd has no such slice."""
    try:
        out = subprocess.run(["systemctl", "show", SLICE, "-p", "CPUUsageNSec", "--value"],
                             capture_output=True, text=True, check=False).stdout.strip()
        return int(out)
    except (OSError, ValueError):
        return None


def children_cpu() -> float:
    ru = resource.getrusage(resource.RUSAGE_CHILDREN)
    return ru.ru_utime + ru.ru_stime


def run_one(dev: str, name: str, lib: Path, out: Path, want: list[str],
            statements: int) -> tuple[list[list[str]], list[str]]:
    """One measured admission → (its records, its problems), the run's line printed."""
    with tempfile.TemporaryDirectory() as cache:
        c0, u0, l0, t0 = slice_cpu(), children_cpu(), os.getloadavg(), time.monotonic()
        r = subprocess.run([dev, "admit", str(lib), "--measure", str(out)], capture_output=True,
                           text=True, env=os.environ | {"FVDEP_CACHE": cache}, check=False)
        t1, u1, l1, c1 = time.monotonic(), children_cpu(), os.getloadavg(), slice_cpu()
    wall, ours = t1 - t0, u1 - u0
    load = "unknown"
    if c0 is not None and c1 is not None:
        load = f"slice {(c1 - c0) / 1e9:.0f} CPU-s, ours {ours:.0f} CPU-s ⇒ fvapi ≈ " \
               f"{max(0.0, (c1 - c0) / 1e9 - ours) / wall:.2f} CPU"
    print(f"run {name}: exit {r.returncode}, {wall:.1f} s wall; {load}; load average "
          f"{l0[0]:.1f} → {l1[0]:.1f}", flush=True)
    problems = []
    if r.returncode != 0 or r.stdout.splitlines() != want:
        problems.append(f"{name}: exit {r.returncode}, stdout {r.stdout.splitlines()!r}; "
                        f"stderr tail {r.stderr.splitlines()[-3:]!r}")
    recs = [line.split("\t") for line in out.read_text(encoding="utf-8").splitlines() if line] \
        if out.exists() else []
    measured = sum(1 for x in recs if x[0] == "work")
    opens = {(x[1], x[2]) for x in recs if x[0] == "open" and len(x) > 2}
    if measured != statements:
        problems.append(f"{name}: {measured} measured statements, expected {statements}")
    if opens != OPEN:
        problems.append(f"{name}: open claims {sorted(opens)}, expected {sorted(OPEN)}")
    return recs, problems


def main() -> int:
    args = sys.argv[1:]
    if not args or args[0].startswith("-"):
        print(__doc__)
        return 2
    dev, rest = args[0], args[1:]
    runs = int(rest[rest.index("--runs") + 1]) if "--runs" in rest else 3
    keep = Path(rest[rest.index("--keep") + 1]) if "--keep" in rest else None
    with tempfile.TemporaryDirectory() as tmp:
        libs = {"launch": Path(tmp) / "launch", "compat": Path(tmp) / "compat"}
        copy_library(libs["launch"])
        compat_library(libs["compat"])
        wants = {"launch": LAUNCH, "compat": COMPAT}
        outdir = keep or Path(tmp) / "records"
        outdir.mkdir(parents=True, exist_ok=True)
        recs: list[list[str]] = []
        problems: list[str] = []
        for i in range(1, runs + 1):
            for name, lib in libs.items():
                rs, ps = run_one(dev, f"{name}-{i}", lib, outdir / f"{name}-{i}.tsv", wants[name],
                                 STATEMENTS[name])
                recs += [[name] + x for x in rs]
                problems += ps
    return report(recs, problems)


def maxima(rows: list[list[str]], key: int, val: int) -> dict[str, int]:
    out: dict[str, int] = {}
    for r in rows:
        out[r[key]] = max(out.get(r[key], 0), int(r[val]))
    return out


def report(recs: list[list[str]], problems: list[str]) -> int:
    by = {k: [r[1:] for r in recs if r[1] == k]
          for k in ("kernel", "work", "size", "walk", "effect", "peak", "total")}
    kern = by["kernel"]
    problems += [f"kernel {r[2]} on {r[1][:12]}: {r[4]}" for r in kern if r[4] != "accept"]
    adm_ms = maxima(kern, 2, 3)
    print(f"kernels: {len(kern)} runs; max ms " + ", ".join(f"{k} {v}" for k, v in adm_ms.items()))
    print("peaks (KiB, the largest single process): " +
          ", ".join(f"{k} {v}" for k, v in maxima(kern, 2, 5).items()) +
          f"; supervisor {max([int(r[1]) for r in by['peak']], default=0)}")
    work = by["work"]
    problems += [f"work {r[1]} {r[2]}: kernels not run" for r in work if r[4] != "true"]
    kinds = maxima([[r[2].split()[0], r[3]] for r in work], 0, 1)
    adm_work = max([int(r[3]) for r in work], default=0)
    print(f"work: {len(work)} statements; max {adm_work} (" +
          ", ".join(f"{k} {v}" for k, v in kinds.items()) + ")")
    print(f"bound: max {max([int(r[6]) for r in work], default=0)} units always suffice (contract "
          "U7 X10)")
    opaques = sorted({o for r in work for o in r[5].split(",") if o})
    print(f"opaques reached: {', '.join(opaques) or 'none'}")
    print("sizes: " + ", ".join(f"{k} max {v} B" for k, v in maxima(by["size"], 1, 3).items()))
    walks = [r for r in by["walk"] if r[3] != "over"]
    problems += [f"walk {r[1]} {r[2]}: past the measurement budget"
                 for r in by["walk"] if r[3] == "over"]
    wmax: dict[str, int] = {}
    for r in walks:
        cls = r[2].split()[0]
        wmax[cls] = max(wmax.get(cls, 0), int(r[3]))
    print("decode walks: " + ", ".join(f"{k} max {v}" for k, v in wmax.items()))
    print("effects: " + ", ".join(f"{k} max {v} ms" for k, v in maxima(by["effect"], 1, 2).items()))
    print("totals (ms): " + ", ".join(r[1] for r in by["total"]))
    deadlines = {k: max(60, math.ceil(max(E_MS[k], adm_ms.get(k, 0)) * 10 / 1000)) for k in E_MS}
    w = math.ceil(max(E_WORK, adm_work) * 10)
    walk_max = max(wmax.values(), default=0)
    print("Q1's rule over the union (E + admission): deadlines " +
          ", ".join(f"{k} {v} s" for k, v in deadlines.items()) + f"; W {w}; decodeNodes "
          f"{DECODE_NODES} {'stands' if DECODE_NODES >= 10 * walk_max else 'too small'} "
          f"(10 × {walk_max} = {10 * walk_max})")
    for p in problems:
        print(f"PROBLEM {p}")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())

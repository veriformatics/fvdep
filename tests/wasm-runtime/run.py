"""The lanes of fvdep's WebAssembly runtime (contract docs/contracts/U21-wasm.md W7): stage
`wasm-runtime`. One program over the functions that Lean's compiled C calls (driver.c), its cases made
from a seed, against Lean's own runtime (reference.c), which never changes:

  lane        the runtime on this machine under gcc's sanitizers, + the fuzzer's inputs
  plain       the runtime as it ships, inside a WebAssembly module
  checked     the same behind a memory that watches every block, undefined behaviour = a trap
  face        memory.c + entry.c from outside
  functions   every function of c/wasm ran; c/wasm/functions.tsv = what a program may call: the
              functions of the runtime + of lean.h that a lane ran

  run.py [--write] [--source <c/wasm>] [--out <dir>] [--cases <n>]   exit 1 = something failed"""

import argparse
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from lanes import ROOT, SEED, Lanes, Red  # noqa: E402  (beside this file: -I leaves its directory out)


def main() -> int:
    options = argparse.ArgumentParser(description="the lanes of c/wasm")
    options.add_argument("--write", action="store_true", help="write c/wasm/functions.tsv")
    options.add_argument("--source", type=pathlib.Path, default=ROOT / "c/wasm")
    options.add_argument("--out", type=pathlib.Path, default=ROOT / ".gate/wasm-runtime")
    options.add_argument("--cases", type=int, default=2000)
    options.add_argument("--only", action="append", help="one lane (a narrowed run)")
    given = options.parse_args()
    lanes = Lanes(given.source.resolve(), given.out.resolve(), given.cases)
    lanes.reference()
    runs = {
        "lane": lanes.lane,
        "plain": lanes.plain,
        "checked": lanes.checked,
        "face": lanes.face,
        "functions": lambda: lanes.functions(given.write),
    }
    failed = 0
    for name, run in runs.items():
        if given.only and name not in given.only:
            continue
        try:
            found = run()
            print(f"PASS {name}: {'; '.join(found.strip().splitlines())}", flush=True)
        except Red as red:
            failed += 1
            print(f"FAIL {name}: {red}", flush=True)
    print(f"wasm-runtime: seed {SEED}, {failed} failed")
    return failed > 0


if __name__ == "__main__":
    sys.exit(main())

/-! fvdep's WebAssembly runtime (contract `docs/contracts/U21-wasm.md` W, S5; residue
`wasm-runtime`: tested, not proven, its arithmetic on big numbers aside), embedded in fvdep:
`c/wasm/` byte for byte (`lake test` holds each text = its file). -/

namespace FvdepCore.Wasm.Runtime

/-- Lean's C of `FvdepCore.Wasm.Number` (contract `docs/contracts/U27-numbers.md` C1): made by
`fvdep-dev wasm numbers`, proven as Lean code. -/
def digits : String := include_str ".." / ".." / ".." / "c" / "wasm" / "digits.c"

/-- The parts that stand before the programs' C, in this order. -/
def before : List (String × String) :=
  [("head.c", include_str ".." / ".." / ".." / "c" / "wasm" / "head.c"),
    ("memory.c", include_str ".." / ".." / ".." / "c" / "wasm" / "memory.c"),
    ("object.c", include_str ".." / ".." / ".." / "c" / "wasm" / "object.c"),
    ("array.c", include_str ".." / ".." / ".." / "c" / "wasm" / "array.c"),
    ("string.c", include_str ".." / ".." / ".." / "c" / "wasm" / "string.c"), ("digits.c", digits),
    ("number.c", include_str ".." / ".." / ".." / "c" / "wasm" / "number.c")]

/-- The part after it: the memory's owner + the frame of every call. -/
def entry : String := include_str ".." / ".." / ".." / "c" / "wasm" / "entry.c"

/-- A line per function: its name, a tab, the missing function behind it, if any. -/
def functions : String := include_str ".." / ".." / ".." / "c" / "wasm" / "functions.tsv"

end FvdepCore.Wasm.Runtime

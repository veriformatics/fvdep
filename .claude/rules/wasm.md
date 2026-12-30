---
paths:
  - "c/wasm/**"
  - "tests/wasm-runtime/**"
  - "tests/fuzz/wasm_runtime.c"
  - "tools/wasm_names.py"
---

# The WebAssembly runtime (contract `docs/contracts/U21-wasm.md` W; rulings `docs/rulings/U21.md` U21-R)

- `c/wasm/` = ONE text, compiled with the programs' C between its parts: head, memory, object, array, string, number, <the programs + `fv_start_constants`>, entry, one `FV_PROGRAM` line per program → no file compiles alone; a name at file scope starts with `fv_` (the programs' own names stand in the same text); `lean.h` = the one header (no C library exists there).
- What it must do = what Lean's runtime of the pinned toolchain does (`src/runtime/*.cpp` at the toolchain's commit), ownership of arguments included; the reference = that runtime itself, never a table of expected values.
- Every object has its size in the word before it, however it was allocated: `lean_free_object` reads it there.
- An edit → `python3 -I tests/wasm-runtime/run.py` (30 s, runs on the desktop: no fvdep build), then `heavy nice python3 -I tests/wasm-runtime/mutants.py [<part of a label>…]` (2 min for all; the anchors of an edited line move with it: stage `mutants`). A fault that no lane finds → a better case; code whose fault changes nothing → simpler code, never a weaker table.
- One case: `.gate/wasm-runtime/lane .gate/wasm-runtime/reference.so show <seed> <operation> <k>` = both transcripts; `… cases <seed> <n> <operation>` = one operation. A new function → its operation in `driver.c` (each read of the case's bytes in a statement of its own: C fixes no order inside an expression), then `run.py --write` + its diff read: a row that turns callable = programs may use it.
- `lean.h` itself reads 8-byte fields at places that are 4 mod 8 on a 32-bit machine → the alignment check stays off in `checked`.
- A finding of the campaign (`tools/fuzz.sh campaign wasm-runtime SECONDS`, weekly in `fuzz.yml`) → its input into `tests/fuzz/wasm-runtime/` + the fix in one unit. The first byte of an input = the operation by its place in `OPERATIONS` → a new operation goes to the end of that list, else the corpus means other cases.
- A new Lean release: the difference of `include/lean/lean.h` + of `src/runtime` read (a changed meaning behind an unchanged signature shows in no compile error), every lane, `--write`, the mutants.

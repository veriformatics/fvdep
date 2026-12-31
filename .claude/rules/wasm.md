---
paths:
  - "c/wasm/**"
  - "tests/wasm-runtime/**"
  - "tests/fuzz/wasm_runtime.c"
  - "tools/wasm_names.py"
  - "tests/wasm/**"
  - "tool/FvdepCore/Wasm.lean"
  - "tool/FvdepCore/Wasm/**"
  - "tool/FvdepAudit/Wasm/**"
  - "tool/FvdepDev/WasmNumbers.lean"
  - "tool/FvdepCore/Workflow/BuildWasm.lean"
  - "tool/FvdepAudit/Workflow/BuildWasm/**"
  - "docs/webassembly.md"
  - "docs/wasm-freeze.txt"
  - "tool/FvdepIO/Wasm/**"
  - "tool/FvdepDev/Wasm.lean"
  - "tool/FvdepFuzz/Wasm.lean"
  - "tool/Tests/Wasm*.lean"
---

# The command + its files (contract `docs/contracts/U21-wasm.md` B, H, L, O; rulings U21-D, U21-F)

- `fvdep build-wasm` = the pure plan `FvdepCore.Workflow.BuildWasm` over the stages that it shares with `build-lib` (`FvdepCore.Workflow.Deliver`: preflight, D2, pins, barrier → C5 → phase 1 → form + binding, clock, O2) → a change there = both commands' relations + proofs (`FvdepAudit.Workflow.{Deliver,BuildLib,BuildWasm}`), + the suites of both.
- The loader = `tool/FvdepCore/Wasm/loader.mjs`, embedded; its first line = the empty list that a build replaces (`Wasm.Loader.loaderText`). An edit → `python3 -I tests/wasm/run.py --packs <dir>` (below) in Node + both browsers, a row in `FAULTS` (`tests/wasm/engines.py`) for the line that is new.
- The suite `tests/wasm/` (stage `wasm-suite`): tester-20's cases (`suite.py`, `artifacts.py`, `probes.mjs`: what the files must do in any engine) + MAIN's (`engines.py`). Every case = a process of its own over one state directory (`Lab.once`: a locked project or a build is made by the first case that asks). By hand: `FVDEP_VFLAB_MEMORY=14G tools/vflab-run bash tests/wasm/suite.sh --merged --keep .gate/wasm-kept`, then the browsers here: `rsync -a vflab:gate/ws/<workspace>/.gate/wasm-kept/ <dir>/` + `FVDEP_CHROME=<program> FVDEP_FIREFOX=<program> python3 -I tests/wasm/run.py --packs <dir>` (no fvdep build on the desktop).
- `tests/wasm/PINNED.tsv` = the SHA-256 of four modules, equal on every host (C4): a change of the runtime, the recipe, the slicer, the toolchain or the programs = new digests in the same commit, its cause in the body; a difference without such a change = a build that depends on its host.
- The runtime's identity = `docs/wasm-freeze.txt` (stage `coverage`, `FvdepLedger.Freeze.wasmSpec`; W6): `tools/vflab-run bash -c 'cd tool && lake build -q FvdepLedger && lake exe fvdep-ledger --wfreeze-print'` → the line into the file. Under `/1` it moves freely until a package that carries it is released; then a change = `/2`.

# From emitted C to one text (contract `docs/contracts/U21-wasm.md` S, T1, M; rulings `docs/rulings/U21.md` U21-X)

- `FvdepCore.Wasm.Slice.cut` = every decision between the C files + the C text, in S6's order; `Slice.request` = the names that step T is asked for; `Module.stop` = the last look at the linked bytes. A stop = data (`Slice.Stop`, a text), its line = the command's.
- By hand (`fvdep-dev`, built in `tool/`; a row = `<id>=<name>=<symbol>=<0|1>`): `wasm make --name <n> --row <row>… --out <dir> <C root>` = the whole way from a program's own C files to `<n>.wasm` (`<n>.c` beside it = the text that was compiled); its parts: `wasm emit <names file> <dir>` = step T, `wasm slice --row <row>… <C file>…` → the text, then the `FV_PROGRAM` lines, `wasm recipe <n>` = the two commands, `wasm module <file> <export>…` → `ok`, or the stop. C files of a real closure: `fvdep-dev phase check`'s.
- Step T = `tool/FvdepIO/Wasm/Emit.lean`: fvdep embeds its text + runs it with `lean --run` over the pinned toolchain → it imports `Lean` + the frame's module alone; `run` is its one entry. A stop there names a module of Lean's library; a name that it does not find + the runtime does not have = S5's refusal.
- The recipe's flags stand in `FvdepCore.Wasm.Build` (`compile`, `link`) alone; the runtime's lanes read them there → a change = every lane again + W6's identity.
- The reader keeps the emitter's alphabet strict: a new Lean release that writes another byte, another first or last line, another initializer = a refusal on every program, never a wrong slice → read `Lean/Compiler/LCNF/EmitC.lean`'s difference, then widen reader + spec together.
- A name stands in every maximal run of word bytes, string literals + field names included → a slice holds too much rather than too little.

# The WebAssembly runtime (contract `docs/contracts/U21-wasm.md` W; rulings `docs/rulings/U21.md` U21-R)

- `c/wasm/` = ONE text, compiled with the programs' C between its parts: head, memory, object, array, string, digits, number, <the programs + `fv_start_constants`>, entry, one `FV_PROGRAM` line per program → no file compiles alone; a name at file scope starts with `fv_` (the programs' own names stand in the same text); `lean.h` = the one header (no C library exists there).
- Numbers past the small range (contract `docs/contracts/U27-numbers.md`) = `FvdepCore.Wasm.Number`: Lean, proven (`FvdepAudit.Wasm.Number`, one claim per entry), compiled; `c/wasm/digits.c` = its C, made, never edited; `number.c` = the object, small or not, ownership, the end of the memory — no arithmetic, no sign rule. An edit of the module → `tools/vflab-run bash -c 'cd tool && lake build -q «fvdep-dev» && .lake/build/bin/fvdep-dev wasm numbers .lake/build/ir/FvdepCore/Wasm/Number.c'` → the text into the file (`lake test`'s two `wasm build: digits.c` cases hold it), every lane, the claims, identity + pins. A new entry joins `FvdepDev.WasmNumbers`' list (the ledger reads it off the made text) + gets its claim; a name outside that module's closed lists = the maker's refusal: write the code without it (no constant, no `Nat` power, divisor or shift: they come back here).
- What it must do = what Lean's runtime of the pinned toolchain does (`src/runtime/*.cpp` at the toolchain's commit), ownership of arguments included; the reference = that runtime itself, never a table of expected values.
- Every object has its size in the word before it, however it was allocated: `lean_free_object` reads it there.
- An edit → `python3 -I tests/wasm-runtime/run.py` (30 s, runs on the desktop: no fvdep build), then `heavy nice python3 -I tests/wasm-runtime/mutants.py [<part of a label>…]` (2 min for all; the anchors of an edited line move with it: stage `mutants`). A fault that no lane finds → a better case; code whose fault changes nothing → simpler code, never a weaker table.
- One case: `.gate/wasm-runtime/lane .gate/wasm-runtime/reference.so show <seed> <operation> <k>` = both transcripts; `… cases <seed> <n> <operation>` = one operation. A new function → its operation in `driver.c` (each read of the case's bytes in a statement of its own: C fixes no order inside an expression), then `run.py --write` + its diff read: a row that turns callable = programs may use it.
- `lean.h` itself reads 8-byte fields at places that are 4 mod 8 on a 32-bit machine → the alignment check stays off in `checked`.
- A finding of the campaign (`tools/fuzz.sh campaign wasm-runtime SECONDS`, weekly in `fuzz.yml`) → its input into `tests/fuzz/wasm-runtime/` + the fix in one unit. The first byte of an input = the operation by its place in `OPERATIONS` → a new operation goes to the end of that list, else the corpus means other cases.
- A new Lean release: the difference of `include/lean/lean.h` + of `src/runtime` read (a changed meaning behind an unchanged signature shows in no compile error), every lane, `--write`, the mutants.

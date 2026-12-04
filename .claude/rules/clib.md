---
paths:
  - "c/clib/**"
  - "tool/FvdepCore/CLib/**"
  - "tool/FvdepIO/CLib.lean"
  - "tool/FvdepDev/CLib.lean"
  - "tools/clib-native.*"
  - "tools/clib-root.sh"
  - "tests/workflow/clib/**"
  - "docs/clib-freeze.txt"
---

# C library build (contract `docs/contracts/U9-clib.md` S, P2, C)

- `c/clib/` = the shim's sources, embedded by `include_str` (`FvdepCore.CLib.Shim.sources`; `lake test`'s `clib: S` case holds each text = its file) + compiled inside the C step alone, never by the lakefile; Lake 4.35 traces no `include_str` file ⇒ `FvdepCore.CLib.Shim` belongs to its own library `FvdepShim` (`tool/lakefile.lean`: `needs := #[clib_sources]`, the `input_dir` `c/clib`; the last library declared that claims a module owns it), so an edit there rebuilds the module + its dependents: `-std=gnu11 -Wall -Wextra -Werror` + the `-D` parameters (`FVDEP_SHIM_ID` both; the stub's `FVDEP_M`, `FVDEP_FN`, `FVDEP_INIT`, `FVDEP_OPTION`); freestanding (S8): `lean/lean.h` + `fvdep_glibc.h` + `fvdep_shim.h` alone — glibc's types, prototypes + constants by hand, each a row of the header's tables (stage `clib-abi` checks them against the system headers).
- The native manifest `FvdepCore.CLib.Native` = generated: `tools/vflab-run bash tools/clib-native.sh` prints its entries (the shipped recipe's commands over the launch abi closure, traced per process: leanc, clang + ld.lld), `--check` compares them with the committed module (rc 1 on a difference) ⇒ rerun it after a recipe argv change + at a toolchain bump. A pin's `mode` = the staged copy's bits (0555 under `bin/`, 0444 the rest), never observed.
- Identity `fvdep/c-shim/1` (contract U9 S9) = `docs/clib-freeze.txt` (stage `coverage`: `fvdep-ledger … --cfreeze`, `FvdepLedger.Freeze.clibSpec`): the digest over `c/clib/**` (embedded), the header template, the recipe, the binding rule + result class, P's pins + stop rules, the C step's IO (`observe`, `viewKey`, `valid`, `stage`, `build`) + U5's compile environment, + the `stemExact`, `qualifyExact`, `clibPinExact` statements ⇒ a change there under the same id → `ledger: clib: freeze:`; until U9's close or a release (a git tag or a GitHub release) a reviewed change re-records under the kept id (`tools/vflab-run bash -c 'cd tool && lake build -q FvdepLedger && lake exe fvdep-ledger --cfreeze-print'` → the line into `docs/clib-freeze.txt`, the ruling in the commit body), after it = a new shim id + C4's requalification.
- C4's control = stage `workflow-suite`'s `W.clib.*` (`tests/workflow/cases.py`): `tools/clib-root.sh` assembles the launch abi closure's C on a fresh cache (shared with `tools/clib-native.sh`), then `W.clib.c4` (a second cold cache + a warm rebuild = the same bytes; the helper = `HELPER_SHA256` `10f1c7fb…`: every host must reproduce it), `W.clib.elf` (S1, S5, S6 + C2's layout by `readelf`), `W.clib.host` + `W.clib.hooks` (`tests/workflow/clib/host.c` over both libraries from two directories: vectors, rejections, S3's argument rule, one helper mapped, threads, fork; the test helper's counts, poisoning, NOMEM, another shim id) ⇒ a shim source or recipe change = a new `HELPER_SHA256` + the freeze re-recorded in the same unit.
- The C step = `FvdepCore.CLib.Recipe.commands` through `fvdep-step`'s `--run` sequence (no host shell: P2's host inputs stay kernel + glibc), every argv path absolute. Seams: `fvdep-dev clib qualify|build|recipe|helper`; a cold `build` stages the 422 MB view under `FVDEP_CACHE` (≈ 1 min beside a gate, 16 s warm).

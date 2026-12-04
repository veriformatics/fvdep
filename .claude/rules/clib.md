---
paths:
  - "c/clib/**"
  - "tool/FvdepCore/CLib/**"
  - "tool/FvdepIO/CLib.lean"
  - "tool/FvdepDev/CLib.lean"
  - "tools/clib-native.*"
---

# C library build (contract `docs/contracts/U9-clib.md` S, P2, C)

- `c/clib/` = the shim's sources, embedded by `include_str` (`FvdepCore.CLib.Shim.sources`; `lake test`'s `clib: S` case holds each text = its file) + compiled inside the C step alone, never by the lakefile: `-std=gnu11 -Wall -Wextra -Werror` + the `-D` parameters (`FVDEP_SHIM_ID` both; the stub's `FVDEP_M`, `FVDEP_FN`, `FVDEP_INIT`, `FVDEP_OPTION`); freestanding (S8): `lean/lean.h` + `fvdep_glibc.h` + `fvdep_shim.h` alone — glibc's types, prototypes + constants by hand, each a row of the header's tables (stage `clib-abi` checks them against the system headers).
- The native manifest `FvdepCore.CLib.Native` = generated: `tools/vflab-run bash tools/clib-native.sh` prints its entries (the shipped recipe's commands over the launch abi closure, traced per process: leanc, clang + ld.lld), `--check` compares them with the committed module (rc 1 on a difference) ⇒ rerun it after a recipe argv change + at a toolchain bump. A pin's `mode` = the staged copy's bits (0555 under `bin/`, 0444 the rest), never observed.
- C4's rerun until U9-D1b's `W.clib.*` land: `fvdep-dev clib build --impl Launch.Base64Abi.encode --abi Fvdep.Abi.V1_0_0.encoder --id base64.encode --out <dir> <c root>` over the launch abi closure (`tools/clib-native.sh` assembles that root) → `libfvdep_base64_encode.so` `0ce18acf…`, `libfvdep_shim.so.1` `10f1c7fb…`; another digest after a recipe or source change = a new C4 qualification.
- The C step = `FvdepCore.CLib.Recipe.commands` through `fvdep-step`'s `--run` sequence (no host shell: P2's host inputs stay kernel + glibc), every argv path absolute. Seams: `fvdep-dev clib qualify|build|recipe|helper`; a cold `build` stages the 422 MB view under `FVDEP_CACHE` (≈ 1 min beside a gate, 16 s warm).

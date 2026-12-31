---
paths:
  - "vendor/**"
  - "c/**"
  - "tools/vendor-hacl.sh"
  - "tools/check-vendor.sh"
  - "tool/FvdepIO/Sys.lean"
  - "tool/FvdepIO/Sys/**"
  - "tool/FvdepDev/**"
---

# Vendored C + fvdep's native code (contract `docs/contracts/U3-codecs.md` S1–S5 + F1–F6)

- `vendor/<upstream>/` = upstream bytes, never edited: `lock.json` pins upstream, commit + each file's sha256; stage `vendor` (`tools/check-vendor.sh`) = every locked file present with its digest + nothing else (local); stage `vendor-upstream` (`bash tools/vendor-hacl.sh --check`) = a fresh fetch of the locked commit yields exactly the lock + the tree (network, writes nothing). `bash tools/vendor-hacl.sh` (no argument) re-vendors the locked commit, rc 1 unless it reproduces the lock; `bash tools/vendor-hacl.sh <commit>` relocks = a bump (Renovate's `git-refs` manager moves `commit` alone → red on `vendor-upstream` until relocked in the same PR), decided by the gate's SHA-256 tests. The script's loop variables (`fmode`, `ftype`) stay distinct from its run mode (`action`): a shared name turns `--check` into a relock. `.gitignore` re-includes `vendor/**/dist/` past its `dist/` rule.
- Each vendored upstream: a `docs/dependencies.md` row (stage `deps`), a Renovate manager (stage `renovate`), an OSV query by its locked commit (stage `vulns`).
- `c/` = fvdep's own C, built by `tool/lakefile.lean` with the toolchain clang (`-std=gnu11 -O3 -fPIC -Wall -Wextra -Werror`; HACL keeps its own warning policy), every header in the Lake trace (`cTrace`), linked through `FvdepIO`'s `moreLinkObjs`; CodeQL `c-cpp` (`codeql.yml`, build mode `none`, `paths: c`) scans it on every `main` + `ci/**` push, an open alert holding the unit red (`tools/ci-gate.sh`). `c/fvdep_sha256_core.{h,c}` + `c/fvdep_sha512_core.{h,c}` stay Lean-free (the sanitizer + fuzz harnesses' surface); their limits are `-D` macros (SHA-256's three: S3; SHA-512's one-shot + chunk ceilings: it counts lengths in 128 bits, so no total limit), so test builds lower them (fuzz targets `sha256`, `sha512`).
- `c/fvdep_sys.{c,h}` = F1's persistence shim: each export = one libc call (a dynamic symbol, so an `LD_PRELOAD` interposer sees it), errno returned at once, no retry or policy (its only branches: `write`'s bounds check + result marshalling) + fvapi's writer guard. Policy stays in `tool/FvdepIO/Sys/Policy.lean`, proven over the syscall-script model (`FvdepAudit/Sys`): logic in C escapes the F4 claims. A new export → a `Model.Request` constructor + residue `sys-shim`'s boundary. `FvdepDev` (`fvdep-dev sys run`, the F6 driver) never enters a shipped module (stage `imports`, probe `imports-dev-shipped`).
- fvdep's C reaches glibc's stat family through the old wrappers the toolchain's headers name: `nm -D tool/.lake/build/bin/fvdep-grow` shows `__fxstatat@GLIBC_2.4` (for `fstatat`) + `__xstat`, `__lxstat`, `__fxstat` `@GLIBC_2.2.5` (for `stat`, `lstat`, `fstat`) → an `LD_PRELOAD` interposer defines the name `nm` shows, forwarding to the next definition (`dlvsym(RTLD_NEXT, <name>, <its version>)`, else `dlsym(RTLD_NEXT, <name>)`), beside the modern one (`tool/Tests/GrowIOT.lean` `goneC`); an interposer of the modern name alone never fires.
- `c/fvdep_snapshot.{c,h}` = S1's `openat` + `fstat` (residue `project-snapshot`, contract U5 S1): the one-component name guard (empty, `.`, `..`, `/`, NUL → `EINVAL`) stays in C below every caller — `O_NOFOLLOW` covers a name's last component alone, `..` leaves the directory, an absolute name ignores it; each step's decision = pure `FvdepCore.Phase.snapNames`/`snapDecide`/`snapRead` (`lake test`'s `snapshot:` cases).
- `c/clib/` (U9's C shim) = no lakefile target: embedded + compiled inside the C step (`.claude/rules/clib.md`). `c/wasm/` (U21's WebAssembly runtime) likewise, for a 32-bit target without a C library (`.claude/rules/wasm.md`).
- Every `@[extern]` declaration lies in a residue's ledger `boundary` (`tool/FvdepLedger/Rows.lean`; `sha` = the four SHA-256 externs + `FvdepIO.Hash.sha512`): a new extern joins its residue's list or the `compiled` check fails.

---
paths:
  - "tool/FvdepCore/Grow/**"
  - "tool/FvdepAudit/Grow/**"
  - "tool/FvdepFuzz/Grow.lean"
---

# Growth (contract `docs/contracts/U13-growth.md`)

- G3's reader (`tool/FvdepCore/Grow/Delta.lean`) = git's `diff-tree -r -z --no-renames --ignore-submodules=none --raw` bytes as measured on git 2.53.0 (the record layout; full names whatever `core.abbrev` says; records in ascending path-byte order) ⇒ a git upgrade or a new option → re-measure in `tools/vflab-run`'s private `/tmp` (every status letter, a repository `core.abbrev`, a `.gitmodules` with `ignore = all`, a pushed `refs/replace/*` ref) before the reader changes. Every growth git call runs with `GIT_NO_REPLACE_OBJECTS=1` (a pushed replace ref otherwise substitutes the commit G3 judges while the clone checks out the real tip); `--ignore-submodules=none` keeps a work tree's `.gitmodules` from hiding a gitlink.
- An edit to `Delta.lean` → `tools/vflab-run bash -c 'cd tool && lake build FvdepAudit.Grow.Delta.Proof «fvdep-tests» FvdepFuzz && FVDEP_TEST_ONLY="grow delta" lake test && cd .. && bash tools/fuzz.sh replay growth-delta'`.
- `fvdep-grow` = `FvdepCore.Grow.Cli.plan` (pure) + `FvdepIO.Grow` (residue `growth-io`; `Ledger.extraRoots`). A new growth effect = its `FvdepCore.Grow.Eff` + `Response` constructors, its `Grow.Fits` arm, its `fits_any` arm (`FvdepAudit/Index/Command/Proof/Basic.lean`), the interpreter's `perform` arm + each command's `*Allowed` set in the same commit; a new top-level `FvdepCore.Response` constructor also extends the three case lists of `FvdepCore/Status.lean`'s `commitFiles` lemmas. A new residue id stays out of `check`'s, `lock`'s, `status`'s, `upgrade`'s + `build-lib`'s `Trusted base:` lists: the `trustedIds` filters (`FvdepCore.Workflow.Check` + `.Status`) + the five specs' (`FvdepAudit.Workflow.{Check,Lock,Status,Upgrade,BuildLib}.Spec`).

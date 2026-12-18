---
paths:
  - "tool/FvdepCore/Grow/**"
  - "tool/FvdepAudit/Grow/**"
  - "tool/FvdepFuzz/Grow.lean"
---

# Growth (contract `docs/contracts/U13-growth.md`)

- G3's reader (`tool/FvdepCore/Grow/Delta.lean`) = git's `diff-tree -r -z --no-renames --ignore-submodules=none --raw` bytes as measured on git 2.53.0 (the record layout; full names whatever `core.abbrev` says; records in ascending path-byte order) ⇒ a git upgrade or a new option → re-measure in `tools/vflab-run`'s private `/tmp` (every status letter, a repository `core.abbrev`, a `.gitmodules` with `ignore = all`, a pushed `refs/replace/*` ref) before the reader changes. Every growth git call runs with `GIT_NO_REPLACE_OBJECTS=1` (a pushed replace ref otherwise substitutes the commit G3 judges while the clone checks out the real tip); `--ignore-submodules=none` keeps a work tree's `.gitmodules` from hiding a gitlink.
- An edit to `Delta.lean` → `tools/vflab-run bash -c 'cd tool && lake build FvdepAudit.Grow.Delta.Proof «fvdep-tests» FvdepFuzz && FVDEP_TEST_ONLY="grow delta" lake test && cd .. && bash tools/fuzz.sh replay growth-delta'`.

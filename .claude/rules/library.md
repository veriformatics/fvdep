---
paths:
  - "c/fvdep_spawn.*"
  - "tool/FvdepIO/Library.lean"
  - "tool/FvdepIO/Git.lean"
  - "tool/FvdepIO/Project.lean"
  - "tool/FvdepCore/Library.lean"
  - "tool/FvdepDev/Library.lean"
  - "tool/FvdepDev/Project.lean"
---

# Library snapshots (contract `docs/contracts/U5b-oracle.md` P + L)

- git argv = separate elements (each `-c` value its own; the root = the last element of each recursive `ls-tree`); a git call other than the fetch + the init never carries a bare `fetch` or `init` element: tester-7's `PATH` shims (`tests/oracle/`) match on them + count the calls.
- git's environment = exactly L3's list (`gitEnv`). New git behaviour or a git upgrade → `tools/vflab-run bash tools/git-probe.sh` (the exact L3 argv + environment per failure class: exit, objects received, stderr) first, then extend `transportLine` with the measured line + its `lake test` sample (`LibraryR.transportLines`); server text (`remote:`, `remote error:`) never counts.
- The group kill (`FvdepIO.Git.killGroup`) happens before the reap alone (an unreaped leader holds its group id); the normal path reaps without a kill.
- L3's interrupt forwarding (`c/fvdep_spawn.c`): a git child is reaped by `FvdepIO.Git.wait` alone (`FvdepIO.Spawn.wait` = bwrap's: a plain `waitpid` frees the group id while the record still names it, so a forwarded kill could reach a reused group); the record changes with the four signals blocked + inside `fvdep_enter`/`fvdep_leave` (the handler, on any thread, waits out a change in flight); the handler calls async-signal-safe functions alone + installs only over a default disposition (an ignored SIGINT stays ignored). A test interrupting a subject launches it through `FvdepIO.Git.spawn` (every signal default: a gate's background stage ignores SIGINT + SIGQUIT) under `prlimit --core=1:1` (SIGQUIT dumps core: `.claude/rules/gate.md`).
- Store writes happen under the store lock; `removeAll` never follows a link; every refusal text comes from `FvdepCore.Library` (tested presentation).

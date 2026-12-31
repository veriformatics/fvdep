---
paths:
  - "tests/**"
  - "tool/Tests.lean"
  - "tool/Tests/**"
  - "docs/contracts/**"
---

# Test form (adapts `.agent/law/late.md` `Engineering` `Tests`)

- A contract predicate proved as a closed Lean theorem about the shipped function covers every input → that proof = its property test (a generated test of it cannot fail); a predicate without a closed proof → a property-based test, seed fixed + printed (`FVDEP_TEST_SEED` overrides for exploration).
- Proofs leave out what they do not model → tests still cover IO, FFI glue, the compiled C, the sandbox + external tools, and resources (time, memory, process cleanup). Byte-level readers (lockfiles, JSON, TOML) + native C get a coverage-guided fuzz target (sanitizers on for C); campaigns run in the campaign tier, the gate replays the committed corpus + every crash input.
- `lake test` (in `tool/`) = the Lean driver `tool/Tests.lean`: one PASS/FAIL line per case, the slowest case, exit = failures; the cases = `tool/Tests/<group>.lean`, one module per group importing what it uses, and only the lists that the driver's `main` names run (a new group = its module + an import + its list there); `FVDEP_TEST_ONLY=<text>` keeps the cases whose name holds the text (a narrowed run vouches for nothing); its library cases run the built `.lake/build/bin/fvdep-dev` → build `«fvdep-dev»` before `lake test` (a stale one passes silently; the gate's `lean-build` builds every target first). `tests/cli/smoke.sh <binary>` = the built binary's streams + exit codes. The blind acceptance suite (`tests/acceptance/`): a case written ahead of its code enters `MANIFEST.tsv` as `unmerged`; the unit that turns it green sets `merged` (the gate's `acceptance` stages run the merged cases) + records its red run (a stub revision of opposite polarity, or the unfixed revision) in its commit body; expected values change only on evidence that a test errs against the contract.
- A program a suite writes, then runs (a `bwrap` logger, a fake tool) → a child writes its bytes (each harness's `executable`: `tee` over stdin, then `chmod`). Written by a threaded harness itself, the open write descriptor passes to whatever child another thread forks meanwhile, and until that child reaches its own exec the program's `execve` fails `ETXTBSY` (`Text file busy`), a flake of loaded hosts.
- A suite's deadline = a hang's bound, never a speed limit: one constant per class of command, several times what the command takes on a loaded vflab (one admission: 40 s on an idle runner, past 180 s at load 40; `tests/growth/harness.py` `stuck_after`). A command that wrongly waits for what its case holds (a lock, a gate, a FIFO without a writer) never ends → the same bound names it: a short one adds a red under load + catches nothing more. The queue for a suite's own permits or workers has no deadline + stays out of a case's seconds.
- A fixture repository's git helper passes `-c maintenance.auto=false`: a commit otherwise starts `git maintenance` in the background, whose `objects/maintenance.lock` comes + goes inside a tree a case may compare.
- Fixtures shaped like secrets (a URI with `user:password@`, key- or token-like strings) → build them from separate literals: stage `secrets` (betterleaks) scans the tree + every reachable commit, so a flagged literal reds every later gate until no ref reaches it (amend before any other ref holds the commit).

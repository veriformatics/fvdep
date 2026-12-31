---
paths:
  - "tests/oracle/**"
---

# Suite `oracle-suite`

- Stage `oracle-suite` (fast gate too; `tests/oracle/run.sh`: tester-7's 76 blind U5b cases) = `fvdep oracle` + the dev seam `fvdep-dev oracle … [--limit <name>=<n>]… [--replies <file>]` (the shipped plan + interpreter; `--replies` = the evaluate effect answers the file's bytes, no step) over local git sources + the fixture library `tests/oracle/fixtures` (built once per run: `fvdep index` ×2, two commits; only when a selected case needs it), each case on its own `FVDEP_CACHE` with one seeded toolchain record; `PATH` shims for `git` + `bwrap` observe calls (an argv element `fetch`/`init` names git's fetch/init: `.claude/rules/library.md`); verdict reused like the suites' (key = the suite + the shipped code + the dev driver + `StepMain` + `Main` + `tools/pidns-check.sh`; `FVDEP_ORACLE_CASE` = an id prefix, a narrowed run writes no mark; `FVDEP_ORACLE_JOBS` 1–8, default 2); refuses a host PID namespace like the sandbox suites. Probe `oracle-suite`: `O.help` planted to expect exit 1 → `FAIL O.help` (no fixture build).

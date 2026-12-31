---
paths:
  - "tests/sandbox/**"
  - "tests/isolation/**"
---

# The sandbox's stages

- Stages `sandbox-suite` (`tests/sandbox/run.sh --case R. --case K. --case P. --case S. --case B.`: tester-6's 45 blind D2 + 25 D3 + 46 D1 + 3 D4 cases, each case on its own `FVDEP_CACHE` seeded with one toolchain record per run (`run.py` `seed_toolchain`: T1's fingerprint costs ~14 CPU-s cold, setup built once; no case checks T1, `lake test` covers its recompute)) + `isolation` (`tests/isolation/run.sh`: MAIN's G cases + P1's library-roots-first order, each killed by a mutant of `tests/isolation/mutants.py`) = suites over the runner + helper (`suite`; key = the suite + the shipped code + the dev driver + `StepMain` + `tools/pidns-check.sh`; `FVDEP_SANDBOX_CASE` / `FVDEP_ISOLATION_CASE` narrow a run, which writes no mark); both drivers refuse a job sharing the host's PID namespace (`.claude/rules/sandbox.md`). Probes `sandbox-suite` (R.signal's code flipped → `FAIL R.signal`), `isolation` (G1.env's keys → `FAIL G1.env`), `isolation-pidns` (a planted proc root showing kthreadd → `shares the host's PID namespace`).

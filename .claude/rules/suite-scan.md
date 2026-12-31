---
paths:
  - "tests/scan/**"
---

# Suite `scan-suite`

- Stage `scan-suite` (shard `library-2`, fast gate too; `tests/scan/suite.sh` → `run.py`; contract U12 Q1) = tester-15's blind U12 suite (452 cases, every one red at its base: `RED.jsonl`) through the built `fvdep scan` over fixture directories + local library sources (`FVDEP_LIBRARY_URL`; no step): E1's places + the cache rules (`environment.`), R1 + E2's status snapshot (`status.`), each reader's layout, graph rules + refusal causes (`toml.`, `yaml.`, `pnpm.`, `npm.`, `cargo.`, `uv.`, `lake.`, `id.`), K's classes (`class.`), L8's rows + order (`rows.`, `order.`), B's budgets below, at + past each limit (`budget.`), the text + `--json` outputs + stops (`output.`, `json.`, `errors.`, `cli.`, `effects.`, `writer.`: no write, no writer lock); `FVDEP_SCAN_JOBS` cases at once (default 4); verdict reused like the suites' (key = the suite + the shipped code + `Main`; `FVDEP_SCAN_CASE` = a substring of the case ids, a narrowed run writes no mark). Rulings on the blind text (`QUESTIONS.md`; Decisions U12-C): `yaml.seq-same-column` expects line 2 (Y6: a pending key's missing value = the key's location; the checker agrees), `npm.dangling-workspace` + `npm.link-to-nonlocal` name the link's target. Probe `scan-suite`: `errors.no-lockfile`'s expected tail planted → `FAIL errors.no-lockfile`.

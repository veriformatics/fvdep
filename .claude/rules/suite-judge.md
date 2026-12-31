---
paths:
  - "tests/judge/**"
  - "tests/canaries/**"
---

# The kernels' stages

- Stage `judge-suite` (fast gate too; `tests/judge/run.sh`; contract U7 E1 + D1) = the 10 launch cases (`examples/launch`: `fvdep.toml` = the 6 fn entries, `fvdep-abi.toml` = the 4 abi ones, `Launch/Proof/*` = their proofs) through `fvdep-dev phase check … --profile --judge [--manifest …]` (U6's profile, U5's phases, J: S, G, A + the three real kernels, U2's verdict), each case PASS = exit 0 + its `PROVEN <id>@1.0.0 <impl>` line; `FVDEP_JUDGE_JOBS` at once (default 3) on one shared `FVDEP_CACHE` (the library fills once); verdict reused like the suites' (`FVDEP_JUDGE_CASE` = one case id, `E.fn.parse` the fastest; a narrowed run writes no mark). Probe `judge-suite`: a case expecting another verdict line → `FAIL E.fn.parse`.
- Stage `verification-canaries` (fast gate too; `tests/canaries/run.sh`; contract U7 C1) = the raw controls (`tests/canaries/raw/`: unmodified Lean Kernel Arena inputs, `NOTICE` = their source + licence; `MANIFEST.tsv` = each path, its SHA-256 + the expected kernel vector pinned from its logical class before measuring) through the three pinned kernels alone (`fvdep-dev judge kernels`: K4 + K1 + K2), PASS = the bytes = the pin + the measured vector = the expected one; the profile's `canaries` (`FvdepCore.Judge.verification`) = the manifest's SHA-256 (`lake test` `judge C1`) → a canary change = a new manifest digest in the profile + a new profile id (the profile is frozen: `.claude/rules/judge.md`). Verdict reused like the suites' (`FVDEP_CANARY_CASE` = one path; a narrowed run writes no mark). Probe `verification-canaries`: a bad control expecting acceptance → `FAIL raw/bad/002_badDef.ndjson`. C2's judge-path controls = `judge-suite`'s R cases.

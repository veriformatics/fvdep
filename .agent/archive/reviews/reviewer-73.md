# reviewer-73: fidelity review of draft 1 (npm:semver@7.8.6) @ db327706

Lane astra; brief sha256 e74611c1f388ce83; 20 rows.

## verdicts-1.md (sha256 82d90e38efe88870; revisions named in its head: db327706)

### reviewer-73: fidelity review of draft 1 (npm:semver@7.8.6) @ db327706

| row | verdict | findings |
|---|---|---|
| S1 | pass |  |
| S2 | pass |  |
| S3 | pass |  |
| S4 | pass |  |
| S5 | finding | P-A, P-B |
| S6 | finding | S-A, S-B, S-C, S-D |

## verdicts-27.md (sha256 97d7b8b8d8aab0dd; revisions named in its head: e08494ba)

### reviewer-73: fidelity review of draft 27 (regexp.escape@1.0.0 + npm:escape-string-regexp@5.0.0) @ e08494ba

| row | verdict | findings |
|---|---|---|
| E1 | pass |  |
| E2 | finding | E-A, E-B |
| E3 | pass |  |
| E4 | pass |  |
| E5 | finding | E-A, E-C |
| E6 | pass |  |
| E7 | finding | P-A |
| E8 | finding | E-A, E-B, E-C, E-D, E-E |
| E9 | pass |  |

### Round 2 @ 187fa980

| finding | closed/open | note |
|---|---|---|
| E-A | closed | Contract :10–11,124–128 and message :4 now distinguish a decoded literal suffix from rejection. |
| E-B | closed | Contract :119–121 gives two terms for a raw supplementary character in non-Unicode mode (§22.2.3.3 steps 12–14). |
| E-C | closed | Contract :124,130,135–137 and profile :44–45 now give the correct steps, note and index.js:9–10. See the separate scope caveat below. |
| E-D | closed | docs/library.md:68 restricts the initial rule to ASCII and distinguishes line terminators and lone surrogates. |
| E-E | closed | Commit :5 separates 1,917 Node rows from 212 test262 rows (196 explicit expectations and 16 computed), 2,129 total. |

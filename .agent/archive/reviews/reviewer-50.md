# | row | verdict | lenses failed | one-line finding |

Lane astra; brief sha256 0489593a40bbe498; 7 rows.

## verdicts.md (sha256 3efa62ea5fed3780; revisions named in its head: 14eacde37356684afb7e2f53d788030e2e150696)

| row | verdict | lenses failed | one-line finding |
|---|---|---|---|
| R1 | gap | W | R1a: the refusal oracle uses the shipped ID classifier without a ledger sharing/pinning statement. |
| R2 | gap | W | R2a: same classifier in the byte/refusal claims, including hand-built class mismatches. |
| R3 | faithful | — | — |
| R4 | faithful | — | — |
| R5 | inconsistent | T | R5a: root docstring still counts six files; L1 + the policy count seven. |
| R6 | gap | F/W/T | R6a: the required fetch timestamps are computed by the same helper on both sides. R6b: unlock is requested, not acknowledged. |
| R7 | gap | W/T | R7a: the leading refusal reuses the whole result; R7b: the fallback ledger list omits fetch. |

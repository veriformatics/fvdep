# | row | verdict | lenses failed | one-line finding |

Lane astra; brief sha256 79659cb5de703a8b; 9 rows.

## verdicts.md (sha256 05e4c7140e36d17f; revisions named in its head: none)

| row | verdict | lenses failed | one-line finding |
|---|---|---|---|
| R1 | faithful | — | — |
| R2 | inconsistent | T | R2a: the rendered workflow-io scope omits diff at the snapshot; D1–D3 claims otherwise faithful. |
| R3 | faithful | — | — |
| R4 | gap | W, T | R4a: leading-option refusal shares its entire expected outcome. R4b: fallback text omits diff. |
| R5 | faithful | — | — |
| R6 | gap | F | R6a: accepts/refuses exact; no assertion on a refused origin’s or descriptor’s public code. |
| R7 | gap | F, W | R7a: selection refusals untyped by the claim. R7b: registry import names share an unpinned construction. |
| R8 | gap | F, W, T | R8a: only the spec’s hidden key is bound. R7b: shared roots. R8b: transport read, discovery count and proof inputs missing from descriptions. |
| R9 | inconsistent | T | R9a: the ordered-violations summary omits rule (g); U3 T2 and T4 still omit proof_for. |

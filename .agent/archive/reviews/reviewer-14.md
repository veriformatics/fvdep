# reviewer-14 verdicts (U5-D3 statement faithfulness)

Lane astra; brief sha256 not kept as a file; 19 rows.

## verdicts.md (sha256 7c61d019764e4092; revisions named in its head: none)

### reviewer-14 verdicts (U5-D3 statement faithfulness)

| id | claim | contract clause | verdict (faithful/gap) | finding (file:line + fix) |
|---|---|---|---|---|
| R1 | importAbsent | U5 K2-in-a-phase + P5 | faithful | `Rows.lean:1401–1404`: exactly the last class; all four earlier matches excluded. `Build.lean:432–433` uses K2's four exact first components. |
| R2 | importLibrary | U5 K2-in-a-phase | faithful | `Rows.lean:1408–1411`: source present and none of the three higher-priority classes matches, including overlaps. |
| R3 | snapReads | U5 S1 + T3 sourceBytes | faithful | `Rows.lean:1415–1422`: iff regular leaf, both inclusive `fstat` bounds, cap exactly `min(fileBytes, totalBytes − used)`; no implicit `used ≤ totalBytes` premise. |
| R4 | snapDescends | U5 S1 | faithful | `Rows.lean:1425–1427`: iff interior directory, arbitrary size. With R3 and the three `Snap` constructors, all other observations refuse. |
| R5 | snapReadAccepts | U5 S1 | gap | F4 (minor), `Rows.lean:1432`: exact acceptance and byte count; any refusal suffices on growth. Prove which bound stopped the read. |
| R6 | snapNamesNone | U5 S1 (names) | gap | F5 (minor), `Rows.lean:1438`: exact clean-list test; rejection need not identify a listed offender or its cause. Constrain the returned pair. |
| R7 | observe1Exact | U5 P5 + P8 | faithful | `Rows.lean:1444–1449`: on each contract-admissible stop, the clauses force one result, including the exact failure reason or infrastructure code/detail. `none` forces the supplied export digest. See domain note. |
| R8 | observe2Exact | U5 P5 + P6 + P8 | gap | F1 (major), `Rows.lean:1452`: carries a supplied e1, not necessarily the export of the preceding phase. Prove the handoff that `check` uses. |
| R9 | driveStopsNotPass | U5 P8 | faithful | `Rows.lean:1460–1462`: excludes a passing verdict from *every returned stop* in P8's recorder. `driveTrace` already forces a stop at a nonpassing step; R9 alone is not the whole-phase trace. |
| R10 | stepsPlan | U5 P1 | faithful | `Rows.lean:1465–1466`: exact list for the window, including empty order. The definitional equality is appropriate: P1 specifies this very sequence. Not a clock or two-phase sequencing law. |
| R11 | familyExact | U5 P2 | gap | F2 (major), `Rows.lean:1470`: membership ignores multiplicity; the frame checker observes length. Prove `Nodup` as well, or permutation of the three/seven distinct paths. |
| R12 | sourceFilesDistinct | U5 S2 | gap | F3 (major), `Rows.lean:1480`: distinctness holds even if every source is omitted. Prove which path and bytes enter the digest as well as unique paths. |

### Round 2 (re-review of the fixes alone)

| id | finding | fix to judge | verdict (closed/open) | note (file:line) |
|---|---|---|---|---|
| F1 | R8 e1 handoff | `FvdepIO/Phase.lean`: `phaseBody`/`phase` take `e1`; `observe2 e1 outcome e`; graph refusal `.phase2 e1 (.failed …)`; `check` passes phase 1's `e1`; `bindE1` removed | open | **Code fix confirmed.** `tool/FvdepIO/Phase.lean:448–453` gates phase 2 on `.phase1 (.ok e1)` and passes that binder; :424, :280, :368 use it for both graph refusal and the normal observer. The original *proof* acceptance is still open: `tool/FvdepLedger/Rows.lean:1453` still quantifies an unrelated `e1`. For example, omitting the argument at runner :450 would use :423's `e1 : Digest := ""` without changing any reviewed theorem. |
| F2 | R11 multiplicity | new claim `familyNodup` | closed | `tool/FvdepLedger/Rows.lean:1523` requires `(family isModule m).Nodup` for both headers, every module. With `familyExact` (:1470–1477) that pins exactly one occurrence of each required path, without fixing order. |
| F3 | R12 content | new claim `sourceFilesExact` | closed | `tool/FvdepLedger/Rows.lean:1528` requires `(p, b) ∈ sourceFiles ms ↔ ∃ m, (m, b) ∈ ms ∧ p = stem m ++ ".lean"`. `tool/FvdepCore/Phase.lean:119` maps dots to slashes. Neither dropped modules nor replaced bytes satisfy the iff; R12 supplies distinct paths on valid inputs. `tool/FvdepIO/Phase.lean:437–438` digests these lists. |
| F4 | R5 binding cap | new claim `snapReadRefuses` | open | `tool/FvdepLedger/Rows.lean:1504–1510` covers both strict comparisons. On a tie neither implication fires. Example: `fileBytes=8`, `totalBytes=12`, `used=4`, `n=9`. R5 forces an error; even `.unopened 2` meets both statements. S1 (:36) requires a binding cap, not a particular tie-break. Require `.grewFile 8` **or** `.grewTotal 12` on this tie (generalize to the two configured caps). Code already returns the former. |
| F5 | R6 offender | new claim `snapNamesSome` | open | `tool/FvdepLedger/Rows.lean:1516–1520` requires membership, then checks each name cause *if* returned. Nothing requires either cause. On `["Good", "Bad!"]`, `some ("Good", .unopened 2)` satisfies both implications and `snapNamesNone`, despite naming a good module. `Refusal.unopened` exists at `tool/FvdepCore/Phase.lean:184`. Require a disjunction of the two permitted `(cause, supporting fact)` pairs. |
| G1 | whole-phase plan | pure `FvdepCore.Phase.phasePlan` (used by `FvdepIO/Phase.lean`'s `drive`) + claim `phasePlanFirst` | open | **Plan portion closed:** `tool/FvdepLedger/Rows.lean:1533` fixes the exact lists for phases 1 and 2; `tool/FvdepIO/Phase.lean:364–365` passes that plan to `drive`. The original register also covered the two-phase trace, artifact-to-step binding and deadline window. This list equation cannot observe a reset clock (:313–325), a different artifact accumulation (:353–357), or the two-phase handoff. Retain `.agent/review.md:70`; the lists alone do not discharge P8 (`docs/contracts/U5-sandbox.md:60`). |
| G2 | import table | new claims `importListed`, `importBuilt`, `importToolchain` | closed | `tool/FvdepLedger/Rows.lean:1485–1498`: listed iff present in this phase; built iff unlisted and present in phase 1; toolchain iff neither prior class matches and K2's ownership predicate holds. With :1401–1411 for library and absent, this covers all five classes, including overlaps. |

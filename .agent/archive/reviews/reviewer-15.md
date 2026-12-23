# reviewer-15 — U5 close statement faithfulness (first review of these texts; no fix rounds)

Lane astra; brief sha256 not kept as a file; 10 rows.

## verdicts.md (sha256 0c6bc602b54a07c7; revisions named in its head: none)

### reviewer-15 — U5 close statement faithfulness (first review of these texts; no fix rounds)

| id | claim(s) | contract clause | verdict (faithful/gap/over) | finding (file:line + fix) |
|---|---|---|---|---|
| R1 | compileArgvExact | T2 compile argv; P1 | gap | `tool/FvdepLedger/Rows.lean:1558`: exact command shape relative to the shipped `stem`, not an independent guarantee of T2's `A.B` → `A/B`. Bind `stem` to the dotted components joined by `/`. |
| R2 | recipesExact | T2 recipe fields and effective environment | gap | `tool/FvdepLedger/Rows.lean:1576,1579`: only the consumer's effective environment is constrained; a correct record does not force `stepEnv` to use it. Require both environments and pin the consumer's fields used in the key/record. |
| R3 | snapReadAccepts + snapReadRefuses (pair) | S1; F4 | faithful | `tool/FvdepLedger/Rows.lean:1430,1507`: at/below the read cap, exactly `ok (used + n)`; above the minimum, strict inequalities name the binding configured cap, equality permits only the two correct causes. At `(8,12,4,9)`: `grewFile 8` or `grewTotal 12`. `tool/FvdepIO/Snapshot.lean:94,100,104` passes the cap `snapReads` pins. |
| R4 | snapNamesNone + snapNamesSome (pair) | S1; F5 | faithful | `tool/FvdepLedger/Rows.lean:1436,1524`: `none` iff all names plain and distinct; every `some` names a member with an invalid component or at least two occurrences, paired with its matching cause. `("Good", .unopened 2)` satisfies neither. `tool/FvdepIO/Snapshot.lean:119,123`: refusal returns before opening the project directory. |
| R5 | observe2Exact + handoffExact (pair) | P5, P6; F1 | faithful | `tool/FvdepLedger/Rows.lean:1452,1461`: `some e1` iff phase 1 observed `ok` at that same digest; `observe2` binds both verdict-bearing outcomes to it, forwards infrastructure, which has no digest. No `pass` stop in `drive` (`tool/FvdepCore/Phase.lean:89`). IO connection checked in R6. |
| R6 | `check` → `handoff` → `phase … e1` → `observe2 e1` | P6; executed function | faithful | `tool/FvdepIO/Phase.lean:443–449,419,363,275–282`: only `some e1` starts phase 2; the same argument reaches `phaseBody`, the driver's observation and a graph refusal. No phase 2 on `none`. |
| R7 | `stepEnv` in `FvdepIO.Phase.stepRun` and `FvdepIO.Cache.fill` | T2, R1 | faithful | `tool/FvdepIO/Phase.lean:119,123,155–162,170–171`; `tool/FvdepIO/Cache.lean:280,287`: both base environments come from `stepEnv`. Compile and roots append nothing; export alone adds P4's `LEAN_ABORT_ON_PANIC=1`. |
| R8 | `compileArgv` in `FvdepIO.Phase.stepCommand` and `FvdepIO.Cache.fill` | T2, P1 | faithful | `tool/FvdepIO/Phase.lean:122–123,155,170–171`; `tool/FvdepIO/Cache.lean:283–287`: each module compile passes `compileArgv`'s result after the helper's `--`. P4 roots checks and export are separate step kinds. |

### Round 2

| id | fix | verdict | note (file:line) |
|---|---|---|---|
| R1 | `stemComponents` + unchanged `compileArgvExact` | closed | `tool/FvdepLedger/Rows.lean:1547–1548,1558–1569`: `cs = ["A", "B"]` forces `stem "A.B" = "A/B"`; identity would require `"A.B" = "A/B"`. Substituting in either argv equality gives `./A/B.lean` and the three `A/B` output stems. Every U3 T3 module name is a dot-join of components containing no dot (`tool/FvdepAudit/Manifest/Spec.lean:95–99`, `tool/FvdepAudit/Manifest/Proof/Rules.lean:71`), so the argument is not limited to that example. |
| R2 | full recipe record + both effective environments | closed | `tool/FvdepLedger/Rows.lean:1575–1597`: `options := []` and `threads := 4` constrain the consumer record itself, regardless of the renderer. The library inherits the other fields and substitutes its id and qualified options. The last conjunct checks the library's actual `stepEnv`; a library-only reversal contradicts the literal `/fvdep/lib:/fvdep/prior`. |

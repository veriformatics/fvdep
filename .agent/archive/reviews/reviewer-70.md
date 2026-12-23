# reviewer-70 verdicts — U13 close statement faithfulness @ 157acd6b

Lane astra; brief sha256 5379adfb88911f70; 10 rows.

## verdicts.md (sha256 7de08cfc7ac6db52; revisions named in its head: 157acd6b)

### reviewer-70 verdicts — U13 close statement faithfulness @ 157acd6b

| row | verdict | lenses failed | one-line finding |
|---|---|---|---|
| R1 | gap | W | S1’s default root and failure outcome come from the implementation. |
| R2 | gap | W | Commit protocols reuse the state lock path, empty state and git decisions. |
| R3 | gap | W | Queue edits share Guard defaults; the absent-state oracle shares State.empty. |
| R4 | gap | F, W | The spec does not exclude authoritative writes inside the shared fetch. |
| R5 | gap | F | No claim requires a write decision on a successful, encodable ranking. |
| R6 | gap | F, W, T | NextRun delegates exits and streams to report; a failed unstage can still give exit 0. |
| R7 | gap | F, T | GitReadS forgets the supplied root; registryRequest pins a list, not status handling. |
| R8 | gap | F, W | Shared archive runs can hide pre-commit effects; Start.report supplies exit decisions. |
| R9 | gap | F, W, T | archiveRequest pins constants but not which responses can supply staged bytes. |
| R10 | inconsistent | T | Agreement omits exhaustion; ledger overstates the interpreter, git and HTTP guarantees. |

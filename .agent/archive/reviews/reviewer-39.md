# reviewer-39 verdicts (U9 close: statements + texts restated after round 2 @ cf67305; read at 5ea27ea)

Lane astra; brief sha256 13db6b6d278e14eb; 7 rows.

## verdicts.md (sha256 216e2d4d7f9ade75; revisions named in its head: cf67305, 5ea27ea, 5ea27eabde09fe139e8820bf010d965c9d0bee58, 78b5657268dc5364c153e8bd8c4f7417ecd2c010, cf67305dbadbb9b567d4cbb3cebaac0cdff26075)

### reviewer-39 verdicts (U9 close: statements + texts restated after round 2 @ cf67305; read at 5ea27ea)

| Row | Verdict | Anchors | Finding + fix |
|---|---|---|---|
| R1 | closed | `tool/FvdepCore/Workflow/BuildLib.lean:391` “halt (.infra .io (examineLine out why))”; `tool/FvdepAudit/Workflow/BuildLib/Spec.lean:516` “Halted (infraS .io (examineS out why))”; `tool/FvdepIO/Workflow.lean:342` “return .outDir (.error (.examine (errText e)))” | Pass. Only observational success runs the overlap check. An examination error names the requested output, not a path selected by IO; the missing-cache error keeps its own message. |
| R2 | closed | `tool/FvdepLedger/Rows.lean:8030` “answered + a nonempty stdout write last (its lines = O5's: `buildLibOrder`)”; `docs/verification.md:6268` “a nonempty stdout write last (its lines = O5's: `buildLibOrder`)” | Pass. The exact O5 text belongs to the run relation, not the exit corollary. The rendered claim and all 26 source literal segments agree (2031 UTF-8 bytes). |
| R3 | closed | `README.md:106` “the runtime file that the command names, and do not replace either file”; `tool/Tests.lean:9058` “ls.length == 7”; `tool/Tests.lean:9066` “ls[6]! == ""” | Pass. The host premise names the helper and runtime. Six LF-terminated lines are required; extra trailing text now fails the Lean predicate. |
| R4 | closed | `docs/contracts/U9-clib.md:17` “Every eligibility check + refusal (B2's chain through the clock) precedes O2's first effect”; `tool/FvdepCore/Workflow/BuildLib.lean:14` “Every eligibility check precedes O2's first effect”; `tool/Tests.lean:9040` “clockStop, exit 2, no O2 effect” | Pass. B2 and the module header distinguish eligibility from publication checks. The clock case tests an effect trace, not disk state. |
| R5 | closed | `README.md:95` “fvdep build-lib base64.encode --out encode-lib”; `README.md:99` “its parent directory must exist.”; `tool/FvdepIO/Workflow.lean:427` “(IO.FS.createDir p).toBaseIO” | Pass. The relative example needs only the working directory as its parent. O2 makes the leaf, not missing ancestors. |

### Register

| Row | Verdict | Anchors | Finding + fix |
|---|---|---|---|
| X1 | new-gap | `docs/contracts/U9-clib.md:64` “At O2 (after every check)”; `tool/FvdepCore/Workflow/BuildLib.lean:109` “O: the writes (after every check)”; `tool/FvdepAudit/Workflow/BuildLib/Spec.lean:148` “O: the writes, in O1's directory (after every check)” | Finding X1 (minor, explanatory text). These three descriptions retain the unqualified phrase R4 removed from B2 and the module header. The guard still checks the lock node and directory after the make effect. Qualify these as “after the eligibility checks” or delete the parentheticals. No code or theorem change. |
| X2 | new-gap | `README.md:128` “the proof covers the C library, not the binding”; `docs/contracts/U7-judge.md:9` “PROVEN is a statement about the logical term.”; `docs/contracts/U9-clib.md:5` “tested residue = the shim's C” | Finding X2 (major, user-facing proof scope). The sentence includes the compiled library and its shim in what the proof covers. The preceding loader paragraph names additional trust, but it does not extend the theorem to the shared object. Say that the proof covers the Lean implementation; the C shim, native build and binding are trusted. The differential tests are evidence about the binding, not a proof. |

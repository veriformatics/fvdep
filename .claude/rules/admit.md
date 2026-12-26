---
paths:
  - "tool/FvdepCore/Admit/**"
  - "tool/FvdepIO/Admit.lean"
  - "tool/FvdepIO/Admit/**"
  - "tool/FvdepIO/Observe.lean"
  - "tool/FvdepAudit/Admit/**"
  - "tool/FvdepDev/Admit.lean"
  - "tests/admit/**"
---

# Library admission (`fvdep admit`; contract `docs/contracts/U7-judge.md` Part B)

- The plan (`FvdepCore.Admit.Plan`) = B1–B10 + U10 B's profile targets (the published ones = U7's path over the carrier, the previews = B2) as a pure effect plan; `AdmitRun` (`FvdepAudit/Admit/Run/Spec.lean`) restates it apart and `admitOrder` + `admitPrefix` + `admitResults` + the stage claims (`AdmitStageClaims`) prove the two equal → a plan edit = the spec's matching edit + its proofs (`Run/Proof/{Pure,Global,Entries,Claims,Trace}.lean`) in the same unit; a helper the spec calls by name instead of restating = a shared block, named in the claim's docstring (reviewers grade restated vs shared).
- The observation step: the supervisor's questions (`questionsOf`: e1's constants in the reader's order — the answers are positional) + the join (`observed`: real e1 rows before synthetic companions) are claimed (`questionsAsked`, `joinExact`); the driver (`FvdepIO.Observe` + `Admit.Driver`) = residue `observe-driver`: its embedded module texts = the files (`lake test` Q4) → an edit to an embedded module rebuilds the driver text; a new driver dependency joins `embedded` + the ledger's `StepSource`.
- Caps: the observation request ≤ `Limits.requestBytes` (checked by the plan before staging), its answers ≤ 16 MiB, B5's per-walk `decodeNodes`; each value changes only on a Q2 re-measurement (`tests/admit/measure.py`, below).
- Kept kernel accepts (contract U7 K5b): `admit` + `fvdep-grow admit` alone read + write `<cache>/verdict/v1` (one file per K5 key, the profile id in the key, accepts alone, written by an atomic replace; `FvdepIO.Judge.Store.*`, `keptName`); an input that changes a verdict joins `ReuseKey` (`FvdepCore.Judge.Reuse`), else a stale file answers it; the planted files that must not answer = `admit.control.kept-verdicts`.
- Q2 (`.claude/rules/judge.md`): `fvdep-dev admit <lib> --measure <file>` runs the shipped plan + interpreter + records each effect, kernel, export, statement + walk; `fvdep-dev admit <lib> --limit <name>=<n>…` = the plan under overridden T limits (dev only); `--candidate` = B5's index.
- The verification freeze's closure includes admission's statement policy (`statementsOf`, `requestOf`, `templateOf`, `keyOf`, `candidateRoots`, `roots1`, `roots2` + the helpers they reach) → an edit there moves `docs/verification-freeze.txt` = a new verification profile id (receipts exist since U8: Decisions U7-B) + Q's requalification.
- B4's provisional read (before C2's authoritative one): `guessedModule` takes a user-named private name (`_private.<M>.0.<n>`) for its encoded module `M` (a generated, macro-scoped one falls to the other rules), `<M>.entry` for `M`'s entry iff `M` is a library module of the phase-1 closure, any other name by its first component (`FvdepPreview` → `FvdepPreview.Registry`, else `Fvdep.Registry`) — never admits: its result selects the candidate roots + the observation questions (a guess can cost work or stop admission earlier), and B5 accepts only an authoritative read over observed origins equal to it in all five lists; it agrees with the observed module on the readable forms the controls pin (a helper declared in its registry module, a user-named private helper, a closure module's entry), known residual = a list helper named `<M>.entry` for a closure module `M` other than its list's registry module (contract U7 B4) → a guess change keeps V1's reason for a misplaced entry module (`controls.py` `misplaced-entry`) + the preview helpers' outcomes (`preview-helper`, `-entry` + `-private` admitted; `-unowned` + `-elsewhere` refused).
- Stage `admit` (`tests/admit/run.sh`) = the library end to end + B6's proof failures + B10's cache cases + B9's base + B5's oracle + B4a's request cap + B·G's fixture controls (`controls.py`); the IO-routed controls are credited by interpreter mutants (a mutant per routing decision), the pure-decided ones are smoke of proved paths.

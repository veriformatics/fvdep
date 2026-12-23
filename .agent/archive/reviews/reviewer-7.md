# reviewer-7 round 1 — U4 C-rules-a-fix re-review (snapshot 7ed9fe0)

Lane astra; brief sha256 da2d532a4ee78b0e; 52 rows.

## verdicts.md (sha256 dc82564ae0acaea6; revisions named in its head: 7ed9fe0, 7ed9fe032c83ada2aad463180f237cf621597d1c, 67c147534af96133297b1d03ccdc0e1f0d030555)

### reviewer-7 round 1 — U4 C-rules-a-fix re-review (snapshot 7ed9fe0)

| id | target (file) | source clause | verdict | review | evidence at 7ed9fe0 | finding |
|---|---|---|---|---|---|---|
| R1 | `propIn` (`tool/FvdepCore/Index/Rules.lean`) + `propIn_iff` header (`tool/FvdepAudit/Index/Rules/Proof/Claims.lean`) + `PropObligation` (`tool/FvdepAudit/Index/Rules/Spec.lean`) | U4 C3 V4 (an obligation = `S.<name>`: a definition declared in S of type exactly `Prop`) + C6 (an obligation's `name` = its last component) | faithful | pass | `tool/FvdepCore/Index/Rules.lean:328–336`; `tool/FvdepAudit/Index/Rules/Spec.lean:75–82`; `tool/FvdepAudit/Index/Rules/Proof/Claims.lean:60–61`: the Bool check and independent existential require one string child of S, declared in S as a definition, with metadata-transparent type Prop. The iff quantifies every Facts/entry/name without a validity premise; canonical ids enable the honest case and V1 owns malformed ids, while each named namespace/owner/numeric boundary is refused. | — |
| R2 | V4's first-offender row in spec `entryRows` + the shipped V4 check order after the fix | U4 C9 (V4: the first offending obligation in entry order) | faithful | pass | `tool/FvdepAudit/Index/Rules/Spec.lean:130–138,215–216`; `tool/FvdepCore/Index/Rules.lean:339–342,506–510,573–586`: the independently stated valid-prefix witness selects the first bad obligation, matching find?, then Nodup/firstRepeat selects the first later duplicate only after every obligation passes the Prop rule. The same entry subject + V4 violation is reported; empty/honest lists pass, and a later bad obligation outranks an earlier duplicate because C9 orders the two reasons. | — |
| R3 | `tool/Tests.lean` case "rules: V4 — an obligation declared in S outside S's namespace → not a Prop definition in S": its expected report | U4 C3 V4 + C9 reason text | faithful | pass | `tool/Tests.lean:545–581,655–661`; `tool/FvdepCore/Index/Rules.lean:419,449–454`: the fixture preserves module S, definition kind and Prop type while changing the name to Foo.p, behind the valid S.bits obligation; its earlier rows pass by construction. Expected `(base64.encode@1.0.0, obligationNotProp Foo.p S)` follows C3 V4 and renders C9's exact reason; this review grades the expectation statically, not its recorded red/green execution. | — |
| R4 | F4 repair: `validateFirst` docstring (`tool/FvdepLedger/Rows.lean`) + Decisions U4 "C-rules" sentence (`.agent/spec.md`) | U4 C9 offender orders; reviewer-6 F4 repair text | faithful | pass | `tool/FvdepLedger/Rows.lean:1160–1164`; `.agent/spec.md:64`; `tool/FvdepAudit/Index/Rules/Spec.lean:126–138,215–216`: both repaired texts expressly retain V4's entry-order exception, while the first-failing-row statement preserves C9's reason/flag order and least-carrier rules elsewhere. F4's `[S.z, S.a]` counterexample now agrees with the prose: with both invalid, S.z is reported, not S.a. | — |
| R5 | G3 repair: contract C9's own-file sentence vs spec `observedRow` + `specChecks` order + the shipped order | U4 C9 + C3 V1 | faithful | pass | `docs/contracts/U4-library.md:45`; `tool/FvdepAudit/Index/Rules/Spec.lean:103–108,201–208`; `tool/FvdepCore/Index/Rules.lean:461–467,573–586`: the requirement now matches the independently stated guarded implication and shipped disjunction—canonical id/version plus matching canonical module require the observed file; malformed identities or another module leave V1 responsible. All own-file rows precede all entry rows, and a missing canonical file reports the load form with that entry's id@version, not a V1/V4 refusal. | — |
| R6 | G5 repair: `spelled` docstring vs its code + its callers' input domain (`Facts.entryFiles`) | U4 C3 V2 (entry files) | faithful | pass | `tool/FvdepCore/Index/Rules.lean:555–567,573–579`; `tool/FvdepCore/Index/Registry.lean:55–64`; `tool/FvdepAudit/Index/Rules/Spec.lean:203–206`: the new sentence confines the helper to observed V*.lean entry paths and explicitly says the suffix is unchecked, so dropping five characters is justified there; G5's V.txt path is outside that documented domain. The complete snapshot search under tool/ finds only the shipped checks call and its shared-spec counterpart; both take their paths from Facts.entryFiles, and C9's id@version subject remains unchanged. | — |
| R7 | G4 closure: contract C3 V4 + C6 text (obligation-name uniqueness rationale) vs Decisions U4 "V4 (MAIN finding at C-rules-a)" | U4 C3 V4, C6; `.agent/spec.md` Decisions U4 rulings | faithful | pass | `docs/contracts/U4-library.md:40,43`; `.agent/spec.md:64`; `tool/FvdepAudit/Index/Rules/Spec.lean:77–82,135–138`: V4 now requires every obligation to be one string child of the same S and forbids repeated full names, so equality of last components would force equality of full names and violate Nodup. G4's distinct nested S.Left.p/S.Right.p pair now fails V4; the C6 rationale and Decisions sentence therefore state the repaired invariant without relying on a later schema refusal. | — |

### Check × target verdicts

| check × target | review | finding |
|---|---|---|
| R1.a | pass | — |
| R1.b | pass | — |
| R1.c | pass | — |
| R1.d | pass | — |
| R1.e | pass | — |
| R2.a | pass | — |
| R2.b | pass | — |
| R2.c | pass | — |
| R2.d | pass | — |
| R2.e | pass | — |
| R3.a | pass | — |
| R3.b | pass | — |
| R3.c | pass | — |
| R3.d | pass | — |
| R3.e | pass | — |
| R4.a | pass | — |
| R4.b | pass | — |
| R4.c | pass | — |
| R4.d | pass | — |
| R4.e | pass | — |
| R5.a | pass | — |
| R5.b | pass | — |
| R5.c | pass | — |
| R5.d | pass | — |
| R5.e | pass | — |
| R6.a | pass | — |
| R6.b | pass | — |
| R6.c | pass | — |
| R6.d | pass | — |
| R6.e | pass | — |
| R7.a | pass | — |
| R7.b | pass | — |
| R7.c | pass | — |
| R7.d | pass | — |
| R7.e | pass | — |

### Boundary notes

| case | V4 reading |
|---|---|
| S.p declared in S | Prop rule passes. Metadata around Prop is transparent, not a type synonym reduction. |
| Foo.p declared in S | Prop rule refuses the namespace mismatch, despite correct module of origin. |
| S.p declared in another module | Prop rule refuses the owner mismatch; prefix alone is insufficient. |
| S.a.b as nested Name.str constructors | Prop rule refuses: the immediate parent is S.a, not S. A single quoted string component containing a dot is a different Name shape. |
| Name.num S 3 | Prop rule refuses: a numeric component is not Name.str. C2 already excludes numeric name literals at the real registry boundary; the raw predicate still covers them. |
| The obligation equals S | Prop rule refuses: S is not its own direct child. |
| [S.p, S.p] | If S.p is valid, the Prop row passes and the next V4 row reports obligationTwice S.p. |
| [S.p, S.p, Foo.p] | The first V4 reason reports Foo.p before the duplicate reason; C9 orders reasons before selecting an offender inside one reason. |
| [S.z, S.a], both invalid | The first V4 reason reports S.z, not the lexically smaller S.a. |
| Empty or honest one-element obligations | Both V4 rows pass; the iff and first-offender witnesses are not vacuous. |

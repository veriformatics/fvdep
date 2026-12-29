# U14 Contract form — contract (agent-read; F form, N need, V versions 1.1.0, C consumers, G gate, D docs, X amendments)

Sources: `.agent/spec.md` Decisions (Specification form, Contract form, Version 1.1.0 of the seven launch operations, Sentences, Module updates, Library layout + identity, Growth + the contract form), `docs/library.md`; contracts U4 (B1–B5, C1, C5, C6), U7 (B), U11 (T, U, D), U13 (M1, M2). Standards: RFC 4648 §3–§5; Semantic Versioning 2.0.0 (items 2, 9–11); ECMA-262, 17th edition (June 2026), `EncodeForRegExpEscape`.

Tiers: kernel = the seven contract modules + their registry entries (a wrong statement reaches every user + is immutable once pushed: checked by the obligations' proofs, N, the reviews below), the form check (`steps/StatementsMain.lean`), the changed forms (`steps/Statements/Change.lean`). data = the fixtures' two-version rows. docs = D.

Reviews before the push that freezes the text: standard ↔ statement by an independent lane (reviewer-75, reviewer-76: escape's model against Node 26's `RegExp.escape` on every Unicode scalar value, both alphabets, each sentence against its Lean piece), a reader trial (classifier-1, classifier-2: 50 inputs answered from the statements + sentences alone, all right), consultants 34–36 (the form), consultant-37 (this contract) + consultant-38 (pre-mortem).

Owns (each unit's commit gates green alone): package `steps/` with the targets `Statements` + `statements` alone, its build in `lean-build`, its place in `meta`, `lean-style`, `python` + the probe copies, `tools/update-steps.sh`. The programs, their records + their stage = U15.

## F Form

- F1 Binds each registry entry (`Fvdep.Registry.modules`) except the seven pairs (`base64.encode`, `base64.decode`, `base64.encode_url`, `base64.decode_url`, `semver.parse`, `semver.compare`, `regexp.escape` at 1.0.0).
- F2 Statement: `Correct : <type of the spec constant> → Prop` in the spec constant's namespace; `CorrectBytes : <type of the ABI form> → Prop` beside it iff the entry's `abi` = `some <shape>` (either without the other = a finding).
- F3 Obligations: `oneResult := ∀ f, Correct f ↔ f = <spec>`, listed; with an ABI shape also `oneResultBytes := ∀ f, CorrectBytes f ↔ f = <shape> <spec>`, listed. Compared as terms: another wording of the same claim = a finding.
- F4 Order: each written declaration of the library that the statement reaches stands above the heading `/-! ## The simplest program … -/` of its module (where the module has one); each other declaration that the program reaches stands below it; the statement never reaches the spec constant. The spec constant's module has the heading.
- F5 Text (people check it; the module doc = the first thing `git` or an editor shows): id@version, standard + sections + edition, which definition is the statement, each choice the contract makes where the standard leaves one open. A definition's docstring says what it is in plain words.
- F6 `statements check` (exe of package `steps`, run in `steps/`): rc 0 + `statements: <n> contract versions`; each finding = one stderr line `statements: <subject>: <text>` (subject = `<id>@<version>`, or the definition or theorem that several versions share), rc 1; `statements export` = the same findings, else one JSON document (`schema` 1): per version its spec constant + type, ABI shape, the statement's + the program's declarations (name, module, lines, whether a proposition), + per need of N3 the definition, part, change, what the part becomes (`becomes` = `le` | `length` | `true` | `false`), theorem, arguments (a definition by name + place, else the value). An argument with neither = a finding.

## N Need: no part of a statement is idle

- N1 Parts of a Prop-valued definition the statement reaches: descend through the body of ∀ + ∃ and both sides of ∧ + ∨, stop at any other expression (↔ included: its sides' ∧ join no part); the leaves, numbered in text order. A definition without a joint has no part to change.
- N2 Changed forms: under ∧ one weaker form (`a < b` on Nat → `a ≤ b`; equal lists → equal lengths, unless the right side is `[]`; any other part → `True`); under ∨ the part `cut` (→ `False`) + `free` (→ `True`). A result the weaker form admits, the form without the part admits too → one witness covers "weakened" + "removed".
- N3 Each changed form has a theorem in `steps/Statements/**` whose type is exactly `changed% <change> <part> <definition> <arguments>` = the changed form + the definition disagree at these closed arguments; axioms ⊆ the standard three, replayed by `leanchecker`. The check rebuilds each form from the compiled definition: a clause added to a statement without its theorem = a finding. The evidence = about that definition at those arguments (one alphabet of a shared relation, one program), never an admission or a `fvdep check`.

## V Versions 1.1.0

| id | statement | program | obligations | compat |
|---|---|---|---|---|
| `base64.encode` `base64.encode_url` | the result is the base64 text of the bytes (`IsBase64`, `Fvdep.Base64.Rfc4648.V1_1_0`) | bits → groups of six → symbols → = signs | `oneResult`, `oneResultBytes` | 1.0.0 proven |
| `base64.decode` `base64.decode_url` | a list of bytes comes back exactly when the text is its base64 text | read back, then encode + compare | `oneResult`, `oneResultBytes` | 1.0.0 proven |
| `semver.parse` | a version comes back exactly when the text is that version's text (`IsVersion`) | split + check each part | `oneResult` | 1.0.0 proven |
| `semver.compare` | lower ↔ the first comes before the second (`Precedes`), higher ↔ the second before the first | the rules in order | `oneResult` | 1.0.0 proven |
| `regexp.escape` | the first character by its own rule, each other one by the rules (`written`) | the same rules as a program | `oneResult` | 1.0.0 proven |

- V1 Types = 1.0.0's (compat V6): the two semver operations keep `Fvdep.Semver.Version.V1_0_0.Version`.
- V2 No byte of a 1.0.0 entry's closure changes: its `index.json` digest stays (stage `index-history`).
- V3 1.1.0 lists no law of 1.0.0 again: each follows from `compat` + 1.0.0's proven obligations.

## C Consumers

- C1 The publication changes no project's pin + no verdict of an unchanged 1.0.0 request; after a fetch `outdated` names 1.1.0 with `same behaviour (proven)`.
- C2 `upgrade` 1.0.0 → 1.1.0 of a real fn + abi module: the proof carried over (U11 T: `proof_for = "1.0.0"`), DELIVERED, the implementation's + the proof's sources unchanged (case `W.upgrade.form`).
- C3 `brief` + `show` without a version = the latest of the selected snapshot (cases `W.brief`, `W.show`).
- C4 A proof module may import `FvdepProofs.<contract module>`: `theorem p : impl = spec := (oneResult impl).mp <proof of Correct impl>` → PROVEN: a consumer proves the statement alone, never the simplest program (case `W.guide`: the guide's second example).
- C5 `fvdep oracle` at 1.1.0 answers at the wire's input bound (strings of 64 KiB, interface §8) as 1.0.0 does: `docs/rulings/U14.md`.

## G Gate

- G1 Stage `statements` = N3's replay + F6 + `steps/records/statements.json` = the export, byte for byte + the sentences (`steps/sentences.py`; form: Decisions Sentences): `steps/sentences/<Lean module>.toml` (`schema = 1`) gives a definition a lead (the question it answers) + its pieces, each with one sentence; the pieces in order = the definition's body (white space aside); each part of N1 lies in a span of whole sentences; no entry for a definition no statement uses. Probes: `statements` (every finding of F2–F6 + N3, each named: an obligation with one direction alone, a statement's definition below the heading, a program's above it, a need theorem removed, + the made versions + needs of `tests/statements/planted/`), `statements-sentences` (a record byte, a piece).
- G2 Suites that assume one version per operation start from the first versions (`tests/baseline.py` `first_versions`: a copy whose registry holds the 1.0.0 entries alone, a setup change: no expectation loosened); suites over the real library hold both versions' rows.

## D Docs

- D1 `docs/library.md`: F1–F5 as the rule for new versions, the seven 1.1.0 rows. `docs/growth.md` + the drafting steps. `docs/implementing.md`: C4's route. README step 2 = what `fvdep show` prints + where the statement stands.

## X Amendments

- U4 (library): an operation's latest version = 1.1.0; launch modules at 1.0.0 stay as published. U13: a draft takes F (Growth + the contract form).

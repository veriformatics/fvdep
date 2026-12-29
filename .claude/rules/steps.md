---
paths:
  - "steps/**"
  - "tools/update-steps.sh"
---

# Package `steps/` (contracts `docs/contracts/U14-statements.md`, `U15-steps.md`, `U16-measurement.md`, `U17-page.md`)

- Beside the library, imported by no library module: nothing here enters an entry's identity or an admission. `Statements/**` = for each part of each statement a theorem that the statement needs it; exe `statements` (`StatementsMain.lean`) = the form check + its export; `sentences/<Lean module>.toml` = the sentence beside each piece of a statement; `records/*.json` = committed records, made by `bash tools/update-steps.sh [statements]` (desktop → vflab, bytes written back), compared byte for byte by the gate.
- `records/statements.json` holds line numbers → any edit of a contract module of the form, a need or `StatementsMain.lean` remakes it (`… statements`: under a minute, warm).
- By hand: `cd steps && lake build Statements statements && .lake/build/bin/statements check` (run in `steps/`: its module path is relative), then `python3 -I steps/sentences.py`.
- A new contract version → `Statements/<Dep>.lean` (imported by `Statements.lean`): `theorem x : changed% <weaker|cut|free> <part> <definition> <arguments>` = the changed form holds there + the definition does not (`cut`: the other way round) → the witness = the smallest input that only this part refuses (or, for `cut`, that only this part lets in); a definition with unapplied `∀` takes a program as its argument (one that breaks this part alone). The checker names each part without its theorem. An argument is a named definition, a text, bytes or a version, else the page cannot show it (a finding).
- A sentence says what its piece says, in plain words, no more: a reader other than its author checks a changed one against the Lean text + a boundary example (the gate checks coverage, never meaning). A piece may end inside a definition's part; a part lies in a span of whole sentences.
- Text people read here (sentences, series texts, comments in programs) = human-facing register, no superlative without its case ("the fastest"), no claim about speed or memory that no record holds.

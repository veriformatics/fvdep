---
paths:
  - "steps/**"
  - "tools/update-steps.sh"
---

# Package `steps/` (contracts `docs/contracts/U14-statements.md`, `U15-steps.md`, `U16-measurement.md`, `U17-page.md`)

- Beside the library, imported by no library module: nothing here enters an entry's identity or an admission. `Statements/**` = for each part of each statement a theorem that the statement needs it; exe `statements` (`StatementsMain.lean`) = the form check + its export; `sentences/<Lean module>.toml` = the sentence beside each piece of a statement; `records/*.json` = committed records, made by `bash tools/update-steps.sh [statements]` (desktop → vflab, bytes written back), compared byte for byte by the gate.
- `records/statements.json` holds line numbers → any edit of a contract module of the form, a need or `StatementsMain.lean` remakes it (`… statements`: under a minute, warm).
- By hand: `cd steps && lake build Statements statements && .lake/build/bin/statements check` (run in `steps/`: its module path is relative), then `python3 -I steps/sentences.py`.
- A new contract version → `Statements/<Dep>.lean` (imported by `Statements.lean`): `theorem x : changed% <weaker|cut|free> <part> <definition> <arguments>` = the changed form holds there + the definition does not (`cut`: the other way round) → the witness = the smallest input that only this part refuses (or, for `cut`, that only this part lets in); a definition with unapplied `∀` takes a program as its argument (one that breaks this part alone). The checker names each part without its theorem; a definition that joins nothing with ∧ or ∨ has no part to change (`no such part`) → no theorem, no file. An argument is a named definition, a text, bytes or a version, else the page cannot show it (a finding).
- A step (contract U15) = `Steps/<Dep>/<Op>/<Name>.lean` (one self-contained program: it imports modules of its contract entry's closure alone, never another step) + `StepsProof/<same path>.lean` (theorem `<constant> = <spec>` | `<constant> = Fvdep.Abi.V1_0_0.<shape> <spec>`) + a `[[steps]]` table in `series/<operation>/<version>.toml` (slug = the module's last name in small letters; a slug is never used again: a step that leaves = a `retired` row). Order of work: `python3 -I steps/series.py` (the form of every series, a second) → `cd steps && lake build` → `bash tools/update-steps.sh <operation>@<version>/<slug>` (that step judged by `fvdep check`, its row written; no argument = all of them, ten minutes on an idle host) → the records committed with it (any byte of a program, a proof or a library module of its closure changes its row). A refused step prints the judge's cause (`detail: …`).
- What the judge asks of a program beyond `lake build`: the implementation profile (no `theorem`, no `by` term but `decreasing_by` with `omega` or `decide`, no attribute, no `where` helper by equations) + a constant graph without `USize` (its `opaque` `System.Platform.getNumBits` → `graph_mismatch`: places = `UInt32` inside a piece). A step's program over byte arrays reads best with each `push` on a line of its own (the page shows the lines that change).
- The measurement (contract U16) = one job, one record, replaced as a whole: `git add` the new programs → `python3 -I steps/measure.py arms --write` → `bash tools/measure-steps.sh --check $(git write-tree)` (every program once: a wrong answer, a crash or 60 s names its cell), then the same line without `--check` = the attempts (a public log; the first one that counts is the record, whatever it shows) → `steps/records/measured.json` → `python3 -I steps/speed.py --check`. A step without a number shows "Not measured yet": a series can grow without a new run. `Bench.lean`, `measure.py` + `lakefile.lean` = the harness: one byte changed there makes every number stale → a change there + a new run = one unit (a layout of `Bench/Arms.lean` that lean-fmt wants otherwise → that file leaves lean-fmt's list). No number from another machine or run ever joins the record.
- The page (contract U17) = `steps/page/`: `data.js` is made (`python3 -I steps/page.py --write`: after any change of a series, a sentence, a record, a program, a contract or `index.json`; committed with it), the rest is written by hand. What a reader could take for a claim is decided in `page.py` + `speed.py` (which text is the statement, the proof mark, each comparison or why there is none); the scripts draw. A new measured operation → `page.py` `CASES`, `INPUTS`, `FIRST`; a picture of its example → `FIGURES` + a drawer in `sheet.js` (none = no picture); a value of a new Lean type in the examples → `page.py` `shown`. Look at it: `python3 -m http.server 8712 --bind 127.0.0.1 -d steps/page`; a page change → captures at 1440, 1024, 820 + 390 px, `base64.decode` + `regexp.escape` (several kinds of input) among them, looked at, then `tests/page/browser.mjs` whole. A character outside the fonts' cut → `sheet.css` `unicode-range` + `bash tools/page-fonts.sh`.
- "Use this program in your project" (page, `docs/implementing.md`) = the files + the entry of `record.py` `request` + `entry`, the ones stage `steps` judges → a change of that layout changes the page + the guide's example (`tests/page/data.py` `the_guide`).
- A sentence says what its piece says, in plain words, no more: a reader other than its author checks a changed one against the Lean text + a boundary example (the gate checks coverage, never meaning). A piece may end inside a definition's part; a part lies in a span of whole sentences. The same reader checks a changed step text (`idea`, `why`, `learn`) against the program + the one before it.
- Text people read here (sentences, series texts, comments in programs) = human-facing register, no superlative without its case ("the fastest"), no claim about speed or memory that no record holds.

## A red check → what makes it green

Desktop, repo root; after more than one change: from the top down, the records committed with their cause.

| The check says | Do |
|---|---|
| `statements: <id>@<version>: …`, `… no proof that it needs part <n> (<change>)` | the contract module, or its theorem in `Statements/<Dep>.lean` |
| `records/statements.json is not the export of this tree` | `bash tools/update-steps.sh statements` |
| `the pieces are not the definition`, `a statement without sentences`, `<n> parts, <m> of them between its sentences` | `sentences/<Lean module>.toml` |
| `series/<file>: no <operation>/<version>.toml` | the file under its right name, or gone |
| `a contract version without a series` | `series/<operation>/<version>.toml`, step `contract` first → `bash tools/update-steps.sh <operation>@<version>/contract` |
| `<step>: <commit> has it as …: keep it or retire it` | the step back, or a `[[retired]]` row (`slug`, `reason`, `commit` = the last one that holds the program) |
| `Bench/Arms.lean: not the programs of the series files` | `python3 -I steps/measure.py arms --write` |
| `FAIL proven.json <step>: no row`, `another digests.…`, `<step>: its proven row is not for the files of this tree` | `bash tools/update-steps.sh <step>`; many steps (a library module changed) → without an argument |
| `the other rows are made under …: write all of them`, `its proven row is made under …, this tree checks under …` | `bash tools/update-steps.sh` |
| `page/data.js is not made from the files of this tree` | `python3 -I steps/page.py --write` |
| `hidden: <step>: …` | nothing red: the page shows the reason; numbers again = a new run, a unit of its own |

A new verification profile or Lean version: first the library + the profile qualified (`.claude/rules/judge.md`), then `bash tools/update-steps.sh` (every record), `python3 -I steps/page.py --write`; after a new Lean version every number hides itself until a new measurement.

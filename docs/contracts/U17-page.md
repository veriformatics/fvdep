# U17 Page — contract (agent-read; P data, V view, K keys + links, T motion, S static files, A access, W words, G gate)

Sources: `.agent/spec.md` Decisions (Viewer, Viewer's place, Sentences, Steps, Speed + memory), `.agent/law/design.md`; contracts U14 (N, G1), U15 (S, R), U16 (S, W). The approved look = the prototype's `web/ledger/` page (a sheet, a table of steps, one open row).

Tiers: kernel = `steps/page.py` + `steps/sentences.py` (what the page claims: which text is a statement, which row is proven for which statement, which number shows). data = `model.js` (line identities, links; tested alone), `sheet.js` + `stage.js` + `sheet.css` (drawing). docs = the page's own words.

## P Data

- P1 `steps/page/data.js` = `window.STEPS = <JSON>;` = a pure function of committed files (`python3 -I steps/page.py --write`): the series, the sentences, the Lean sources of contracts, programs + proofs, the four records, `index.json` (current versions, notices). No Lean run, no clock, no network. Each step holds the whole text of its program + proof (a series over another one's programs repeats them: a row needs no lookup); display values, no raw batches.
- P2 Per operation + version: title, short line, standard + link, the type, the module + its file; the statement `Correct` (+ `CorrectBytes` where the operation has a byte-array form) as pieces {sentence, Lean}; every other definition it uses (its words) with sentences or its docstring, in the order of the library; the choices the contract makes (its module doc); examples with the contract's own answers; a picture of the longest accepted one (bits + symbols | the named parts of a version | the first difference of two versions | each character + what it becomes), made from the contract's answer, a finding where the two do not fit; the needs (U14 N3); the theorems `oneResult` + `oneResultBytes` with their places; the steps; the versions without a sheet (from before the form).
- P3 Per step: slug, texts, shape, the whole file of the program (what the copy gives, last line end included), the whole file of its proof, the lines + the change against the step before it, its proven row (U15 R1) iff U15 R1b holds for this tree, else none + why; its numbers or the reason why there is none (U16 S: per case the time, its range, the 8 process values, processor time, the change against the step before, marks — all computed here, the page ranks nothing; `loop` = the null program's time where it stops marks + comparisons).
- P3b Code view = what the row shows, counts + compares: the declarations of the program's file that the operation's constant reaches, in their order, without imports, `namespace`, `open`, comments between declarations, statements, obligations, proofs. For `contract`: the program declarations of U14's export (helpers in shared modules included: a decoder shows `decodeWith`'s body). Lines = its lines that hold code (no comment, no blank line); the page says so.
- P3c What "Proven" shows: the equation that `fvdep check` judged (`<program> = <the contract's program>` | `… = <shape> <…>`), then the library's theorem `oneResult` | `oneResultBytes` that ties it to `Correct` | `CorrectBytes`; for `contract` that the check judged a call of it (proof `rfl`) + that `oneResult` says why it is correct; the check's trusted parts, once.
- P4 Sentences = U14 G1 (`steps/sentences.py`: `definitions`, `parts` = the parts of a definition, each with its text + its span of sentences).
- P5 A need stands beside the last sentence of the span that holds its part: the exact change in words (from the export's `becomes`: `<` → `≤` | only the same length on both sides | without the part | the part always true), what goes wrong then ("this would count as true" | "… as false" | "this program would count as correct"), the example as the record names it (values by the definition's argument names, an alphabet by its name; a program by name + its text), the theorem. The part's text stands in the words only where a row's needs concern different parts. A claim about that definition at that example, no more.

## V View

- V1 One sheet per operation: title + short line, standard, then the statement on top, then the examples, then the table of steps. On the statement's view the sentence that says when a program is correct is on the first screen; no fact stands under a tab alone. One step alone (a new operation) → "the only program so far", no comparison.
- V2 Statement: each sentence beside its Lean piece; the words one step away, in the place where they are used; a table of accepted + refused examples with the contract's answers (operations that refuse nothing: no such column).
- V3 "The simplest program gives the only correct result": the sentence + the theorem `oneResult` with its file.
- V4 One table row per step: number, title, lines, time per case, memory, proof: three columns with their own headings (measured time, measured memory, proven result). The open row holds the program with its changes marked, the idea, why, what to learn, the numbers with their spread, the proof (the statement it proves, for a byte-array step the byte-array one; what the check bound), the file paths, a way to copy the whole file. In the table a time = a dot on a logarithmic axis that all columns share (the same width = the same factor everywhere) + its number; from the open row: the program | beside it the texts + the numbers against the step before in short | below both the 8 process values of each case (this step above the one before, one scale), memory | the proof. A series without a number → no column for it, the reason above the table.
- V5 While a step is open, the operation's title, the standard + a visible way back to the statement stay on the screen.
- V6 Proven, measured + explained are apart in words + looks: a proof mark only on a row of `proven.json`; a time never beside the word "proven"; the page says what a proof does not cover (speed, memory, running out of memory) + what it trusts.
- V7 A step without a proven row shows "Not checked for this revision"; a hidden number shows its reason (U16 S6).
- V8 The list of operations = the first thing at `#`: each with its short line + number of steps.
- V9 A version that the library retracted: its sheet says so first (reason, replacement), shows its steps as history, without a proof mark, group or badge; it is never the current one.

## K Keys + links

- K1 Links: `#<id>@<version>/<slug>` = one step for good; `#<id>@<version>` = that version's statement; `#<id>/<slug>`, `#<id>` = the current version = the greatest one (by its numbers: 1.10.0 after 1.2.0) with a series + without a retraction. The address always shows the full form of what is open (a short form is replaced, no entry in the history). A page for a statement of more than one version names the newer one.
- K2 An unknown operation, version or slug → a sentence that says which part is unknown + the nearest thing that exists as a link (the version's statement | the current one | the list); a retired slug (U15 S4) → its reason + where its program last stood; never another page in silence.
- K3 Right + left arrow keys = the next + the step before: right from the statement = step 1, left from step 1 = the statement; at the last step right does nothing (no entry in the history); Escape = back to the statement. Not while a field has the focus, not with a modifier key, not while a code frame that scrolls sideways has the focus. Every key has a visible control.
- K4 The browser's Back + Forward walk through what was open; view, focus + place on the screen come back.

## T Motion

- T1 From step to step the head of the open row stays at its place on the screen, the first change comes into view inside the code; lines in both programs glide, lines of the old one leave, new ones arrive + stay marked (the marks at rest = the change against the step before the open one, whichever way one came). No drag slider.
- T2 A key pressed during a motion ends it at the step of the address at once + starts the next one from there; a held key never queues motions.
- T3 `prefers-reduced-motion`: no movement, the change shown at once.

## S Static files

- S1 `steps/page/` holds plain files: opens by double click (`file://`), under any path of a web server, offline. Relative addresses alone, no request to another host by itself (links to the standard + the run's log are the reader's to follow).
- S2 Works under `default-src 'none'; script-src 'self'; style-src 'self'; font-src 'self'; img-src 'self'; base-uri 'none'; form-action 'none'`: no inline script or style, no `style` attribute in markup, no `eval`, no `data:` address, classic scripts. Text from the data enters as text, never as markup. Copy works without the clipboard interface too (the text gets selected).
- S3 Fonts as files with their licences beside them: Archivo (texts) + JuliaMono (code; every character of Lean's text), cut to the characters that `sheet.css` names (`unicode-range`) by `tools/page-fonts.sh` (pinned originals + tools, the same bytes on each run); the cut JuliaMono bears another name (`Sheet Mono`): its licence keeps the name for the original.

## A Access

- A1 Every control by keyboard with a visible focus; headings + table semantics; a step change is announced; colour never alone carries a meaning; contrast >= 4.5:1 for text.
- A2 From 320 px width on: no sideways scroll of the page; code scrolls or wraps inside its own frame; targets >= 44 px on touch (the numbered cells of the way to the steps are narrower on a phone: the arrows beside them + the rows of the table lead to the same places).
- A3 Print: statement, examples, the table + the open program, nothing cut off.

## W Words

- W1 ASD-STE100, short sentences; the same word for the same thing (statement, step, program, proof). Lines = a size, never "difficulty".
- W2 The page never says that a proof covers a package, the compiler or the machine; it names what is trusted (the foot of each sheet: proven | measured | explained).

## G Gate

- G1 Stage `page` (U16's, extended; no Lean; Node = the pinned tree `node` of `tools/trees.lock`): `page.py --check` = U16 G1, every row of P3 + every need of P5 renders, `data.js` = the rendering, a program without a proven row or with a stale number listed by key (red: a missing row or one that is not this tree's; a hidden number is listed, never red), `tests/page/data.py` (what `page.py` decides, over small made inputs); then Node (`tests/page/model.mjs`) over `model.js` with the real data (line identities: every program comes out of its rows byte for byte; every link of every operation + step resolves; unknown ones do not) + with a made one (versions 1.2.0 + 1.10.0, a retired slug, a retracted version, a single step) + S2 + S3 by scan of the files (each character of a program or proof inside the code font's cut).
- G2 Stage `page-browser` (`tests/page/browser.mjs`: headless Chrome over its debugging protocol, driven by the pinned Node; served with S2's policy under a nested path, + three cases from `file://`): its fonts loaded; a deep link to a byte-array step names `CorrectBytes` + the way back; arrows both ways, a key during a motion, one frame inside a motion with a line between its two places, the open row's head at its place; Escape, Back; an unknown link; reduced motion = no such frame; 320 px without sideways scroll on every sheet; 44 px targets; keyboard focus visible, the new step announced; the copy = the file; nothing cut off on paper; no console error, no blocked or foreign request. CI's shard: a missing or broken Chrome = red; a host without one (vflab) reports the case `SKIP` by name (as `F.filesystem.zfs` the other way round).
- G3 Probes: `page-data` (a changed sentence with old `data.js`), `page-proof` (a proven row removed; a program changed under its row → no mark + the key named, both), `page-inline` (an inline style), `page-motion` (the glide's frames removed → the browser case red; where `CI` is set alone).
- G4 Size + speed (`node tests/page/browser.mjs --times`), told in `docs/rulings/U17.md`: bytes of `data.js`, time to a deep link's first view + from key to motion on a small device's profile, with today's data + with 100 operations made from it; one file stays until those numbers say otherwise.

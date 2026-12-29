# U17 Page — contract (agent-read; P data, V view, K keys + links, T motion, S static files, A access, W words, G gate)

Sources: `.agent/spec.md` Decisions (Viewer, Viewer's place, Sentences, Steps, Speed + memory), `.agent/law/design.md`; contracts U14 (N, G1), U15 (S, R), U16 (S, W). The approved look = the prototype's `web/ledger/` page (a sheet, a table of steps, one open row).

Tiers: kernel = `steps/page.py` + `steps/sentences.py` (what the page claims: which text is a statement, which row is proven for which statement, which number shows). data = `model.js` (line identities, links; tested alone), `sheet.js` + `stage.js` + `sheet.css` (drawing). docs = the page's own words.

## P Data

- P1 `steps/page/data.js` = `window.STEPS = <JSON>;` = a pure function of committed files (`python3 -I steps/page.py --write`): the series, the sentences, the Lean sources of contracts, programs + proofs, the four records, `index.json` (current versions, notices). No Lean run, no clock, no network. Each source file once, by its path; display values, no raw batches.
- P2 Per operation + version: title, short line, standard + link, the type, the module + its file; the statement `Correct` (+ `CorrectBytes` where the operation has a byte-array form) as pieces {sentence, Lean}; every other definition it uses (its words) with sentences or its docstring, in the order of the library; the choices the contract makes (its module doc); examples with the contract's own answers; the needs (U14 N3); the steps.
- P3 Per step: slug, texts, shape, the whole file of the program (what the copy gives, last line end included), the whole file of its proof, the lines + the change against the step before it, its proven row (U15 R1) iff U15 R1b holds for this tree, else none + why; its numbers or the reason why there is none (U16 S: groups, badges + ratios come computed, the page ranks nothing).
- P3b Code view = what the row shows, counts + compares: the program's declarations in their order, without imports, `namespace`, `open`, statements, obligations, proofs. For `contract`: the program declarations of U14's export (helpers in shared modules included: a decoder shows `decodeWith`'s body). Lines = its lines that hold code (no comment, no blank line); the page says so.
- P3c What "Proven" shows: the equation that `fvdep check` judged (`<program> = <the contract's program>` | `… = <shape> <…>`), then the library's theorem `oneResult` | `oneResultBytes` that ties it to `Correct` | `CorrectBytes`; for `contract` that the check judged a call of it (proof `rfl`) + that `oneResult` says why it is correct; the check's trusted parts, once.
- P4 Sentences = U14 G1 (`steps/sentences.py`: `definitions`, `spans`).
- P5 A need stands beside the sentences whose span holds its part: which part, the exact change (weaker: what it becomes | always true | left out), the example as the record names it (values, a program or an alphabet by name + its text), what the definition says of it + what the changed one says. A claim about that definition at that example, no more.

## V View

- V1 One sheet per operation: title + short line, standard, then the statement on top, then the examples, then the table of steps. On the statement's view the sentence that says when a program is correct is on the first screen; no fact stands under a tab alone. One step alone (a new operation) → "the only program so far", no comparison.
- V2 Statement: each sentence beside its Lean piece; the words one step away, in the place where they are used; a table of accepted + refused examples with the contract's answers (operations that refuse nothing: no such column).
- V3 "The simplest program gives the only correct result": the sentence + the theorem `oneResult` with its file.
- V4 One table row per step: number, title, lines, time per case, memory, proof: three columns with their own headings (measured time, measured memory, proven result). The open row holds the program with its changes marked, the idea, why, what to learn, the numbers with their spread, the proof (the statement it proves, for a byte-array step the byte-array one; what the check bound), the file paths, a way to copy the whole file.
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
- S3 Fonts as files with their licences beside them.

## A Access

- A1 Every control by keyboard with a visible focus; headings + table semantics; a step change is announced; colour never alone carries a meaning; contrast >= 4.5:1 for text.
- A2 From 320 px width on: no sideways scroll of the page; code scrolls or wraps inside its own frame; targets >= 44 px on touch.
- A3 Print: statement, examples, the table + the open program, nothing cut off.

## W Words

- W1 ASD-STE100, short sentences; the same word for the same thing (statement, step, program, proof). Lines = a size, never "difficulty".
- W2 The page never says that a proof covers a package, the compiler or the machine; it names what is trusted.

## G Gate

- G1 Stage `page` (U16's, extended; no Lean; Node = the pinned tree `node` of `tools/trees.lock`): `page.py --check` = U16 G1, every row of P3 + every need of P5 renders, `data.js` = the rendering, a program without a proven row or with a stale number listed by key (red: a row that is not this tree's); then Node over `model.js` with the real data (line identities: every program comes out of its rows byte for byte; every link of every operation + step resolves; unknown ones do not) + with a made one (versions 1.2.0 + 1.10.0, a retired slug, a retracted version, a single step) + S2 by scan of the files.
- G2 The page in a browser (`tests/page/`: headless Chrome over its debugging protocol, driven by the pinned Node; served with S2's policy under a nested path, + once from `file://`): its fonts loaded; a deep link to a byte-array step names `CorrectBytes` + the way back; arrows both ways, a key during a motion, one frame inside a motion with a line between its two places, the open row's head at its place; Escape, Back; an unknown link; reduced motion = no such frame; 320 px without sideways scroll; keyboard focus visible; no console error, no blocked request. CI's shard: a missing or broken Chrome = red; a host without one (vflab) reports the case `SKIP` by name (as `F.filesystem.zfs` the other way round).
- G3 Probes: `page-data` (a changed sentence with old `data.js`), `page-proof` (a proven row removed; a program changed under its row → no mark + the key named, both), `page-inline` (an inline style), `page-motion` (the glide's frames removed → the browser case red; CI alone).
- G4 Size + speed told in `docs/rulings/U17.md`: bytes of `data.js`, time to a deep link's first view + from key to motion on a small device's profile, with today's data + with 100 operations made from it; one file stays until those numbers say otherwise.

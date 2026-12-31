# U15 Steps — contract (agent-read; P programs, S series, R records, L ladders, D dropped ideas, O the prototype's steps, G gate, X amendments)

Sources: `.agent/spec.md` Decisions (Steps, Specification form, Contract form, Sentences, Conformance method, Verification profile), `docs/library.md` (C ABI shapes), `docs/interface.md` (`check`, `oracle`, `show`), contracts U5b (E), U6 (implementation profile), U7 (G5, K), U8 (C1–C11), U14.

Tiers: kernel = `steps/record.py` (which judgment becomes a row: request, verdict, evidence, receipt) + stage `steps`' comparison. data = the programs + their proofs (`fvdep check` judges each one again: a wrong program gets no row), `steps/series.py` (the form of a series), the records (remade + compared). docs = the texts of a series (people check them; a copy pass by another vendor's lane, each fact checked by MAIN against the program).

## P Programs

- P1 `steps/` = Lake package `steps` over the library by path: `Steps` (programs), `StepsProof` (proofs), `Statements` (U14 N), exe `statements`. Neither the library nor the tool imports it.
- P2 A program = one module `Steps/<Dep>/<Op>/<Name>.lean` with the whole program in it: it imports modules of its contract entry's own closure alone (no other step) → a reader copies one file into a project, + the entry's digest covers all that the program rests on. A later contract version that a program's proof cannot serve too → modules under `Steps/<Dep>/<Op>/V<x>_<y>_<z>/` beside the old ones (no path moves).
- P3 Every program is judged as any consumer's module: U6's profile at role consumer, the pinned kernels. A place in an array = `UInt32` inside a piece of the input; never `USize`: the judge's constant graph reaches the `opaque` `System.Platform.getNumBits`, outside the verification profile's list (U7 G5) → `graph_mismatch`.
- P4 One module serves both alphabets of base64: constants `encode` + `encodeUrl` (`decode` + `decodeUrl`).
- P5 Proof = `StepsProof/<same path>.lean`, a theorem with the constant's last name: `<constant> = <spec>` (shape `fn`) | `<constant> = <the entry's ABI shape> <spec>` (shape `abi`) = what `fvdep check` judges; the way from there to the statement = the contract's own `oneResult` | `oneResultBytes` (admitted with the library). It rests on its own program + the shared lemma modules `StepsProof/Base64/{Text,Bytes,Places,Numbers,Whole}.lean`, `StepsProof/Regexp/Units.lean` + `FvdepProofs` (U14 C4) → a change of one program leaves every other proof standing. Exceptions: `Semver/Parse/Fused` goes through `OnePass`, `Semver/Parse/Rules` through the library's 1.0.0 program.
- P6 A comment says what a reader needs to follow the program, in plain sentences; no measured number.

## S Series

- S1 `steps/series/<id>/<version>.toml` for each (id, version) of `records/statements.json` (U14 F1's entries, read from the registry) + no other; a missing or an extra file = a finding (any file beside the form `<id>/<version>.toml` included).
- S2 `schema = 1`; members `title`, `short`, `standard`, `link`, `constant`, `examples`, and either `steps` (+ `retired` when a step left) or `steps_of` (the steps of the same version of an operation of the same dependency, with this file's constant: the URL-safe operations). An unknown or a missing member → refusal naming it.
- S3 Step = `slug`, `title`, `idea`, `why`, `learn`, + from the second one on `module`, `shape`. The first step's slug = `contract`: the contract's own simplest program, no module.
- S4 Slug = small letters + digits, unique in its series, = the module's last name in small letters → a slug names one idea for good. A step that leaves a series = a `retired` row (`slug`, `reason`, `commit` = the last one that holds it); its slug is never used again. Checked against the series files of HEAD + each of its parents, as `index-history` does: each (id, version, slug) listed there = a step with the same constant + shape here, or a retired row; a retired row stays. Texts + order are free.
- S5 Every module of `Steps` belongs to a series of its own `<Dep>/<Op>`, every named module exists.
- S6 One step = one idea. It stays when, in one measured case on one machine, it takes at least 10% less time than the step before it (its median <= 0.90 × that one's), or lowers the first call's peak memory by a resolved amount, or when the next step rests on it (then `why` says how); L names the evidence, U16 X judges it again on the published record. A rule for choosing examples, no claim of a general gain. Processors differ in what an idea gains (`unchecked` 6–15%, the encoder's `words` 5–21%) → the published record never decides alone; it shows whatever it measured. The order shows each idea's effect; it claims nothing about the order of speed.
- S7 `idea` = what the program does now; `why` = what it no longer has to do; `learn` = one thing to learn from it. No measured number, no "fastest".
- S8 Example = one input + a `note`; the input's member says its form: `text` | `utf8` (bytes, written as the text whose UTF-8 they are) | `utf16` (code units, written as the text whose UTF-16 they are) | `bytes` (hexadecimal digits) | `versions` (two texts, read by `semver.parse` of the same version) | `args` (interface §8's own form, for any other signature). Each series accepts one at least; one whose operation returns an `Option` refuses one too.

## R Records

- R1 `steps/records/proven.json` {`schema` 1, `profile` = the verification profile, `steps`}: `<id>@<version>/<slug>` → `request` {module, version, shape, impl, proof}, `digests` {spec_closure, impl_sources, proof_sources, phase1_export, solution_export} = what the receipt of `fvdep check --json` binds. One project per step, holding that one module, over a library repository made from this tree. A row exists iff verdict `proven` ∧ evidence `proof` ∧ policy `required` ∧ the receipt's request = the step's ∧ (exit 0 ∨ exit 1 because this library retracted the version, by nothing else): a retracted version's steps stay provable history (Decisions Retraction), U17 shows them as such.
- R1b Without Lean, from the committed files: `spec_closure`, `impl_sources` + `proof_sources` (the receipts' frames, U3 H3, over the entry's closure + the project's files, the made ones of R2 included; `record.py` holds them = the receipt's) + `profile` (= the id of `docs/verification-profile.json`) say whether a row belongs to this tree → U17 marks no program whose row does not.
- R2 Step `contract` takes the same check: a program that calls the contract's one, proof `rfl` → "Proven" means the same on every row.
- R3 The check's time + the library commit stay out: both change without a change of sources → equal sources give equal bytes.
- R4 `steps/records/examples.json` {`schema` 1, `examples`: `<id>@<version>` → rows `args` + `answer` | `refused`}: the contract's own answer to each example (`fvdep oracle <id>@<version>`, `op` = the last name of the spec constant): one reply per input, `ok` | `err`; any other reply, S8's rule unmet = a finding. Made before the first step is judged.
- R5 `steps/records/statements.json` = U14 G1's.
- R6 `bash tools/update-steps.sh` (desktop → vflab) remakes the three + writes the bytes back.

## L Ladders at the first release

Leads from before the published run, never the page's numbers: I = instructions per byte read (base64, 3,000 bytes) or per call | per character (`perf stat`, desktop). Time = microseconds, the lowest of a GitHub-hosted run on EPYC 9V74 \| EPYC 7763 \| EPYC 9V45 (five runs; encode by bytes of input, decode by bytes of text). Both alphabets run the same modules; the URL-safe series rest on the standard one's evidence.

| operation | steps in order | evidence that each step stays |
|---|---|---|
| `base64.encode`, `base64.encode_url` | `contract` `groups` `arrays` `reserve` `words` `inplace` `table` `tasks` | I 4,676 → 268 → 45 → 45. `reserve`: memory alone (peak of a first call: 2 MB less at 300,001 bytes, 22 MB less at 12,000,000). `words` 7.08 → 6.59 \| 11.15 → 8.75 \| 5.12 → 4.72 at 3,000 (21% on one machine, 5–8% else; `inplace` rests on it). `inplace` 6.59 → 2.63 \| 8.75 → 3.00 \| 4.72 → 1.49. `table` 2.63 → 2.09 \| 3.00 → 2.39 \| 1.49 → 1.25. `tasks` at 12,000,000: 9,184 → 4,378 \| 9,893 → 5,075 \| 5,362 → 2,871 |
| `base64.decode`, `base64.decode_url` | `contract` `groups` `table` `arrays` `reserve` `unchecked` `words` `inplace` `tasks` | I 14,416 → 6,978 → 441 → 37 → 36. `reserve`: memory alone (4 MB, 15 MB). `unchecked` at 300,000: 539 → 466 \| 761 → 670 \| 353 → 331. `words` 4.91 → 4.37 \| 6.52 → 5.00 at 3,000 (5–7% at the larger sizes; `inplace` rests on it). `inplace` 4.37 → 1.80 \| 5.00 → 2.08. `tasks` at 12,000,000: 7,614 → 3,569 \| 8,242 → 4,214 \| 4,184 → 2,131 |
| `semver.compare` | `contract` `fields` | I per pair, releases \| pre-releases \| long ones: 784 → 252 \| 900 → 334 \| 3,151 → 2,589 |
| `semver.parse` | `contract` `rules` `onepass` `fused` | I per text, short \| with identifiers \| refused: 6,118 → 2,894 → 1,134 → 587 \| 10,864 → 5,439 → 2,411 → 1,700 \| 12,360 → 5,422 → 2,657 → 2,237 |
| `regexp.escape` | `contract` `common` `table` `onepass` | I per character: 1,074 → 682 → 314 → 275 |

- L1 The two directions of base64 place their 256-place table apart: the encoder's gains 0–4% before the writes in place + 16–21% after them; the decoder's 6–15% before them + 5–12% after.
- L2 Writes in place without 32-bit places (whole input, `Nat` places) gain little by themselves (encode +1% \| −16% \| −11%, decode +8% \| −3% \| −1%) → `words` stands before `inplace`.

## D Ideas tried + left out

Measured on programs of the exploration, before the ladders were fixed: "ns", "ms" = the lowest of one run on a shared 8-CPU host, both programs in that run (30 MB unless named); "I" = instructions per byte (`perf stat`); % of the runners = L's five runs. "Not kept" = tried, no gain seen, number not recorded.

| operation | idea | measured |
|---|---|---|
| encode | arithmetic on single bytes as a step of its own | no gain alone (not kept) → part of `table` |
| encode | the list loop with an accumulator (tail recursion) | saves the call stack alone; `arrays` replaces the lists anyway |
| encode | one 32-bit number for the group | no gain (not kept) |
| encode | tables of 4,096 pairs of symbols (three layouts) | 1,371 → 1,916 to 2,034 ns at 1,000 bytes; 65.5 → 71.6 to 142.8 ms |
| encode | two groups per round of the loop | 1,371 → 1,722 ns; 65.5 → 75.4 ms |
| decode | two groups per round of the loop | 1,119 → 1,179 ns; 37.1 → 40.1 ms |
| decode | four tables of shifted 32-bit entries | 0% on the runners |
| decode | one 32-bit number for the group | 6% fewer instructions, no fewer cycles |
| both | places of the machine's own word size (`USize`) | I 12.7 against 13.0 with `UInt32`: as fast; the judge refuses it (P3) |
| both | `UInt64` \| `Nat` places in the loop | I 34.7 \| 39.3 against 13.0 |
| both | pieces of 1,024 to 65,536 groups | 16,384 best or equal at 1 MB |
| both | eight tasks, whatever the size | encode 63.2 (no task) → 88.1 ms; decode 24.3 to 27.9 (pieces) → 32.7 to 40.2 ms |
| both | at most eight tasks at a time | encode 52.2 → 62.2 ms; decode 24.5 → 50.8 ms |
| `semver.compare` | own loops in place of the core's list comparison | I 0 to 8% fewer; time −4% to +3% |
| `semver.compare` | `<` before `==` for the numbers | 771 → 744 µs for 10,000 pairs (3.5%, most of it the loop around) |
| `semver.parse` | sharing the tail of the text for the last word | 8.01 → 8.07 ms for 10,000 texts, more cases to read |
| `semver.parse` | digits in a 64-bit number | 8.07 → 7.32 ms (9%), a second path for longer numbers |
| `semver.parse` | a path of its own for one-digit numbers | 5.40 → 5.45 ms; 5.13 → 4.73 ms in another run |
| `semver.parse` | a table of character classes | 7.39 → 7.46 ms |
| `semver.parse` | arrays \| strings for the words | 5.16 → 7.58 ms \| 4.65 → 7.02 ms |
| `regexp.escape` | cases without the table; borrowing the input list | slower, or within noise (not kept) |
| `regexp.escape` | the result in an array \| a string | 39.4 → 41.6 µs \| 36.4 → 71.1 µs at 1,000 characters |
| `regexp.escape` | sharing runs of the input that need no escape | 39.4 → 43.8 µs |
| `regexp.escape` | pieces of 256 characters | under 2% at 1 MB |

## O The prototype's 13 steps (`prototype/steps/` at tag `prototype-steps`)

Judged by `lake build` + an axiom audit alone then. Each idea = a step here that `fvdep check` proved, or its ruling below.

| prototype | here |
|---|---|
| encode 1 Follow the statement | `contract` |
| encode 2 Three bytes at a time | `groups` |
| encode 3 A table of symbols | gone: the contract's alphabet is a `Vector`, so every program reads a symbol at its place from step 1 on |
| encode 4 Byte arrays in place of lists | `arrays` |
| encode 5 Arithmetic on single bytes + reserved memory | two ideas → `reserve`, + the arithmetic in `table` |
| encode 6 No range check on the table | `table` (no `theorem`, no `by` term inside the program) |
| encode 7 Pieces in parallel | `words` (the pieces) + `tasks`; new between them: `inplace` |
| decode 1 Read back, then check | `contract` |
| decode 2 Four symbols at a time | `groups` |
| decode 3 A table of numbers | `table` |
| decode 4 Byte arrays in place of lists | `arrays` + `reserve` |
| decode 5 No range check on the table | `unchecked`; new after it: `words`, `inplace`, `tasks` |
| compare 1 | `contract`; new after it: `fields` |

## G Gate

- G1 Stage `steps` (keyed; a CI shard of its own; refuses a job without a PID namespace of its own) = `python3 -I steps/record.py`: the series files' form (S), the examples (R4), then every step of every series judged; the two records remade, then compared byte for byte with the committed ones. Red: a finding of S, a step without a row (its verdict + the judge's cause printed), a row that differs (its changed members named), is missing or is extra (named). The refusal line holds the reasons of the judged run; the run after it, for the judge's own cause, is labelled so. Kernels past their time limits alone (every reason `kernel_timeout`) = no word on the proof: that step (line `AGAIN <step>: …`) is judged again once every step has been, alone, at most three times, + the first answer stands, the third whatever it is; every other refusal stands at once, one with such a kernel beside it included; a check without an end in an hour = `FAIL <step>: exit 124, …`, the others go on (`tests/page/judged.py`).
- G2 `lean-build` builds every target of `steps/` (stage `meta` holds the list); `lean-style` covers the package; `python` covers `steps/*.py`.
- G3 Probes, narrowed (`record.py --only <key>`: that key alone resolved, judged, compared; never the stage's mark): `steps-swap` (the URL constant's body made the standard alphabet's → that step refused, named), `steps-record` (one digit of a committed digest changed → that row named), `steps-series` (`steps/series.py` alone, no Lean: a program that no series names; the URL series' file gone; a slug moved to another module → all three named in one run).
- G4 Growth of the stage: its wall-clock stands in the step ledger; a CI job near 2,000 s → the keys split into shards (their union = every key, checked), before a job reaches 2,400 s.
- G5 The blind case `records.remake` runs G1's own command → MANIFEST status `stage:steps`: stage `steps` runs it once for both.

## X Amendments

- U13: a draft in the new form comes with its series file (step `contract` alone suffices), its examples + its sentences, made + checked beside the draft before admission (`docs/growth.md` step 7); they enter with MAIN's merge commit (M2), records remade on the merged tree; the staged allowlist (M1) stays.
- A new verification profile or toolchain: qualify it, then `update-steps.sh` replays every step (U7 V3: an old row is stale); the measured record stays fresh under a new profile, stale under a new toolchain (U16 S6). Order + commands: `.claude/rules/steps.md`.
- `.agent/deferred.md`: closes "Step programs under the library's own admission" (O + R).

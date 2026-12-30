# U16 Measurement — contract (agent-read; C cases, M protocol, H harness, R record, S statistics, W words, G gate)

Sources: `.agent/spec.md` Decisions (Speed + memory, Steps, Viewer); scientist-3's design before the runs (M1–M12) + scientist-4's appraisal of it as adapted here (A1–A10); consultants 37 + 38; contracts U1 (C5 `tools/hosted-run.sh`), U15 (P2, S, R1).

Tiers: kernel = `steps/speed.py` (which number shows, which one is hidden, group + badge: what a reader believes). data = the harness + its inputs (every result compared with the expected one before a time counts), the record (one run, raw). A measurement proves nothing about a program: Decisions' line between proven + measured holds in every word (W).

The question it answers: what happened in one named job on one shared virtual machine. Not: the speed on a type of machine, a cause, another input, a package.

## C Cases

One case = one input class + size of one operation; a panel = one case with every step of the series that C measures there.

| operation | case | input | not measured |
|---|---|---|---|
| `base64.encode` | `32`, `3000`, `300001`, `12000000` | that many bytes: a prefix of one xorshift64 stream (start 88172645463325252, shifts 13, 7, 17; byte = bits 24–31) | list steps at `12000000` |
| `base64.decode` | `valid-44`, `valid-4000`, `valid-400004`, `valid-16000000` | the base64 text of these bytes (that many bytes of text) | list steps at `16000000` |
| `base64.decode` | `last-44`, `last-4000`, `last-400004`, `last-16000000`; `first-4000`, `first-131072` | the same text, its last symbol before the `=` signs, or its first one, replaced with `!` → refused | list steps at `16000000` |
| `semver.parse` | `releases` (8 texts), `identifiers` (12), `long` (4), `refused` (8) | fixed texts in the harness | |
| `semver.compare` | `releases` (64 pairs), `identifiers` (144), `long` (16) | every ordered pair of the texts above, both sides parsed beforehand | |
| `regexp.escape` | `prose-32`, `prose-3000`, `prose-300000`; `letters-3000`; `signs-3000` | characters: a prefix of one repeated sentence of 90; small letters alone; six signs + spaces in turn | |
| `regexp.escape` from 2.0.0 on (kind `regexp.escape@2`) | the same | the same characters as the bytes of their UTF-16 code units, the low byte first | |

- C1 The URL-safe operations are not measured: each time + memory place of their pages says `Not measured for this alphabet` + links to the standard alphabet's sheet; no number, rank or ratio crosses over.
- C2 Expected answers: base64 = Python's `base64` (strict); the others = the contract's own program.
- C3 A list step of an operation measured over byte arrays (base64, `regexp.escape@2`) runs behind the contract's byte-array form (its ABI shape): its time holds the conversion; the page says so.
- C4 Units on the page: base64 = one call on that many bytes (of input | of text); parse = one text of the case, its mean over a sweep; compare = one ordered pair, likewise; escape = one call on that many characters. A refused case says `refused` + where the wrong symbol stands.
- C5 An operation outside this table = `Not measured yet`; it changes no cell of the others.

## M Protocol `steps-bench/1` (fixed before the run)

- M1 Time = elapsed nanoseconds (monotonic clock) + processor nanoseconds of the process (all its threads: C's `clock`, microseconds × 1,000; Lean's own `getrusage` binding rounds to milliseconds), per finished call: input in memory + kept, the call through one indirect call for every program, the result looked at in constant time (empty or not | its kind) + released inside the batch. Never inside: input, start, checks, printing.
- M2 8 passes. A pass runs every cell once, each in a fresh process, one process at a time; panels in shuffled order; the programs of a panel shuffled in each odd pass, in the reverse order in the next even one. The order follows from the seed `steps-bench/1`; the record holds the order that ran.
- M3 In a process: one sweep with every result checked, then batches of 1, 2, 4, … sweeps until one takes 12 ms or longer; that size stays for 3 batches (1 batch where one sweep takes 50 ms or longer). The checked sweep + the search count for nothing.
- M4 Each panel holds a null program too (it returns a ready answer): its time stands in the record, is never subtracted, never a competitor.
- M5 Memory = a run of its own: 3 fresh processes per cell at one case (encode `300001`, decode `valid-400004`, escape `prose-300000`, parse the last `long` text, compare the first `long` text with the last one), + `arrays` + `reserve` at encode `12000000` + decode `valid-16000000` (where a step that only asks for its memory once can show it). In a process: huge pages off (`prctl(PR_SET_THP_DISABLE)` before its exec: with them every rise was a multiple of 2 MiB), every page of the files that the process maps read into memory (`MADV_POPULATE_READ`: something on the hosted runners reads the code of each new process some 25 ms after its start, + 1.9 MiB in whichever call runs then), the input written + kept, no expected answer in memory, the reading of `/proc/self/status` done once, peak reset (`5` → `/proc/self/clear_refs`), H0 = `VmHWM` + the resident size (apart by at most 128 KiB, else unresolved), the first call, H1 = `VmHWM` with input + result alive; then the answer is checked. Beside them in each panel, 3 visits each: a call that does nothing + one that maps + writes 8 MiB.
- M6 Machine: one job on a GitHub-hosted runner (`tools/hosted-run.sh`), `LEAN_NUM_THREADS=4`. The job runs one benchmark at a time; other load of the host is out of its control. The record names what the machine shows of itself (processor model, processors, memory, image, kernel).
- M7 Screen for drift, no proof of a quiet host: `semver.compare`'s contract program on `releases`, a sweep count fixed once (a batch of at least 100 ms), the median of three batches before + after each pass = 16 values; largest / smallest past 1.20 → the attempt is void. At most three attempts per protocol + tree; the first complete one that passes is the record; three void ones → the protocol is ruled again. The record lists every attempt (run, reason). Never another attempt for another processor, a badge or an effect.
- M8 Before the first attempt, unscored (`tools/measure-steps.sh --check <tree-ish>`): every program once on every case C measures it at (stack, time, answer) + in its memory case, a program that counts its calls (their number = sweeps × calls of a sweep), one with a wrong answer → refused in both modes. In an attempt a wrong answer, a crash or 60 s in one process → no record, the cell named: a cause to find, never a retry of that cell.

## H Harness

- H1 `steps/Bench.lean` + `steps/Bench/Arms.lean` = exe `bench`, one process of a measurement: `bench list` | `answers <case> <dir>` | `time <program> <case> <dir> [<sweeps>]` | `memory <program> <case> <dir>`; a case = `<operation>/<name>` = the files `<dir>/<case>.in` + `.out`. Beside the programs of the table: `null` (M4), `count` + `wrong` (M8), `empty` + `block-<bytes>` (M5's controls). `Arms` = `measure.py`'s rendering of the series files (constants + shapes, in the order of their keys: a text or an order of steps never changes it), committed (G1), outside the harness digest: a layout that lean-fmt wants otherwise → the file leaves lean-fmt's list, never an edit of `measure.py` for it. `bench list` = that table, compared before the first pass. One sweep loop per operation, compiled once, serves every program.
- H2 `steps/measure.py`: `arms [--write]` | `check <dir>` (M8) | `run <dir>` = inputs → passes → one attempt's record (exit 3 = void, at once past M7's limit; 1 = no record) | `record <file>…` = the attempts in their order → `steps/records/measured.json`. `bash tools/measure-steps.sh <tree-ish>` (desktop) = the attempts on a runner over a committed tree, each kept raw under `.gate/measure/<tree>/`.

## R Record `steps/records/measured.json`

- R1 `schema` 1. One document of one complete run, raw: `protocol`, `harness` (SHA-256 over the framed files `Bench.lean`, `measure.py`, `lakefile.lean`; `Arms.lean` stays out: `programs` binds each arm), `toolchain`, `binary` (SHA-256 of `bench`), `run` {id, url, start, end}, `attempts` (each: run, `result`, processor, the 16 medians of M7's control), `machine`, `cases` (case → calls of a sweep, SHA-256 of input + expected answers), `programs` (key `<id>@<version>/<slug>` → constant, shape, `source`), `order` (pass → [`<id>@<version> <case name>`, slugs]), `times` (cell `<id>@<version>/<slug> <case name>`, slug `null` = M4's → pass 1–8 → [sweeps, wall ns…, processor ns…]), `memory` (cell → visit → [resident size, H0, H1] KiB), `controls` (`screen` = M7's, `memory` = M5's cells `<id>@<version>/empty …` + `…/block-8388608 …`), `left_out` (cell → reason: C's alone).
- R2 `source` = SHA-256 over the framed set: the program's own module, its constant + shape, the contract entry's digest in `index.json` (U15 P2: nothing else reaches the program).
- R3 Complete against its own roster (`programs` × C): counts, positive wall times, 8 passes, planned batches; a missing, double or foreign cell = a finding. Raw values are never edited; a new run replaces the whole document.
- R4 No name of a person, a path of a home directory or a host name.

## S Statistics (`steps/speed.py`, from the record alone; exact values, rounded once for display)

- S1 A process' value = the median of its batches / (sweeps × calls of a sweep). The number shown = the median of the 8 process values (mean of the two middle ones); the middle half = their quartiles (medians of the lower + the upper four). Processor time likewise, a number of its own (all threads together). The open row shows the 8 values too: a steady cell can still span more than 1.20 from its lowest process to its highest one.
- S2 A cell is unsteady when upper / lower quartile passes 1.20, or the larger / smaller of the medians of passes 1–4 + 5–8 passes 1.10. The page shows its number with that word.
- S3 A panel counts when every step that C measures there is fresh (S6) + steady, two at least, + its null is steady, its median <= 20% of the smallest one. Then: "within 10% of the lowest time" = median <= 1.10 × the lowest one; "fastest measured here for this input" = one step alone, every other step past 1.10 × its value in all 8 passes (so in the medians too). Else no group, no badge. A null past that 20% is told beside its column with its time (`loop`): so much of each number there is the measuring loop's.
- S4 Against the step before it, same panel, both fresh + steady, the null steady + at most 20% of the faster one's median (else the page shows both times, no comparison + its reason: this time or the one before is unsteady | the null's time): R = its median / this one's; its value past 1.10 × this one's in all 8 passes → "about <R> times as fast as the step before"; this one's past 1.10 × its value in all 8 → "about <1/R> times as long as the step before"; else "no clear difference from the step before", no word for equal: the page says what it means (W1). Two significant digits, half up. No step before it in the panel, or its number hidden → nothing.
- S5 Memory: rise = H1 − H0, per cell the median of 3; floor = the largest of 128 KiB, 4 × the largest rise of the empty call, 4 × the largest error of the 8 MiB one. A rise below the floor in one visit → "under <floor> KiB", never none; a control out of its range (empty past 1 MiB, the other outside 7–9 MiB) or an unresolved reading → no memory number in that panel. "The peak rose less than in the step before" = its largest rise + the floor <= the other's smallest.
- S6 Fresh: a cell shows iff the record's program (constant, shape, `source`) = this tree's, + `harness`, `toolchain`, `protocol` = this tree's. Else the page shows no number + says why: `The program changed after the measurement` | `The measuring program changed` | `The Lean version changed` | `Not measured yet` | `Not measured for this alphabet` | the reason in `left_out`. No group, badge or ratio uses a hidden number.

## W Words

- W1 Allowed: "on this machine", "for this input", "median of 8 processes", "within 10% of the lowest time" (= of the lowest median), "fastest measured here for this input" (= every other program took over 10% longer in all eight passes), S4's three texts, the third one with its meaning ("the difference was not above 10% in the same direction in all eight passes"), "processor time" = the time of all processors together, "the first call raised the measured peak memory of the process by about <n>", "under <floor> KiB, the smallest rise that this measurement reports", a left-out case's reason + that another machine showed it before this run.
- W2 Never: "the fastest", "equally fast", "zero memory", "constant time", "faster for larger inputs", "uses four cores", a number of processors used, a number of allocated bytes, a speed of a package, a browser or another machine; a proof as a reason for speed or memory, a time as a reason for correctness.
- W3 Beside the numbers: the machine (a shared virtual one; processor model, virtual processors, memory, system), the date, a link to the run's public log, the number of discarded attempts, + that the times + their order can change when the same test runs again, and hold for these Lean programs + inputs alone.

## G Gate

- G1 Stage `page` (shard `checks`: no Lean; U17 extends it): `python3 -I steps/speed.py --check` = the record's form (R1, R3) + layout, the arms file = the rendering of the series; `python3 -I tests/page/measured.py` = S over fixed small records worked out by hand (thresholds met exactly, one reversed pass, a missing predecessor, a single step, a changed program, a record with a gap). A stale number is no red: it is hidden (S6) + listed by `--check`; a close leaves none stale but C1's + `left_out`'s.
- G2 `lean-build` builds `bench`. Probes `steps-arms` (two arms swapped → named), `steps-times` (a pass removed from a cell → named).

## X After the run

- A `scientist` reads the record before the page shows it (design ↔ run, claims ↔ numbers).
- U15 S6 again, for each step after the first: kept = S4's "times as fast" with the median at most 0.90 × the one before in some panel, or S5's "less memory", or the next step rests on it; any other → ruled in `docs/rulings/U15.md` (its text must fit what the page shows).

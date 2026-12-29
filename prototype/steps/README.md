# Prototype: a specification and its steps

A specification opens with a statement that a person can read. The first program is the simplest
one that follows it. Each next step adds one optimization idea, and every step has a proof against the
same statement. The viewer shows the steps from the simplest to the last optimization.

This directory is a prototype. Its programs are not library entries, and `fvdep` does not read them.
`lake build` checked its proofs with the Lean kernel, and `Audit.lean` listed their axioms. The
library's own admission, which uses three proof checkers, did not run on them.

## See it

```sh
python3 -m http.server 8700 --bind 127.0.0.1 -d prototype/steps/web
```

Open <http://127.0.0.1:8700/>. The left and right arrow keys move from the statement through the steps.
Escape shows the whole table.

## Files

| Path | Content |
|---|---|
| `Steps/Base64/Statement.lean`, `Steps/Semver/Statement.lean` | the statements |
| `Steps/Base64/Encode/S1.lean` to `S7.lean`, `Steps/Base64/Decode/S1.lean` to `S5.lean`, `Steps/Semver/Compare/S1.lean` | the steps, each a complete program |
| `Steps/Proof/` | one proof for each step, and the proofs that exactly one result is correct |
| `content.json` | the texts about each step, written by hand |
| `measured.tsv`, `audit.jsonl` | the last measurement, and the statement and axioms of each proof |
| `web/ledger/` | the viewer |
| `web/data.js` | everything above in one file, made by `build.py` |

## Make the data again

`python3 prototype/steps/build.py` reads the files again. `bash prototype/steps/measure.sh` first
builds and checks every step, and measures it on an idle machine.

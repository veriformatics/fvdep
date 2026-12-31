---
paths:
  - "packages/**"
  - "tests/packages/**"
  - "tools/update-packages.sh"
---

# The npm packages (contract `docs/contracts/U28-packages.md`; rulings `docs/rulings/U28.md`)

- `packages/<directory>/` = the glue (`glue.mjs`), the types, the README, `package.json`, the project's manifest + lock (`proof/`), the build record. `packages/{call.js,NOTICE.md}` = in both. Every other file of a tarball is made by `packages/pack.py`: programs + proofs come out of `steps/` → an edit of a program or proof that a manifest names, of the loader, the runtime, the slicer or the recipe turns stage `packages` red until lock + record are made anew: `bash tools/update-packages.sh [<directory>…]` (desktop; `--tarballs` = tarballs of the committed state → `.gate/packages/`).
- npm never takes the same version twice → once a version is there, another byte in its tarball = another `version` in `package.json` (+ `docs/rulings/U28.md`: why).
- The library commit in `proof/fvdep.toml` = a pushed commit of `main`: the project is checked as any user would, over the network. It moves only when a package needs what a later commit has.
- `NOTICE.md` ← the pinned toolchain: `python3 -I packages/notice.py --write`; a toolchain bump changes it.
- By hand on the desktop (no fvdep build): tarballs from `tools/update-packages.sh --tarballs`, then `FVDEP_CHROME=<program> FVDEP_FIREFOX=<program> python3 -I tests/packages/run.py --tarballs .gate/packages --packer packages/pack.py --esbuild .tools/esbuild/bin/esbuild`; after a change of the glue, the types, the packer or a case: `heavy nice python3 -I tests/packages/mutants.py [<part of a label>…]` (35 s; the module = the stand-in of `tests/wasm`).
- `tests/packages/` = tester-21's blind cases (`QUESTIONS.md` = its readings; `CONTROLS.tsv` + `RED.jsonl` = each case red once) + MAIN's `projects.py` + `mutants.py`; an expected value changes only on evidence that the case errs against the contract.
- The texts of the READMEs: a sentence about proof or trust keeps its scope (contract U27 O1's three sentences stand word for word: case `D.words`), a number needs its record in `docs/rulings/U28.md` (`D.measurements`), every program shown runs (`D.examples`).

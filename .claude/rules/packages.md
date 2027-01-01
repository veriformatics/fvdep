---
paths:
  - "packages/**"
  - "tests/packages/**"
  - "tools/update-packages.sh"
  - "tools/stage-packages.sh"
  - "tools/released.sh"
  - "tools/name-package.sh"
  - ".github/workflows/release.yml"
---

# The npm packages (contract `docs/contracts/U28-packages.md`; rulings `docs/rulings/U28.md`)

- `packages/<directory>/` = the glue (`glue.mjs`), the types, the README, `package.json`, the project's manifest + lock (`proof/`), the build record. `packages/{call.js,NOTICE.md}` = in both. Every other file of a tarball is made by `packages/pack.py`: programs + proofs come out of `steps/` → an edit of a program or proof that a manifest names, of the loader, the runtime, the slicer or the recipe turns stage `packages` red until lock + record are made anew: `bash tools/update-packages.sh [<directory>…]` (desktop; `--tarballs` = tarballs of the committed state → `.gate/packages/`).
- npm never takes the same version twice → once a version is there (`packages/released.tsv`), other contents = another `version` in `package.json`, its reason in `docs/rulings/U29.md` (stage `packages`, case `C1.<directory>`). A change of the module alone, the answers + the text of the READMEs' claims equal (another Lean release, loader or runtime) = a patch version, released only when a user gains from it.
- The library commit in `proof/fvdep.toml` = a pushed commit of `main`: the project is checked as any user would, over the network. It moves only when a package needs what a later commit has.
- `NOTICE.md` ← the pinned toolchain: `python3 -I packages/notice.py --write`; a toolchain bump changes it.
- A new Lean release: fvdep then refuses the old pin (`Library commit … uses Lean …`), + the new one must be a commit on that release → two commits, pushed together: the bump (stage `packages` red there), then both manifests pin it, lock + record made anew (`tools/update-packages.sh` takes an unpushed commit of this checkout); the second one's gate = the pair's.
- By hand on the desktop (no fvdep build): tarballs from `tools/update-packages.sh --tarballs`, then `FVDEP_CHROME=<program> FVDEP_FIREFOX=<program> python3 -I tests/packages/run.py --tarballs .gate/packages --packer packages/pack.py --esbuild .tools/esbuild/bin/esbuild`; after a change of the glue, the types, the packer or a case: `heavy nice python3 -I tests/packages/mutants.py [<part of a label>…]` (35 s; the module = the stand-in of `tests/wasm`).
- `tests/packages/` = tester-21's blind cases (`QUESTIONS.md` = its readings; `CONTROLS.tsv` + `RED.jsonl` = each case red once) + MAIN's `projects.py` + `mutants.py`; an expected value changes only on evidence that the case errs against the contract.
- The texts of the READMEs: a sentence about proof or trust keeps its scope (contract U27 O1's three sentences stand word for word: case `D.words`), a number needs its record in `docs/rulings/U28.md` (`D.measurements`), every program shown runs (`D.examples`; the page: `T2.chrome`, `T2.firefox`).

# Release (contract `docs/contracts/U29-release.md`; rulings `docs/rulings/U29.md`)

- `.github/workflows/release.yml` = the one way to npm: `gh workflow run release.yml -f package=all|base64|regexp-escape` on `main` once that commit's gate is green there → job `green` (`tools/ci-gate.sh --commit`), `build` (the whole stage over the public library; its tarballs = the run's artifact; the run's summary = what the user compares), `stage` (environment `npm`, GitHub's identity: npm's waiting area). The user approves on npmjs.com (`Staged Packages`) with his security key: tell him the run's address + that a trusted publisher made anew lives 2 days without a use.
- After the approval: `bash tools/released.sh <directory> <version> <run>` → its row into `packages/released.tsv`, a first version's name out of README.md's line "not on npm yet: <names>." (a new package stands in that line until then; stage `packages`, case `C1.readme`), committed.
- A new package, once, the user with his key at the desktop: (1) `export npm_config_userconfig=$XDG_RUNTIME_DIR/npm-release`, `.tools/node/bin/npm login --auth-type=web` (user account `veriformatics-dev`; the page it opens takes the key); (2) `bash tools/name-package.sh <directory>…` (`--dry-run` first); (3) `npm access set mfa=publish <name>` (= "Require two-factor authentication and disallow tokens"); (4) `npm stage list <name>` → `npm stage reject <id>` of the stand-in `0.0.0-name`: his approval page then shows the release alone; (5) the release above; (6) `npm logout`, that file gone. His part: each of these commands asks for the key on a page of its own, which lives 5 minutes (past it `E404 … /v1/done`: run the command again) + offers to leave the key out for the next 5 → all of them in one go, each in a terminal (`script -q -e -f -c '<command>' <log>`, its input held open: without a terminal npm prints no page), the page's address out of the log opened on his desktop, the chat saying what to click before it opens; the approval page needs a reload once npm's review ("Validating") has ended + its buttons are below the fold. The GitHub environment `npm` = `main` alone (`gh api repos/{owner}/{repo}/environments/npm/deployment-branch-policies`).
- A bad version: never removed, never replaced. The fix + a higher version by the way above; then, the user's key beside it, `npm deprecate <name>@<bad> "<what is wrong>; use <new>"`. Reasons: a wrong answer, a retraction notice of a contract that the package states (the notice goes out first; stage `packages` says `NOTE C1.<directory>`, a release of that text is red), a hole in what it runs on. No promise about the time.
- A change of `release.yml` or its scripts: `git push -f origin HEAD:ci/release-<n>` runs jobs `build` + `rehearse` (+ the gate), npm asked with `--dry-run`; the branch deleted after.

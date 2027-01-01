# U29 — Release of the npm packages (contract; agent-read)

How a version of `@veriformatics/base64` | `@veriformatics/regexp-escape` reaches npm. Binding: `.agent/spec.md` Decisions (npm packages: "GitHub prepares, you approve"; the names; a version is never replaced), contract U28 (what a tarball is). Rulings `docs/rulings/U29.md`; the procedure = `.claude/rules/packages.md` `Release`.

Tiers: kernel = which commit + which bytes may enter npm's waiting area (R2 to R4, C1); docs = the summary (R5), the procedure (P).

## R The workflow `.github/workflows/release.yml`

- R1 Starts by hand alone (`workflow_dispatch`; input `package` = `all` | `base64` | `regexp-escape`), stages from `main` alone. A push to `ci/release**` proves a change of the workflow: jobs `build` + `rehearse` (what `stage` does, npm asked with `--dry-run`, no identity, no environment), nothing else.
- R2 Job `green`: the commit that is released = a commit of `main` with a complete gate run (every job of `tools/gate.sh` `ci_jobs` succeeded), a codeql run that succeeded, no open code-scanning alert on `main`: `tools/ci-gate.sh --commit <sha>` = the CI gate's own verdict without its push. No run, a cancelled one, an answer that it cannot read → red.
- R3 Job `build`: no secret, no identity. `tests/packages/suite.sh --keep dist` over the public library (`FVDEP_LIBRARY_URL` = the repository on GitHub): every project judged + built, every case over the tarballs, both browsers (`CI` set: a missing one = red). `dist/` = exactly the tarballs that every case passed over; their SHA-256 = an output of the job.
- R4 Job `stage` (after both; the GitHub environment `npm`, which `main` alone may use; `id-token: write`): the tarballs come as the run's artifact, the whole set + each SHA-256 = `build`'s output, else red, nothing asked of npm (`tools/stage-packages.sh`); then for each asked package `npm stage publish <tarball>` with the pinned Node.js + its npm. It runs no code of a package + no build. No npm token exists: npm takes GitHub's short-lived identity for this repository, this workflow file, this environment, + adds its signed statement of origin.
- R5 The run's summary = for each tarball: name, version, SHASUM (what npmjs.com shows), integrity, SHA-256, size; the commit; where + how to approve, in words for the person who approves.
- R6 Nothing in the repository publishes: npm holds a staged version back until a maintainer approves it with the second factor.

## C Checks in the gate

- C1 `packages/released.tsv` = one row per released version: package, version, the digest of its contents (paths + bytes, whatever npm's compression), npm's integrity, the commit. Stage `packages` case `C1.<directory>`: a version that stands there = the same contents in this tree, else the version must be raised. A contract version that the package's project names + this tree's feed retracts (the project itself sees the notices of its pinned commit alone) → a release is red; the gate prints `NOTE C1.<directory>: …` + stays green: no notice waits for a package (P3). A release adds its row (P4). Case `C1.readme`: README.md names exactly the packages without a row as not on npm yet.
- C2 `release.yml` under stage `workflows` (actionlint, zizmor); `tools/ci-gate.sh --commit` probed with a stand-in for `gh`: a complete green commit passes; a job short, a red codeql run, an open alert, no run → named, never 0. `tools/stage-packages.sh` probed with a stand-in for npm: one tarball more → red.

## P The procedure

- P1 Once per package, the user's key beside it: the name comes to be on npm (npm keeps a settings page + a trusted publisher for an existing package alone; the first staging makes a public placeholder `0.0.0-stage`), then `npm trust github <name> --repo veriformatics/fvdep --file release.yml --env npm --allow-stage-publish`, publishing by token forbidden. The stand-in version that the name came with is rejected before the release waits beside it. A new trusted publisher must be used within 2 days.
- P2 A release: `gh workflow run release.yml -f package=<p>` on `main` → the run's summary → the user approves in `Staged Packages` on npmjs.com (the SHASUM = the summary's).
- P3 A bad version: never removed, never replaced: the fix + a higher version through P2, then `npm deprecate <name>@<bad> "<what is wrong>; use <new>"` (the second factor). A retraction notice of a contract that a package states = such a fix.
- P4 After the approval: `tools/released.sh <directory> <version> <run>`: npm serves the bytes that the run tested, its statement of origin names the run's commit → the row of C1, committed.

# reviewer-1 — CLI statement faithfulness

Lane astra; brief sha256 not kept as a file; 22 rows.

## verdicts.md (sha256 c0de23285264c376; revisions named in its head: c9cab81905a34282c59594b232497dd99f6f74a1)

### reviewer-1 — CLI statement faithfulness

| id | item | requirement (source) | verdict | review | reason |
|---|---|---|---|---|---|
| D1 | `Outcome` | Invocation result = stdout, stderr, exit code (K2; header). | faithful | pass | `tool/FvdepCore/Cli.lean:10–14`: two `String` payloads + `UInt32` exit model K2's three pure-dispatch observables. Actual values use 0/2. Not an IO execution trace; header `:3–5` now qualifies the bridge to binary output. |
| D2 | `ok` | stdout payload, empty stderr, exit 0 (K2; §1). | faithful | pass | `tool/FvdepCore/Cli.lean:27`: constructor fields exactly `out`, empty string, 0. Arbitrary `out` may be empty; K2's real successful calls supply nonempty version/usage text. No helper-wide nonemptiness claim. |
| D3 | `usageError` | usage on stderr, empty stdout, exit 2, no effect (K2; §1). | faithful | pass | `tool/FvdepCore/Cli.lean:30`: fields exactly empty string, `usage`, 2; a pure value performs no effect. Permitted diagnostic write = `tool/FvdepIO/Run.lean:15–18`; no filesystem/network mutation in this shipped path. |
| D4 | `run` accepted set | Exactly five K2 argv vectors succeed with required stdout. | faithful | pass | `tool/FvdepCore/Cli.lean:34–36`: singleton `--version`; singleton `--help`/`help`; pairs `help help`/`help --help`; mutually exclusive literal-list cases; catch-all rejects the complement. `help` is U1's only command, so interface §1's command-help forms reduce to those pairs. |
| D5 | `run` rejected set | No command; unrecognized command/option; missing/extra argument → usage error. | faithful | pass | `tool/FvdepCore/Cli.lean:36`: catch-all covers every other `List String`, including empty lists/tokens and arbitrarily long lists. U1 has no command with a required operand; bare `help` is valid. K2: `docs/contracts/U1-foundation.md:47`; interface: `docs/interface.md:7`. |
| D6 | `--version` output | Exactly `fvdep <version>` + LF; version = `Fvdep.version`. | faithful | pass | `tool/FvdepCore/Cli.lean:34`: fixed prefix + `Fvdep.version` + one LF, routed through `ok`. `Fvdep/Version.lean:5` supplies `0.1.0`; no parallel dispatch version constant. |
| T1 | `run_streams` statement | K2's parenthesized pure stream/exit proposition for every argument list, no premise. | faithful | pass | `tool/FvdepCore/Cli.lean:40–44` = K2's two disjuncts, universally quantified by `args`; no domain premise or theorem-local surrogate. Does not prove the accepted grammar, success stdout bytes/nonemptiness, or IO execution. D4–D6 + tests cover the first two; P1/P2 delimit the IO bridge. Future-command restriction: C1. |
| T2 | axioms | Standard axioms alone. | faithful | pass | MAIN reports `#print axioms FvdepCore.Cli.run_streams` = `[propext, Classical.choice, Quot.sound]`, `run` = `[propext]`, on the pre-fix tree with Lean 4.35.0. Within the allowed set. Re-review diff changes only the core file's header comment; definitions/proof unchanged. Independent axiom rerun unconfirmed; MAIN reports the fixed tree builds. |
| P1 | call path | Executable forwards argv to core, emits nonempty fields verbatim in stream order, returns stored exit on successful writes; IO failures → 2. | faithful | pass | Pre-fix finding F1, now closed. `tool/lakefile.lean:28–30` selects `Main` + binary name `fvdep`; `tool/Main.lean:3` forwards its argv unchanged through `tool/FvdepIO.lean:1`. `tool/FvdepIO/Run.lean:9–19` evaluates the reviewed core, writes/flushes stdout then stderr, returns `o.exit`; `:20–27` maps a thrown IO failure to 2, attempts the §2 diagnostic only on stderr, and preserves 2 if that attempt also fails. No unrelated shipped write path. |
| P2 | doc claim | Header's binary-level claim follows from P1 with explicit execution boundary. | faithful | pass | Pre-fix finding F1, now closed. Exact qualifier at `tool/FvdepCore/Cli.lean:4–5`: `whenever` / `its writes succeed (a failed write → exit 2, ` + reference to `FvdepIO.run`. Thus the theorem describes pure output; IO-failure behavior is separately implemented/tested, not claimed proved. Trusted residue: Lean compilation/runtime, argv decoding into `List String`, `getStdout/getStderr`, `putStr/flush`, IO exception propagation, and process exit-code delivery. |
| R1 | residue → tests | Non-proved output predicates + execution boundary have tests; uncovered dimensions named. | faithful | pass | Pre-fix finding F1, now closed. `tool/Tests.lean:69–88` checks full outcomes for accepted/rejected calls + seeded grammar-edge samples; `tests/cli/smoke.sh:35–58` exercises argv/stream/exit bridging; `:63–85` adds full stdout device, closed stdout, failed usage stderr, and both-stream failure. MAIN reports four new cases FAIL on the old binary (rc 1 each), PASS on the fixed binary (smoke rc 0). Coverage is finite and the IO layer remains unproved; exact limits below. |

### Acceptance + evidence

| invocation | observed result before fix | required |
|---|---|---|
| `$B --version` (positive control) | stdout `fvdep 0.1.0`, rc 0 | Same |
| `$B --version >/dev/full` | stderr below, rc 1 | rc 2 |
| `$B help >/dev/full` | same stderr, rc 1 | rc 2 |
| `$B frobnicate 2>/dev/full` | rc 1 | rc 2; no writable stderr required |
| `$B --version >&-` | stderr below, rc 1 | rc 2 |

### Read-state identities

| source | pre-fix SHA-256 | fixed SHA-256 |
|---|---|---|
| `tool/FvdepCore/Cli.lean` | `1c94e1aa32478adc8658617c6e1297f4dd40cbf6fda1bf0ac42e37ae74859d43` | `fd1b4ad369a390ed605bed6c56186500a3b6d5ee7b9d8803e32948f73a4f8808` |
| `tool/FvdepIO/Run.lean` | `f0dccb568dab9bddfdf021f15e0afcc5bd1b0ec8e4462854bb494b4b1771e11e` | `bf6a4273d90429aa627715d8279c439da6f05e94d8f3bb46cc25545691dba548` |
| `tool/Tests.lean` | `a995ec54ab8ab154c67ff2cd80b392fd8cac42f123628a72d96d890368a4c799` | unchanged (`cmp` rc 0) |
| `tests/cli/smoke.sh` | `7e1c46885cb7d8d4a33fb1aacc1e5b9b0a71822f8d5e4bc4226b7bfce67f8f63` | `67f90c0a9ede9dd7acf8db945ea1ca29542748f3a31b1ad861f567a00c57bd40` |
| `docs/interface.md` | `bb96618df4ea82669eda528d5c4636446dcfb581de25b7a987164ef686bae63a` | `cd7bd445dc7478106f92c644be65e03d71a896f2cd1d2be867af510ab1f5c7c5` |
| `docs/contracts/U1-foundation.md` | `8a01119f5ad40c1d5f4f228d1f50eb5976afcb09c742f62be04ed360bf127455` | `730e615ce4b0780484228bb3f6014ff0b3b7def8f6ba40a78ff3ffde80c0dee4` |

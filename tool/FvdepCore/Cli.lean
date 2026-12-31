import Fvdep.Version
import FvdepCore.Admit.Bridge
import FvdepCore.Index.Command
import FvdepCore.Oracle.Command
import FvdepCore.Trust
import FvdepCore.Workflow.BuildLib
import FvdepCore.Workflow.BuildWasm
import FvdepCore.Workflow.Check
import FvdepCore.Workflow.Fetch
import FvdepCore.Workflow.Init
import FvdepCore.Workflow.Lock
import FvdepCore.Workflow.Outdated
import FvdepCore.Workflow.ProfileCheck
import FvdepCore.Workflow.Report
import FvdepCore.Workflow.Scan
import FvdepCore.Workflow.Status
import FvdepCore.Workflow.Upgrade
import FvdepIO.Sha256

/-! Command-line dispatch as a pure function (`docs/interface.md` §1; contract U1 K2): the IO layer
writes the outcome verbatim, so these theorems are about what the binary prints + returns whenever
its writes succeed (a failed write → exit 2, `FvdepIO.run`). -/

namespace FvdepCore.Cli

/-- One invocation's whole observable result. -/
structure Outcome where
  stdout : String
  stderr : String
  exit : UInt32
  deriving Repr, DecidableEq

/-- Human-facing usage text (CLI help). -/
def usage : String :=
  "Usage: fvdep <command> [<arguments>]\n\n" ++
    "Checks Lean implementations against fvdep's formal specifications.\n\n" ++
    "Commands:\n" ++
    "  admit <dir>       Check a library working copy for admission.\n" ++
    "  brief <id>        Print how to implement one library operation and check it.\n" ++
    "  build-lib <id>    Build the C library of one module of the project.\n" ++
    "  build-wasm <id>...\n" ++
    "                    Build one WebAssembly module from modules of the project.\n" ++
    "  check [<id>...]   Check the project's modules against the pinned library.\n" ++
    "  diff <id> <from> <to>\n" ++
    "                    Compare two versions of one library operation.\n" ++
    "  fetch             Record the library's latest versions and retractions.\n" ++
    "  help [<command>]  Show this help, or the help for one command.\n" ++
    "  index [--check]   Write index.json for a library working copy, or check it.\n" ++
    "  init              Create fvdep.toml in the project directory.\n" ++
    "  list              List the library's operations and package profiles.\n" ++
    "  lock              Check every module of the project, then write fvdep.lock.\n" ++
    "  oracle <id>@<version>\n" ++
    "                    Answer adapter protocol requests with a library spec.\n" ++
    "  outdated          Show the newer versions of the project's modules.\n" ++
    "  profile <profile> --check -- <adapter>\n" ++
    "                    Check a package profile's model against the package.\n" ++
    "  scan [<dir>]      Show which locked dependencies the library covers.\n" ++
    "  show <target>     Show one library operation or one package profile.\n" ++
    "  status            Show whether each module of the project is delivered.\n" ++
    "  trust             Show what fvdep trusts, and why.\n" ++
    "  upgrade <id>...   Move modules of the project to other versions.\n\n" ++
    "Options:\n" ++
    "  --help            Show this help.\n" ++
    "  --version         Show the fvdep version.\n"

/-- Human-facing usage text of `fvdep index` (contract U4 C9 help). -/
def indexUsage : String :=
  "Usage: fvdep index [--check]\n\n" ++
    "Builds the fvdep library in the current directory and writes index.json.\n" ++
    "Run this command in a library working copy: a directory that holds\n" ++
    "lean-toolchain and Fvdep/Registry.lean. The build runs that library's code\n" ++
    "with your access: build only a library that you trust. For any other\n" ++
    "library, use fvdep admit: it builds in a sandbox.\n\n" ++
    "Options:\n" ++
    "  --check  Compare index.json with the library. Do not change index.json.\n" ++
    "           Exit code 1 if they differ.\n" ++
    "  --help   Show this help.\n"

/-- Success: `out` on stdout, nothing on stderr, exit 0. -/
def ok (out : String) : Outcome := ⟨out, "", 0⟩

/-- A call outside the grammar: usage on stderr, nothing on stdout, exit 2. -/
def usageError : Outcome := ⟨"", usage, 2⟩

/-- U1 K2 (U11 close) `cliUsageErrorExact`: the usage refusal = an empty stdout, fvdep's usage on
stderr, exit 2. -/
theorem usageError_eq : usageError = ⟨"", usage, 2⟩ := rfl

/-- The commands with a usage of their own (`index` + `help` aside): each one's usage text + whether
it takes a leading `--project <dir>` (U8 A3). -/
def commandUsage : String → Option (String × Bool)
  | "oracle" => some (Oracle.Command.usage, true)
  | "admit" => some (Admit.Plan.usage, false)
  | "trust" => some (Trust.usage, false)
  | "check" => some (Workflow.Check.usage, true)
  | "lock" => some (Workflow.Lock.usage, true)
  | "status" => some (Workflow.Status.usage, true)
  | "init" => some (Workflow.Init.usage, true)
  | "fetch" => some (Workflow.Fetch.usage, false)
  | "list" => some (Workflow.Report.listUsage, true)
  | "show" => some (Workflow.Report.showUsage, true)
  | "brief" => some (Workflow.Report.briefUsage, true)
  | "build-lib" => some (Workflow.BuildLib.usage, true)
  | "build-wasm" => some (Workflow.BuildWasm.usage, true)
  | "profile" => some (Workflow.ProfileCheck.usage, true)
  | "outdated" => some (Workflow.Outdated.usage, true)
  | "diff" => some (Workflow.Report.diffUsage, false)
  | "upgrade" => some (Workflow.Upgrade.usage, true)
  | "scan" => some (Workflow.Scan.usage, true)
  | _ => none

/-- A command line's command word, whether a leading `--project <dir>` precedes it, and the rest. -/
def lineCommand : List String → Option (String × Bool × List String)
  | "--project" :: _ :: c :: rest => some (c, true, rest)
  | c :: rest => some (c, false, rest)
  | [] => none

/-- A command's line outside its plan: `--help` alone = its usage on stdout, exit 0; anything else =
its usage on stderr, exit 2. -/
def helpOr (u : String) (rest : List String) : Outcome :=
  if rest = ["--help"] then ok u else ⟨"", u, 2⟩

/-- `help <command>`: the command's usage on stdout, exit 0; an unknown command = fvdep's usage
refusal. -/
def helpFor (c : String) : Outcome :=
  match commandUsage c with
  | some (u, _) => ok u
  | none => usageError

/-- A line outside the fixed forms: its command's help or usage refusal (a leading `--project`
before a command that takes none = fvdep's), else fvdep's usage refusal. -/
def dispatch (args : List String) : Outcome :=
  match lineCommand args with
  | some (c, lead, rest) =>
    match commandUsage c with
    | some (u, takes) => if lead && !takes then usageError else helpOr u rest
    | none => usageError
  | none => usageError

/-- `--version`, `--help`, `help`, `help help`, `help --help`, `index --help`, `help index` +
`trust` = their outputs; `help <c>` = `c`'s usage on stdout (`helpFor`; an unknown `c` = fvdep's
usage refusal); every other line = `dispatch`: a command of `commandUsage` with `--help` alone = its
usage on stdout, any other line of it = its usage refusal; a leading `--project <dir>` before a
command taking none, an unknown command = fvdep's usage refusal. The well-formed lines of the
commands with a plan (`PlanArgs`) run as their own plans instead (`plan`). -/
def run : List String → Outcome
  | ["--version"] => ok s!"fvdep {Fvdep.version}\n"
  | ["--help"] | ["help"] | ["help", "help"] | ["help", "--help"] => ok usage
  | ["index", "--help"] | ["help", "index"] => ok indexUsage
  | ["trust"] => ok (Trust.text FvdepCore.Judge.verification)
  | ["help", c] => helpFor c
  | args => dispatch args

/-- The usage a failing line gets: its command's (`commandUsage`; after a leading `--project <dir>`
only for a command taking one), else fvdep's. -/
def usageOf (args : List String) : String :=
  match lineCommand args with
  | some (c, lead, _) =>
    match commandUsage c with
    | some (u, takes) => if lead && !takes then usage else u
    | none => usage
  | none => usage

/-- A dispatched line writes one stream alone: `dispatch`'s outcome = exit 0 + stderr empty, or exit
2 + stdout empty + `usageOf`'s text on stderr. -/
theorem dispatch_streams (args : List String) :
    ((dispatch args).exit = 0 ∧ (dispatch args).stderr = "") ∨
      ((dispatch args).exit = 2 ∧
        (dispatch args).stdout = "" ∧ (dispatch args).stderr = usageOf args) := by
  unfold dispatch usageOf
  cases lineCommand args with
  | none => simp [usageError]
  | some t =>
    obtain ⟨c, lead, rest⟩ := t
    simp only
    cases commandUsage c with
    | none => simp [usageError]
    | some p =>
      obtain ⟨u, takes⟩ := p
      simp only
      cases lead <;> cases takes <;>
        simp only [Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
          ↓reduceIte] <;>
        first
        | simp [usageError]
        | ( unfold helpOr
            split <;> simp [ok])

/-- `help <command>` writes one stream alone, an unknown command's refusal = fvdep's usage. -/
theorem helpFor_streams (c : String) :
    ((helpFor c).exit = 0 ∧ (helpFor c).stderr = "") ∨
      ((helpFor c).exit = 2 ∧
        (helpFor c).stdout = "" ∧ (helpFor c).stderr = usageOf ["help", c]) := by
  unfold helpFor
  cases commandUsage c with
  | some p => simp [ok]
  | none => simp [usageError, usageOf, lineCommand, commandUsage]

/-- Every outcome `run` gives (the command lines outside `PlanArgs`: `plan` runs the rest as their
own plans) writes one stream alone: exit 0 with stderr empty, or exit 2 with its command's usage on
stderr (`usageOf`) + stdout empty. -/
theorem run_streams (args : List String) :
    ((run args).exit = 0 ∧ (run args).stderr = "") ∨
      ((run args).exit = 2 ∧ (run args).stdout = "" ∧ (run args).stderr = usageOf args) := by
  unfold run
  split
  all_goals
    first
    | exact dispatch_streams _
    | exact helpFor_streams _
    | simp [ok]

/-- The output effects an outcome's plan performs: stdout, then stderr, each when nonempty. -/
def outputs (o : Outcome) : List (Eff × Response) :=
  (if o.stdout.isEmpty then [] else [(.out o.stdout, .done)]) ++
    (if o.stderr.isEmpty then [] else [(.err o.stderr, .done)])

/-- Stderr (when nonempty), then the exit code. -/
def emitErr (o : Outcome) : Plan UInt32 :=
  if o.stderr.isEmpty then .pure o.exit else .step (.err o.stderr) fun _ => .pure o.exit

/-- An outcome as a plan (contract U2 X5): stdout, then stderr (each when nonempty), then its exit
code. -/
def emit (o : Outcome) : Plan UInt32 :=
  if o.stdout.isEmpty then emitErr o else .step (.out o.stdout) fun _ => emitErr o

/-- C4's digest function = H3's hash step (HACL*, residue `sha`): over an entry's frame it
equals `FvdepIO.Hash.digest .entry` of the entry's closure files (by `rfl` in
`tool/Tests/Assemble.lean`). -/
def sha (b : ByteArray) : String := FvdepIO.Hash.sha256Hex b

/-- A well-formed `fvdep oracle` line: its target + `--project` (contract U5b E1 + P1), else
`none`. -/
def oracleArgs : List String → Option (Oracle.Target × Option String)
  | "oracle" :: rest =>
    (Oracle.Command.parseArgs rest).bind fun (t, p) => (Oracle.Target.parse t).map fun x => (x, p)
  | ["--project", d, "oracle", s] => (Oracle.Target.parse s).map fun x => (x, some d)
  | _ => none

/-- Interface §1: `--json` among a command's tokens — the first one before a standalone `--`, never
a value (`--project`'s, `--base`'s) — + the other tokens in order; a second one stays (every reader
refuses it: no target or directory starts with `-`). -/
def takeJson : List String → Bool × List String
  | [] => (false, [])
  | "--" :: rest => (false, "--" :: rest)
  | "--json" :: rest => (true, rest)
  | "--project" :: d :: rest => ((takeJson rest).1, "--project" :: d :: (takeJson rest).2)
  | "--base" :: d :: rest => ((takeJson rest).1, "--base" :: d :: (takeJson rest).2)
  | x :: rest => ((takeJson rest).1, x :: (takeJson rest).2)

/-- U7 Part B B1's operands: the library directory + `--base`, on either side of it; an argument
starting with `-` is no directory or revision. -/
def admitToks : List String → Option (String × Option String)
  | [d] => if d.startsWith "-" then none else some (d, none)
  | [d, "--base", r] | ["--base", r, d] =>
    if d.startsWith "-" || r.startsWith "-" then none else some (d, some r)
  | _ => none

/-- A well-formed `fvdep admit` line (contract U7 Part B B1): its operands + `--json` (interface
§1), read as (directory, base, json). -/
def admitArgs : List String → Option (String × Option String × Bool)
  | "admit" :: rest => (admitToks (takeJson rest).2).map fun x => (x.1, x.2, (takeJson rest).1)
  | _ => none

/-- C1's tokens after `check`, read from `a`: ids in order, `--json` once, one command-local
`--project <dir>` (U8 A3); anything else (an unknown option, a malformed id, a missing value) =
`none`. -/
def checkToks : List String → Workflow.Check.Args → Option Workflow.Check.Args
  | [], a => some a
  | "--json" :: rest, a => if a.json then none else checkToks rest { a with json := true }
  | "--project" :: d :: rest, a =>
    if a.project.isSome then none else checkToks rest { a with project := some d }
  | ["--project"], _ => none
  | s :: rest, a =>
    (Ids.ModuleId.parse s).bind fun m => checkToks rest { a with ids := a.ids ++ [m] }

/-- A well-formed `fvdep check` line (contract U8 C1 + A3): `check` + its tokens, or a leading
`--project <dir>` + `check` + tokens without a second `--project`. -/
def checkArgs : List String → Option Workflow.Check.Args
  | "check" :: rest => checkToks rest {}
  | "--project" :: d :: "check" :: rest =>
    (checkToks rest {}).bind fun a =>
      if a.project.isSome then none else some { a with project := some d }
  | _ => none

/-- K1's tokens after `lock`, read from `a`: `--json` once, one command-local `--project <dir>` (U8
A3); anything else = `none`. -/
def lockToks : List String → Workflow.Lock.Args → Option Workflow.Lock.Args
  | [], a => some a
  | "--json" :: rest, a => if a.json then none else lockToks rest { a with json := true }
  | "--project" :: d :: rest, a =>
    if a.project.isSome then none else lockToks rest { a with project := some d }
  | _, _ => none

/-- A well-formed `fvdep lock` line (contract U8 K1 + A3): `lock` + its tokens, or a leading
`--project <dir>` + `lock` + tokens without a second `--project`. -/
def lockArgs : List String → Option Workflow.Lock.Args
  | "lock" :: rest => lockToks rest {}
  | "--project" :: d :: "lock" :: rest =>
    (lockToks rest {}).bind fun a =>
      if a.project.isSome then none else some { a with project := some d }
  | _ => none

/-- S1's tokens after `status`, read from `a`: `--json` once, one command-local `--project <dir>`
(U8 A3); anything else = `none`. -/
def statusToks : List String → Workflow.Status.Args → Option Workflow.Status.Args
  | [], a => some a
  | "--json" :: rest, a => if a.json then none else statusToks rest { a with json := true }
  | "--project" :: d :: rest, a =>
    if a.project.isSome then none else statusToks rest { a with project := some d }
  | _, _ => none

/-- A well-formed `fvdep status` line (contract U8 S1 + A3): `status` + its tokens, or a leading
`--project <dir>` + `status` + tokens without a second `--project`. -/
def statusArgs : List String → Option Workflow.Status.Args
  | "status" :: rest => statusToks rest {}
  | "--project" :: d :: "status" :: rest =>
    (statusToks rest {}).bind fun a =>
      if a.project.isSome then none else some { a with project := some d }
  | _ => none

/-- I1's tokens after `init`, read from `a`: `--development` once, one command-local
`--project <dir>` (U8 A3); anything else = `none`. -/
def initToks : List String → Workflow.Init.Args → Option Workflow.Init.Args
  | [], a => some a
  | "--development" :: rest, a =>
    if a.development then none else initToks rest { a with development := true }
  | "--project" :: d :: rest, a =>
    if a.project.isSome then none else initToks rest { a with project := some d }
  | _, _ => none

/-- A well-formed `fvdep init` line (contract U8 I1 + A3): `init` + its tokens, or a leading
`--project <dir>` + `init` + tokens without a second `--project`. -/
def initArgs : List String → Option Workflow.Init.Args
  | "init" :: rest => initToks rest {}
  | "--project" :: d :: "init" :: rest =>
    (initToks rest {}).bind fun a =>
      if a.project.isSome then none else some { a with project := some d }
  | _ => none

/-- R2's tokens after `list`, read from `a`: `--previews` once, `--json` once, one command-local
`--project <dir>` (U8 A3); any other token = none. -/
def listToks : List String → Workflow.Report.ListArgs → Option Workflow.Report.ListArgs
  | [], a => some a
  | "--previews" :: rest, a =>
    if a.previews then none else listToks rest { a with previews := true }
  | "--json" :: rest, a => if a.json then none else listToks rest { a with json := true }
  | "--project" :: d :: rest, a =>
    if a.project.isSome then none else listToks rest { a with project := some d }
  | _, _ => none

/-- A well-formed `fvdep list` line (contract U8 R2 + A3): `list` + its tokens, or a leading
`--project <dir>` + `list` + tokens without a second `--project`. -/
def listArgs : List String → Option Workflow.Report.ListArgs
  | "list" :: rest => listToks rest {}
  | "--project" :: d :: "list" :: rest =>
    (listToks rest {}).bind fun a =>
      if a.project.isSome then none else some { a with project := some d }
  | _ => none

/-- R3 + R4's tokens after the command: one target (no leading `--`) + one command-local `--project
<dir>`, in either order (U8 A3); any other token = none. -/
def targetToks : List String → Option String → Option String → Option (String × Option String)
  | [], some t, p => some (t, p)
  | [], none, _ => none
  | "--project" :: d :: rest, t, none => targetToks rest t (some d)
  | x :: rest, none, p => if x.startsWith "--" then none else targetToks rest (some x) p
  | _ :: _, _, _ => none

/-- A well-formed `fvdep show` line (contract U8 R3 + A3): `show` + its tokens (`--json` among
them), or a leading `--project <dir>` + `show` + tokens without a second `--project`. -/
def showArgs : List String → Option Workflow.Report.TargetArgs
  | "show" :: rest =>
    (targetToks (takeJson rest).2 none none).map fun x => ⟨x.1, x.2, (takeJson rest).1⟩
  | "--project" :: d :: "show" :: rest =>
    (targetToks (takeJson rest).2 none none).bind fun x =>
      if x.2.isSome then none else some ⟨x.1, some d, (takeJson rest).1⟩
  | _ => none

/-- A well-formed `fvdep brief` line (contract U8 R4 + A3): `brief` + its tokens (`show`'s), or a
leading `--project <dir>` + `brief` + tokens without a second `--project`. -/
def briefArgs : List String → Option Workflow.Report.TargetArgs
  | "brief" :: rest => (targetToks rest none none).map fun x => ⟨x.1, x.2, false⟩
  | "--project" :: d :: "brief" :: rest =>
    (targetToks rest none none).bind fun x => if x.2.isSome then none else some ⟨x.1, some d, false⟩
  | _ => none

/-- B1's tokens after `build-lib`, read into (the module id, `--out`, `--project`): one operand
= the module id (`ModuleId.parse`, no `@<ver>`), `--out <dir>` once (`<dir>` nonempty, not
starting with `-`), one command-local `--project <dir>` (U11 P1 + U8 A3); anything else (a second
operand, a malformed id or `--out` value, a missing value, an unknown option) = `none`. -/
def buildLibToks :
    List String →
      Option Ids.ModuleId × Option String × Option String →
      Option (Option Ids.ModuleId × Option String × Option String)
  | [], s => some s
  | "--out" :: d :: rest, (m, o, p) =>
    if o.isSome || d.isEmpty || d.startsWith "-" then none else buildLibToks rest (m, some d, p)
  | "--project" :: d :: rest, (m, o, p) =>
    if p.isSome then none else buildLibToks rest (m, o, some d)
  | ["--out"], _ => none
  | ["--project"], _ => none
  | s :: rest, (m, o, p) =>
    if m.isSome then none else (Ids.ModuleId.parse s).bind fun x => buildLibToks rest (some x, o, p)

/-- A well-formed `fvdep build-lib` line (contract U9 B1 + U11 P1 + U8 A3): `build-lib` + its
tokens holding the module id, or a leading `--project <dir>` + `build-lib` + tokens holding the id
+ no second `--project`. -/
def buildLibArgs : List String → Option Workflow.BuildLib.Args
  | "build-lib" :: rest =>
    match buildLibToks rest (none, none, none) with
    | some (some m, o, p) => some ⟨m, o, p⟩
    | _ => none
  | "--project" :: d :: "build-lib" :: rest =>
    match buildLibToks rest (none, none, none) with
    | some (some m, o, none) => some ⟨m, o, some d⟩
    | _ => none
  | _ => none

/-- B1's tokens after `build-wasm` (contract U21), read into (the ids so far, `--name`, `--out`,
`--project`): each option once, `<dir>` as `build-lib`'s, any other token a module id that did not
stand before. -/
def buildWasmToks :
    List String →
      List Ids.ModuleId × Option String × Option String × Option String →
      Option (List Ids.ModuleId × Option String × Option String × Option String)
  | [], s => some s
  | "--name" :: n :: rest, (ids, name, o, p) =>
    if name.isSome then none else buildWasmToks rest (ids, some n, o, p)
  | "--out" :: d :: rest, (ids, name, o, p) =>
    if o.isSome || d.isEmpty || d.startsWith "-" then none
    else buildWasmToks rest (ids, name, some d, p)
  | "--project" :: d :: rest, (ids, name, o, p) =>
    if p.isSome then none else buildWasmToks rest (ids, name, o, some d)
  | ["--name"], _ => none
  | ["--out"], _ => none
  | ["--project"], _ => none
  | s :: rest, (ids, name, o, p) =>
    (Ids.ModuleId.parse s).bind fun m =>
      if ids.contains m then none else buildWasmToks rest (ids ++ [m], name, o, p)

/-- B1: at least one id + the build's name (`Wasm.buildName`), else no line. -/
def buildWasmNamed (asked : Option String) (ids : List Ids.ModuleId) (out project : Option String) :
    Option Workflow.BuildWasm.Args :=
  if ids.isEmpty then none
  else (FvdepCore.Wasm.buildName asked ids).map fun name => ⟨ids, name, out, project⟩

/-- A well-formed `fvdep build-wasm` line (contract U21 B1): `build-wasm` + its tokens, or a leading
`--project <dir>` + `build-wasm` + tokens without one of their own. -/
def buildWasmArgs : List String → Option Workflow.BuildWasm.Args
  | "build-wasm" :: rest =>
    match buildWasmToks rest ([], none, none, none) with
    | some (ids, name, o, p) => buildWasmNamed name ids o p
    | none => none
  | "--project" :: d :: "build-wasm" :: rest =>
    match buildWasmToks rest ([], none, none, none) with
    | some (ids, name, o, none) => buildWasmNamed name ids o (some d)
    | _ => none
  | _ => none

/-- U10 C5's tokens after the command: before `--` (or the line's end) one target (no leading
`--`), one `--check`, at most one command-local `--project <dir>` (`<dir>` ≠ `--`: the first
standalone `--` = the separator), any order; `--` + ≥ 1 token = the adapter's argv, verbatim. -/
def profileToks :
    List String →
      Option String → Bool → Option String → Option (String × Option String × Option (List String))
  | [], some t, true, p => some (t, p, none)
  | "--" :: argv, some t, true, p => if argv.isEmpty then none else some (t, p, some argv)
  | "--check" :: rest, t, false, p => profileToks rest t true p
  | "--project" :: d :: rest, t, c, none =>
    if d == "--" then none else profileToks rest t c (some d)
  | x :: rest, none, c, p => if x.startsWith "--" then none else profileToks rest (some x) c p
  | _, _, _, _ => none

/-- A well-formed `fvdep profile` line (contract U10 C5): `profile` + its tokens (`--json` before
`--`), or a leading `--project <dir>` + `profile` + tokens holding no command-local `--project`;
the target = C1's `ProfileRef`. -/
def profileArgs : List String → Option Workflow.ProfileCheck.Args
  | "profile" :: rest =>
    (profileToks (takeJson rest).2 none false none).bind fun x =>
      (Package.ProfileRef.parse x.1).map fun r =>
        { target := r, project := x.2.1, argv := x.2.2, json := (takeJson rest).1 }
  | "--project" :: d :: "profile" :: rest =>
    (profileToks (takeJson rest).2 none false none).bind fun x =>
      if x.2.1.isSome then none
      else
        (Package.ProfileRef.parse x.1).map fun r =>
          { target := r, project := some d, argv := x.2.2, json := (takeJson rest).1 }
  | _ => none

/-- O1's tokens after `outdated`, read from `a`: `--json` once, one command-local `--project <dir>`
(U8 A3); anything else = `none`. -/
def outdatedToks : List String → Workflow.Outdated.Args → Option Workflow.Outdated.Args
  | [], a => some a
  | "--json" :: rest, a => if a.json then none else outdatedToks rest { a with json := true }
  | "--project" :: d :: rest, a =>
    if a.project.isSome then none else outdatedToks rest { a with project := some d }
  | _, _ => none

/-- A well-formed `fvdep outdated` line (contract U11 O1 + U8 A3): `outdated` + its tokens, or a
leading `--project <dir>` + `outdated` + tokens without a second `--project`. -/
def outdatedArgs : List String → Option Workflow.Outdated.Args
  | "outdated" :: rest => outdatedToks rest {}
  | "--project" :: d :: "outdated" :: rest =>
    (outdatedToks rest {}).bind fun a =>
      if a.project.isSome then none else some { a with project := some d }
  | _ => none

/-- A well-formed `fvdep diff` line (contract U11 D1): `diff` + exactly three operands, none
starting with `--`; no option (interface §1: no `--project`). -/
def diffArgs : List String → Option Workflow.Report.DiffArgs
  | ["diff", a, b, c] =>
    if a.startsWith "--" || b.startsWith "--" || c.startsWith "--" then none else some ⟨a, b, c⟩
  | _ => none

/-- U1's tokens after `upgrade`, read into (the module ids, `--to`, `--json`, `--project`): each
operand = a module id (`ModuleId.parse`), after the ids before it, `--to <ver>` once
(`EntryVersion.parse`), `--json` once, one command-local `--project <dir>` (U8 A3); anything else (a
malformed id or version, a missing value, an unknown option) = `none`. -/
def upgradeToks :
    List String →
      List Ids.ModuleId × Option Ids.EntryVersion × Bool × Option String →
      Option (List Ids.ModuleId × Option Ids.EntryVersion × Bool × Option String)
  | [], s => some s
  | "--json" :: rest, (ms, t, j, p) => if j then none else upgradeToks rest (ms, t, true, p)
  | "--to" :: v :: rest, (ms, t, j, p) =>
    if t.isSome then none
    else (Ids.EntryVersion.parse v).bind fun w => upgradeToks rest (ms, some w, j, p)
  | "--project" :: d :: rest, (ms, t, j, p) =>
    if p.isSome then none else upgradeToks rest (ms, t, j, some d)
  | ["--to"], _ => none
  | ["--project"], _ => none
  | s :: rest, (ms, t, j, p) =>
    (Ids.ModuleId.parse s).bind fun x => upgradeToks rest (ms ++ [x], t, j, p)

/-- U1: at least one module id; `--to` = the version of exactly one. -/
def upgradeIds (ms : List Ids.ModuleId) (t : Option Ids.EntryVersion) : Bool :=
  !ms.isEmpty && (t.isNone || ms.length == 1)

/-- A well-formed `fvdep upgrade` line (contract U11 U1 + P1 + U8 A3): `upgrade` + its tokens, or a
leading `--project <dir>` + `upgrade` + tokens without a second `--project`; its ids as `upgradeIds`
says. -/
def upgradeArgs : List String → Option Workflow.Upgrade.Args
  | "upgrade" :: rest =>
    (upgradeToks rest ([], none, false, none)).bind fun (ms, t, j, p) =>
      if upgradeIds ms t then some ⟨ms, t, j, p⟩ else none
  | "--project" :: d :: "upgrade" :: rest =>
    (upgradeToks rest ([], none, false, none)).bind fun (ms, t, j, p) =>
      if upgradeIds ms t && p.isNone then some ⟨ms, t, j, some d⟩ else none
  | _ => none

/-- A1's tokens after `scan`, read from `a`: at most one directory operand (not starting with `-`:
a dash-led directory is spelled with a leading `./`), `--json` once, one command-local
`--project <dir>` (U8 A3), any order; anything else (a second operand, a missing value, `--`, an
unknown option) = `none`. -/
def scanToks : List String → Workflow.Scan.Args → Option Workflow.Scan.Args
  | [], a => some a
  | "--json" :: rest, a => if a.json then none else scanToks rest { a with json := true }
  | "--project" :: d :: rest, a =>
    if a.project.isSome then none else scanToks rest { a with project := some d }
  | ["--project"], _ => none
  | s :: rest, a =>
    if a.dir.isSome || s.startsWith "-" then none else scanToks rest { a with dir := some s }

/-- A well-formed `fvdep scan` line (contract U12 A1 + U8 A3): `scan` + its tokens, or a leading
`--project <dir>` + `scan` + tokens without a second `--project`. -/
def scanArgs : List String → Option Workflow.Scan.Args
  | "scan" :: rest => scanToks rest {}
  | "--project" :: d :: "scan" :: rest =>
    (scanToks rest {}).bind fun a =>
      if a.project.isSome then none else some { a with project := some d }
  | _ => none

/-- `fvdep admit` (contract U7 Part B B1, SHA-256, T's default limits + `verification`): the text
plan, or `--json`'s over the same judging. -/
def admitPlan (dir : String) (rev : Option String) (json : Bool) : Plan UInt32 :=
  if json then Admit.Bridge.jsonPlan sha {} FvdepCore.Judge.verification dir rev
  else Admit.Plan.plan sha {} FvdepCore.Judge.verification dir rev

/-- The whole command line as a plan: `main` = `FvdepIO.execute (plan args)`; `fvdep index
[--check]` (contract U4 C1), a well-formed `fvdep oracle` (contract U5b O1, T's default limits), a
well-formed `fvdep admit` (contract U7 Part B B1, T's default limits + `verification`), a
well-formed `fvdep check` (contract U8 C1 + J1, T's default limits), a well-formed `fvdep lock`
(contract U8 K1 + J1, T's default limits), a well-formed `fvdep status` (contract U8 S1 + J1, T's
default limits), a well-formed `fvdep init` (contract U8 I1, T's default limits), a well-formed
`fvdep list` (contract U8 R2 + J1, T's default limits), a well-formed `fvdep show` (contract U8 R3,
T's default limits), a well-formed `fvdep brief` (contract U8 R4, T's default limits), a well-formed
`fvdep build-lib` (contract U9 B1, SHA-256, T's default limits), a well-formed `fvdep profile …
--check` (contract U10 C5, SHA-256, T's default limits), a well-formed `fvdep outdated` (contract
U11 O1, T's default limits), a well-formed `fvdep diff` (contract U11 D1, SHA-256, T's default
limits), a well-formed `fvdep upgrade` (contract U11 U1, SHA-256, T's default limits), a
well-formed `fvdep scan` (contract U12 A1, T's default limits), a well-formed `fvdep build-wasm`
(contract U21 B1, SHA-256, T's default limits), `fvdep fetch` (contract U11 F) +
`fvdep trust --json` (interface §6) = their own plans, every other command line = its outcome. -/
def plan (args : List String) : Plan UInt32 :=
  match args with
  | ["index"] => Index.Command.plan sha false
  | ["index", "--check"] => Index.Command.plan sha true
  | ["trust", "--json"] => Trust.jsonPlan FvdepCore.Judge.verification
  | _ =>
    match oracleArgs args with
    | some (t, p) => Oracle.Command.plan sha {} t p
    | none =>
      match admitArgs args with
      | some (d, r, j) => admitPlan d r j
      | none =>
        match checkArgs args with
        | some a => Workflow.Check.plan sha {} a
        | none =>
          match lockArgs args with
          | some a => Workflow.Lock.plan sha {} a
          | none =>
            match statusArgs args with
            | some a => Workflow.Status.plan sha {} a
            | none =>
              match initArgs args with
              | some a => Workflow.Init.plan {} a
              | none =>
                match listArgs args with
                | some a => Workflow.Report.listPlan {} a
                | none =>
                  match showArgs args with
                  | some a => Workflow.Report.showPlan sha {} a
                  | none =>
                    match briefArgs args with
                    | some a => Workflow.Report.briefPlan sha {} a
                    | none =>
                      match buildLibArgs args with
                      | some a => Workflow.BuildLib.plan sha {} a
                      | none =>
                        match profileArgs args with
                        | some a => Workflow.ProfileCheck.plan sha {} a
                        | none =>
                          match outdatedArgs args with
                          | some a => Workflow.Outdated.plan {} a
                          | none =>
                            match diffArgs args with
                            | some a => Workflow.Report.diffPlan sha {} a
                            | none =>
                              match upgradeArgs args with
                              | some a => Workflow.Upgrade.plan sha {} a
                              | none =>
                                match scanArgs args with
                                | some a => Workflow.Scan.plan {} a
                                | none =>
                                  match buildWasmArgs args with
                                  | some a => Workflow.BuildWasm.plan sha {} a
                                  | none =>
                                    if args = ["fetch"] then Workflow.Fetch.plan {}
                                    else emit (run args)

/-- The command lines `plan` runs as its own plans: `fvdep index [--check]`, a well-formed `fvdep
oracle`, a well-formed `fvdep admit`, a well-formed `fvdep check`, a well-formed `fvdep lock`, a
well-formed `fvdep status`, a well-formed `fvdep init`, a well-formed `fvdep list`, a well-formed
`fvdep show`, a well-formed `fvdep brief`, a well-formed `fvdep build-lib`, a well-formed `fvdep
profile … --check`, a well-formed `fvdep outdated`, a well-formed `fvdep diff`, a well-formed
`fvdep upgrade`, a well-formed `fvdep scan`, a well-formed `fvdep build-wasm`, `fvdep fetch` +
`fvdep trust --json`. -/
def PlanArgs (args : List String) : Prop :=
  args = ["index"] ∨
    args = ["index", "--check"] ∨
    args = ["trust", "--json"] ∨
    (oracleArgs args).isSome ∨
    (admitArgs args).isSome ∨
    (checkArgs args).isSome ∨
    (lockArgs args).isSome ∨
    (statusArgs args).isSome ∨
    (initArgs args).isSome ∨
    (listArgs args).isSome ∨
    (showArgs args).isSome ∨
    (briefArgs args).isSome ∨
    (buildLibArgs args).isSome ∨
    (profileArgs args).isSome ∨
    (outdatedArgs args).isSome ∨
    (diffArgs args).isSome ∨
    (upgradeArgs args).isSome ∨
    (scanArgs args).isSome ∨ (buildWasmArgs args).isSome ∨ args = ["fetch"]

/-- `fvdep index [--check]` runs the index plan with SHA-256 hex digests. -/
theorem plan_index :
    plan ["index"] = Index.Command.plan sha false ∧
      plan ["index", "--check"] = Index.Command.plan sha true := ⟨rfl, rfl⟩

/-- A well-formed `fvdep oracle` runs the oracle plan with SHA-256 hex digests + T's default
limits. -/
theorem plan_oracle (args : List String) (t : Oracle.Target) (p : Option String)
    (h : oracleArgs args = some (t, p)) : plan args = Oracle.Command.plan sha {} t p := by
  unfold plan
  split
  · simp [oracleArgs] at h
  · simp [oracleArgs] at h
  · simp [oracleArgs] at h
  · simp [h]

/-- U5b O1's grammar (+ U8 A3's leading option): a well-formed `oracle` line = `oracle <target>`,
or with one `--project <dir>` on either side of the target (a first `--project` = the option) or
before the command, the target parsing (E1). -/
theorem oracleArgs_eq (args : List String) (t : Oracle.Target) (p : Option String) :
    oracleArgs args = some (t, p) ↔
      ∃ s,
        Oracle.Target.parse s = some t ∧
          (args = ["oracle", s] ∧ p = none ∨
            ∃ d,
              p = some d ∧
                (args = ["oracle", "--project", d, s] ∨
                  s ≠ "--project" ∧ args = ["oracle", s, "--project", d] ∨
                  args = ["--project", d, "oracle", s])) := by
  constructor
  · intro h
    unfold oracleArgs at h
    split at h
    next rest =>
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨⟨s, p'⟩, hp, x, hx, rfl, rfl⟩ := h
      refine ⟨s, hx, ?_⟩
      match rest, hp with
      | [_], hp =>
        simp only [Oracle.Command.parseArgs, Option.some.injEq, Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        exact .inl ⟨rfl, rfl⟩
      | [a, b, c], hp =>
        simp only [Oracle.Command.parseArgs] at hp
        by_cases h1 : a = "--project"
        · subst h1
          simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp
          obtain ⟨rfl, rfl⟩ := hp
          exact .inr ⟨b, rfl, .inl rfl⟩
        · have h1' : (a == "--project") = false := by simpa using h1
          simp only [h1', Bool.false_eq_true, ↓reduceIte] at hp
          by_cases h2 : b = "--project"
          · subst h2
            simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hp
            obtain ⟨rfl, rfl⟩ := hp
            exact .inr ⟨c, rfl, .inr (.inl ⟨h1, rfl⟩)⟩
          · have h2' : (b == "--project") = false := by simpa using h2
            simp [h2'] at hp
      | [], hp => simp [Oracle.Command.parseArgs] at hp
      | [_, _], hp => simp [Oracle.Command.parseArgs] at hp
      | _ :: _ :: _ :: _ :: _, hp => simp [Oracle.Command.parseArgs] at hp
    next d s =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨x, hx, rfl, rfl⟩ := h
      exact ⟨s, hx, .inr ⟨d, rfl, .inr (.inr rfl)⟩⟩
    next => cases h
  · rintro ⟨s, hx, ⟨rfl, rfl⟩ | ⟨d, rfl, rfl | ⟨hs, rfl⟩ | rfl⟩⟩
    · simp [oracleArgs, Oracle.Command.parseArgs, hx]
    · simp [oracleArgs, Oracle.Command.parseArgs, hx]
    · have hs' : (s == "--project") = false := by simpa using hs
      simp [oracleArgs, Oracle.Command.parseArgs, hs', hx]
    · simp [oracleArgs, hx]

/-- An `oracle` line outside the grammar (`oracleArgs`), `oracle --help` aside: exit 2, `oracle`'s
usage on stderr, stdout empty (contract U5b O1; its plan performs that outcome: `plan_complete`). -/
theorem run_oracle_malformed (rest : List String) (help : rest ≠ ["--help"])
    (_ : oracleArgs ("oracle" :: rest) = none) :
    (run ("oracle" :: rest)).exit = 2 ∧
      (run ("oracle" :: rest)).stdout = "" ∧
      (run ("oracle" :: rest)).stderr = Oracle.Command.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U8 A3: a leading-`--project` `oracle` line outside the grammar (`oracleArgs`), `--help` aside:
exit 2, `oracle`'s usage on stderr, stdout empty (as `run_oracle_malformed`). -/
theorem run_oracle_malformed_leading (d : String) (rest : List String) (help : rest ≠ ["--help"])
    (_ : oracleArgs ("--project" :: d :: "oracle" :: rest) = none) :
    (run ("--project" :: d :: "oracle" :: rest)).exit = 2 ∧
      (run ("--project" :: d :: "oracle" :: rest)).stdout = "" ∧
      (run ("--project" :: d :: "oracle" :: rest)).stderr = Oracle.Command.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- A well-formed `fvdep admit` runs the admission plan — the text's or `--json`'s — with SHA-256
hex digests, T's default limits + the verification profile `verification` (contract U7 Part B B1).
-/
theorem plan_admit (args : List String) (d : String) (r : Option String) (j : Bool)
    (h : admitArgs args = some (d, r, j)) : plan args = admitPlan d r j := by
  have ho : oracleArgs args = none := by
    unfold admitArgs at h
    split at h <;> simp_all [oracleArgs]
  unfold plan
  split
  · simp [admitArgs] at h
  · simp [admitArgs] at h
  · simp [admitArgs] at h
  · simp [ho, h]

/-- `admit`'s plan: the text's, or `--json`'s over the same inputs. -/
theorem admitPlan_eq (d : String) (r : Option String) :
    admitPlan d r false = Admit.Plan.plan sha {} FvdepCore.Judge.verification d r ∧
      admitPlan d r true = Admit.Bridge.jsonPlan sha {} FvdepCore.Judge.verification d r := by
  simp [admitPlan]

/-- `fvdep trust --json` runs its own plan over `verification`. -/
theorem plan_trust : plan ["trust", "--json"] = Trust.jsonPlan FvdepCore.Judge.verification := rfl

/-- An `admit` line outside the grammar (`admitArgs`), `admit --help` aside: exit 2, `admit`'s usage
on stderr, stdout empty (contract U7 Part B B1; its plan performs that outcome: `plan_complete`). -/
theorem run_admit_malformed (rest : List String) (help : rest ≠ ["--help"])
    (_ : admitArgs ("admit" :: rest) = none) :
    (run ("admit" :: rest)).exit = 2 ∧
      (run ("admit" :: rest)).stdout = "" ∧ (run ("admit" :: rest)).stderr = Admit.Plan.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- A well-formed `fvdep check` line (`--json` included) runs the check plan with SHA-256 hex
digests + T's default limits (contract U8 C1 + J1). -/
theorem plan_check (args : List String) (a : Workflow.Check.Args) (h : checkArgs args = some a) :
    plan args = Workflow.Check.plan sha {} a := by
  have ho : oracleArgs args = none := by
    unfold checkArgs at h
    split at h <;> simp_all [oracleArgs]
  have ha : admitArgs args = none := by
    unfold checkArgs at h
    split at h <;> simp_all [admitArgs]
  unfold plan
  split
  · simp [checkArgs] at h
  · simp [checkArgs] at h
  · simp [checkArgs] at h
  · simp [ho, ha, h]

/-- A `check` line outside the grammar (`checkArgs`), `check --help` aside: exit 2, `check`'s usage
on stderr, stdout empty (contract U8 C1; its plan performs that outcome: `plan_complete`). -/
theorem run_check_malformed (rest : List String) (help : rest ≠ ["--help"])
    (_ : checkArgs ("check" :: rest) = none) :
    (run ("check" :: rest)).exit = 2 ∧
      (run ("check" :: rest)).stdout = "" ∧
      (run ("check" :: rest)).stderr = Workflow.Check.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U8 A3: a leading-`--project` `check` line outside the routed grammar, `--help` aside: exit 2,
`check`'s usage on stderr, stdout empty (as `run_check_malformed`). -/
theorem run_check_malformed_leading (d : String) (rest : List String) (help : rest ≠ ["--help"])
    (_ : checkArgs ("--project" :: d :: "check" :: rest) = none) :
    (run ("--project" :: d :: "check" :: rest)).exit = 2 ∧
      (run ("--project" :: d :: "check" :: rest)).stdout = "" ∧
      (run ("--project" :: d :: "check" :: rest)).stderr = Workflow.Check.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- A well-formed `fvdep lock` line (`--json` included) runs the lock plan with SHA-256 hex digests
+ T's default limits (contract U8 K1 + J1). -/
theorem plan_lock (args : List String) (a : Workflow.Lock.Args) (h : lockArgs args = some a) :
    plan args = Workflow.Lock.plan sha {} a := by
  have ho : oracleArgs args = none := by
    unfold lockArgs at h
    split at h <;> simp_all [oracleArgs]
  have ha : admitArgs args = none := by
    unfold lockArgs at h
    split at h <;> simp_all [admitArgs]
  have hc : checkArgs args = none := by
    unfold lockArgs at h
    split at h <;> simp_all [checkArgs]
  unfold plan
  split
  · simp [lockArgs] at h
  · simp [lockArgs] at h
  · simp [lockArgs] at h
  · simp [ho, ha, hc, h]

/-- A `lock` line outside the grammar (`lockArgs`), `lock --help` aside: exit 2, `lock`'s usage on
stderr, stdout empty (contract U8 K1; its plan performs that outcome: `plan_complete`). -/
theorem run_lock_malformed (rest : List String) (help : rest ≠ ["--help"])
    (_ : lockArgs ("lock" :: rest) = none) :
    (run ("lock" :: rest)).exit = 2 ∧
      (run ("lock" :: rest)).stdout = "" ∧ (run ("lock" :: rest)).stderr = Workflow.Lock.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U8 A3: a leading-`--project` `lock` line outside the grammar, `--help` aside: exit 2, `lock`'s
usage on stderr, stdout empty (as `run_lock_malformed`). -/
theorem run_lock_malformed_leading (d : String) (rest : List String) (help : rest ≠ ["--help"])
    (_ : lockArgs ("--project" :: d :: "lock" :: rest) = none) :
    (run ("--project" :: d :: "lock" :: rest)).exit = 2 ∧
      (run ("--project" :: d :: "lock" :: rest)).stdout = "" ∧
      (run ("--project" :: d :: "lock" :: rest)).stderr = Workflow.Lock.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U8 C1 + A3 + interface §1: `check`'s help (`check --help`, `help check`, a leading
`--project <dir>` before `check --help`) = exit 0, `check`'s usage on stdout, stderr empty. -/
theorem run_check_help :
    run ["check", "--help"] = ⟨Workflow.Check.usage, "", 0⟩ ∧
      run ["help", "check"] = ⟨Workflow.Check.usage, "", 0⟩ ∧
      ∀ d : String, run ["--project", d, "check", "--help"] = ⟨Workflow.Check.usage, "", 0⟩ :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- U8 K1 + A3 + interface §1: `lock`'s help (`lock --help`, `help lock`, a leading
`--project <dir>` before `lock --help`) = exit 0, `lock`'s usage on stdout, stderr empty. -/
theorem run_lock_help :
    run ["lock", "--help"] = ⟨Workflow.Lock.usage, "", 0⟩ ∧
      run ["help", "lock"] = ⟨Workflow.Lock.usage, "", 0⟩ ∧
      ∀ d : String, run ["--project", d, "lock", "--help"] = ⟨Workflow.Lock.usage, "", 0⟩ :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- A well-formed `fvdep status` line (`--json` included) runs the status plan with SHA-256 hex
digests + T's default limits (contract U8 S1 + J1). -/
theorem plan_status (args : List String) (a : Workflow.Status.Args) (h : statusArgs args = some a) :
    plan args = Workflow.Status.plan sha {} a := by
  have ho : oracleArgs args = none := by
    unfold statusArgs at h
    split at h <;> simp_all [oracleArgs]
  have ha : admitArgs args = none := by
    unfold statusArgs at h
    split at h <;> simp_all [admitArgs]
  have hc : checkArgs args = none := by
    unfold statusArgs at h
    split at h <;> simp_all [checkArgs]
  have hl : lockArgs args = none := by
    unfold statusArgs at h
    split at h <;> simp_all [lockArgs]
  unfold plan
  split
  · simp [statusArgs] at h
  · simp [statusArgs] at h
  · simp [statusArgs] at h
  · simp [ho, ha, hc, hl, h]

/-- A `status` line outside the grammar (`statusArgs`), `status --help` aside: exit 2, `status`'s
usage on stderr, stdout empty (contract U8 S1; its plan performs that outcome: `plan_complete`). -/
theorem run_status_malformed (rest : List String) (help : rest ≠ ["--help"])
    (_ : statusArgs ("status" :: rest) = none) :
    (run ("status" :: rest)).exit = 2 ∧
      (run ("status" :: rest)).stdout = "" ∧
      (run ("status" :: rest)).stderr = Workflow.Status.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U8 A3: a leading-`--project` `status` line outside the grammar, `--help` aside: exit 2,
`status`'s usage on stderr, stdout empty (as `run_status_malformed`). -/
theorem run_status_malformed_leading (d : String) (rest : List String) (help : rest ≠ ["--help"])
    (_ : statusArgs ("--project" :: d :: "status" :: rest) = none) :
    (run ("--project" :: d :: "status" :: rest)).exit = 2 ∧
      (run ("--project" :: d :: "status" :: rest)).stdout = "" ∧
      (run ("--project" :: d :: "status" :: rest)).stderr = Workflow.Status.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U8 S1 + A3 + interface §1: `status`'s help (`status --help`, `help status`, a leading
`--project <dir>` before `status --help`) = exit 0, `status`'s usage on stdout, stderr empty. -/
theorem run_status_help :
    run ["status", "--help"] = ⟨Workflow.Status.usage, "", 0⟩ ∧
      run ["help", "status"] = ⟨Workflow.Status.usage, "", 0⟩ ∧
      ∀ d : String, run ["--project", d, "status", "--help"] = ⟨Workflow.Status.usage, "", 0⟩ :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- A well-formed `fvdep init` line runs the init plan with T's default limits (contract U8 I1). -/
theorem plan_init (args : List String) (a : Workflow.Init.Args) (h : initArgs args = some a) :
    plan args = Workflow.Init.plan {} a := by
  have ho : oracleArgs args = none := by
    unfold initArgs at h
    split at h <;> simp_all [oracleArgs]
  have ha : admitArgs args = none := by
    unfold initArgs at h
    split at h <;> simp_all [admitArgs]
  have hc : checkArgs args = none := by
    unfold initArgs at h
    split at h <;> simp_all [checkArgs]
  have hl : lockArgs args = none := by
    unfold initArgs at h
    split at h <;> simp_all [lockArgs]
  have hs : statusArgs args = none := by
    unfold initArgs at h
    split at h <;> simp_all [statusArgs]
  unfold plan
  split
  · simp [initArgs] at h
  · simp [initArgs] at h
  · simp [initArgs] at h
  · simp [ho, ha, hc, hl, hs, h]

/-- An `init` line outside the grammar (`initArgs`), `init --help` aside: exit 2, `init`'s usage
on stderr, stdout empty (contract U8 I1; its plan performs that outcome: `plan_complete`). -/
theorem run_init_malformed (rest : List String) (help : rest ≠ ["--help"])
    (_ : initArgs ("init" :: rest) = none) :
    (run ("init" :: rest)).exit = 2 ∧
      (run ("init" :: rest)).stdout = "" ∧ (run ("init" :: rest)).stderr = Workflow.Init.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U8 A3: a leading-`--project` `init` line outside the grammar, `--help` aside: exit 2, `init`'s
usage on stderr, stdout empty (as `run_init_malformed`). -/
theorem run_init_malformed_leading (d : String) (rest : List String) (help : rest ≠ ["--help"])
    (_ : initArgs ("--project" :: d :: "init" :: rest) = none) :
    (run ("--project" :: d :: "init" :: rest)).exit = 2 ∧
      (run ("--project" :: d :: "init" :: rest)).stdout = "" ∧
      (run ("--project" :: d :: "init" :: rest)).stderr = Workflow.Init.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U8 I1 + A3 + interface §1: `init`'s help (`init --help`, `help init`, a leading `--project
<dir>` before `init --help`) = exit 0, `init`'s usage on stdout, stderr empty. -/
theorem run_init_help :
    run ["init", "--help"] = ⟨Workflow.Init.usage, "", 0⟩ ∧
      run ["help", "init"] = ⟨Workflow.Init.usage, "", 0⟩ ∧
      ∀ d : String, run ["--project", d, "init", "--help"] = ⟨Workflow.Init.usage, "", 0⟩ :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- A well-formed `fvdep list` line runs the list plan with T's default limits (contract U8 R2). -/
theorem plan_list (args : List String) (a : Workflow.Report.ListArgs) (h : listArgs args = some a) :
    plan args = Workflow.Report.listPlan {} a := by
  have ho : oracleArgs args = none := by
    unfold listArgs at h
    split at h <;> simp_all [oracleArgs]
  have ha : admitArgs args = none := by
    unfold listArgs at h
    split at h <;> simp_all [admitArgs]
  have hc : checkArgs args = none := by
    unfold listArgs at h
    split at h <;> simp_all [checkArgs]
  have hl : lockArgs args = none := by
    unfold listArgs at h
    split at h <;> simp_all [lockArgs]
  have hs : statusArgs args = none := by
    unfold listArgs at h
    split at h <;> simp_all [statusArgs]
  have hi : initArgs args = none := by
    unfold listArgs at h
    split at h <;> simp_all [initArgs]
  unfold plan
  split
  · simp [listArgs] at h
  · simp [listArgs] at h
  · simp [listArgs] at h
  · simp [ho, ha, hc, hl, hs, hi, h]

/-- A `list` line outside the grammar (`listArgs`), `list --help` aside: exit 2, `list`'s usage
on stderr, stdout empty. -/
theorem run_list_malformed (rest : List String) (help : rest ≠ ["--help"])
    (_ : listArgs ("list" :: rest) = none) :
    (run ("list" :: rest)).exit = 2 ∧
      (run ("list" :: rest)).stdout = "" ∧
      (run ("list" :: rest)).stderr = Workflow.Report.listUsage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U8 A3: a leading-`--project` `list` line outside the grammar, `--help` aside: exit 2, `list`'s
usage on stderr, stdout empty (as `run_list_malformed`). -/
theorem run_list_malformed_leading (d : String) (rest : List String) (help : rest ≠ ["--help"])
    (_ : listArgs ("--project" :: d :: "list" :: rest) = none) :
    (run ("--project" :: d :: "list" :: rest)).exit = 2 ∧
      (run ("--project" :: d :: "list" :: rest)).stdout = "" ∧
      (run ("--project" :: d :: "list" :: rest)).stderr = Workflow.Report.listUsage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U8 R2 + A3 + interface §1: `list`'s help (`list --help`, `help list`, a leading `--project
<dir>` before `list --help`) = exit 0, `list`'s usage on stdout, stderr empty. -/
theorem run_list_help :
    run ["list", "--help"] = ⟨Workflow.Report.listUsage, "", 0⟩ ∧
      run ["help", "list"] = ⟨Workflow.Report.listUsage, "", 0⟩ ∧
      ∀ d : String, run ["--project", d, "list", "--help"] = ⟨Workflow.Report.listUsage, "", 0⟩ :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- A well-formed `fvdep show` line runs the show plan with SHA-256 hex digests + T's default limits
(contract U8 R3). -/
theorem plan_show (args : List String) (a : Workflow.Report.TargetArgs)
    (h : showArgs args = some a) : plan args = Workflow.Report.showPlan sha {} a := by
  have ho : oracleArgs args = none := by
    unfold showArgs at h
    split at h <;> simp_all [oracleArgs]
  have ha : admitArgs args = none := by
    unfold showArgs at h
    split at h <;> simp_all [admitArgs]
  have hc : checkArgs args = none := by
    unfold showArgs at h
    split at h <;> simp_all [checkArgs]
  have hl : lockArgs args = none := by
    unfold showArgs at h
    split at h <;> simp_all [lockArgs]
  have hs : statusArgs args = none := by
    unfold showArgs at h
    split at h <;> simp_all [statusArgs]
  have hi : initArgs args = none := by
    unfold showArgs at h
    split at h <;> simp_all [initArgs]
  have hli : listArgs args = none := by
    unfold showArgs at h
    split at h <;> simp_all [listArgs]
  unfold plan
  split
  · simp [showArgs] at h
  · simp [showArgs] at h
  · simp [showArgs] at h
  · simp [ho, ha, hc, hl, hs, hi, hli, h]

/-- A `show` line outside the grammar (`showArgs`), `show --help` aside: exit 2, `show`'s usage
on stderr, stdout empty. -/
theorem run_show_malformed (rest : List String) (help : rest ≠ ["--help"])
    (_ : showArgs ("show" :: rest) = none) :
    (run ("show" :: rest)).exit = 2 ∧
      (run ("show" :: rest)).stdout = "" ∧
      (run ("show" :: rest)).stderr = Workflow.Report.showUsage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U8 A3: a leading-`--project` `show` line outside the grammar, `--help` aside: exit 2, `show`'s
usage on stderr, stdout empty. -/
theorem run_show_malformed_leading (d : String) (rest : List String) (help : rest ≠ ["--help"])
    (_ : showArgs ("--project" :: d :: "show" :: rest) = none) :
    (run ("--project" :: d :: "show" :: rest)).exit = 2 ∧
      (run ("--project" :: d :: "show" :: rest)).stdout = "" ∧
      (run ("--project" :: d :: "show" :: rest)).stderr = Workflow.Report.showUsage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U8 R3 + A3 + interface §1: `show`'s help (`show --help`, `help show`, a leading `--project
<dir>` before `show --help`) = exit 0, `show`'s usage on stdout, stderr empty. -/
theorem run_show_help :
    run ["show", "--help"] = ⟨Workflow.Report.showUsage, "", 0⟩ ∧
      run ["help", "show"] = ⟨Workflow.Report.showUsage, "", 0⟩ ∧
      ∀ d : String, run ["--project", d, "show", "--help"] = ⟨Workflow.Report.showUsage, "", 0⟩ :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- A well-formed `fvdep brief` line runs the brief plan with SHA-256 hex digests + T's default
limits (contract U8 R4). -/
theorem plan_brief (args : List String) (a : Workflow.Report.TargetArgs)
    (h : briefArgs args = some a) : plan args = Workflow.Report.briefPlan sha {} a := by
  have ho : oracleArgs args = none := by
    unfold briefArgs at h
    split at h <;> simp_all [oracleArgs]
  have ha : admitArgs args = none := by
    unfold briefArgs at h
    split at h <;> simp_all [admitArgs]
  have hc : checkArgs args = none := by
    unfold briefArgs at h
    split at h <;> simp_all [checkArgs]
  have hl : lockArgs args = none := by
    unfold briefArgs at h
    split at h <;> simp_all [lockArgs]
  have hs : statusArgs args = none := by
    unfold briefArgs at h
    split at h <;> simp_all [statusArgs]
  have hi : initArgs args = none := by
    unfold briefArgs at h
    split at h <;> simp_all [initArgs]
  have hli : listArgs args = none := by
    unfold briefArgs at h
    split at h <;> simp_all [listArgs]
  have hsh : showArgs args = none := by
    unfold briefArgs at h
    split at h <;> simp_all [showArgs]
  unfold plan
  split
  · simp [briefArgs] at h
  · simp [briefArgs] at h
  · simp [briefArgs] at h
  · simp [ho, ha, hc, hl, hs, hi, hli, hsh, h]

/-- A `brief` line outside the grammar (`briefArgs`), `brief --help` aside: exit 2, `brief`'s usage
on stderr, stdout empty. -/
theorem run_brief_malformed (rest : List String) (help : rest ≠ ["--help"])
    (_ : briefArgs ("brief" :: rest) = none) :
    (run ("brief" :: rest)).exit = 2 ∧
      (run ("brief" :: rest)).stdout = "" ∧
      (run ("brief" :: rest)).stderr = Workflow.Report.briefUsage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U8 A3: a leading-`--project` `brief` line outside the grammar, `--help` aside: exit 2, `brief`'s
usage on stderr, stdout empty. -/
theorem run_brief_malformed_leading (d : String) (rest : List String) (help : rest ≠ ["--help"])
    (_ : briefArgs ("--project" :: d :: "brief" :: rest) = none) :
    (run ("--project" :: d :: "brief" :: rest)).exit = 2 ∧
      (run ("--project" :: d :: "brief" :: rest)).stdout = "" ∧
      (run ("--project" :: d :: "brief" :: rest)).stderr = Workflow.Report.briefUsage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U8 R4 + A3 + interface §1: `brief`'s help (`brief --help`, `help brief`, a leading `--project
<dir>` before `brief --help`) = exit 0, `brief`'s usage on stdout, stderr empty. -/
theorem run_brief_help :
    run ["brief", "--help"] = ⟨Workflow.Report.briefUsage, "", 0⟩ ∧
      run ["help", "brief"] = ⟨Workflow.Report.briefUsage, "", 0⟩ ∧
      ∀ d : String, run ["--project", d, "brief", "--help"] = ⟨Workflow.Report.briefUsage, "", 0⟩ :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- A well-formed `fvdep build-lib` line runs the build-lib plan with SHA-256 hex digests + T's
default limits (contract U9 B1). -/
theorem plan_buildLib (args : List String) (a : Workflow.BuildLib.Args)
    (h : buildLibArgs args = some a) : plan args = Workflow.BuildLib.plan sha {} a := by
  have ho : oracleArgs args = none := by
    unfold buildLibArgs at h
    split at h <;> simp_all [oracleArgs]
  have ha : admitArgs args = none := by
    unfold buildLibArgs at h
    split at h <;> simp_all [admitArgs]
  have hc : checkArgs args = none := by
    unfold buildLibArgs at h
    split at h <;> simp_all [checkArgs]
  have hl : lockArgs args = none := by
    unfold buildLibArgs at h
    split at h <;> simp_all [lockArgs]
  have hs : statusArgs args = none := by
    unfold buildLibArgs at h
    split at h <;> simp_all [statusArgs]
  have hi : initArgs args = none := by
    unfold buildLibArgs at h
    split at h <;> simp_all [initArgs]
  have hli : listArgs args = none := by
    unfold buildLibArgs at h
    split at h <;> simp_all [listArgs]
  have hsh : showArgs args = none := by
    unfold buildLibArgs at h
    split at h <;> simp_all [showArgs]
  have hb : briefArgs args = none := by
    unfold buildLibArgs at h
    split at h <;> simp_all [briefArgs]
  unfold plan
  split
  · simp [buildLibArgs] at h
  · simp [buildLibArgs] at h
  · simp [buildLibArgs] at h
  · simp [ho, ha, hc, hl, hs, hi, hli, hsh, hb, h]

/-- A `build-lib` line outside the grammar (`buildLibArgs`), `build-lib --help` aside: exit 2,
`build-lib`'s usage on stderr, stdout empty. -/
theorem run_buildLib_malformed (rest : List String) (help : rest ≠ ["--help"])
    (_ : buildLibArgs ("build-lib" :: rest) = none) :
    (run ("build-lib" :: rest)).exit = 2 ∧
      (run ("build-lib" :: rest)).stdout = "" ∧
      (run ("build-lib" :: rest)).stderr = Workflow.BuildLib.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U9 B1 + U11 P1 + U8 A3: a leading-`--project` `build-lib` line outside the grammar, `--help`
aside: exit 2, `build-lib`'s usage on stderr, stdout empty. -/
theorem run_buildLib_malformed_leading (d : String) (rest : List String) (help : rest ≠ ["--help"])
    (_ : buildLibArgs ("--project" :: d :: "build-lib" :: rest) = none) :
    (run ("--project" :: d :: "build-lib" :: rest)).exit = 2 ∧
      (run ("--project" :: d :: "build-lib" :: rest)).stdout = "" ∧
      (run ("--project" :: d :: "build-lib" :: rest)).stderr = Workflow.BuildLib.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U9 B1 + U11 P1 + interface §1: `build-lib`'s help (`build-lib --help`, `help build-lib`, a
leading `--project <dir>` before `build-lib --help`) = exit 0, `build-lib`'s usage on stdout,
stderr empty. -/
theorem run_buildLib_help :
    run ["build-lib", "--help"] = ⟨Workflow.BuildLib.usage, "", 0⟩ ∧
      run ["help", "build-lib"] = ⟨Workflow.BuildLib.usage, "", 0⟩ ∧
      ∀ d : String,
        run ["--project", d, "build-lib", "--help"] = ⟨Workflow.BuildLib.usage, "", 0⟩ :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- A well-formed `fvdep profile` line runs the profile check plan with SHA-256 hex digests + T's
default limits (contract U10 C5). -/
theorem plan_profile (args : List String) (a : Workflow.ProfileCheck.Args)
    (h : profileArgs args = some a) : plan args = Workflow.ProfileCheck.plan sha {} a := by
  have ho : oracleArgs args = none := by
    unfold profileArgs at h
    split at h <;> simp_all [oracleArgs]
  have ha : admitArgs args = none := by
    unfold profileArgs at h
    split at h <;> simp_all [admitArgs]
  have hc : checkArgs args = none := by
    unfold profileArgs at h
    split at h <;> simp_all [checkArgs]
  have hl : lockArgs args = none := by
    unfold profileArgs at h
    split at h <;> simp_all [lockArgs]
  have hs : statusArgs args = none := by
    unfold profileArgs at h
    split at h <;> simp_all [statusArgs]
  have hi : initArgs args = none := by
    unfold profileArgs at h
    split at h <;> simp_all [initArgs]
  have hli : listArgs args = none := by
    unfold profileArgs at h
    split at h <;> simp_all [listArgs]
  have hsh : showArgs args = none := by
    unfold profileArgs at h
    split at h <;> simp_all [showArgs]
  have hb : briefArgs args = none := by
    unfold profileArgs at h
    split at h <;> simp_all [briefArgs]
  have hbl : buildLibArgs args = none := by
    unfold profileArgs at h
    split at h <;> simp_all [buildLibArgs]
  unfold plan
  split
  · simp [profileArgs] at h
  · simp [profileArgs] at h
  · simp [profileArgs] at h
  · simp [ho, ha, hc, hl, hs, hi, hli, hsh, hb, hbl, h]

/-- A `profile` line outside the grammar (`profileArgs`), `profile --help` aside: exit 2,
`profile`'s usage on stderr, stdout empty. -/
theorem run_profile_malformed (rest : List String) (help : rest ≠ ["--help"])
    (_ : profileArgs ("profile" :: rest) = none) :
    (run ("profile" :: rest)).exit = 2 ∧
      (run ("profile" :: rest)).stdout = "" ∧
      (run ("profile" :: rest)).stderr = Workflow.ProfileCheck.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U10 C5 + U8 A3: a leading-`--project` `profile` line outside the grammar, `--help` aside:
exit 2, `profile`'s usage on stderr, stdout empty. -/
theorem run_profile_malformed_leading (d : String) (rest : List String) (help : rest ≠ ["--help"])
    (_ : profileArgs ("--project" :: d :: "profile" :: rest) = none) :
    (run ("--project" :: d :: "profile" :: rest)).exit = 2 ∧
      (run ("--project" :: d :: "profile" :: rest)).stdout = "" ∧
      (run ("--project" :: d :: "profile" :: rest)).stderr = Workflow.ProfileCheck.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U10 C5 + interface §1: `profile`'s help (`profile --help`, `help profile`, a leading
`--project <dir>` before `profile --help`) = exit 0, `profile`'s usage on stdout, stderr empty. -/
theorem run_profile_help :
    run ["profile", "--help"] = ⟨Workflow.ProfileCheck.usage, "", 0⟩ ∧
      run ["help", "profile"] = ⟨Workflow.ProfileCheck.usage, "", 0⟩ ∧
      ∀ d : String,
        run ["--project", d, "profile", "--help"] = ⟨Workflow.ProfileCheck.usage, "", 0⟩ :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- `fvdep fetch` runs the fetch plan with T's default limits (contract U11 F). -/
theorem plan_fetch : plan ["fetch"] = Workflow.Fetch.plan {} := by
  have ho : oracleArgs ["fetch"] = none := by simp [oracleArgs]
  have ha : admitArgs ["fetch"] = none := by simp [admitArgs]
  have hc : checkArgs ["fetch"] = none := by simp [checkArgs]
  have hl : lockArgs ["fetch"] = none := by simp [lockArgs]
  have hs : statusArgs ["fetch"] = none := by simp [statusArgs]
  have hi : initArgs ["fetch"] = none := by simp [initArgs]
  have hli : listArgs ["fetch"] = none := by simp [listArgs]
  have hsh : showArgs ["fetch"] = none := by simp [showArgs]
  have hb : briefArgs ["fetch"] = none := by simp [briefArgs]
  have hbl : buildLibArgs ["fetch"] = none := by simp [buildLibArgs]
  have hp : profileArgs ["fetch"] = none := by simp [profileArgs]
  have hod : outdatedArgs ["fetch"] = none := by simp [outdatedArgs]
  have hdf : diffArgs ["fetch"] = none := by simp [diffArgs]
  have hup : upgradeArgs ["fetch"] = none := by simp [upgradeArgs]
  have hsc : scanArgs ["fetch"] = none := by simp [scanArgs]
  have hbw : buildWasmArgs ["fetch"] = none := by simp [buildWasmArgs]
  unfold plan
  simp [ho, ha, hc, hl, hs, hi, hli, hsh, hb, hbl, hp, hod, hdf, hup, hsc, hbw]

/-- A `fetch` line other than `fetch` + `fetch --help`: exit 2, `fetch`'s usage on stderr, stdout
empty (contract U11 F: no option; its plan performs that outcome: `plan_complete`). -/
theorem run_fetch_malformed (rest : List String) (nonempty : rest ≠ []) (help : rest ≠ ["--help"]) :
    (run ("fetch" :: rest)).exit = 2 ∧
      (run ("fetch" :: rest)).stdout = "" ∧
      (run ("fetch" :: rest)).stderr = Workflow.Fetch.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U11 F: a leading `--project <dir>` before `fetch` (a command taking none) = fvdep's usage
refusal: exit 2, fvdep's usage on stderr, stdout empty. -/
theorem run_fetch_leading (d : String) (rest : List String) :
    run ("--project" :: d :: "fetch" :: rest) = usageError := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage]

/-- U11 F + interface §1: `fetch`'s help (`fetch --help`, `help fetch`) = exit 0, its usage on
stdout, stderr empty. -/
theorem run_fetch_help :
    run ["fetch", "--help"] = ⟨Workflow.Fetch.usage, "", 0⟩ ∧
      run ["help", "fetch"] = ⟨Workflow.Fetch.usage, "", 0⟩ := ⟨rfl, rfl⟩

/-- A well-formed `fvdep outdated` line runs the outdated plan with T's default limits (contract U11
O1). -/
theorem plan_outdated (args : List String) (a : Workflow.Outdated.Args)
    (h : outdatedArgs args = some a) : plan args = Workflow.Outdated.plan {} a := by
  have ho : oracleArgs args = none := by
    unfold outdatedArgs at h
    split at h <;> simp_all [oracleArgs]
  have ha : admitArgs args = none := by
    unfold outdatedArgs at h
    split at h <;> simp_all [admitArgs]
  have hc : checkArgs args = none := by
    unfold outdatedArgs at h
    split at h <;> simp_all [checkArgs]
  have hl : lockArgs args = none := by
    unfold outdatedArgs at h
    split at h <;> simp_all [lockArgs]
  have hs : statusArgs args = none := by
    unfold outdatedArgs at h
    split at h <;> simp_all [statusArgs]
  have hi : initArgs args = none := by
    unfold outdatedArgs at h
    split at h <;> simp_all [initArgs]
  have hli : listArgs args = none := by
    unfold outdatedArgs at h
    split at h <;> simp_all [listArgs]
  have hsh : showArgs args = none := by
    unfold outdatedArgs at h
    split at h <;> simp_all [showArgs]
  have hb : briefArgs args = none := by
    unfold outdatedArgs at h
    split at h <;> simp_all [briefArgs]
  have hbl : buildLibArgs args = none := by
    unfold outdatedArgs at h
    split at h <;> simp_all [buildLibArgs]
  have hp : profileArgs args = none := by
    unfold outdatedArgs at h
    split at h <;> simp_all [profileArgs]
  unfold plan
  split
  · simp [outdatedArgs] at h
  · simp [outdatedArgs] at h
  · simp [outdatedArgs] at h
  · simp [ho, ha, hc, hl, hs, hi, hli, hsh, hb, hbl, hp, h]

/-- An `outdated` line outside the grammar (`outdatedArgs`), `outdated --help` aside: exit 2,
`outdated`'s usage on stderr, stdout empty. -/
theorem run_outdated_malformed (rest : List String) (help : rest ≠ ["--help"])
    (_ : outdatedArgs ("outdated" :: rest) = none) :
    (run ("outdated" :: rest)).exit = 2 ∧
      (run ("outdated" :: rest)).stdout = "" ∧
      (run ("outdated" :: rest)).stderr = Workflow.Outdated.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U11 O1 + U8 A3: a leading-`--project` `outdated` line outside the grammar, `--help` aside:
exit 2, `outdated`'s usage on stderr, stdout empty. -/
theorem run_outdated_malformed_leading (d : String) (rest : List String) (help : rest ≠ ["--help"])
    (_ : outdatedArgs ("--project" :: d :: "outdated" :: rest) = none) :
    (run ("--project" :: d :: "outdated" :: rest)).exit = 2 ∧
      (run ("--project" :: d :: "outdated" :: rest)).stdout = "" ∧
      (run ("--project" :: d :: "outdated" :: rest)).stderr = Workflow.Outdated.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U11 O1 + interface §1: `outdated`'s help (`outdated --help`, `help outdated`, a leading
`--project <dir>` before `outdated --help`) = exit 0, `outdated`'s usage on stdout, stderr empty. -/
theorem run_outdated_help :
    run ["outdated", "--help"] = ⟨Workflow.Outdated.usage, "", 0⟩ ∧
      run ["help", "outdated"] = ⟨Workflow.Outdated.usage, "", 0⟩ ∧
      ∀ d : String, run ["--project", d, "outdated", "--help"] = ⟨Workflow.Outdated.usage, "", 0⟩ :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- A well-formed `fvdep diff` line runs the diff plan with SHA-256 hex digests + T's default limits
(contract U11 D1). -/
theorem plan_diff (args : List String) (a : Workflow.Report.DiffArgs) (h : diffArgs args = some a) :
    plan args = Workflow.Report.diffPlan sha {} a := by
  have ho : oracleArgs args = none := by
    unfold diffArgs at h
    split at h <;> simp_all [oracleArgs]
  have ha : admitArgs args = none := by
    unfold diffArgs at h
    split at h <;> simp_all [admitArgs]
  have hc : checkArgs args = none := by
    unfold diffArgs at h
    split at h <;> simp_all [checkArgs]
  have hl : lockArgs args = none := by
    unfold diffArgs at h
    split at h <;> simp_all [lockArgs]
  have hs : statusArgs args = none := by
    unfold diffArgs at h
    split at h <;> simp_all [statusArgs]
  have hi : initArgs args = none := by
    unfold diffArgs at h
    split at h <;> simp_all [initArgs]
  have hli : listArgs args = none := by
    unfold diffArgs at h
    split at h <;> simp_all [listArgs]
  have hsh : showArgs args = none := by
    unfold diffArgs at h
    split at h <;> simp_all [showArgs]
  have hb : briefArgs args = none := by
    unfold diffArgs at h
    split at h <;> simp_all [briefArgs]
  have hbl : buildLibArgs args = none := by
    unfold diffArgs at h
    split at h <;> simp_all [buildLibArgs]
  have hp : profileArgs args = none := by
    unfold diffArgs at h
    split at h <;> simp_all [profileArgs]
  have hod : outdatedArgs args = none := by
    unfold diffArgs at h
    split at h <;> simp_all [outdatedArgs]
  unfold plan
  split
  · simp [diffArgs] at h
  · simp [diffArgs] at h
  · simp [diffArgs] at h
  · simp [ho, ha, hc, hl, hs, hi, hli, hsh, hb, hbl, hp, hod, h]

/-- A `diff` line outside the grammar (`diffArgs`), `diff --help` aside: exit 2, `diff`'s usage
on stderr, stdout empty. -/
theorem run_diff_malformed (rest : List String) (help : rest ≠ ["--help"])
    (_ : diffArgs ("diff" :: rest) = none) :
    (run ("diff" :: rest)).exit = 2 ∧
      (run ("diff" :: rest)).stdout = "" ∧
      (run ("diff" :: rest)).stderr = Workflow.Report.diffUsage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U11 D1 + interface §1: a leading `--project <dir>` before `diff` (a command taking none) =
fvdep's usage refusal: exit 2, fvdep's usage on stderr, stdout empty. -/
theorem run_diff_leading (d : String) (rest : List String) :
    run ("--project" :: d :: "diff" :: rest) = usageError := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage]

/-- U11 D1 + interface §1: `diff`'s help (`diff --help`, `help diff`) = exit 0, its usage on
stdout, stderr empty. -/
theorem run_diff_help :
    run ["diff", "--help"] = ⟨Workflow.Report.diffUsage, "", 0⟩ ∧
      run ["help", "diff"] = ⟨Workflow.Report.diffUsage, "", 0⟩ := ⟨rfl, rfl⟩

/-- A well-formed `fvdep upgrade` line runs the upgrade plan with SHA-256 hex digests + T's default
limits (contract U11 U1). -/
theorem plan_upgrade (args : List String) (a : Workflow.Upgrade.Args)
    (h : upgradeArgs args = some a) : plan args = Workflow.Upgrade.plan sha {} a := by
  have ho : oracleArgs args = none := by
    unfold upgradeArgs at h
    split at h <;> simp_all [oracleArgs]
  have ha : admitArgs args = none := by
    unfold upgradeArgs at h
    split at h <;> simp_all [admitArgs]
  have hc : checkArgs args = none := by
    unfold upgradeArgs at h
    split at h <;> simp_all [checkArgs]
  have hl : lockArgs args = none := by
    unfold upgradeArgs at h
    split at h <;> simp_all [lockArgs]
  have hs : statusArgs args = none := by
    unfold upgradeArgs at h
    split at h <;> simp_all [statusArgs]
  have hi : initArgs args = none := by
    unfold upgradeArgs at h
    split at h <;> simp_all [initArgs]
  have hli : listArgs args = none := by
    unfold upgradeArgs at h
    split at h <;> simp_all [listArgs]
  have hsh : showArgs args = none := by
    unfold upgradeArgs at h
    split at h <;> simp_all [showArgs]
  have hb : briefArgs args = none := by
    unfold upgradeArgs at h
    split at h <;> simp_all [briefArgs]
  have hbl : buildLibArgs args = none := by
    unfold upgradeArgs at h
    split at h <;> simp_all [buildLibArgs]
  have hp : profileArgs args = none := by
    unfold upgradeArgs at h
    split at h <;> simp_all [profileArgs]
  have hod : outdatedArgs args = none := by
    unfold upgradeArgs at h
    split at h <;> simp_all [outdatedArgs]
  have hdf : diffArgs args = none := by
    unfold upgradeArgs at h
    split at h <;> simp_all [diffArgs]
  unfold plan
  split
  · simp [upgradeArgs] at h
  · simp [upgradeArgs] at h
  · simp [upgradeArgs] at h
  · simp [ho, ha, hc, hl, hs, hi, hli, hsh, hb, hbl, hp, hod, hdf, h]

/-- An `upgrade` line outside the grammar (`upgradeArgs`), `upgrade --help` aside: exit 2,
`upgrade`'s usage on stderr, stdout empty. -/
theorem run_upgrade_malformed (rest : List String) (help : rest ≠ ["--help"])
    (_ : upgradeArgs ("upgrade" :: rest) = none) :
    (run ("upgrade" :: rest)).exit = 2 ∧
      (run ("upgrade" :: rest)).stdout = "" ∧
      (run ("upgrade" :: rest)).stderr = Workflow.Upgrade.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U11 U1 + P1 + U8 A3: a leading-`--project` `upgrade` line outside the grammar, `--help` aside:
exit 2, `upgrade`'s usage on stderr, stdout empty. -/
theorem run_upgrade_malformed_leading (d : String) (rest : List String) (help : rest ≠ ["--help"])
    (_ : upgradeArgs ("--project" :: d :: "upgrade" :: rest) = none) :
    (run ("--project" :: d :: "upgrade" :: rest)).exit = 2 ∧
      (run ("--project" :: d :: "upgrade" :: rest)).stdout = "" ∧
      (run ("--project" :: d :: "upgrade" :: rest)).stderr = Workflow.Upgrade.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U11 U1 + P1 + interface §1: `upgrade`'s help (`upgrade --help`, `help upgrade`, a leading
`--project <dir>` before `upgrade --help`) = exit 0, `upgrade`'s usage on stdout, stderr empty. -/
theorem run_upgrade_help :
    run ["upgrade", "--help"] = ⟨Workflow.Upgrade.usage, "", 0⟩ ∧
      run ["help", "upgrade"] = ⟨Workflow.Upgrade.usage, "", 0⟩ ∧
      ∀ d : String, run ["--project", d, "upgrade", "--help"] = ⟨Workflow.Upgrade.usage, "", 0⟩ :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- A well-formed `fvdep scan` line runs the scan plan with T's default limits (contract U12 A1). -/
theorem plan_scan (args : List String) (a : Workflow.Scan.Args) (h : scanArgs args = some a) :
    plan args = Workflow.Scan.plan {} a := by
  have ho : oracleArgs args = none := by
    unfold scanArgs at h
    split at h <;> simp_all [oracleArgs]
  have ha : admitArgs args = none := by
    unfold scanArgs at h
    split at h <;> simp_all [admitArgs]
  have hc : checkArgs args = none := by
    unfold scanArgs at h
    split at h <;> simp_all [checkArgs]
  have hl : lockArgs args = none := by
    unfold scanArgs at h
    split at h <;> simp_all [lockArgs]
  have hs : statusArgs args = none := by
    unfold scanArgs at h
    split at h <;> simp_all [statusArgs]
  have hi : initArgs args = none := by
    unfold scanArgs at h
    split at h <;> simp_all [initArgs]
  have hli : listArgs args = none := by
    unfold scanArgs at h
    split at h <;> simp_all [listArgs]
  have hsh : showArgs args = none := by
    unfold scanArgs at h
    split at h <;> simp_all [showArgs]
  have hb : briefArgs args = none := by
    unfold scanArgs at h
    split at h <;> simp_all [briefArgs]
  have hbl : buildLibArgs args = none := by
    unfold scanArgs at h
    split at h <;> simp_all [buildLibArgs]
  have hp : profileArgs args = none := by
    unfold scanArgs at h
    split at h <;> simp_all [profileArgs]
  have hod : outdatedArgs args = none := by
    unfold scanArgs at h
    split at h <;> simp_all [outdatedArgs]
  have hdf : diffArgs args = none := by
    unfold scanArgs at h
    split at h <;> simp_all [diffArgs]
  have hup : upgradeArgs args = none := by
    unfold scanArgs at h
    split at h <;> simp_all [upgradeArgs]
  unfold plan
  split
  · simp [scanArgs] at h
  · simp [scanArgs] at h
  · simp [scanArgs] at h
  · simp [ho, ha, hc, hl, hs, hi, hli, hsh, hb, hbl, hp, hod, hdf, hup, h]

/-- A `scan` line outside the grammar (`scanArgs`), `scan --help` aside: exit 2, `scan`'s usage on
stderr, stdout empty. -/
theorem run_scan_malformed (rest : List String) (help : rest ≠ ["--help"])
    (_ : scanArgs ("scan" :: rest) = none) :
    (run ("scan" :: rest)).exit = 2 ∧
      (run ("scan" :: rest)).stdout = "" ∧ (run ("scan" :: rest)).stderr = Workflow.Scan.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U12 A1 + U8 A3: a leading-`--project` `scan` line outside the grammar, `--help` aside: exit 2,
`scan`'s usage on stderr, stdout empty. -/
theorem run_scan_malformed_leading (d : String) (rest : List String) (help : rest ≠ ["--help"])
    (_ : scanArgs ("--project" :: d :: "scan" :: rest) = none) :
    (run ("--project" :: d :: "scan" :: rest)).exit = 2 ∧
      (run ("--project" :: d :: "scan" :: rest)).stdout = "" ∧
      (run ("--project" :: d :: "scan" :: rest)).stderr = Workflow.Scan.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U12 A1 + interface §1: `scan`'s help (`scan --help`, `help scan`, a leading `--project <dir>`
before `scan --help`) = exit 0, `scan`'s usage on stdout, stderr empty. -/
theorem run_scan_help :
    run ["scan", "--help"] = ⟨Workflow.Scan.usage, "", 0⟩ ∧
      run ["help", "scan"] = ⟨Workflow.Scan.usage, "", 0⟩ ∧
      ∀ d : String, run ["--project", d, "scan", "--help"] = ⟨Workflow.Scan.usage, "", 0⟩ :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- A well-formed `fvdep build-wasm` line runs the build-wasm plan with SHA-256 hex digests + T's
default limits. -/
theorem plan_buildWasm (args : List String) (a : Workflow.BuildWasm.Args)
    (h : buildWasmArgs args = some a) : plan args = Workflow.BuildWasm.plan sha {} a := by
  have ho : oracleArgs args = none := by
    unfold buildWasmArgs at h
    split at h <;> simp_all [oracleArgs]
  have ha : admitArgs args = none := by
    unfold buildWasmArgs at h
    split at h <;> simp_all [admitArgs]
  have hc : checkArgs args = none := by
    unfold buildWasmArgs at h
    split at h <;> simp_all [checkArgs]
  have hl : lockArgs args = none := by
    unfold buildWasmArgs at h
    split at h <;> simp_all [lockArgs]
  have hs : statusArgs args = none := by
    unfold buildWasmArgs at h
    split at h <;> simp_all [statusArgs]
  have hi : initArgs args = none := by
    unfold buildWasmArgs at h
    split at h <;> simp_all [initArgs]
  have hli : listArgs args = none := by
    unfold buildWasmArgs at h
    split at h <;> simp_all [listArgs]
  have hsh : showArgs args = none := by
    unfold buildWasmArgs at h
    split at h <;> simp_all [showArgs]
  have hb : briefArgs args = none := by
    unfold buildWasmArgs at h
    split at h <;> simp_all [briefArgs]
  have hbl : buildLibArgs args = none := by
    unfold buildWasmArgs at h
    split at h <;> simp_all [buildLibArgs]
  have hp : profileArgs args = none := by
    unfold buildWasmArgs at h
    split at h <;> simp_all [profileArgs]
  have hod : outdatedArgs args = none := by
    unfold buildWasmArgs at h
    split at h <;> simp_all [outdatedArgs]
  have hdf : diffArgs args = none := by
    unfold buildWasmArgs at h
    split at h <;> simp_all [diffArgs]
  have hup : upgradeArgs args = none := by
    unfold buildWasmArgs at h
    split at h <;> simp_all [upgradeArgs]
  have hsc : scanArgs args = none := by
    unfold buildWasmArgs at h
    split at h <;> simp_all [scanArgs]
  unfold plan
  split
  · simp [buildWasmArgs] at h
  · simp [buildWasmArgs] at h
  · simp [buildWasmArgs] at h
  · simp [ho, ha, hc, hl, hs, hi, hli, hsh, hb, hbl, hp, hod, hdf, hup, hsc, h]

/-- A `build-wasm` line outside the grammar (`buildWasmArgs`), `build-wasm --help` aside: exit 2,
`build-wasm`'s usage on stderr, stdout empty. -/
theorem run_buildWasm_malformed (rest : List String) (help : rest ≠ ["--help"])
    (_ : buildWasmArgs ("build-wasm" :: rest) = none) :
    (run ("build-wasm" :: rest)).exit = 2 ∧
      (run ("build-wasm" :: rest)).stdout = "" ∧
      (run ("build-wasm" :: rest)).stderr = Workflow.BuildWasm.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U21 B1 + U8 A3: a leading-`--project` `build-wasm` line outside the grammar, `--help` aside:
exit 2, `build-wasm`'s usage on stderr, stdout empty. -/
theorem run_buildWasm_malformed_leading (d : String) (rest : List String) (help : rest ≠ ["--help"])
    (_ : buildWasmArgs ("--project" :: d :: "build-wasm" :: rest) = none) :
    (run ("--project" :: d :: "build-wasm" :: rest)).exit = 2 ∧
      (run ("--project" :: d :: "build-wasm" :: rest)).stdout = "" ∧
      (run ("--project" :: d :: "build-wasm" :: rest)).stderr = Workflow.BuildWasm.usage := by
  unfold run
  split <;> simp_all [dispatch, lineCommand, commandUsage, helpOr]

/-- U21 B1 + interface §1: `build-wasm`'s help (`build-wasm --help`, `help build-wasm`, a leading
`--project <dir>` before `build-wasm --help`) = exit 0, `build-wasm`'s usage on stdout, stderr
empty. -/
theorem run_buildWasm_help :
    run ["build-wasm", "--help"] = ⟨Workflow.BuildWasm.usage, "", 0⟩ ∧
      run ["help", "build-wasm"] = ⟨Workflow.BuildWasm.usage, "", 0⟩ ∧
      ∀ d : String,
        run ["--project", d, "build-wasm", "--help"] = ⟨Workflow.BuildWasm.usage, "", 0⟩ :=
  ⟨rfl, rfl, fun _ => rfl⟩

theorem plan_outcome (args : List String) (h : ¬PlanArgs args) : plan args = emit (run args) := by
  unfold plan
  split
  · exact absurd (.inl rfl) h
  · exact absurd (.inr (.inl rfl)) h
  · exact absurd (.inr (.inr (.inl rfl))) h
  · match ho : oracleArgs args with
    | some _ => exact absurd (by simp [PlanArgs, ho]) h
    | none =>
      match ha : admitArgs args with
      | some _ => exact absurd (by simp [PlanArgs, ha]) h
      | none =>
        match hc : checkArgs args with
        | some _ => exact absurd (by simp [PlanArgs, hc]) h
        | none =>
          match hl : lockArgs args with
          | some _ => exact absurd (by simp [PlanArgs, hl]) h
          | none =>
            match hs : statusArgs args with
            | some _ => exact absurd (by simp [PlanArgs, hs]) h
            | none =>
              match hi : initArgs args with
              | some _ => exact absurd (by simp [PlanArgs, hi]) h
              | none =>
                match hli : listArgs args with
                | some _ => exact absurd (by simp [PlanArgs, hli]) h
                | none =>
                  match hsh : showArgs args with
                  | some _ => exact absurd (by simp [PlanArgs, hsh]) h
                  | none =>
                    match hb : briefArgs args with
                    | some _ => exact absurd (by simp [PlanArgs, hb]) h
                    | none =>
                      match hbl : buildLibArgs args with
                      | some _ => exact absurd (by simp [PlanArgs, hbl]) h
                      | none =>
                        match hp : profileArgs args with
                        | some _ => exact absurd (by simp [PlanArgs, hp]) h
                        | none =>
                          match hod : outdatedArgs args with
                          | some _ => exact absurd (by simp [PlanArgs, hod]) h
                          | none =>
                            match hdf : diffArgs args with
                            | some _ => exact absurd (by simp [PlanArgs, hdf]) h
                            | none =>
                              match hup : upgradeArgs args with
                              | some _ => exact absurd (by simp [PlanArgs, hup]) h
                              | none =>
                                match hsc : scanArgs args with
                                | some _ => exact absurd (by simp [PlanArgs, hsc]) h
                                | none =>
                                  match hbw : buildWasmArgs args with
                                  | some _ => exact absurd (by simp [PlanArgs, hbw]) h
                                  |
                                  none =>
                                    have hf : args ≠ ["fetch"] := fun e => h (by simp [PlanArgs, e])
                                    simp [hf]

/-- Outside `fvdep index [--check]` + the well-formed `fvdep oracle`, `fvdep admit`, `fvdep check`,
`fvdep lock`, `fvdep status`, `fvdep init`, `fvdep list`, `fvdep show` + `fvdep brief` lines
`plan` runs, a
completed run of the plan performs exactly the outcome's outputs + ends with its exit code; it never
reads or replaces a file. -/
theorem plan_complete (args : List String) (hi : ¬PlanArgs args) (evs : List (Eff × Response))
    (code : UInt32) :
    Plan.Runs (plan args) evs (some code) ↔ evs = outputs (run args) ∧ code = (run args).exit := by
  rw [plan_outcome args hi]
  generalize run args = o
  unfold emit emitErr outputs
  cases o.stdout.isEmpty <;> cases o.stderr.isEmpty <;>
    simp [Plan.runs_step_iff, Plan.runs_pure_iff, Plan.fits_out, Plan.fits_err, eq_comm]
  case false.false =>
    constructor
    · rintro ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, _, rfl, rfl, _, _, rfl, rfl, rfl, rfl⟩
  case false.true =>
    constructor
    · rintro ⟨_, _, rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, _, rfl, rfl, rfl, rfl⟩
  case true.false =>
    constructor
    · rintro ⟨_, _, rfl, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, _, rfl, rfl, rfl, rfl⟩

/-- Outside `fvdep index [--check]` + the well-formed `fvdep oracle`, `fvdep admit`, `fvdep check`,
`fvdep lock`, `fvdep status`, `fvdep init`, `fvdep list`, `fvdep show` + `fvdep brief` lines
`plan` runs, an
interrupted run performs a prefix of the outcome's outputs. -/
theorem plan_interrupted (args : List String) (hi : ¬PlanArgs args) (evs : List (Eff × Response)) :
    Plan.Runs (plan args) evs none → evs <+: outputs (run args) := by
  rw [plan_outcome args hi]
  generalize run args = o
  unfold emit emitErr outputs
  cases o.stdout.isEmpty <;> cases o.stderr.isEmpty <;>
    simp [Plan.runs_step_iff, Plan.runs_pure_iff, Plan.fits_out, Plan.fits_err] <;>
    rintro (h | h) <;>
    simp_all

end FvdepCore.Cli

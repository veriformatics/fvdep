import Fvdep.Version
import FvdepCore.Grow.Finish
import FvdepCore.Grow.Judging
import FvdepCore.Grow.Overview
import FvdepCore.Grow.Queue
import FvdepCore.Grow.Rank
import FvdepCore.Grow.Start
import FvdepIO.Sha256
import FvdepIO.Sha512

/-! `fvdep-grow`'s command line (contract `docs/contracts/U13-growth.md` C1 + C2, interface §9):
the grammar (`parse`: argv parsed whole before any effect), the lines outside the commands (`fixed`:
`--version`, the help texts, the usage refusal = one stderr line, exit 2) + `plan` (`main` =
`FvdepIO.Grow.execute (plan args)`). -/

namespace FvdepCore.Grow.Cli

open FvdepCore FvdepCore.Grow

/-- A6's two ends without an admission. -/
inductive How where
  | decline
  | abandon
  deriving DecidableEq, Repr

/-- A6: the end + its reason as `finish`'s mode. -/
def How.mode : How → String → Finish.Mode
  | .decline, r => .decline r
  | .abandon, r => .abandon r

/-- C1's commands, their operands checked. -/
inductive Cmd where
  | queueAdd (target : String)
  | queueRemove (target : String)
  | queueList (json : Bool)
  | rank (candidates : Option String)
  | next (json : Bool)
  | start
  | input (n : Nat) (url : String)
  | admit (n : Nat)
  | finish (n : Nat) (how : How) (reason : String)
  | attach (n : Nat)
  | status (json : Bool)
  deriving DecidableEq, Repr

/-- C1's `<n>`: a canonical decimal (no sign, no leading zero) from 1 to 2^31. -/
def attemptArg (s : String) : Option Nat :=
  match Ids.parseNat s.toList with
  | some n => if 1 ≤ n ∧ n ≤ maxNext then some n else none
  | none => none

/-- C1: an operand — nonempty, not led by `-` (a word led by `-` reads as an option; a path with a
directory part names such a file). -/
def operand (f : String) : Bool :=
  match f.toList with
  | '-' :: _ => false
  | _ :: _ => true
  | [] => false

/-- C1: a well-formed command line (a target = Q1's, a URL = S4's `<url>`, a reason = S4's
`<text>`, a candidate file = an `operand`), else `none`. -/
def parse : List String → Option Cmd
  | ["queue", "add", t] => if Text.isTarget t then some (.queueAdd t) else none
  | ["queue", "remove", t] => if Text.isTarget t then some (.queueRemove t) else none
  | ["queue", "list"] => some (.queueList false)
  | ["queue", "list", "--json"] => some (.queueList true)
  | ["rank"] => some (.rank none)
  | ["rank", "--candidates", f] => if operand f then some (.rank (some f)) else none
  | ["next"] => some (.next false)
  | ["next", "--json"] => some (.next true)
  | ["start"] => some .start
  | ["input", n, u] => (attemptArg n).bind fun k => if Text.isUrl u then some (.input k u) else none
  | ["admit", n] => (attemptArg n).map .admit
  | ["finish", n, "--decline", r] =>
    (attemptArg n).bind fun k => if Doc.isText 1024 r then some (.finish k .decline r) else none
  | ["finish", n, "--abandon", r] =>
    (attemptArg n).bind fun k => if Doc.isText 1024 r then some (.finish k .abandon r) else none
  | ["attach", n] => (attemptArg n).map .attach
  | ["status"] => some (.status false)
  | ["status", "--json"] => some (.status true)
  | _ => none

/-! ## The lines outside the commands (human-facing help + usage) -/

/-- `fvdep-grow --help`. -/
def help : List String :=
  ["Usage: fvdep-grow <command> [<arguments>]", "",
    "Grows the fvdep library one package at a time. Each command does one step;",
    "nothing runs on a schedule.",
    "The state directory is FVDEP_GROWTH_STATE (default /srv/data/fvdep/growth).", "", "Commands:",
    "  queue add <target>     Add a package to the queue.",
    "  queue remove <target>  Remove a package from the queue.",
    "  queue list             List the queue.", "  rank [--candidates <file>]",
    "                         Record a new ranking snapshot of npm packages.",
    "  next                   Show the package that start would pick.",
    "  start                  Start an attempt for the next package.",
    "  input <n> <url>        Add a source file to the inputs of attempt <n>.",
    "  admit <n>              Check the draft of attempt <n> for admission.",
    "  finish <n> --decline <reason>",
    "                         End attempt <n> and decline the package.",
    "  finish <n> --abandon <reason>",
    "                         End attempt <n>; a later attempt continues the draft.",
    "  attach <n>             Record the new drop files of attempt <n>.",
    "  status                 Show the budget, the attempts and the queue.",
    "  help                   Show this help.", "",
    "A target is <ecosystem>:<package>[@<version>][#<variant>].",
    "The ecosystems are npm, crates and pypi.",
    "Run fvdep-grow <command> --help for the help of one command.", "", "Options:",
    "  --help     Show this help.", "  --version  Show the fvdep-grow version."]

/-- The tail of every command's help. -/
def helpOption : List String := ["", "Options:", "  --help  Show this help."]

/-- The tail of a report command's help. -/
def reportOption : List String :=
  ["", "Options:", "  --json  Print the report as one JSON document.", "  --help  Show this help."]

def queueHelp : List String :=
  ["Usage: fvdep-grow queue add <target>", "       fvdep-grow queue remove <target>",
      "       fvdep-grow queue list [--json]", "",
      "Adds a package to the queue, removes it, or lists the queue.",
      "start picks from the queue first, then from the ranking snapshot.",
      "A target is <ecosystem>:<package>[@<version>][#<variant>].",
      "The ecosystems are npm, crates and pypi; the ranking holds npm packages.",
      "A target without a version grows the latest version of the package."] ++
    reportOption

def rankHelp : List String :=
  ["Usage: fvdep-grow rank [--candidates <file>]", "",
    "Records a new ranking snapshot: the candidate npm packages ordered by their",
    "downloads in the last week. next and start pick from it after the queue.", "", "Options:",
    "  --candidates <file>  Take the candidates from <file>: one npm package name",
    "                       per line. Without it, the candidates are the most",
    "                       downloaded packages that ecosyste.ms lists.",
    "  --help               Show this help."]

def nextHelp : List String :=
  ["Usage: fvdep-grow next [--json]", "",
      "Shows the package that start would pick now, and the candidates it skips.",
      "next changes nothing."] ++
    reportOption

def startHelp : List String :=
  ["Usage: fvdep-grow start", "",
      "Starts an attempt for the next package: it reserves the time of the attempt",
      "from the daily budget, stages the inputs of the package and creates",
      "the draft branch of the attempt."] ++
    helpOption

def inputHelp : List String :=
  ["Usage: fvdep-grow input <n> <url>", "",
      "Downloads <url> into the inputs of attempt <n>: a standard or an upstream test",
      "source that the draft uses. <url> must be an https URL."] ++
    helpOption

def admitHelp : List String :=
  ["Usage: fvdep-grow admit <n>", "",
      "Checks the draft of attempt <n> for admission to the library and records",
      "the result. Run it before the cutoff of the attempt."] ++
    helpOption

def finishHelp : List String :=
  ["Usage: fvdep-grow finish <n> --decline <reason>",
      "       fvdep-grow finish <n> --abandon <reason>", "",
      "Ends attempt <n> without an admission.",
      "  --decline <reason>  Decline the package: it is out of scope or out of reach",
      "                      now. The ranking snapshot does not offer it again; a",
      "                      queue entry still can.",
      "  --abandon <reason>  Stop the attempt. A later attempt continues the draft.",
      "A reason is 1 to 1024 bytes of text on one line."] ++
    helpOption

def attachHelp : List String :=
  ["Usage: fvdep-grow attach <n>", "",
      "Records the new files in the drop directory of attempt <n>, for example",
      "the fidelity review that follows the admission."] ++
    helpOption

def statusHelp : List String :=
  ["Usage: fvdep-grow status [--json]", "",
      "Shows the budget of today, the open attempt, the recent attempts, the merge",
      "state of each recent or unmerged admitted draft and the queue. status changes",
      "nothing."] ++
    reportOption

/-- C1: the commands' help texts (`<command> --help`), by command word. -/
def commandHelp : String → Option (List String)
  | "queue" => some queueHelp
  | "rank" => some rankHelp
  | "next" => some nextHelp
  | "start" => some startHelp
  | "input" => some inputHelp
  | "admit" => some admitHelp
  | "finish" => some finishHelp
  | "attach" => some attachHelp
  | "status" => some statusHelp
  | _ => none

/-- C1's usage refusal: one line, its command's forms by the first word (else fvdep-grow's). -/
def usageLine : List String → String
  | "queue" :: _ =>
    "Usage: fvdep-grow queue add <target> | queue remove <target> | queue list [--json] " ++
      "(a target is <ecosystem>:<package>[@<version>][#<variant>]; ecosystems: npm, crates, pypi)"
  | "rank" :: _ => "Usage: fvdep-grow rank [--candidates <file>]"
  | "next" :: _ => "Usage: fvdep-grow next [--json]"
  | "start" :: _ => "Usage: fvdep-grow start"
  | "input" :: _ =>
    "Usage: fvdep-grow input <n> <url> (<n> is an attempt number, <url> an https URL)"
  | "admit" :: _ => "Usage: fvdep-grow admit <n> (<n> is an attempt number)"
  | "finish" :: _ =>
    "Usage: fvdep-grow finish <n> --decline <reason> | finish <n> --abandon <reason> " ++
      "(a reason is 1 to 1024 bytes of text on one line)"
  | "attach" :: _ => "Usage: fvdep-grow attach <n> (<n> is an attempt number)"
  | "status" :: _ => "Usage: fvdep-grow status [--json]"
  | _ => "Usage: fvdep-grow <command> [<arguments>] (fvdep-grow --help lists the commands)"

/-- C1: the lines outside the commands — `--version`, `--help` + `help`, `<command> --help` (stdout,
exit 0); every other line = the usage refusal (one stderr line, stdout empty, exit 2). -/
def fixed : List String → Outcome
  | ["--version"] => ⟨[s!"fvdep-grow {Fvdep.version}"], [], 0, []⟩
  | ["--help"] => ⟨help, [], 0, []⟩
  | ["help"] => ⟨help, [], 0, []⟩
  | [c, "--help"] =>
    match commandHelp c with
    | some h => ⟨h, [], 0, []⟩
    | none => ⟨[], [usageLine [c, "--help"]], 2, []⟩
  | args => ⟨[], [usageLine args], 2, []⟩

/-- K3's + S6's digest: SHA-256 (HACL*, residue `sha`) as lowercase hex. -/
def sha (b : ByteArray) : String := FvdepIO.Hash.sha256Hex b

/-- I3's package digest (the registry's `dist.integrity`): SHA-512 (HACL*, residue `sha`) as
lowercase hex. -/
def sha512 (b : ByteArray) : String := FvdepIO.Hash.sha512Hex b

/-- The whole command line as a plan: a parsed command = its plan (`queue`: Q2–Q4; `rank`: K;
`next`: C3 over G2's base read; `start`: A3 over SHA-256 + SHA-512; `input`: A7 over SHA-256;
`admit`: A5 over SHA-256 + SHA-512; `finish` + `attach`: A6 + A8 over SHA-256; `status`: C4),
every other line = `fixed`'s outcome. -/
def plan (args : List String) : Plan UInt32 :=
  match parse args with
  | some (.queueAdd t) => Queue.addPlan t
  | some (.queueRemove t) => Queue.removePlan t
  | some (.queueList j) => Queue.listPlan j
  | some (.rank f) => Rank.plan sha f
  | some (.next j) => Next.plan sha j
  | some .start => Start.plan sha sha512
  | some (.input n u) => Download.plan sha n u
  | some (.admit n) => Judging.plan sha sha512 n
  | some (.finish n h r) => Finish.plan sha (h.mode r) n
  | some (.attach n) => Finish.plan sha .attach n
  | some (.status j) => Overview.plan sha j
  | none => emit (fixed args)

end FvdepCore.Grow.Cli

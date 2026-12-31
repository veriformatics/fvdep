import FvdepAudit.Admit.Json.Proof
import FvdepAudit.Admit.Observe.Join
import FvdepAudit.Admit.Observe.Proof
import FvdepAudit.Admit.Run.Proof.Claims
import FvdepAudit.Admit.Run.Proof.Names
import FvdepAudit.Admit.Run.Proof.Trace
import FvdepAudit.Admit.Wire.Proof
import FvdepAudit.Build.Proof.Cache
import FvdepAudit.Build.Proof.Key
import FvdepAudit.Build.Proof.Plan
import FvdepAudit.CLib.Proof
import FvdepAudit.Doc.Answer.Proof
import FvdepAudit.Doc.Proof.Envelope
import FvdepAudit.Doc.Proof.Lock
import FvdepAudit.Export.Proof
import FvdepAudit.Grow.Admission.Proof
import FvdepAudit.Grow.Classify.Proof
import FvdepAudit.Grow.Cli.Proof
import FvdepAudit.Grow.Config.Proof
import FvdepAudit.Grow.Delta.Proof
import FvdepAudit.Grow.Download.Proof.Allowed
import FvdepAudit.Grow.Download.Proof.Commit
import FvdepAudit.Grow.Download.Proof.Run
import FvdepAudit.Grow.Drop.Proof
import FvdepAudit.Grow.Finish.Proof.Allowed
import FvdepAudit.Grow.Finish.Proof.Commit
import FvdepAudit.Grow.Finish.Proof.Run
import FvdepAudit.Grow.Judging.Proof.Allowed
import FvdepAudit.Grow.Judging.Proof.Commit
import FvdepAudit.Grow.Move.Proof.Valid
import FvdepAudit.Grow.Next.Proof
import FvdepAudit.Grow.Overview.Proof
import FvdepAudit.Grow.Pin.Proof
import FvdepAudit.Grow.Queue.Proof
import FvdepAudit.Grow.Rank.Proof
import FvdepAudit.Grow.Ranking.Proof
import FvdepAudit.Grow.Refs.Proof
import FvdepAudit.Grow.Select.Proof.Walk
import FvdepAudit.Grow.Start.Proof.Allowed
import FvdepAudit.Grow.Start.Proof.Commit
import FvdepAudit.Grow.Start.Proof.Run
import FvdepAudit.Hash.Proof.Sha256
import FvdepAudit.Index.Alpha.Proof
import FvdepAudit.Index.Assemble.Proof.Claims
import FvdepAudit.Index.Budget.Proof
import FvdepAudit.Index.ByName.Proof
import FvdepAudit.Index.Command.Proof.Claims
import FvdepAudit.Index.History.Proof.Claims
import FvdepAudit.Index.Proof.Claims
import FvdepAudit.Index.Statuses.Proof.Files
import FvdepAudit.Json.Proof.Access
import FvdepAudit.Judge.Graph.Proof
import FvdepAudit.Judge.Graph.Proof.Stop
import FvdepAudit.Judge.Kernel.Package
import FvdepAudit.Judge.Plan.Proof
import FvdepAudit.Judge.Proof
import FvdepAudit.Judge.Reuse.Proof
import FvdepAudit.Judge.Statement.Proof
import FvdepAudit.Judge.Template.Proof
import FvdepAudit.Judge.Work
import FvdepAudit.Library.Proof.Batch
import FvdepAudit.Library.Proof.Feed
import FvdepAudit.Library.Proof.Plan
import FvdepAudit.Lifecycle.Record.Proof.Transition
import FvdepAudit.Lifecycle.Transport.Proof
import FvdepAudit.Line.Proof
import FvdepAudit.Manifest.Proof.Denote
import FvdepAudit.Manifest.Proof.Lake
import FvdepAudit.Manifest.Proof.Text
import FvdepAudit.Oracle.Command.Proof.Claims
import FvdepAudit.Oracle.Parts.Proof
import FvdepAudit.Oracle.Proof
import FvdepAudit.Oracle.Resolve.Proof
import FvdepAudit.Oracle.Sample.Proof
import FvdepAudit.Oracle.SampleRead.Link
import FvdepAudit.Oracle.SampleRead.Proof
import FvdepAudit.Oracle.Wire.Serve
import FvdepAudit.Package.Grammar.Spelling
import FvdepAudit.Package.Target.Proof
import FvdepAudit.Phase.Proof
import FvdepAudit.Profile.Barrier.Proof
import FvdepAudit.Profile.Batch
import FvdepAudit.Profile.Proof
import FvdepAudit.Protocol.Proof.Lines
import FvdepAudit.Protocol.Proof.Request
import FvdepAudit.Protocol.Proof.Sig
import FvdepAudit.Sandbox.Proof
import FvdepAudit.Scan.Cargo.Proof.Exact
import FvdepAudit.Scan.Lake.Proof.Exact
import FvdepAudit.Scan.Model.Proof.Graph
import FvdepAudit.Scan.Model.Proof.Rows
import FvdepAudit.Scan.Model.Proof.Sri
import FvdepAudit.Scan.Npm.Proof.Exact
import FvdepAudit.Scan.Pnpm.Proof.Exact
import FvdepAudit.Scan.Uv.Proof.Exact
import FvdepAudit.Scan.Yaml.Proof.Bound
import FvdepAudit.Step.Proof
import FvdepAudit.Sys.Proof.Claims
import FvdepAudit.Sys.Proof.LockAt
import FvdepAudit.Trust.Json
import FvdepAudit.Wasm.Module.Proof
import FvdepAudit.Wasm.Number.Proof
import FvdepAudit.Wasm.Proof
import FvdepAudit.Wasm.Slice.Proof.Cut
import FvdepAudit.Workflow.Adapter.Proof
import FvdepAudit.Workflow.BuildLib.Proof.Cli
import FvdepAudit.Workflow.BuildLib.Proof.Trace
import FvdepAudit.Workflow.BuildWasm.Proof.Cli
import FvdepAudit.Workflow.BuildWasm.Proof.Trace
import FvdepAudit.Workflow.BuildWasm.Proof.Union
import FvdepAudit.Workflow.Check.Proof.Cli
import FvdepAudit.Workflow.Check.Proof.Lineage
import FvdepAudit.Workflow.Check.Proof.Report
import FvdepAudit.Workflow.Init.Proof.Cli
import FvdepAudit.Workflow.Init.Proof.Trace
import FvdepAudit.Workflow.Lock.Proof.Cli
import FvdepAudit.Workflow.Lock.Proof.Results
import FvdepAudit.Workflow.Lock.Proof.Trace
import FvdepAudit.Workflow.Outdated.Proof.Cli
import FvdepAudit.Workflow.Outdated.Proof.Results
import FvdepAudit.Workflow.Outdated.Proof.Row
import FvdepAudit.Workflow.Outdated.Proof.Trace
import FvdepAudit.Workflow.ProfileCheck.Proof.Cli
import FvdepAudit.Workflow.ProfileCheck.Proof.Parts
import FvdepAudit.Workflow.ProfileCheck.Proof.Trace
import FvdepAudit.Workflow.Report.Proof.Cli
import FvdepAudit.Workflow.Report.Proof.Diff
import FvdepAudit.Workflow.Report.Proof.Profiles
import FvdepAudit.Workflow.Report.Proof.Results
import FvdepAudit.Workflow.Report.Proof.Trace
import FvdepAudit.Workflow.Scan.Proof.Cli
import FvdepAudit.Workflow.Scan.Proof.Results
import FvdepAudit.Workflow.Scan.Proof.Trace
import FvdepAudit.Workflow.Status.Proof.Cli
import FvdepAudit.Workflow.Status.Proof.Results
import FvdepAudit.Workflow.Status.Proof.Trace
import FvdepAudit.Workflow.Upgrade.Proof.Cli
import FvdepAudit.Workflow.Upgrade.Proof.Results
import FvdepAudit.Workflow.Upgrade.Proof.Target
import FvdepAudit.Workflow.Upgrade.Proof.Trace
import FvdepIO.Admit.Driver
import FvdepIO.CLib
import FvdepIO.Judge
import FvdepIO.Library
import FvdepIO.Profile
import FvdepIO.Project
import FvdepIO.Wasm.Emit
import FvdepLedger.Types
import Main

/-! fvdep's coverage ledger (contract `docs/contracts/U2-core.md` L1; rendered into
`docs/verification.md` by `fvdep-ledger --write`). Each statement = a claim's exact proposition; the
checker holds each named theorem's type equal to it. -/

namespace FvdepLedger.Rows

open FvdepCore

/-- U1 K2: the fallback outcome (`Cli.run`: a command line outside `Cli.PlanArgs` performs it,
`cliPlanComplete`) writes one stream alone; a failing one gets its usage (`oracle`'s own for an
`oracle` line, each command's own for its line). -/
def cliStreams : Prop :=
  ∀ args : List String,
    (Cli.run args).exit = 0 ∧ (Cli.run args).stderr = "" ∨
      (Cli.run args).exit = 2 ∧
        (Cli.run args).stdout = "" ∧ (Cli.run args).stderr = Cli.usageOf args

/-- U1 K2 (U11 close): the usage refusal every leading-refusal claim names (`Cli.usageError`) = an
empty stdout, fvdep's usage on stderr, exit 2. -/
def cliUsageErrorExact : Prop := Cli.usageError = ⟨"", Cli.usage, 2⟩

/-- U2 X5: a completed run of the CLI plan over a command line outside `Cli.PlanArgs` (the lines
`Cli.PlanArgs` routes run as their own plans) performs exactly the outcome's outputs, then exits
with its code. -/
def cliPlanComplete : Prop :=
  ∀ (args : List String),
    ¬Cli.PlanArgs args →
      ∀ (evs : List (Eff × Response)) (code : UInt32),
        Plan.Runs (Cli.plan args) evs (some code) ↔
          evs = Cli.outputs (Cli.run args) ∧ code = (Cli.run args).exit

/-- U2 X5: an interrupted run over a command line outside `Cli.PlanArgs` (the lines
`Cli.PlanArgs` routes run as their own plans) performs a prefix of the outcome's outputs. -/
def cliPlanInterrupted : Prop :=
  ∀ (args : List String),
    ¬Cli.PlanArgs args →
      ∀ (evs : List (Eff × Response)),
        Plan.Runs (Cli.plan args) evs none → evs <+: Cli.outputs (Cli.run args)

/-- U5b O1's grammar (+ U8 A3's leading option): a well-formed `oracle` line = `oracle <target>`,
or with one `--project <dir>` on either side of the target (a first `--project` = the option) or
before the command, the target parsing (E1). -/
def cliOracleArgs : Prop :=
  ∀ (args : List String) (t : Oracle.Target) (p : Option String),
    Cli.oracleArgs args = some (t, p) ↔
      ∃ s,
        Oracle.Target.parse s = some t ∧
          (args = ["oracle", s] ∧ p = none ∨
            ∃ d,
              p = some d ∧
                (args = ["oracle", "--project", d, s] ∨
                  s ≠ "--project" ∧ args = ["oracle", s, "--project", d] ∨
                  args = ["--project", d, "oracle", s]))

/-- U5b O1: a well-formed `fvdep oracle` line runs the oracle plan with SHA-256 hex digests + T's
default limits. -/
def cliOracle : Prop :=
  ∀ (args : List String) (t : Oracle.Target) (p : Option String),
    Cli.oracleArgs args = some (t, p) → Cli.plan args = Oracle.Command.plan Cli.sha {} t p

/-- U5b O1: an `oracle` line outside the grammar (`cliOracleArgs`), `oracle --help` aside = exit 2,
`oracle`'s usage on stderr, stdout empty (its plan performs that outcome: `cliPlanComplete`). -/
def cliOracleUsage : Prop :=
  ∀ rest : List String,
    rest ≠ ["--help"] →
      Cli.oracleArgs ("oracle" :: rest) = none →
      (Cli.run ("oracle" :: rest)).exit = 2 ∧
        (Cli.run ("oracle" :: rest)).stdout = "" ∧
        (Cli.run ("oracle" :: rest)).stderr = Oracle.Command.usage

/-- U8 A3: a leading-`--project` `oracle` line outside the grammar (`cliOracleArgs`), `--help`
aside = exit 2, `oracle`'s usage on stderr, stdout empty. -/
def cliOracleUsageLeading : Prop :=
  ∀ (d : String) (rest : List String),
    rest ≠ ["--help"] →
      Cli.oracleArgs ("--project" :: d :: "oracle" :: rest) = none →
      (Cli.run ("--project" :: d :: "oracle" :: rest)).exit = 2 ∧
        (Cli.run ("--project" :: d :: "oracle" :: rest)).stdout = "" ∧
        (Cli.run ("--project" :: d :: "oracle" :: rest)).stderr = Oracle.Command.usage

/-- U7 B1's grammar: a well-formed `admit` line = the grammar written apart (`AdmitLine`: `admit` +
the directory, `--base <rev>` on either side of it, `--json` anywhere among them; neither argument
starts with `-`). -/
def cliAdmitArgs : Prop :=
  ∀ (args : List String) (d : String) (r : Option String) (j : Bool),
    Cli.admitArgs args = some (d, r, j) ↔ FvdepAudit.Admit.Json.Spec.AdmitLine args d r j

/-- U7 B1: a well-formed `fvdep admit` line runs the admission plan — the text's, or `--json`'s over
the same judging — with SHA-256 hex digests, T's default limits + the verification profile
`verification`. -/
def cliAdmit : Prop :=
  ∀ (args : List String) (d : String) (r : Option String) (j : Bool),
    Cli.admitArgs args = some (d, r, j) → Cli.plan args = Cli.admitPlan d r j

/-- U7 B1: `admit`'s plan over SHA-256, T's default limits + `verification` = the text's, or
`--json`'s. -/
def cliAdmitPlan : Prop :=
  ∀ (d : String) (r : Option String),
    Cli.admitPlan d r false = Admit.Plan.plan Cli.sha {} FvdepCore.Judge.verification d r ∧
      Cli.admitPlan d r true = Admit.Bridge.jsonPlan Cli.sha {} FvdepCore.Judge.verification d r

/-- Interface §1: the `--json` option among a command's tokens = `JsonTaken` (the first one before a
standalone `--`, never an option's value; the other tokens in order). -/
def cliJson : Prop :=
  ∀ (ts r : List String) (j : Bool),
    Cli.takeJson ts = (j, r) ↔ FvdepAudit.Doc.Answer.Spec.JsonTaken ts j r

/-- `fvdep trust --json` runs its own plan over `verification`. -/
def cliTrust : Prop := Cli.plan ["trust", "--json"] = Trust.jsonPlan FvdepCore.Judge.verification

/-- U7 B1: an `admit` line outside the grammar (`cliAdmitArgs`), `admit --help` aside = exit 2,
`admit`'s usage on stderr, stdout empty (its plan performs that outcome: `cliPlanComplete`). -/
def cliAdmitUsage : Prop :=
  ∀ rest : List String,
    rest ≠ ["--help"] →
      Cli.admitArgs ("admit" :: rest) = none →
      (Cli.run ("admit" :: rest)).exit = 2 ∧
        (Cli.run ("admit" :: rest)).stdout = "" ∧
        (Cli.run ("admit" :: rest)).stderr = Admit.Plan.usage

/-- U8 C1 + A3: a well-formed `check` line = the grammar written apart (`CheckLine`: `check` + its
tokens — ids, `--json` once, one command-local `--project <dir>` — or a leading `--project <dir>`
+ `check` + tokens without a second one). -/
def cliCheckArgs : Prop :=
  ∀ (args : List String) (a : Workflow.Check.Args),
    Cli.checkArgs args = some a ↔ FvdepAudit.Workflow.Check.Spec.CheckLine args a

/-- U8 C1 + J1: a well-formed `fvdep check` line (`--json` included) runs the check plan with
SHA-256 hex digests + T's default limits. -/
def cliCheck : Prop :=
  ∀ (args : List String) (a : Workflow.Check.Args),
    Cli.checkArgs args = some a → Cli.plan args = Workflow.Check.plan Cli.sha {} a

/-- U8 C1: a `check` line outside the grammar (`cliCheckArgs`), `check --help` aside = exit 2,
`check`'s usage on stderr, stdout empty (its plan performs that outcome: `cliPlanComplete`). -/
def cliCheckUsage : Prop :=
  ∀ rest : List String,
    rest ≠ ["--help"] →
      Cli.checkArgs ("check" :: rest) = none →
      (Cli.run ("check" :: rest)).exit = 2 ∧
        (Cli.run ("check" :: rest)).stdout = "" ∧
        (Cli.run ("check" :: rest)).stderr = Workflow.Check.usage

/-- U8 A3: a leading-`--project` `check` line outside the grammar, `--help` aside = exit 2,
`check`'s usage on stderr, stdout empty. -/
def cliCheckUsageLeading : Prop :=
  ∀ (d : String) (rest : List String),
    rest ≠ ["--help"] →
      Cli.checkArgs ("--project" :: d :: "check" :: rest) = none →
      (Cli.run ("--project" :: d :: "check" :: rest)).exit = 2 ∧
        (Cli.run ("--project" :: d :: "check" :: rest)).stdout = "" ∧
        (Cli.run ("--project" :: d :: "check" :: rest)).stderr = Workflow.Check.usage

/-- U8 K1 + A3: a well-formed `lock` line = the grammar written apart (`LockLine`: `lock` + its
tokens — `--json` once, one command-local `--project <dir>` — or a leading `--project <dir>` +
`lock` + tokens without a second one). -/
def cliLockArgs : Prop :=
  ∀ (args : List String) (a : Workflow.Lock.Args),
    Cli.lockArgs args = some a ↔ FvdepAudit.Workflow.Lock.Spec.LockLine args a

/-- U8 K1 + J1: a well-formed `fvdep lock` line (`--json` included) runs the lock plan with SHA-256
hex digests + T's default limits. -/
def cliLock : Prop :=
  ∀ (args : List String) (a : Workflow.Lock.Args),
    Cli.lockArgs args = some a → Cli.plan args = Workflow.Lock.plan Cli.sha {} a

/-- U8 K1: a `lock` line outside the grammar (`cliLockArgs`), `lock --help` aside = exit 2,
`lock`'s usage on stderr, stdout empty (its plan performs that outcome: `cliPlanComplete`). -/
def cliLockUsage : Prop :=
  ∀ rest : List String,
    rest ≠ ["--help"] →
      Cli.lockArgs ("lock" :: rest) = none →
      (Cli.run ("lock" :: rest)).exit = 2 ∧
        (Cli.run ("lock" :: rest)).stdout = "" ∧
        (Cli.run ("lock" :: rest)).stderr = Workflow.Lock.usage

/-- U8 A3: a leading-`--project` `lock` line outside the grammar, `--help` aside = exit 2, `lock`'s
usage on stderr, stdout empty. -/
def cliLockUsageLeading : Prop :=
  ∀ (d : String) (rest : List String),
    rest ≠ ["--help"] →
      Cli.lockArgs ("--project" :: d :: "lock" :: rest) = none →
      (Cli.run ("--project" :: d :: "lock" :: rest)).exit = 2 ∧
        (Cli.run ("--project" :: d :: "lock" :: rest)).stdout = "" ∧
        (Cli.run ("--project" :: d :: "lock" :: rest)).stderr = Workflow.Lock.usage

/-- U8 C1 + A3 + interface §1: `check`'s help (`check --help`, `help check`, a leading
`--project <dir>` before `check --help`) = exit 0, `check`'s usage on stdout, stderr empty (the
plan performs that outcome: `cliPlanComplete`). -/
def cliCheckHelp : Prop :=
  Cli.run ["check", "--help"] = ⟨Workflow.Check.usage, "", 0⟩ ∧
    Cli.run ["help", "check"] = ⟨Workflow.Check.usage, "", 0⟩ ∧
    ∀ d : String, Cli.run ["--project", d, "check", "--help"] = ⟨Workflow.Check.usage, "", 0⟩

/-- U8 K1 + A3 + interface §1: `lock`'s help (`lock --help`, `help lock`, a leading
`--project <dir>` before `lock --help`) = exit 0, `lock`'s usage on stdout, stderr empty (the
plan performs that outcome: `cliPlanComplete`). -/
def cliLockHelp : Prop :=
  Cli.run ["lock", "--help"] = ⟨Workflow.Lock.usage, "", 0⟩ ∧
    Cli.run ["help", "lock"] = ⟨Workflow.Lock.usage, "", 0⟩ ∧
    ∀ d : String, Cli.run ["--project", d, "lock", "--help"] = ⟨Workflow.Lock.usage, "", 0⟩

/-- U8 S1 + A3: a well-formed `status` line = the grammar written apart (`StatusLine`: `status` +
its tokens — `--json` once, one command-local `--project <dir>` — or a leading `--project <dir>` +
`status` + tokens without a second one). -/
def cliStatusArgs : Prop :=
  ∀ (args : List String) (a : Workflow.Status.Args),
    Cli.statusArgs args = some a ↔ FvdepAudit.Workflow.Status.Spec.StatusLine args a

/-- U8 S1 + J1: a well-formed `fvdep status` line (`--json` included) runs the status plan with
SHA-256 hex digests + T's default limits. -/
def cliStatus : Prop :=
  ∀ (args : List String) (a : Workflow.Status.Args),
    Cli.statusArgs args = some a → Cli.plan args = Workflow.Status.plan Cli.sha {} a

/-- U8 S1: a `status` line outside the grammar (`cliStatusArgs`), `status --help` aside = exit 2,
`status`'s usage on stderr, stdout empty (its plan performs that outcome: `cliPlanComplete`). -/
def cliStatusUsage : Prop :=
  ∀ rest : List String,
    rest ≠ ["--help"] →
      Cli.statusArgs ("status" :: rest) = none →
      (Cli.run ("status" :: rest)).exit = 2 ∧
        (Cli.run ("status" :: rest)).stdout = "" ∧
        (Cli.run ("status" :: rest)).stderr = Workflow.Status.usage

/-- U8 A3: a leading-`--project` `status` line outside the grammar, `--help` aside = exit 2,
`status`'s usage on stderr, stdout empty. -/
def cliStatusUsageLeading : Prop :=
  ∀ (d : String) (rest : List String),
    rest ≠ ["--help"] →
      Cli.statusArgs ("--project" :: d :: "status" :: rest) = none →
      (Cli.run ("--project" :: d :: "status" :: rest)).exit = 2 ∧
        (Cli.run ("--project" :: d :: "status" :: rest)).stdout = "" ∧
        (Cli.run ("--project" :: d :: "status" :: rest)).stderr = Workflow.Status.usage

/-- U8 S1 + A3 + interface §1: `status`'s help (`status --help`, `help status`, a leading
`--project <dir>` before `status --help`) = exit 0, `status`'s usage on stdout, stderr empty (the
plan performs that outcome: `cliPlanComplete`). -/
def cliStatusHelp : Prop :=
  Cli.run ["status", "--help"] = ⟨Workflow.Status.usage, "", 0⟩ ∧
    Cli.run ["help", "status"] = ⟨Workflow.Status.usage, "", 0⟩ ∧
    ∀ d : String, Cli.run ["--project", d, "status", "--help"] = ⟨Workflow.Status.usage, "", 0⟩

/-- U9 B1 + U11 P1 + U8 A3: a well-formed `build-lib` line = the grammar written apart
(`BuildLibLine`: `build-lib` + its tokens — the module id once, `--out <dir>` once (`<dir>`
nonempty, not starting with `-`), one command-local `--project <dir>` — or a leading `--project
<dir>` + `build-lib` + tokens without a second one). -/
def cliBuildLibArgs : Prop :=
  ∀ (args : List String) (a : Workflow.BuildLib.Args),
    Cli.buildLibArgs args = some a ↔ FvdepAudit.Workflow.BuildLib.Spec.BuildLibLine args a

/-- U9 B1: a well-formed `fvdep build-lib` line runs the build-lib plan with SHA-256 hex digests +
T's default limits. -/
def cliBuildLib : Prop :=
  ∀ (args : List String) (a : Workflow.BuildLib.Args),
    Cli.buildLibArgs args = some a → Cli.plan args = Workflow.BuildLib.plan Cli.sha {} a

/-- U9 B1: a `build-lib` line outside the grammar (`cliBuildLibArgs`), `build-lib --help` aside =
exit 2, `build-lib`'s usage on stderr, stdout empty (its plan performs that outcome:
`cliPlanComplete`). -/
def cliBuildLibUsage : Prop :=
  ∀ rest : List String,
    rest ≠ ["--help"] →
      Cli.buildLibArgs ("build-lib" :: rest) = none →
      (Cli.run ("build-lib" :: rest)).exit = 2 ∧
        (Cli.run ("build-lib" :: rest)).stdout = "" ∧
        (Cli.run ("build-lib" :: rest)).stderr = Workflow.BuildLib.usage

/-- U9 B1 + U11 P1 + U8 A3: a leading-`--project` `build-lib` line outside the grammar, `--help`
aside: exit 2, `build-lib`'s usage on stderr, stdout empty. -/
def cliBuildLibUsageLeading : Prop :=
  ∀ (d : String) (rest : List String),
    rest ≠ ["--help"] →
      Cli.buildLibArgs ("--project" :: d :: "build-lib" :: rest) = none →
      (Cli.run ("--project" :: d :: "build-lib" :: rest)).exit = 2 ∧
        (Cli.run ("--project" :: d :: "build-lib" :: rest)).stdout = "" ∧
        (Cli.run ("--project" :: d :: "build-lib" :: rest)).stderr = Workflow.BuildLib.usage

/-- U9 B1 + U11 P1 + interface §1: `build-lib`'s help (`build-lib --help`, `help build-lib`, a
leading `--project <dir>` before `build-lib --help`) = exit 0, `build-lib`'s usage on stdout,
stderr empty. -/
def cliBuildLibHelp : Prop :=
  Cli.run ["build-lib", "--help"] = ⟨Workflow.BuildLib.usage, "", 0⟩ ∧
    Cli.run ["help", "build-lib"] = ⟨Workflow.BuildLib.usage, "", 0⟩ ∧
    ∀ d : String, Cli.run ["--project", d, "build-lib", "--help"] = ⟨Workflow.BuildLib.usage, "", 0⟩

/-- U21 B1: a well-formed `build-wasm` line = the grammar written apart (`BuildWasmLine`:
`build-wasm` + its tokens — at least one module id, none twice, `--name <name>`, `--out <dir>`
(`<dir>` nonempty, not starting with `-`) + one command-local `--project <dir>`, each at most once,
any order — or a leading `--project <dir>` + `build-wasm` + tokens without a second one; the build's
name by B1's rule, needed for two or more ids). -/
def cliBuildWasmArgs : Prop :=
  ∀ (args : List String) (a : Workflow.BuildWasm.Args),
    Cli.buildWasmArgs args = some a ↔ FvdepAudit.Workflow.BuildWasm.Spec.BuildWasmLine args a

/-- U21 B1: a well-formed `fvdep build-wasm` line runs the build-wasm plan with SHA-256 hex digests
+ T's default limits. -/
def cliBuildWasm : Prop :=
  ∀ (args : List String) (a : Workflow.BuildWasm.Args),
    Cli.buildWasmArgs args = some a → Cli.plan args = Workflow.BuildWasm.plan Cli.sha {} a

/-- U21 B1: a `build-wasm` line outside the grammar (`cliBuildWasmArgs`), `build-wasm --help` aside
= exit 2, `build-wasm`'s usage on stderr, stdout empty (its plan performs that outcome:
`cliPlanComplete`). -/
def cliBuildWasmUsage : Prop :=
  ∀ rest : List String,
    rest ≠ ["--help"] →
      Cli.buildWasmArgs ("build-wasm" :: rest) = none →
      (Cli.run ("build-wasm" :: rest)).exit = 2 ∧
        (Cli.run ("build-wasm" :: rest)).stdout = "" ∧
        (Cli.run ("build-wasm" :: rest)).stderr = Workflow.BuildWasm.usage

/-- U21 B1: a leading-`--project` `build-wasm` line outside the grammar, `--help` aside: exit 2,
`build-wasm`'s usage on stderr, stdout empty. -/
def cliBuildWasmUsageLeading : Prop :=
  ∀ (d : String) (rest : List String),
    rest ≠ ["--help"] →
      Cli.buildWasmArgs ("--project" :: d :: "build-wasm" :: rest) = none →
      (Cli.run ("--project" :: d :: "build-wasm" :: rest)).exit = 2 ∧
        (Cli.run ("--project" :: d :: "build-wasm" :: rest)).stdout = "" ∧
        (Cli.run ("--project" :: d :: "build-wasm" :: rest)).stderr = Workflow.BuildWasm.usage

/-- U21 B1 + interface §1: `build-wasm`'s help (`build-wasm --help`, `help build-wasm`, a leading
`--project <dir>` before `build-wasm --help`) = exit 0, `build-wasm`'s usage on stdout, stderr empty
(the plan performs that outcome: `cliPlanComplete`). -/
def cliBuildWasmHelp : Prop :=
  Cli.run ["build-wasm", "--help"] = ⟨Workflow.BuildWasm.usage, "", 0⟩ ∧
    Cli.run ["help", "build-wasm"] = ⟨Workflow.BuildWasm.usage, "", 0⟩ ∧
    ∀ d : String,
      Cli.run ["--project", d, "build-wasm", "--help"] = ⟨Workflow.BuildWasm.usage, "", 0⟩

/-- U10 C5 + A3: a well-formed `profile` line = the grammar written apart (`ProfileLine`:
`profile` + its tokens — one target read by C1's `ProfileRef`, one `--check`, at most one
command-local `--project <dir>`, any order before `--`, then ≥ 1 argv token after it, or none —
or a leading `--project <dir>` + `profile` + tokens without a second one). -/
def cliProfileArgs : Prop :=
  ∀ (args : List String) (a : Workflow.ProfileCheck.Args),
    Cli.profileArgs args = some a ↔ FvdepAudit.Workflow.ProfileCheck.Spec.ProfileLine args a

/-- U10 C5: a well-formed `fvdep profile` line runs the profile check plan with SHA-256 + T's
default limits. -/
def cliProfile : Prop :=
  ∀ (args : List String) (a : Workflow.ProfileCheck.Args),
    Cli.profileArgs args = some a → Cli.plan args = Workflow.ProfileCheck.plan Cli.sha {} a

/-- U10 C5: a `profile` line outside the grammar (`cliProfileArgs`), `profile --help` aside =
exit 2, `profile`'s usage on stderr, stdout empty (its plan performs that outcome:
`cliPlanComplete`). -/
def cliProfileUsage : Prop :=
  ∀ rest : List String,
    rest ≠ ["--help"] →
      Cli.profileArgs ("profile" :: rest) = none →
      (Cli.run ("profile" :: rest)).exit = 2 ∧
        (Cli.run ("profile" :: rest)).stdout = "" ∧
        (Cli.run ("profile" :: rest)).stderr = Workflow.ProfileCheck.usage

/-- U10 C5 + A3: a leading-`--project` `profile` line outside the grammar, `--help` aside = exit
2, `profile`'s usage on stderr, stdout empty. -/
def cliProfileUsageLeading : Prop :=
  ∀ (d : String) (rest : List String),
    rest ≠ ["--help"] →
      Cli.profileArgs ("--project" :: d :: "profile" :: rest) = none →
      (Cli.run ("--project" :: d :: "profile" :: rest)).exit = 2 ∧
        (Cli.run ("--project" :: d :: "profile" :: rest)).stdout = "" ∧
        (Cli.run ("--project" :: d :: "profile" :: rest)).stderr = Workflow.ProfileCheck.usage

/-- U10 C5 + interface §1: `profile`'s help (`profile --help`, `help profile`, a leading
`--project <dir>` before `profile --help`) = exit 0, `profile`'s usage on stdout, stderr empty. -/
def cliProfileHelp : Prop :=
  Cli.run ["profile", "--help"] = ⟨Workflow.ProfileCheck.usage, "", 0⟩ ∧
    Cli.run ["help", "profile"] = ⟨Workflow.ProfileCheck.usage, "", 0⟩ ∧
    ∀ d : String,
      Cli.run ["--project", d, "profile", "--help"] = ⟨Workflow.ProfileCheck.usage, "", 0⟩

/-- U8 I1 + A3: a well-formed `init` line = the grammar written apart (`InitLine`: `init` + its
tokens — `--development` once, one command-local `--project <dir>` — or a leading `--project <dir>`
+ `init` + tokens without a second one). -/
def cliInitArgs : Prop :=
  ∀ (args : List String) (a : Workflow.Init.Args),
    Cli.initArgs args = some a ↔ FvdepAudit.Workflow.Init.Spec.InitLine args a

/-- U8 I1: a well-formed `fvdep init` line runs the init plan with T's default limits. -/
def cliInit : Prop :=
  ∀ (args : List String) (a : Workflow.Init.Args),
    Cli.initArgs args = some a → Cli.plan args = Workflow.Init.plan {} a

/-- U8 I1: an `init` line outside the grammar (`cliInitArgs`), `init --help` aside = exit 2,
`init`'s usage on stderr, stdout empty (its plan performs that outcome: `cliPlanComplete`). -/
def cliInitUsage : Prop :=
  ∀ rest : List String,
    rest ≠ ["--help"] →
      Cli.initArgs ("init" :: rest) = none →
      (Cli.run ("init" :: rest)).exit = 2 ∧
        (Cli.run ("init" :: rest)).stdout = "" ∧
        (Cli.run ("init" :: rest)).stderr = Workflow.Init.usage

/-- U8 A3: a leading-`--project` `init` line outside the grammar, `--help` aside = exit 2,
`init`'s usage on stderr, stdout empty. -/
def cliInitUsageLeading : Prop :=
  ∀ (d : String) (rest : List String),
    rest ≠ ["--help"] →
      Cli.initArgs ("--project" :: d :: "init" :: rest) = none →
      (Cli.run ("--project" :: d :: "init" :: rest)).exit = 2 ∧
        (Cli.run ("--project" :: d :: "init" :: rest)).stdout = "" ∧
        (Cli.run ("--project" :: d :: "init" :: rest)).stderr = Workflow.Init.usage

/-- U8 I1 + A3 + interface §1: `init`'s help (`init --help`, `help init`, a leading `--project
<dir>` before `init --help`) = exit 0, `init`'s usage on stdout, stderr empty. -/
def cliInitHelp : Prop :=
  Cli.run ["init", "--help"] = ⟨Workflow.Init.usage, "", 0⟩ ∧
    Cli.run ["help", "init"] = ⟨Workflow.Init.usage, "", 0⟩ ∧
    ∀ d : String, Cli.run ["--project", d, "init", "--help"] = ⟨Workflow.Init.usage, "", 0⟩

/-- U11 F: `fvdep fetch` runs the fetch plan with T's default limits. -/
def cliFetch : Prop := Cli.plan ["fetch"] = Workflow.Fetch.plan {}

/-- U11 F: a `fetch` line other than `fetch` + `fetch --help` = exit 2, `fetch`'s usage on
stderr, stdout empty (`fetch` takes no option; its plan performs that outcome:
`cliPlanComplete`). -/
def cliFetchUsage : Prop :=
  ∀ rest : List String,
    rest ≠ [] →
      rest ≠ ["--help"] →
      (Cli.run ("fetch" :: rest)).exit = 2 ∧
        (Cli.run ("fetch" :: rest)).stdout = "" ∧
        (Cli.run ("fetch" :: rest)).stderr = Workflow.Fetch.usage

/-- U11 F: a leading `--project <dir>` before `fetch` (a command taking no project) = fvdep's
usage refusal: exit 2, fvdep's usage on stderr, stdout empty. -/
def cliFetchLeading : Prop :=
  ∀ (d : String) (rest : List String),
    Cli.run ("--project" :: d :: "fetch" :: rest) = Cli.usageError

/-- U11 F + interface §1: `fetch`'s help (`fetch --help`, `help fetch`) = exit 0, `fetch`'s usage
on stdout, stderr empty. -/
def cliFetchHelp : Prop :=
  Cli.run ["fetch", "--help"] = ⟨Workflow.Fetch.usage, "", 0⟩ ∧
    Cli.run ["help", "fetch"] = ⟨Workflow.Fetch.usage, "", 0⟩

/-- U11 O1 + U8 A3: a well-formed `outdated` line = the grammar written apart (`OutdatedLine`:
`outdated` + its tokens — `--json` once, one command-local `--project <dir>` — or a leading
`--project <dir>` + `outdated` + tokens without a second one). -/
def cliOutdatedArgs : Prop :=
  ∀ (args : List String) (a : Workflow.Outdated.Args),
    Cli.outdatedArgs args = some a ↔ FvdepAudit.Workflow.Outdated.Spec.OutdatedLine args a

/-- U11 O1: a well-formed `fvdep outdated` line (`--json` included) runs the outdated plan with
T's default limits. -/
def cliOutdated : Prop :=
  ∀ (args : List String) (a : Workflow.Outdated.Args),
    Cli.outdatedArgs args = some a → Cli.plan args = Workflow.Outdated.plan {} a

/-- U11 O1: an `outdated` line outside the grammar (`cliOutdatedArgs`), `outdated --help` aside =
exit 2, `outdated`'s usage on stderr, stdout empty (its plan performs that outcome:
`cliPlanComplete`). -/
def cliOutdatedUsage : Prop :=
  ∀ rest : List String,
    rest ≠ ["--help"] →
      Cli.outdatedArgs ("outdated" :: rest) = none →
      (Cli.run ("outdated" :: rest)).exit = 2 ∧
        (Cli.run ("outdated" :: rest)).stdout = "" ∧
        (Cli.run ("outdated" :: rest)).stderr = Workflow.Outdated.usage

/-- U11 O1 + U8 A3: a leading-`--project` `outdated` line outside the grammar, `--help` aside:
exit 2, `outdated`'s usage on stderr, stdout empty. -/
def cliOutdatedUsageLeading : Prop :=
  ∀ (d : String) (rest : List String),
    rest ≠ ["--help"] →
      Cli.outdatedArgs ("--project" :: d :: "outdated" :: rest) = none →
      (Cli.run ("--project" :: d :: "outdated" :: rest)).exit = 2 ∧
        (Cli.run ("--project" :: d :: "outdated" :: rest)).stdout = "" ∧
        (Cli.run ("--project" :: d :: "outdated" :: rest)).stderr = Workflow.Outdated.usage

/-- U11 O1 + interface §1: `outdated`'s help (`outdated --help`, `help outdated`, a leading
`--project <dir>` before `outdated --help`) = exit 0, `outdated`'s usage on stdout, stderr
empty. -/
def cliOutdatedHelp : Prop :=
  Cli.run ["outdated", "--help"] = ⟨Workflow.Outdated.usage, "", 0⟩ ∧
    Cli.run ["help", "outdated"] = ⟨Workflow.Outdated.usage, "", 0⟩ ∧
    ∀ d : String, Cli.run ["--project", d, "outdated", "--help"] = ⟨Workflow.Outdated.usage, "", 0⟩

/-- U11 U1 + P1 + U8 A3: a well-formed `upgrade` line = the grammar written apart (`UpgradeLine`:
`upgrade` + its tokens — module ids, at least one, `--to <version>` once, then with exactly one id,
`--json` once, one command-local `--project <dir>` — or a leading `--project <dir>` + `upgrade` +
tokens without a second one). -/
def cliUpgradeArgs : Prop :=
  ∀ (args : List String) (a : Workflow.Upgrade.Args),
    Cli.upgradeArgs args = some a ↔ FvdepAudit.Workflow.Upgrade.Spec.UpgradeLine args a

/-- U11 U1: a well-formed `fvdep upgrade` line runs the upgrade plan with SHA-256 + T's default
limits. -/
def cliUpgrade : Prop :=
  ∀ (args : List String) (a : Workflow.Upgrade.Args),
    Cli.upgradeArgs args = some a → Cli.plan args = Workflow.Upgrade.plan Cli.sha {} a

/-- U11 U1: an `upgrade` line outside the grammar (`cliUpgradeArgs`), `upgrade --help` aside = exit
2, `upgrade`'s usage on stderr, stdout empty (its plan performs that outcome: `cliPlanComplete`). -/
def cliUpgradeUsage : Prop :=
  ∀ rest : List String,
    rest ≠ ["--help"] →
      Cli.upgradeArgs ("upgrade" :: rest) = none →
      (Cli.run ("upgrade" :: rest)).exit = 2 ∧
        (Cli.run ("upgrade" :: rest)).stdout = "" ∧
        (Cli.run ("upgrade" :: rest)).stderr = Workflow.Upgrade.usage

/-- U11 U1 + P1 + U8 A3: a leading-`--project` `upgrade` line outside the grammar, `--help` aside:
exit 2, `upgrade`'s usage on stderr, stdout empty. -/
def cliUpgradeUsageLeading : Prop :=
  ∀ (d : String) (rest : List String),
    rest ≠ ["--help"] →
      Cli.upgradeArgs ("--project" :: d :: "upgrade" :: rest) = none →
      (Cli.run ("--project" :: d :: "upgrade" :: rest)).exit = 2 ∧
        (Cli.run ("--project" :: d :: "upgrade" :: rest)).stdout = "" ∧
        (Cli.run ("--project" :: d :: "upgrade" :: rest)).stderr = Workflow.Upgrade.usage

/-- U11 U1 + interface §1: `upgrade`'s help (`upgrade --help`, `help upgrade`, a leading
`--project <dir>` before `upgrade --help`) = exit 0, `upgrade`'s usage on stdout, stderr empty. -/
def cliUpgradeHelp : Prop :=
  Cli.run ["upgrade", "--help"] = ⟨Workflow.Upgrade.usage, "", 0⟩ ∧
    Cli.run ["help", "upgrade"] = ⟨Workflow.Upgrade.usage, "", 0⟩ ∧
    ∀ d : String, Cli.run ["--project", d, "upgrade", "--help"] = ⟨Workflow.Upgrade.usage, "", 0⟩

/-- U11 D1: a `diff` line of the operand grammar = the grammar written apart (`DiffLine`: `diff` +
exactly three operands, none starting with `--`; no option, `--project` included); whether the
operands are an operation id + two versions = D1's first stage (before any read). -/
def cliDiffArgs : Prop :=
  ∀ (args : List String) (a : Workflow.Report.DiffArgs),
    Cli.diffArgs args = some a ↔ FvdepAudit.Workflow.Report.Spec.DiffLine args a

/-- U11 D1: a `fvdep diff` line of the operand grammar (`cliDiffArgs`: an accepted shape, its
operands' syntax still unread) runs the diff plan with SHA-256 + T's default limits. -/
def cliDiff : Prop :=
  ∀ (args : List String) (a : Workflow.Report.DiffArgs),
    Cli.diffArgs args = some a → Cli.plan args = Workflow.Report.diffPlan Cli.sha {} a

/-- U11 D1: a `diff` line outside the grammar (`cliDiffArgs`), `diff --help` aside = exit 2,
`diff`'s usage on stderr, stdout empty (its plan performs that outcome: `cliPlanComplete`). -/
def cliDiffUsage : Prop :=
  ∀ rest : List String,
    rest ≠ ["--help"] →
      Cli.diffArgs ("diff" :: rest) = none →
      (Cli.run ("diff" :: rest)).exit = 2 ∧
        (Cli.run ("diff" :: rest)).stdout = "" ∧
        (Cli.run ("diff" :: rest)).stderr = Workflow.Report.diffUsage

/-- U11 D1 + interface §1: a leading `--project <dir>` before `diff` (a command taking no
project) = fvdep's usage refusal: exit 2, fvdep's usage on stderr, stdout empty. -/
def cliDiffLeading : Prop :=
  ∀ (d : String) (rest : List String), Cli.run ("--project" :: d :: "diff" :: rest) = Cli.usageError

/-- U11 D1 + interface §1: `diff`'s help (`diff --help`, `help diff`) = exit 0, `diff`'s usage
on stdout, stderr empty. -/
def cliDiffHelp : Prop :=
  Cli.run ["diff", "--help"] = ⟨Workflow.Report.diffUsage, "", 0⟩ ∧
    Cli.run ["help", "diff"] = ⟨Workflow.Report.diffUsage, "", 0⟩

/-- U8 R2 + A3: a well-formed `list` line = the grammar written apart (`ListLine`: `list` + its
tokens — `--previews` once, `--json` once, one command-local `--project <dir>` — or a leading
`--project <dir>` + `list` + tokens without a second one). -/
def cliListArgs : Prop :=
  ∀ (args : List String) (a : Workflow.Report.ListArgs),
    Cli.listArgs args = some a ↔ FvdepAudit.Workflow.Report.Spec.ListLine args a

/-- U8 R2: a well-formed `fvdep list` line runs the list plan with T's default limits. -/
def cliList : Prop :=
  ∀ (args : List String) (a : Workflow.Report.ListArgs),
    Cli.listArgs args = some a → Cli.plan args = Workflow.Report.listPlan {} a

/-- U8 R2: a `list` line outside the grammar (`cliListArgs`), `list --help` aside = exit 2,
`list`'s usage on stderr, stdout empty (its plan performs that outcome: `cliPlanComplete`). -/
def cliListUsage : Prop :=
  ∀ rest : List String,
    rest ≠ ["--help"] →
      Cli.listArgs ("list" :: rest) = none →
      (Cli.run ("list" :: rest)).exit = 2 ∧
        (Cli.run ("list" :: rest)).stdout = "" ∧
        (Cli.run ("list" :: rest)).stderr = Workflow.Report.listUsage

/-- U8 A3: a leading-`--project` `list` line outside the grammar, `--help` aside = exit 2,
`list`'s usage on stderr, stdout empty. -/
def cliListUsageLeading : Prop :=
  ∀ (d : String) (rest : List String),
    rest ≠ ["--help"] →
      Cli.listArgs ("--project" :: d :: "list" :: rest) = none →
      (Cli.run ("--project" :: d :: "list" :: rest)).exit = 2 ∧
        (Cli.run ("--project" :: d :: "list" :: rest)).stdout = "" ∧
        (Cli.run ("--project" :: d :: "list" :: rest)).stderr = Workflow.Report.listUsage

/-- U8 R2 + A3 + interface §1: `list`'s help (`list --help`, `help list`, a leading `--project
<dir>` before `list --help`) = exit 0, `list`'s usage on stdout, stderr empty. -/
def cliListHelp : Prop :=
  Cli.run ["list", "--help"] = ⟨Workflow.Report.listUsage, "", 0⟩ ∧
    Cli.run ["help", "list"] = ⟨Workflow.Report.listUsage, "", 0⟩ ∧
    ∀ d : String, Cli.run ["--project", d, "list", "--help"] = ⟨Workflow.Report.listUsage, "", 0⟩

/-- U12 A1 + U8 A3: a well-formed `scan` line = the grammar written apart (`ScanLine`: `scan` + its
tokens — at most one directory operand not starting with `-`, `--json` once, one command-local
`--project <dir>` — or a leading `--project <dir>` + `scan` + tokens without a second one). -/
def cliScanArgs : Prop :=
  ∀ (args : List String) (a : Workflow.Scan.Args),
    Cli.scanArgs args = some a ↔ FvdepAudit.Workflow.Scan.Spec.ScanLine args a

/-- U12 A1: a well-formed `fvdep scan` line runs the scan plan with T's default limits. -/
def cliScan : Prop :=
  ∀ (args : List String) (a : Workflow.Scan.Args),
    Cli.scanArgs args = some a → Cli.plan args = Workflow.Scan.plan {} a

/-- U12 A1: a `scan` line outside the grammar (`cliScanArgs`), `scan --help` aside = exit 2,
`scan`'s usage on stderr, stdout empty (its plan performs that outcome: `cliPlanComplete`). -/
def cliScanUsage : Prop :=
  ∀ rest : List String,
    rest ≠ ["--help"] →
      Cli.scanArgs ("scan" :: rest) = none →
      (Cli.run ("scan" :: rest)).exit = 2 ∧
        (Cli.run ("scan" :: rest)).stdout = "" ∧
        (Cli.run ("scan" :: rest)).stderr = Workflow.Scan.usage

/-- U12 A1 + U8 A3: a leading-`--project` `scan` line outside the grammar, `--help` aside = exit 2,
`scan`'s usage on stderr, stdout empty. -/
def cliScanUsageLeading : Prop :=
  ∀ (d : String) (rest : List String),
    rest ≠ ["--help"] →
      Cli.scanArgs ("--project" :: d :: "scan" :: rest) = none →
      (Cli.run ("--project" :: d :: "scan" :: rest)).exit = 2 ∧
        (Cli.run ("--project" :: d :: "scan" :: rest)).stdout = "" ∧
        (Cli.run ("--project" :: d :: "scan" :: rest)).stderr = Workflow.Scan.usage

/-- U12 A1 + interface §1: `scan`'s help (`scan --help`, `help scan`, a leading `--project <dir>`
before `scan --help`) = exit 0, `scan`'s usage on stdout, stderr empty. -/
def cliScanHelp : Prop :=
  Cli.run ["scan", "--help"] = ⟨Workflow.Scan.usage, "", 0⟩ ∧
    Cli.run ["help", "scan"] = ⟨Workflow.Scan.usage, "", 0⟩ ∧
    ∀ d : String, Cli.run ["--project", d, "scan", "--help"] = ⟨Workflow.Scan.usage, "", 0⟩

/-- U8 R3 + A3: a `show` line of the option/operand grammar = the grammar written apart (`ShowLine`:
`show` + one target operand + at most one command-local `--project <dir>` + `--json`, any order — or
a leading `--project <dir>` + `show` + its operand, without a second one); whether the operand has
an operation reference's or a profile target's syntax = R3's first stage (`Target.parse`, before any
read); whether the snapshot holds it = R3's lookup (`find`). -/
def cliShowArgs : Prop :=
  ∀ (args : List String) (a : Workflow.Report.TargetArgs),
    Cli.showArgs args = some a ↔ FvdepAudit.Workflow.Report.Spec.ShowLine args a

/-- U8 R3: a `fvdep show` line of the option/operand grammar (`cliShowArgs`: an accepted shape,
its operand's syntax still unread) runs the show plan with SHA-256 + T's default limits. -/
def cliShow : Prop :=
  ∀ (args : List String) (a : Workflow.Report.TargetArgs),
    Cli.showArgs args = some a → Cli.plan args = Workflow.Report.showPlan Cli.sha {} a

/-- U8 R3: a `show` line outside the grammar (`cliShowArgs`), `show --help` aside = exit 2,
`show`'s usage on stderr, stdout empty (its plan performs that outcome: `cliPlanComplete`). -/
def cliShowUsage : Prop :=
  ∀ rest : List String,
    rest ≠ ["--help"] →
      Cli.showArgs ("show" :: rest) = none →
      (Cli.run ("show" :: rest)).exit = 2 ∧
        (Cli.run ("show" :: rest)).stdout = "" ∧
        (Cli.run ("show" :: rest)).stderr = Workflow.Report.showUsage

/-- U8 A3: a leading-`--project` `show` line outside the grammar, `--help` aside = exit 2,
`show`'s usage on stderr, stdout empty. -/
def cliShowUsageLeading : Prop :=
  ∀ (d : String) (rest : List String),
    rest ≠ ["--help"] →
      Cli.showArgs ("--project" :: d :: "show" :: rest) = none →
      (Cli.run ("--project" :: d :: "show" :: rest)).exit = 2 ∧
        (Cli.run ("--project" :: d :: "show" :: rest)).stdout = "" ∧
        (Cli.run ("--project" :: d :: "show" :: rest)).stderr = Workflow.Report.showUsage

/-- U8 R3 + A3 + interface §1: `show`'s help (`show --help`, `help show`, a leading `--project
<dir>` before `show --help`) = exit 0, `show`'s usage on stdout, stderr empty. -/
def cliShowHelp : Prop :=
  Cli.run ["show", "--help"] = ⟨Workflow.Report.showUsage, "", 0⟩ ∧
    Cli.run ["help", "show"] = ⟨Workflow.Report.showUsage, "", 0⟩ ∧
    ∀ d : String, Cli.run ["--project", d, "show", "--help"] = ⟨Workflow.Report.showUsage, "", 0⟩

/-- U8 R4 + A3: a `brief` line of the option/operand grammar = the grammar written apart
(`BriefLine`: `brief` + one target operand + at most one command-local `--project <dir>`, either
order — or a leading `--project <dir>` + `brief` + its operand, without a second one); whether the
operand has a `ModuleRef`'s syntax = R4's first stage (before any read); whether the snapshot holds
it = R4's lookup (`find`). -/
def cliBriefArgs : Prop :=
  ∀ (args : List String) (a : Workflow.Report.TargetArgs),
    Cli.briefArgs args = some a ↔ FvdepAudit.Workflow.Report.Spec.BriefLine args a

/-- U8 R4: a `fvdep brief` line of the option/operand grammar (`cliBriefArgs`: an accepted shape,
its operand's syntax still unread) runs the brief plan with SHA-256 + T's default limits. -/
def cliBrief : Prop :=
  ∀ (args : List String) (a : Workflow.Report.TargetArgs),
    Cli.briefArgs args = some a → Cli.plan args = Workflow.Report.briefPlan Cli.sha {} a

/-- U8 R4: a `brief` line outside the grammar (`cliBriefArgs`), `brief --help` aside = exit 2,
`brief`'s usage on stderr, stdout empty (its plan performs that outcome: `cliPlanComplete`). -/
def cliBriefUsage : Prop :=
  ∀ rest : List String,
    rest ≠ ["--help"] →
      Cli.briefArgs ("brief" :: rest) = none →
      (Cli.run ("brief" :: rest)).exit = 2 ∧
        (Cli.run ("brief" :: rest)).stdout = "" ∧
        (Cli.run ("brief" :: rest)).stderr = Workflow.Report.briefUsage

/-- U8 A3: a leading-`--project` `brief` line outside the grammar, `--help` aside = exit 2,
`brief`'s usage on stderr, stdout empty. -/
def cliBriefUsageLeading : Prop :=
  ∀ (d : String) (rest : List String),
    rest ≠ ["--help"] →
      Cli.briefArgs ("--project" :: d :: "brief" :: rest) = none →
      (Cli.run ("--project" :: d :: "brief" :: rest)).exit = 2 ∧
        (Cli.run ("--project" :: d :: "brief" :: rest)).stdout = "" ∧
        (Cli.run ("--project" :: d :: "brief" :: rest)).stderr = Workflow.Report.briefUsage

/-- U8 R4 + A3 + interface §1: `brief`'s help (`brief --help`, `help brief`, a leading `--project
<dir>` before `brief --help`) = exit 0, `brief`'s usage on stdout, stderr empty. -/
def cliBriefHelp : Prop :=
  Cli.run ["brief", "--help"] = ⟨Workflow.Report.briefUsage, "", 0⟩ ∧
    Cli.run ["help", "brief"] = ⟨Workflow.Report.briefUsage, "", 0⟩ ∧
    ∀ d : String, Cli.run ["--project", d, "brief", "--help"] = ⟨Workflow.Report.briefUsage, "", 0⟩

/-- U2 X1: a finished plan performs nothing + yields its value. -/
def planPure : Prop :=
  ∀ {α : Type} (a : α) (evs : List (Eff × Response)) (r : Option α),
    Plan.Runs (.pure a) evs r ↔ evs = [] ∧ r = some a

/-- U2 X1: one step = interrupted before the effect, or the effect with a fitting response, then the
rest. -/
def planStep : Prop :=
  ∀ {α : Type} (e : Eff) (k : Response → Plan α) (evs : List (Eff × Response)) (r : Option α),
    Plan.Runs (.step e k) evs r ↔
      evs = [] ∧ r = none ∨
        ∃ resp rest, evs = (e, resp) :: rest ∧ Fits e resp ∧ Plan.Runs (k resp) rest r

/-- U2 X1: a completed run of `p >>= f` = a completed run of `p`, then of `f` on its value. -/
def planBindSome : Prop :=
  ∀ {α β : Type} (p : Plan α) (f : α → Plan β) (evs : List (Eff × Response)) (b : β),
    Plan.Runs (p.bind f) evs (some b) ↔
      ∃ evs₁ evs₂ a, evs = evs₁ ++ evs₂ ∧ Plan.Runs p evs₁ (some a) ∧ Plan.Runs (f a) evs₂ (some b)

/-- U2 X1: an interrupted run of `p >>= f` = an interrupted `p`, or a completed `p`, then an
interrupted `f`. -/
def planBindNone : Prop :=
  ∀ {α β : Type} (p : Plan α) (f : α → Plan β) (evs : List (Eff × Response)),
    Plan.Runs (p.bind f) evs none ↔
      Plan.Runs p evs none ∨
        ∃ evs₁ evs₂ a, evs = evs₁ ++ evs₂ ∧ Plan.Runs p evs₁ (some a) ∧ Plan.Runs (f a) evs₂ none

end FvdepLedger.Rows

namespace FvdepLedger.Rows.IdsClaims

open FvdepCore.Ids

/-- I1: printing then parsing gives the module id back. -/
def moduleIdRoundTrip : Prop := ∀ (m : ModuleId), ModuleId.parse (toString m) = some m

/-- I1: a parsed module id prints back to exactly the text. -/
def moduleIdCanonical : Prop :=
  ∀ {s : String} {m : ModuleId} (_h : ModuleId.parse s = some m), toString m = s

/-- I2: printing then parsing gives the version back. -/
def versionRoundTrip : Prop := ∀ (v : EntryVersion), EntryVersion.parse (toString v) = some v

/-- I2: a parsed version prints back to exactly the text. -/
def versionCanonical : Prop :=
  ∀ {s : String} {v : EntryVersion} (_h : EntryVersion.parse s = some v), toString v = s

/-- I2: the version order is total. -/
def versionTotal : Prop := ∀ (a b : EntryVersion), a.le b ∨ b.le a

/-- I2: the version order is antisymmetric. -/
def versionAntisymm : Prop := ∀ (a b : EntryVersion) (_h₁ : a.le b) (_h₂ : b.le a), a = b

/-- I2: the version order is transitive. -/
def versionTrans : Prop := ∀ (a b c : EntryVersion) (_h₁ : a.le b) (_h₂ : b.le c), a.le c

/-- I2: `compare` agrees with the order. -/
def versionCompare : Prop :=
  ∀ (a b : EntryVersion),
    (EntryVersion.cmp a b ≠ .gt ↔ a.le b) ∧ (EntryVersion.cmp a b = .eq ↔ a = b)

/-- I3: distinct entries never share a Lean module. -/
def leanModuleInjective : Prop :=
  ∀ {m m' : ModuleId} {v v' : EntryVersion} (_h : leanModule m v = leanModule m' v'),
    m = m' ∧ v = v'

/-- I4: printing then parsing gives the reference back. -/
def refRoundTrip : Prop := ∀ (r : ModuleRef), ModuleRef.parse (toString r) = some r

/-- I4: a parsed reference prints back to exactly the text. -/
def refCanonical : Prop :=
  ∀ {s : String} {r : ModuleRef} (_h : ModuleRef.parse s = some r), toString r = s

/-- I5: a one-component name is reserved by its spelling. -/
def reservedRoot : Prop :=
  ∀ (s : String),
    reserved (.str .anonymous s) =
      (["Init", "Std", "Lean", "Lake"].contains s || s.startsWith "Fvdep")

/-- I5: only the first component decides. -/
def reservedPrefix : Prop :=
  ∀ (p : Lean.Name) (s : String) (_hp : p ≠ .anonymous), reserved (.str p s) = reserved p

/-- I5: a numeric component after the first never decides either. -/
def reservedNum : Prop :=
  ∀ (p : Lean.Name) (k : Nat) (_hp : p ≠ .anonymous), reserved (.num p k) = reserved p

/-- I5: the empty name is never reserved. -/
def reservedAnonymous : Prop := reserved .anonymous = false

/-- I5: a numeric first component is never reserved. -/
def reservedNumRoot : Prop := ∀ (k : Nat), reserved (.num .anonymous k) = false

/-- I6: printing then parsing gives the commit back. -/
def commitRoundTrip : Prop := ∀ (c : Commit), Commit.parse (toString c) = some c

/-- I6: a parsed commit prints back to exactly the text. -/
def commitCanonical : Prop :=
  ∀ {s : String} {c : Commit} (_h : Commit.parse s = some c), toString c = s

end FvdepLedger.Rows.IdsClaims

namespace FvdepLedger.Rows.EvidenceClaims

open FvdepCore.Ids FvdepCore.Evidence

/-- E3: observations under another key never change a result. -/
def isolation : Prop :=
  ∀ (c : ChallengeKey) (os : List Observation),
    result c os = result c (os.filter fun o => o.key == c)

/-- E3: the result depends on the attributed observations alone (challenge key + export
bindings). -/
def attribution : Prop :=
  ∀ (c : ChallengeKey) (os : List Observation), result c (attributed c os) = result c os

/-- E3: an identical duplicate of an observation counts once. -/
def duplicates : Prop :=
  ∀ (c : ChallengeKey) (os : List Observation) (o : Observation) (_ho : o ∈ os),
    result c (os ++ [o]) = result c os

/-- E6: PROVEN ⇔ a proof request whose observations under its key hold every observation of a
passing proof (axioms inside the allowlist) + nothing else but identical duplicates,
observations bound to other exports + comparisons. -/
def provenIff : Prop :=
  ∀ (c : ChallengeKey) (os : List Observation),
    result c os = .verdict .proven [] ↔
      c.request.decl.kind = .proof ∧
        ∃ e1 e2 names,
          (∀ a ∈ names, a ∈ c.profile.allowedAxioms) ∧
            (∀ o ∈ passing e1 e2 names, o ∈ keyed c os) ∧
            ∀ o ∈ keyed c os, o ∈ passing e1 e2 names ∨ Elsewhere e1 e2 o

/-- E5 + E5a: the first attributed infrastructure observation's code beside the walk's negatives,
else PROVEN, NOT PROVEN with the failed phase's reasons, or `internal` for a missing phase or a
protocol violation (negatives kept); the walk obeys `Spec`. -/
def phaseRule : Prop :=
  ∀ (c : ChallengeKey) (os : List Observation) (_hk : c.request.decl.kind = .proof),
    ∃ w,
      Spec c.profile.allowedAxioms (attributedObs c os) w ∧
        (∀ code d rest,
          infras (attributedObs c os) = (code, d) :: rest →
            result c os = .infra ⟨infraCode code, d⟩ (negatives w)) ∧
        (infras (attributedObs c os) = [] →
          (w = .passed → result c os = .verdict .proven []) ∧
            (∀ rs, w = .failed rs → result c os = .verdict .notProven rs) ∧
            (∀ ph ns, w = .missing ph ns → ∃ d, result c os = .infra ⟨.internal, d⟩ ns) ∧
            ∀ d ns, w = .protocol d ns → result c os = .infra ⟨.internal, d⟩ ns)

/-- E4: a verdict names reasons ⇔ it is NOT PROVEN or MISMATCH. -/
def reasonsShape : Prop :=
  ∀ (c : ChallengeKey) (os : List Observation) (v : Verdict) (rs : List Reason)
    (_h : result c os = .verdict v rs), rs ≠ [] ↔ v = .notProven ∨ v = .mismatch

/-- E6: an attributed infrastructure observation ⇒ an infrastructure result. -/
def infraWins : Prop :=
  ∀ (c : ChallengeKey) (os : List Observation) (_h : infras (keyed c os) ≠ []),
    ∃ cause negs, result c os = .infra cause negs

/-- E5: kernel decline + reject keep their own codes. -/
def declineApart : Prop :=
  ∀ (k : Kernel) (st : KernelStatus),
    ((kernelReason k st).map (·.code) = some .kernelReject ↔ st = .reject) ∧
      ((kernelReason k st).map (·.code) = some .kernelDecline ↔ ∃ d, st = .decline d)

/-- E7: MATCHED ⇔ supported comparisons, all matched, no infrastructure failure. -/
def diffMatched : Prop :=
  ∀ (adapter : Option Digest) (ks : List Obs),
    diffResult adapter ks = .verdict .matched [] ↔
      infras ks = [] ∧
        supported (comparisons adapter ks) ≠ [] ∧
        (supported (comparisons adapter ks)).filterMap mismatchReason = []

/-- E7: MISMATCH ⇔ a supported comparison differs, no infrastructure failure. -/
def diffMismatch : Prop :=
  ∀ (adapter : Option Digest) (ks : List Obs),
    (∃ rs, diffResult adapter ks = .verdict .mismatch rs) ↔
      infras ks = [] ∧ (supported (comparisons adapter ks)).filterMap mismatchReason ≠ []

/-- E7: differential evidence is never PROVEN. -/
def diffNotProven : Prop :=
  ∀ (adapter : Option Digest) (ks : List Obs) (rs : List Reason),
    diffResult adapter ks ≠ .verdict .proven rs

/-- E7: an infrastructure observation ⇒ infrastructure with its code, the mismatches seen kept. -/
def diffInfra : Prop :=
  ∀ (adapter : Option Digest) (ks : List Obs) (code : Infra) (d : String)
    (rest : List (Infra × String)) (_h : infras ks = (code, d) :: rest),
    diffResult adapter ks =
      .infra ⟨infraCode code, d⟩ ((supported (comparisons adapter ks)).filterMap mismatchReason)

/-- E7: no supported comparison ⇒ infrastructure `adapter`. -/
def diffUnsupported : Prop :=
  ∀ (adapter : Option Digest) (ks : List Obs) (_h : infras ks = [])
    (_hs : supported (comparisons adapter ks) = []),
    diffResult adapter ks = .infra ⟨.adapter, "no supported comparison"⟩ []

/-- E7: a proof request never reads comparisons. -/
def proofIgnoresComparisons : Prop :=
  ∀ (allowed : List String) (a : Digest) (op i : String) (r : Comparison) (ks : List Obs),
    proofResult allowed (.compare a op i r :: ks) = proofResult allowed ks

end FvdepLedger.Rows.EvidenceClaims

namespace FvdepLedger.Rows.StatusClaims

open FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status

/-- P1: proof required ⇔ PROVEN + not retracted. -/
def meetsRequired : Prop :=
  ∀ (r : Result) (ret : Option Retraction),
    meets .required r ret = true ↔ (∃ rs, r = .verdict .proven rs) ∧ ret = none

/-- P1: development ⇔ PROVEN or MATCHED. -/
def meetsDevelopment : Prop :=
  ∀ (r : Result) (ret : Option Retraction),
    meets .development r ret = true ↔ ∃ rs, r = .verdict .proven rs ∨ r = .verdict .matched rs

/-- P2: exit 0 ⇔ every module 0. -/
def exitOk : Prop := ∀ (es : List Exit), commandExit es = .ok ↔ ∀ e ∈ es, e = .ok

/-- P2: exit 2 ⇔ some module 2. -/
def exitFailure : Prop := ∀ (es : List Exit), commandExit es = .failure ↔ .failure ∈ es

/-- P2: the exit codes 0, 1, 2. -/
def exitCodes : Prop := Exit.code .ok = 0 ∧ Exit.code .negative = 1 ∧ Exit.code .failure = 2

/-- P2: a module exits 2 ⇔ its result is infrastructure. -/
def moduleFailure : Prop :=
  ∀ (p : Policy) (r : Result) (ret : Option Retraction),
    moduleExit p r ret = .failure ↔ ∃ c ns, r = .infra c ns

/-- P2: a module exits 0 ⇔ its result meets the policy. -/
def moduleOk : Prop :=
  ∀ (p : Policy) (r : Result) (ret : Option Retraction),
    moduleExit p r ret = .ok ↔ meets p r ret = true

/-- P2 + P9: `check` exits 0 ⇔ every fresh result meets the policy. -/
def checkOk : Prop :=
  ∀ (p : Policy) (rs : List (Result × Option Retraction)),
    checkExit p rs = .ok ↔ ∀ x ∈ rs, meets p x.1 x.2 = true

/-- P2 + P9: `check` exits 2 ⇔ some fresh result is infrastructure. -/
def checkFailure : Prop :=
  ∀ (p : Policy) (rs : List (Result × Option Retraction)),
    checkExit p rs = .failure ↔ ∃ x ∈ rs, ∃ c ns, x.1 = .infra c ns

/-- P3: a proof receipt ⇔ a well-shaped proof request PROVEN with its exports. -/
def proofReceipt : Prop :=
  ∀ (c : Common) (r : Result) (ex : Option (Digest × Digest)) (c' : Common) (e1 e2 : Digest),
    receiptOf c r ex = some (.proof c' e1 e2) ↔
      shaped c.request = true ∧
        c.request.decl.kind = .proof ∧ (∃ rs, r = .verdict .proven rs) ∧ ex = some (e1, e2) ∧ c' = c

/-- P3: a differential receipt ⇔ a well-shaped differential request MATCHED. -/
def differentialReceipt : Prop :=
  ∀ (c : Common) (r : Result) (ex : Option (Digest × Digest)) (c' : Common),
    receiptOf c r ex = some (.differential c') ↔
      shaped c.request = true ∧
        c.request.decl.kind = .differential ∧ (∃ rs, r = .verdict .matched rs) ∧ c' = c

/-- P4: no change ⇔ same request, library + profile. -/
def noChanges : Prop :=
  ∀ (rc : Receipt) (i : Inputs),
    changes rc i = [] ↔
      rc.common.request = i.request ∧ rc.common.library = i.library ∧ rc.common.profile = i.profile

/-- P4: the changes = exactly the differing input fields, in report order. -/
def changesExact : Prop :=
  ∀ (rc : Receipt) (i : Inputs), changes rc i = inputFields.filter (inputDiffers rc i)

/-- P5: exactly the disagreements, each with its cause. -/
def agreementExact : Prop :=
  ∀ (mf : Manifest) (lk : Lock) (d : Disagreement),
    d ∈ agreement mf lk ↔
      d = .library ∧ lk.library ≠ mf.library ∨
        (∃ x ∈ mf.decls,
          entriesFor lk x.module = [] ∧ d = .missing x.module ∨
            2 ≤ (entriesFor lk x.module).length ∧ d = .duplicate x.module ∨
            ∃ rc,
              entriesFor lk x.module = [rc] ∧
                rc.common.request.decl ≠ x ∧ d = .declaration x.module) ∨
        ∃ rc ∈ lk.entries,
          (∀ x ∈ mf.decls, x.module ≠ rc.common.request.decl.module) ∧
            d = .extra rc.common.request.decl.module

/-- P8: a retraction = the first notice naming (id, version), its reason + replacement. -/
def retractionFirst : Prop :=
  ∀ (s : Snapshot) (m : ModuleId) (v : EntryVersion) (r : Retraction),
    retraction s m v = some r ↔
      ∃ pre n post,
        s.notices = pre ++ n :: post ∧
          (n.module = m ∧ n.version = v) ∧
          (∀ x ∈ pre, ¬(x.module = m ∧ x.version = v)) ∧ r = ⟨n.reason, n.replacement⟩

/-- P8: no notice names (id, version) ⇒ no retraction. -/
def retractionNone : Prop :=
  ∀ (s : Snapshot) (m : ModuleId) (v : EntryVersion),
    retraction s m v = none ↔ ∀ n ∈ s.notices, ¬(n.module = m ∧ n.version = v)

/-- P8: appending notices never removes a retraction. -/
def retractionMonotone : Prop :=
  ∀ (s : Snapshot) (more : List Notice) (m : ModuleId) (v : EntryVersion) (r : Retraction)
    (_h : retraction s m v = some r), retraction ⟨s.notices ++ more⟩ m v = some r

/-- P8: a listed (id, version) is retracted. -/
def retractionListed : Prop :=
  ∀ (s : Snapshot) (n : Notice) (_h : n ∈ s.notices), retraction s n.module n.version ≠ none

/-- P6: no status reason ⇔ delivered. -/
def deliveredReason : Prop :=
  ∀ (mf : Manifest) (lk : Lock) (s : Snapshot) (i : Inputs),
    statusReason mf lk s i = none ↔ Delivered mf lk s i

/-- P6: the status reason = the first that applies, with its payload. -/
def statusReasonOrder : Prop :=
  ∀ (mf : Manifest) (lk : Lock) (s : Snapshot) (i : Inputs) (r : StatusReason),
    statusReason mf lk s i = some r ↔
      agreement mf lk ≠ [] ∧ r = .disagree (agreement mf lk) ∨
        agreement mf lk = [] ∧
          ((entriesFor lk i.request.decl.module).head? = none ∧ r = .noEntry ∨
            ∃ rc,
              (entriesFor lk i.request.decl.module).head? = some rc ∧
                (rc.common.profile ≠ i.profile ∧ r = .olderProfile ∨
                  rc.common.profile = i.profile ∧
                    (changes rc i ≠ [] ∧ r = .stale (changes rc i) ∨
                      changes rc i = [] ∧
                        ((∃ c, rc = .differential c) ∧ r = .testEvidenceOnly ∨
                          ∃ c e1 e2 rt,
                            rc = .proof c e1 e2 ∧
                              retraction s i.request.decl.module i.request.decl.version = some rt ∧
                              r = .retracted rt))))

/-- P8: a retracted module is never delivered. -/
def retractedUndelivered : Prop :=
  ∀ (mf : Manifest) (lk : Lock) (s : Snapshot) (i : Inputs) (n : Notice) (_hn : n ∈ s.notices)
    (_hm : n.module = i.request.decl.module) (_hv : n.version = i.request.decl.version),
    ¬Delivered mf lk s i

/-- P7: `status` exit 0 under proof policy ⇔ the files agree + every module delivered. -/
def statusRequired : Prop :=
  ∀ (mf : Manifest) (lk : Lock) (s : Snapshot) (is : List Inputs),
    statusExit .required mf lk s is = .ok ↔ agreement mf lk = [] ∧ ∀ i ∈ is, Delivered mf lk s i

/-- P7: `status` exit 0 under development policy ⇔ the files agree + every module's receipt
current. -/
def statusDevelopment : Prop :=
  ∀ (mf : Manifest) (lk : Lock) (s : Snapshot) (is : List Inputs),
    statusExit .development mf lk s is = .ok ↔
      agreement mf lk = [] ∧
        ∀ i ∈ is, ∃ rc, (entriesFor lk i.request.decl.module).head? = some rc ∧ changes rc i = []

/-- P9: the lock is written ⇔ every module meets the policy. -/
def lockCommit : Prop :=
  ∀ (p : Policy) (rs : List (Result × Option Retraction)),
    lockDecision p rs = .commit ↔ ∀ x ∈ rs, meets p x.1 x.2 = true

/-- P9: a refusal exits 1 or 2. -/
def lockRefuse : Prop :=
  ∀ (p : Policy) (rs : List (Result × Option Retraction)) (e : Exit)
    (_h : lockDecision p rs = .refuse e), e = .negative ∨ e = .failure

/-- P9: a refusal ⇔ some module misses the policy; its exit = `check`'s. -/
def lockRefuseExact : Prop :=
  ∀ (p : Policy) (rs : List (Result × Option Retraction)) (e : Exit),
    lockDecision p rs = .refuse e ↔ (∃ x ∈ rs, meets p x.1 x.2 = false) ∧ e = checkExit p rs

/-- P9: a lock entry is current ⇔ no input, policy or export changed. -/
def lockCurrent : Prop :=
  ∀ (rc fresh : Receipt),
    lockState (some rc) fresh = .current ↔
      changes rc fresh.inputs = [] ∧
        rc.common.policy = fresh.common.policy ∧ rc.exports = fresh.exports

/-- P9: an out-of-date lock entry always names what changed. -/
def lockOutOfDate : Prop :=
  ∀ (rc fresh : Receipt) (cs : List Change),
    lockState (some rc) fresh = .outOfDate cs ↔ cs ≠ [] ∧ cs = lockChanges rc fresh

/-- P9: the lock changes = exactly the differing fields, in report order. -/
def lockChangesExact : Prop :=
  ∀ (rc fresh : Receipt), lockChanges rc fresh = lockFields.filter (lockDiffers rc fresh)

/-- X2: a completed commit replaced every file, in order. -/
def commitAll : Prop :=
  ∀ (fs : List (ProjectFile × ByteArray)) (evs : List (Eff × Response))
    (_h : Plan.Runs (commitFiles fs) evs (some none)),
    evs = fs.map fun x => (Eff.replace x.1 x.2, Response.replace (.ok ()))

/-- X2: a failed replace ends the writes. -/
def commitStops : Prop :=
  ∀ (fs : List (ProjectFile × ByteArray)) (evs : List (Eff × Response)) (f : ProjectFile)
    (e : String) (_h : Plan.Runs (commitFiles fs) evs (some (some (f, e)))),
    ∃ pre b,
      evs = pre ++ [(Eff.replace f b, Response.replace (.error e))] ∧
        ∀ x ∈ pre, x.2 = Response.replace (.ok ())

/-- X2: the commit performs its replaces alone, in order. -/
def commitOrder : Prop :=
  ∀ (fs : List (ProjectFile × ByteArray)) (evs : List (Eff × Response))
    (r : Option (Option (ProjectFile × String))) (_h : Plan.Runs (commitFiles fs) evs r),
    evs.map Prod.fst <+: fs.map fun x => Eff.replace x.1 x.2

end FvdepLedger.Rows.StatusClaims

namespace FvdepLedger.Rows.JsonClaims

open FvdepCore.Json

/-- J6: decoding returns exactly the outcome the byte grammar assigns (total + deterministic; errors
+ the duplicate-key site included). -/
def decodeExact : Prop :=
  ∀ (b : ByteArray) (r : Except DecodeError Value),
    decode b = r ↔ FvdepAudit.Json.Spec.Outcome b.data.toList r

/-- J1, J6: a successful decode returns a valid value. -/
def decodeValid : Prop :=
  ∀ (b : ByteArray) (v : Value), decode b = .ok v → FvdepAudit.Json.Spec.Valid v

/-- J6: the grammar is deterministic: a text denotes one value (members in text order). -/
def textUnique : Prop :=
  ∀ (bs : FvdepAudit.Json.Spec.Bytes) (v w : Value),
    FvdepAudit.Json.Spec.Text bs v → FvdepAudit.Json.Spec.Text bs w → v = w

/-- J6: the shipped printer emits exactly the reviewed canonical text. -/
def printExact : Prop := ∀ v : Value, (print v).data.toList = FvdepAudit.Json.Spec.canonical v

/-- J6: the canonical text of a valid value decodes, by the grammar, to that value. -/
def roundTrip : Prop :=
  ∀ v : Value,
    FvdepAudit.Json.Spec.Valid v →
      FvdepAudit.Json.Spec.Outcome (FvdepAudit.Json.Spec.canonical v) (.ok v)

/-- J6 corollary: shipped `print`, then shipped `decode`, returns a valid value unchanged. -/
def printDecode : Prop := ∀ v : Value, FvdepAudit.Json.Spec.Valid v → decode (print v) = .ok v

/-- J6 corollary: canonical text tells valid values apart. -/
def canonicalInjective : Prop :=
  ∀ v w : Value,
    FvdepAudit.Json.Spec.Valid v →
      FvdepAudit.Json.Spec.Valid w →
      FvdepAudit.Json.Spec.canonical v = FvdepAudit.Json.Spec.canonical w → v = w

/-- J5: `Value.object ms` = `ms` stably sorted by key: a permutation, keys ascending, members with
equal keys in their original order (children untouched). -/
def objectLaw : Prop :=
  ∀ ms : List (String × Value),
    ∃ ms',
      Value.object ms = .obj ms' ∧
        ms'.Perm ms ∧
        ms'.Pairwise (fun a b => a.1 ≤ b.1) ∧ ∀ k, ms'.filter (·.1 == k) = ms.filter (·.1 == k)

/-- J5: `get? key` = the value of the first member whose key equals `key`; `none` for an absent key
or a non-object. -/
def getLaw : Prop :=
  (∀ (ms : List (String × Value)) (k : String) (w : Value),
      (Value.obj ms).get? k = some w ↔
        ∃ pre post, ms = pre ++ (k, w) :: post ∧ ∀ p ∈ pre, p.1 ≠ k) ∧
    (∀ (ms : List (String × Value)) (k : String),
      (Value.obj ms).get? k = none ↔ ∀ p ∈ ms, p.1 ≠ k) ∧
    ∀ (v : Value) (k : String), (∀ ms, v ≠ .obj ms) → v.get? k = none

/-- J5: each projection returns exactly its constructor's payload, `none` for the rest. -/
def asLaws : Prop :=
  (∀ v b, Value.asBool? v = some b ↔ v = .bool b) ∧
    (∀ v n, Value.asInt? v = some n ↔ v = .int n) ∧
    (∀ v s, Value.asStr? v = some s ↔ v = .str s) ∧
    (∀ v xs, Value.asArr? v = some xs ↔ v = .arr xs) ∧
    ∀ v ms, Value.asObj? v = some ms ↔ v = .obj ms

end FvdepLedger.Rows.JsonClaims

namespace FvdepLedger.Rows.DocClaims

open FvdepCore.Json FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Doc
  FvdepAudit.Doc.Spec

/-- D7: a receipt's JSON is exactly its D3 layout (`evidence` = the receipt constructor's kind). -/
def receiptEncodeExact : Prop := ∀ (r : Receipt), r.toJson = receiptLayout r

/-- D7: on a J1-valid value the D5 walk finds no violation exactly when the value is the layout of a
well-formed receipt. -/
def receiptSchemaExact : Prop :=
  ∀ (v : Value) (_hv : FvdepAudit.Json.Spec.Valid v),
    firstViolation receiptTy v = none ↔ ∃ r, ReceiptWF r ∧ v = receiptLayout r

/-- D7: a well-formed receipt's JSON is a J1-valid value. -/
def receiptValid : Prop := ∀ (r : Receipt) (_h : ReceiptWF r), FvdepAudit.Json.Spec.Valid r.toJson

/-- D8: `Receipt.wellFormed` decides D2 + D3 well-formedness. -/
def receiptCheck : Prop := ∀ (r : Receipt), r.wellFormed = true ↔ ReceiptWF r

/-- D5 + D8: each receipt field's general type (what `wrong_type` is judged against) in the shared
schema data = interface §6 + D3's, written apart. -/
def receiptKindsExact : Prop := kindTable "" [] receiptTy = receiptKinds

end FvdepLedger.Rows.DocClaims

namespace FvdepLedger.Rows.DocClaims

open FvdepCore.Json FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Doc
  FvdepAudit.Doc.Spec

/-- D7: a lock's JSON is exactly its D4 layout. -/
def lockEncodeExact : Prop := ∀ (l : Lock), l.toJson = lockLayout l

/-- D7: on a J1-valid value the D5 walk finds no violation exactly when the value is the layout of a
well-formed lock. -/
def lockSchemaExact : Prop :=
  ∀ (v : Value) (_hv : FvdepAudit.Json.Spec.Valid v),
    firstViolation lockTy v = none ↔ ∃ l, LockWF l ∧ v = lockLayout l

/-- D7: on a J1-valid value, `Lock.ofJson` accepts exactly the layouts of well-formed locks,
returning that lock. -/
def lockDecodeOk : Prop :=
  ∀ (v : Value) (_hv : FvdepAudit.Json.Spec.Valid v) (l : Lock),
    Lock.ofJson v = .ok l ↔ LockWF l ∧ v = lockLayout l

/-- D7: `Lock.ofJson` refuses with exactly the walk's first violation, on every value. -/
def lockDecodeError : Prop :=
  ∀ (v : Value) (e : DocError), Lock.ofJson v = .error e ↔ firstViolation lockTy v = some e

/-- D7: a well-formed lock's JSON is a J1-valid value. -/
def lockValid : Prop := ∀ (l : Lock) (_h : LockWF l), FvdepAudit.Json.Spec.Valid l.toJson

/-- D8: `Lock.wellFormed` decides D2 + D4 well-formedness (receipts + strictly ascending module
ids). -/
def lockCheck : Prop := ∀ (l : Lock), l.wellFormed = true ↔ LockWF l

/-- D5 + D8: each lock field's general type in the shared schema data = interface §6 + D4's,
written apart. -/
def lockKindsExact : Prop := kindTable "" [] lockTy = lockKinds

/-- D7 LockBytes: a well-formed lock's canonical bytes decode back to it. -/
def lockBytesEncode : Prop := ∀ (l : Lock) (_h : LockWF l), decodeLock (encodeLock l) = .ok l

/-- D7 LockBytes: bytes `decodeLock` accepts decode (J3) to the layout of the well-formed lock it
returns. -/
def lockBytesOk : Prop :=
  ∀ (b : ByteArray) (l : Lock) (_h : decodeLock b = .ok l),
    LockWF l ∧ ∃ v, decode b = .ok v ∧ v = lockLayout l

/-- D7 LockBytes: `decodeLock` refuses with J3's text error first, else the walk's first violation.
-/
def lockBytesError : Prop :=
  ∀ (b : ByteArray) (e : LockError),
    decodeLock b = .error e ↔
      (∃ j, decode b = .error j ∧ e = .text j) ∨
        ∃ v d, decode b = .ok v ∧ firstViolation lockTy v = some d ∧ e = .doc d

/-- D7: `Lock.normalize` keeps the library + the receipts (a permutation), orders module ids
nondecreasingly, keeps equal ids in input order (each id's receipts = the same sequence). -/
def normalizePreserves : Prop :=
  ∀ (l : Lock),
    l.normalize.library = l.library ∧
      l.normalize.entries.Perm l.entries ∧
      (l.normalize.entries.map idOf).Pairwise (· ≤ ·) ∧
      ∀ k,
        l.normalize.entries.filter (fun r => idOf r == k) = l.entries.filter (fun r => idOf r == k)

/-- D7: normalizing well-formed receipts with distinct module ids gives a well-formed lock. -/
def normalizeSorted : Prop :=
  ∀ (l : Lock) (_hd : (l.entries.map idOf).Nodup) (_hw : ∀ r ∈ l.entries, ReceiptWF r),
    LockWF l.normalize

end FvdepLedger.Rows.DocClaims

namespace FvdepLedger.Rows.DocClaims

open FvdepCore.Ids FvdepCore.Status FvdepCore.Doc FvdepAudit.Doc.Spec FvdepAudit.Json.Spec

/-- D7: the envelope's JSON is exactly its D6 layout (the result members verbatim; diagnostics
clipped). -/
def envelopeEncodeExact : Prop := ∀ (e : Envelope), e.toJson = envelopeLayout e

/-- D8: `Envelope.wellFormed` decides D6 well-formedness. -/
def envelopeCheck : Prop := ∀ (e : Envelope), e.wellFormed = true ↔ EnvelopeWF e

/-- D7: a well-formed envelope's JSON is a J1-valid value. -/
def envelopeValid : Prop := ∀ (e : Envelope) (_h : EnvelopeWF e), Valid e.toJson

end FvdepLedger.Rows.DocClaims

namespace FvdepLedger.Rows.DocClaims

open FvdepCore.Doc FvdepAudit.Doc.Spec

/-- D7: `clip` keeps a text within 65,536 bytes, else its longest scalar-boundary prefix within
65,520 bytes followed by ` [truncated]`. -/
def clipExact : Prop := ∀ (s : String), clip s = clipSpec s

/-- D7: every clipped text fits 65,536 UTF-8 bytes. -/
def clipBound : Prop := ∀ (s : String), (clip s).utf8ByteSize ≤ 65536

end FvdepLedger.Rows.DocClaims

namespace FvdepLedger.Rows.HashClaims

open FvdepCore.Hash FvdepAudit.Hash.Spec

/-- H4: `hex` = each byte's two lowercase hex digits, high nibble first. -/
def hexExact : Prop := ∀ (b : ByteArray), hex b = hexSpec b

/-- H4: `frame`'s bytes = H2's layout. -/
def frameLayout : Prop :=
  ∀ (t : String) (fs : List (String × ByteArray)), (frame t fs).data.toList = frameSpec t fs

/-- H4: inside H2's domain, `unframe` returns the tag + the files in path order. -/
def frameDecode : Prop :=
  ∀ (t : String) (fs : List (String × ByteArray)) (_h : FrameDomain t fs),
    unframe (frame t fs) = some (t, byPath fs)

/-- H4: inside H2's domain, equal frames have equal tags + the same files (in any order). -/
def frameInjective : Prop :=
  ∀ (t : String) (fs : List (String × ByteArray)) (t' : String) (fs' : List (String × ByteArray))
    (_h : FrameDomain t fs) (_h' : FrameDomain t' fs') (_he : frame t fs = frame t' fs'),
    t = t' ∧ fs.Perm fs'

/-- H4: `unframe` accepts exactly frames: a decoded tag + files lie in H2's domain, their paths
strictly ascend, and they frame back to the input bytes. -/
def unframeExact : Prop :=
  ∀ (b : ByteArray) (t : String) (fs : List (String × ByteArray)) (_h : unframe b = some (t, fs)),
    FrameDomain t fs ∧ (fs.map (·.1)).Pairwise (· < ·) ∧ frame t fs = b

/-- S3: a stream's byte count saturates at 2^64 − 1 on its way to the C limit check (never wraps).
-/
def saturateLaw : Prop :=
  ∀ (n : Nat), (FvdepIO.Hash.Sha256.saturate n).toNat = min n (UInt64.size - 1)

end FvdepLedger.Rows.HashClaims

namespace FvdepLedger.Rows.ManifestClaims

open FvdepCore.Manifest FvdepAudit.Manifest.Spec

/-- T5 `Utf8Offset`: `none` exactly on valid UTF-8, else the length of the longest valid prefix. -/
def utf8Offset : Prop :=
  ∀ (b : ByteArray),
    (utf8ErrorOffset b = none ↔ ValidUtf8 b) ∧
      ∀ k,
        utf8ErrorOffset b = some k ↔
          ¬ValidUtf8 b ∧
            ValidUtf8 (b.extract 0 k) ∧ ∀ j, k < j → j ≤ b.size → ¬ValidUtf8 (b.extract 0 j)

/-- T5 `TextStage`: size first, then a BOM, then the first UTF-8 offset, else the text whose bytes
are the input. -/
def textStageExact : Prop := ∀ (b : ByteArray), TextSpec b (textStage b)

end FvdepLedger.Rows.ManifestClaims

namespace FvdepLedger.Rows.ManifestClaims

open Lean FvdepCore.Manifest FvdepIO.Toml FvdepAudit.Manifest.Spec

/-- T5 `OfLakeExact`: `ofLake` rebuilds Lake's table exactly when every key is one string component
(else it names a key of another shape), + always answers one of the two. -/
def ofLakeExact : Prop :=
  ∀ (d : Lake.Toml.Table),
    (∀ t, ofLake d = .ok t ↔ ∃ ms, t = .tbl ms ∧ LakeMembers d.items.toList ms) ∧
      (∀ n, ofLake d = .error n → BadKey d n) ∧ ((∀ n, ¬BadKey d n) → ∃ t, ofLake d = .ok t)

end FvdepLedger.Rows.ManifestClaims

namespace FvdepLedger.Rows.ManifestClaims

open FvdepCore.Manifest FvdepAudit.Manifest.Spec

/-- T5 `ValidateExact`: `validate` accepts exactly the trees that spell a well-formed manifest,
returning it. -/
def validateOk : Prop := ∀ (t : Tree) (m : ManifestFile), validate t = .ok m ↔ ManifestSpec t m

/-- T5 `ValidateExact`: `validate` refuses with exactly the first of T3 + D5's ordered
violations. -/
def validateError : Prop :=
  ∀ (t : Tree) (e : ManifestError),
    validate t = .error e ↔ FvdepAudit.Manifest.Spec.firstViolation t = some e

/-- T5 `ValidateWellFormed`: every manifest `validate` returns is well formed. -/
def validateWellFormed : Prop :=
  ∀ (t : Tree) (m : ManifestFile) (_h : validate t = .ok m), WellFormed m

/-- T5 `TreeRoundTrip`: the tree a well-formed manifest prints to validates back to it. -/
def treeRoundTrip : Prop := ∀ (m : ManifestFile) (_hw : WellFormed m), validate (toTree m) = .ok m

/-- T5 `PrintExact`: the printer's bytes = T4's canonical layout. -/
def printExact : Prop :=
  ∀ (m : ManifestFile) (_hw : WellFormed m), (printManifest m).data.toList = canonicalManifest m

/-- T5 `PrintDenotes`: the printer's bytes are a document of T4's TOML 1.0 subset denoting
`toTree m`. -/
def printDenotes : Prop :=
  ∀ (m : ManifestFile) (_hw : WellFormed m), TomlText (printManifest m).data.toList (toTree m)

end FvdepLedger.Rows.ManifestClaims

namespace FvdepLedger.Rows.SysClaims

open FvdepIO.Sys FvdepIO.Sys.Model FvdepIO.Sys.Policy FvdepAudit.Sys.Spec

/-- F4 `NoFalseSuccess` + `ErrorExact` + `RetryBounded` (create): the result is exactly the one the
protocol relation `Create` assigns to the calls (ok + error alike). -/
def createExact : Prop :=
  ∀ (path : Path) (mode : Mode) (script : Script) (r : Except SysError Nat),
    ((create scripted path mode).run script).result = r ↔
      Create path mode ((create scripted path mode).run script).events r

/-- F4 `NoFalseSuccess` + `ErrorExact` + `RetryBounded` (writer calls): the result is exactly the
one `WriterOperation` assigns to the calls. -/
def writerExact : Prop :=
  ∀ (owned : WriterState) (action : WriterAction) (script : Script)
    (_hc : Consistent ((writer scripted owned action).run script).events) (r : Except SysError Nat),
    ((writer scripted owned action).run script).result = r ↔
      WriterOperation owned action ((writer scripted owned action).run script).events r

/-- F4 `NoFalseSuccess` + `ErrorExact` + `RetryBounded` (`syncDir`): the result is exactly the one
`Directory` assigns to the calls. -/
def directoryExact : Prop :=
  ∀ (path : Path) (script : Script) (r : Except SysError Nat),
    ((directory scripted path).run script).result = r ↔
      Directory path ((directory scripted path).run script).events r

/-- F4 `NoFalseSuccess`: a successful write's calls acknowledge exactly its bytes. -/
def writeAcknowledged : Prop :=
  ∀ (owned : WriterState) (size : Nat) (script : Script) (n : Nat)
    (_hc : Consistent ((writer scripted owned (.write size)).run script).events)
    (_ok : ((writer scripted owned (.write size)).run script).result = .ok n),
    acknowledged ((writer scripted owned (.write size)).run script).events = size

/-- F4 `RetryBounded`: one F3 step = at most `budget + 1` calls of one request; with 64 retries the
65th EINTR ends it as `retryExhausted`. -/
def retryBounded : Prop :=
  (∀ (request : Request) (budget : Nat) (events : Trace) (result : Except Cause Nat),
      Retry request budget events result → events.length ≤ budget + 1) ∧
    (∀ request : Request,
      Retry request 64 (List.replicate 65 ⟨request, .error 4⟩) (.error .retryExhausted)) ∧
    ∀ (request : Request) (budget : Nat) (events : Trace) (result : Except Cause Nat),
      Retry request budget events result → ∀ e ∈ events, e.request = request

/-- F4 `CloseOnce`: a writer's calls (the finalizer included) attempt close at most once, never on a
closed writer. -/
def closeOnceActions : Prop :=
  ∀ (owned : WriterState) (steps : List WriterAction) (script : Script)
    (_hc : Consistent ((actions scripted owned steps).run script).events),
    closeCount ((actions scripted owned steps).run script).events ≤ if owned.closed then 0 else 1

/-- F4 `CloseOnce`: `syncDir` attempts close at most once, exactly once after its open succeeded. -/
def closeOnceDirectory : Prop :=
  ∀ (path : Path) (script : Script),
    closeCount ((directory scripted path).run script).events ≤ 1 ∧
      ((∃ e ∈ ((directory scripted path).run script).events,
          ∃ fd, e.request = .openDir path ∧ e.response = .ok fd) →
        closeCount ((directory scripted path).run script).events = 1)

/-- F4 `SameDescription`: a writer call uses only the writer's descriptor (write chunks ≤ 2^30
bytes); a closed writer issues no call. -/
def sameDescription : Prop :=
  ∀ (owned : WriterState) (action : WriterAction) (script : Script)
    (_hc : Consistent ((writer scripted owned action).run script).events),
    writerOnly owned.fd ((writer scripted owned action).run script).events ∧
      (owned.closed = true → ((writer scripted owned action).run script).events = [])

/-- F4 `ReplaceExact`: `replace`'s calls + result follow F2's protocol written apart (`Replace`:
temp walk, all bytes, fsync, one close, one rename step, `syncDir`, cleanup order + causes,
`durability`), which fixes the result from the calls. -/
def replaceExact : Prop :=
  ∀ (dir : Path) (name : Name) (pid size : Nat) (script : Script) (r : Except SysError Unit)
    (_hc : Consistent ((replace scripted dir name pid size).run script).events),
    ((replace scripted dir name pid size).run script).result = r ↔
      Replace dir name pid size ((replace scripted dir name pid size).run script).events r

/-- F4 `ReplaceOldOrNew` over the directory model: after a complete run the target holds its old
state or the new bytes (new on success + on a `durability` failure, old when no rename was
attempted); the same at every interruption (the call in flight taking effect or not), absent +
present targets alike. -/
def replaceOldOrNew : Prop :=
  ∀ (dir : Path) (name : Name) (pid : Nat) (payload : List UInt8) (script : Script) (s₀ : DirState)
    (run : Recorded (Except SysError Unit))
    (_hrun : run = (replace scripted dir name pid payload.length).run script)
    (_hc : Consistent run.events),
    (∀ s,
        Steps payload s₀ run.events s →
          OldOrNew payload s₀ s (targetText dir name) ∧
            (run.result = .ok () → s.files (targetText dir name) = some payload) ∧
            (∀ e,
              run.result = .error e →
                e.durability = true → s.files (targetText dir name) = some payload) ∧
            (NoRename run.events →
              s.files (targetText dir name) = s₀.files (targetText dir name))) ∧
      ∀ done x rest s₁ s,
        run.events = done ++ x :: rest →
          Steps payload s₀ done s₁ →
          InFlight payload s₁ x.request s →
          OldOrNew payload s₀ s (targetText dir name) ∧
            (NoRename (done ++ [x]) →
              s.files (targetText dir name) = s₀.files (targetText dir name))

/-- F4: `ReplaceOldOrNew`'s bridge to U2 X4's `Holds` for a present target: a complete success =
`Holds`' `ok` step, a failure or an interruption (any message) = `keep` or `land`. -/
def replaceHolds : Prop :=
  ∀ (dir : Path) (name : Name) (pid : Nat) (payload old : List UInt8) (script : Script)
    (s₀ : DirState) (f : FvdepCore.ProjectFile) (run : Recorded (Except SysError Unit))
    (_hrun : run = (replace scripted dir name pid payload.length).run script)
    (_hc : Consistent run.events) (_hold : s₀.files (targetText dir name) = some old),
    (∀ s,
        Steps payload s₀ run.events s →
          ∃ c,
            s.files (targetText dir name) = some c ∧
              (run.result = .ok () →
                FvdepCore.Status.Holds f (bytesOf old)
                  [(.replace f (bytesOf payload), .replace (.ok ()))] (bytesOf c)) ∧
              ∀ e msg,
                run.result = .error e →
                  FvdepCore.Status.Holds f (bytesOf old)
                    [(.replace f (bytesOf payload), .replace (.error msg))] (bytesOf c)) ∧
      ∀ done x rest s₁ s msg,
        run.events = done ++ x :: rest →
          Steps payload s₀ done s₁ →
          InFlight payload s₁ x.request s →
          ∃ c,
            s.files (targetText dir name) = some c ∧
              FvdepCore.Status.Holds f (bytesOf old)
                [(.replace f (bytesOf payload), .replace (.error msg))] (bytesOf c)

/-- F4's model step, policy half: a scripted `replace` reads its answers in order (`Causal`: its
record lists the script's answers in order, the answers it consumed fix its run, and its call k +
whether it is issued depend on answers 0…k−1 alone). -/
def replaceCausal : Prop :=
  ∀ (dir : Path) (name : Name) (pid size : Nat), Causal (replace scripted dir name pid size)

/-- F2 `readFile`: the calls + result follow the protocol written apart (`ReadFile`: ENOENT =
absent, reads of ≤ 2^20 bytes until 0, the caller's byte cap, one close, the close's failure as
primary or secondary cause), which fixes the result from the calls. -/
def readExact : Prop :=
  ∀ (path : Path) (cap : Nat) (script : Script) (r : Except SysError (Option Nat))
    (_hc : Consistent ((readFile scripted path cap).run script).events),
    ((readFile scripted path cap).run script).result = r ↔
      ReadFile path cap ((readFile scripted path cap).run script).events r

/-- F4 `LockExact`: `act` runs exactly when the lock file's open + `flock` succeed, once, on the
answers that follow; its result is returned; the description is closed on every exit after its open;
a refusal (EWOULDBLOCK = `busy`) or an open failure runs nothing. -/
def lockExact : Prop :=
  ∀ {α : Type} (dir : Path) (act : ScriptIO α) (script : Script) (r : Except SysError α),
    ((withLock scripted dir act).run script).result = r ↔
      Lock dir act script ((withLock scripted dir act).run script).events r

/-- U9 O2 `LockAtExact`: `withLockAt` = `LockExact`'s protocol on any lock file — `act` runs
exactly when the file's open + `flock` succeed, once, on the answers that follow; its result is
returned; the description is closed on every exit after its open; a refusal (EWOULDBLOCK = `busy`)
or an open failure runs nothing. -/
def lockAtExact : Prop :=
  ∀ {α : Type} (path : Path) (act : ScriptIO α) (script : Script) (r : Except SysError α),
    ((withLockAt scripted path act).run script).result = r ↔
      LockAt path.toString act script ((withLockAt scripted path act).run script).events r

/-- U9 O2 (1) `RemoveExact`: `remove dir name` = its unlink (ENOENT = nothing removed, no sync;
another failure = that error), then the directory's sync (`Directory`; its failure = the error
with `durability`). -/
def removeExact : Prop :=
  ∀ (dir : Path) (name : Name) (script : Script) (r : Except SysError Bool),
    ((Policy.remove scripted dir name).run script).result = r ↔
      Remove dir name ((Policy.remove scripted dir name).run script).events r

/-- F4 `ReplaceSingleTouch`: one rename step is the only call naming the target (none when the run
stops before it); every write, the data fsync + the temp's close use the descriptor the temp's
create returned; nothing after the rename writes. -/
def replaceSingleTouch : Prop :=
  ∀ (dir : Path) (name : Name) (pid size : Nat) (script : Script)
    (_hc : Consistent ((replace scripted dir name pid size).run script).events),
    (∀ e ∈ ((replace scripted dir name pid size).run script).events,
        ¬Names (targetText dir name) e.request) ∨
      ∃ (walk data renames rest : Trace) (temp target : Path) (mode : Mode) (fd : Nat) (renamed :
        Except Cause Nat),
        ((replace scripted dir name pid size).run script).events =
            walk ++ ⟨.create temp mode, .ok fd⟩ :: data ++ renames ++ rest ∧
          target.toString = targetText dir name ∧
          Retry (.rename temp target) 64 renames renamed ∧
          writerOnly fd data ∧
          (∀ e ∈ rest, ∀ g o c, e.request ≠ .write g o c) ∧
          ∀ e ∈ walk ++ ⟨.create temp mode, .ok fd⟩ :: data ++ rest,
            ¬Names (targetText dir name) e.request

/-- F2: attempt `n`'s temp = `<dir>/.<name>.tmp-<pid>-<n>` (the text the protocol claims name). -/
def tempPathText : Prop :=
  ∀ (dir : Path) (name : Name) (pid n : Nat),
    (tempPath dir name pid n).toString = tempText dir name pid n

/-- F2: the target = `<dir>/<name>`. -/
def atText : Prop := ∀ (dir : Path) (name : Name), (dir.at name).toString = targetText dir name

/-- F2: the writer lock = `<dir>/.fvdep-writer.lock`. -/
def lockPathText : Prop := ∀ (dir : Path), (lockPath dir).toString = lockText dir

end FvdepLedger.Rows.SysClaims

namespace FvdepLedger.Rows.ProtocolClaims

open FvdepCore.Json FvdepCore.Protocol FvdepAudit.Protocol.Spec

/-- U4 B2: each value encodes to its §8 wire layout, written apart. -/
def valLayout : Prop := ∀ (x : Val), encodeVal x = valSpec x

/-- U4 B2: decoding at a type returns exactly the value of that type whose layout it is; every
other value is refused. -/
def valExact : Prop :=
  ∀ (t : Ty) (v : Value) (x : Val), decodeVal t v = some x ↔ x.ty = t ∧ valSpec x = v

/-- U4 B4: a value whose wire strings fit J1's bound encodes to a J1-valid value (integers, depth
+ key order hold by construction). -/
def valValid : Prop :=
  ∀ x : Val,
    FvdepAudit.Json.Spec.stringsFit (valSpec x) = true → FvdepAudit.Json.Spec.Valid (encodeVal x)

/-- U4 B3: a request line decodes to arguments exactly when J decodes it to the request object
of the target's op whose arguments are their layouts, in order, typed by the signature. -/
def requestExact : Prop :=
  ∀ (sig : Sig) (b : ByteArray) (xs : List Val),
    decodeRequest sig b = .ok xs ↔
      decode b = .ok (requestLayout sig.op (xs.map valSpec)) ∧ xs.map Val.ty = sig.args

/-- U4 B3: a reply line = the canonical text of its reply object (written apart) + LF. -/
def replyExact : Prop :=
  ∀ r : Reply, encodeReply r = (FvdepCore.Json.print (replyLayout r)).push 0x0A

end FvdepLedger.Rows.ProtocolClaims

namespace FvdepLedger.Rows.ProtocolClaims

open FvdepCore.Protocol FvdepAudit.Protocol.Spec

/-- U4 B3: the request lines = the LF-separated segments, a final empty segment dropped (EOF adds
no line). -/
def linesExact : Prop := ∀ (b : ByteArray), (lines b).map (·.data.toList) = linesSpec b.data.toList

/-- U4 B1: `sigOf` = the type table over `Expr` shapes, written apart. -/
def sigExact : Prop :=
  ∀ (e : Lean.Expr) (ts : List Ty) (r : RTy), sigOf e = some (ts, r) ↔ SigIs e ts r

end FvdepLedger.Rows.ProtocolClaims

namespace FvdepLedger.Rows.IndexClaims

open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc FvdepCore.Index FvdepAudit.Doc.Spec
  FvdepAudit.Index.Spec

/-- U4 C6: an index's JSON is exactly its layout, written apart. -/
def indexEncodeExact : Prop := ∀ (i : IndexFile), i.toJson = indexLayout i

/-- U10 I4: the schema selector = `SchemaTwo` (written apart): schema 2 exactly for a root object
whose `schema` member is the integer 2, schema 1's discriminator for every other value. -/
def indexSelectorExact : Prop :=
  ∀ (v : Value), (SchemaTwo v → indexTyOf v = indexTy2) ∧ (¬SchemaTwo v → indexTyOf v = indexTy)

/-- U4 C6 + C8 (U10 I4: under the schema the value's `schema` member selects): on a value whose
objects hold their keys in ascending order (J1's member order: every value J's decoder returns) the
D5 walk finds no violation exactly when the value is the layout of an index whose every node is well
formed. -/
def indexSchemaExact : Prop :=
  ∀ (v : Value) (_hk : FvdepAudit.Json.Spec.keysAscend v = true),
    firstViolation (indexTyOf v) v = none ↔ ∃ i, IndexNodeWF i ∧ v = indexLayout i

/-- U4 C6: on a value whose objects hold their keys in ascending order, `IndexFile.ofJson` accepts
exactly the layouts of well-formed indexes (nodes + relational clauses), returning that index. -/
def indexDecodeOk : Prop :=
  ∀ (v : Value) (_hk : FvdepAudit.Json.Spec.keysAscend v = true) (i : IndexFile),
    IndexFile.ofJson v = .ok i ↔ IndexWF i ∧ v = indexLayout i

/-- U4 C6 (U10 I3 + I4): on a value whose objects hold their keys in ascending order,
`IndexFile.ofJson` refuses with the walk's first violation (under the selected schema), else the
first relational violation (notices, profile rows, removed records, in order). -/
def indexDecodeError : Prop :=
  ∀ (v : Value) (_hk : FvdepAudit.Json.Spec.keysAscend v = true) (e : DocError),
    IndexFile.ofJson v = .error e ↔
      firstViolation (indexTyOf v) v = some e ∨
        ∃ i,
          IndexNodeWF i ∧
            firstViolation (indexTyOf v) v = none ∧
            v = indexLayout i ∧ (relationViolations i).head? = some e

/-- U4 C6 (U11 close): on every value, a violation the D5 walk finds under the selected schema =
`IndexFile.ofJson`'s refusal (no premise: the walk runs before any relational clause). -/
def indexDecodeWalk : Prop :=
  ∀ (v : Value) (e : DocError),
    firstViolation (indexTyOf v) v = some e → IndexFile.ofJson v = .error e

/-- U4 C6: a well-formed index's JSON is a J1-valid value. -/
def indexValid : Prop := ∀ (i : IndexFile) (_h : IndexWF i), FvdepAudit.Json.Spec.Valid i.toJson

/-- U4 C6: `IndexFile.wellFormed` decides `IndexWellFormed`. -/
def indexCheck : Prop := ∀ (i : IndexFile), i.wellFormed = true ↔ IndexWF i

/-- U4 C6 + C8 (U10 I3): each index field's general type in the schema data of both schemas = C6's
+ I3's, written apart. -/
def indexKindsExact : Prop :=
  kindTable "" [] indexTy = indexKinds ∧ kindTable "" [] indexTy2 = indexKinds2

/-- U4 C6 + U10 I4: `encodeIndex` refuses an index outside its schema (1 without profiles, 2 with),
else returns its canonical text + LF. -/
def indexEncodeBytes : Prop :=
  ∀ (i : IndexFile) (b : ByteArray),
    encodeIndex i = .ok b ↔ IndexWF i ∧ b = (print (indexLayout i)).push 0x0A

/-- U4 C6 + C9: `encodeIndex` refuses with the first violation of the index's layout: the walk's
(under its schema), else the first relational one. -/
def indexEncodeError : Prop :=
  ∀ (i : IndexFile) (e : DocError),
    encodeIndex i = .error e ↔
      firstViolation (indexTyOf (indexLayout i)) (indexLayout i) = some e ∨
        firstViolation (indexTyOf (indexLayout i)) (indexLayout i) = none ∧
          (relationViolations i).head? = some e

/-- U4 C8 `IndexBytes`: a well-formed index's bytes decode back to it. -/
def indexBytesEncode : Prop :=
  ∀ (i : IndexFile) (_h : IndexWF i), decodeIndex ((print (indexLayout i)).push 0x0A) = .ok i

/-- U4 C8 `IndexBytes`: `decodeIndex` accepts exactly the bytes whose text (one final LF removed) J
decodes to the layout of a well-formed index, returning that index. -/
def indexBytesOk : Prop :=
  ∀ (b : ByteArray) (i : IndexFile),
    decodeIndex b = .ok i ↔ decode (withoutFinalLF b) = .ok (indexLayout i) ∧ IndexWF i

/-- U4 C8 `IndexBytes`: a document refusal of `decodeIndex` = the first violation of the value J
decodes from the bytes (one final LF removed): the walk's, else the first relational one. -/
def indexBytesDoc : Prop :=
  ∀ (b : ByteArray) (e : DocError),
    decodeIndex b = .error (.doc e) ↔
      ∃ v,
        decode (withoutFinalLF b) = .ok v ∧
          (firstViolation (indexTyOf v) v = some e ∨
            ∃ i,
              IndexNodeWF i ∧
                firstViolation (indexTyOf v) v = none ∧
                v = indexLayout i ∧ (relationViolations i).head? = some e)

/-- U4 C8 `IndexBytes`: a text refusal of `decodeIndex` = J's refusal of the bytes (one final LF
removed). -/
def indexBytesText : Prop :=
  ∀ (b : ByteArray) (j : DecodeError),
    decodeIndex b = .error (.text j) ↔ decode (withoutFinalLF b) = .error j

end FvdepLedger.Rows.IndexClaims

namespace FvdepLedger.Rows.LifecycleClaims

open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc FvdepCore.Lifecycle FvdepAudit.Doc.Spec
  FvdepAudit.Lifecycle.Spec
open FvdepCore.Index (IndexFile)
open FvdepCore.Index.Registry (Entry)
open FvdepCore.Index.Statuses (EntryStatus locator)
open FvdepAudit.Index.Spec (withoutFinalLF)

/-- U11 A1: a feed's JSON is exactly its layout, written apart. -/
def lifecycleEncodeExact : Prop := ∀ (f : Feed), f.toJson = feedLayout f

/-- U11 A1 + A7 `LifecycleSchemaExact`: on a J1-valid value the D5 walk finds no violation exactly
when the value is the layout of a feed whose every node is well formed. -/
def lifecycleSchemaExact : Prop :=
  ∀ (v : Value) (_hv : FvdepAudit.Json.Spec.Valid v),
    firstViolation lifecycleTy v = none ↔ ∃ f, FeedNodeWF f ∧ v = feedLayout f

/-- U11 A4: on a J1-valid value, `Feed.ofJson` accepts exactly the layouts of well-formed feeds
(nodes + relational clauses), returning that feed. -/
def lifecycleDecodeOk : Prop :=
  ∀ (v : Value) (_hv : FvdepAudit.Json.Spec.Valid v) (f : Feed),
    Feed.ofJson v = .ok f ↔ LifecycleWF f ∧ v = feedLayout f

/-- U11 A4: `Feed.ofJson` refuses with the walk's first violation, else the first relational
violation (notices, operations, removed records, in order). -/
def lifecycleDecodeError : Prop :=
  ∀ (v : Value) (_hv : FvdepAudit.Json.Spec.Valid v) (e : DocError),
    Feed.ofJson v = .error e ↔
      firstViolation lifecycleTy v = some e ∨
        ∃ f,
          FeedNodeWF f ∧
            firstViolation lifecycleTy v = none ∧
            v = feedLayout f ∧ (relationViolations f).head? = some e

/-- U11 A1: a well-formed feed's JSON is a J1-valid value. -/
def lifecycleValid : Prop := ∀ (f : Feed) (_h : LifecycleWF f), FvdepAudit.Json.Spec.Valid f.toJson

/-- U11 A1: `Feed.wellFormed` decides `LifecycleWellFormed`. -/
def lifecycleCheck : Prop := ∀ (f : Feed), f.wellFormed = true ↔ LifecycleWF f

/-- U11 A7 `LifecycleKindsExact`: each feed field's general type in the schema data = A1's, written
apart. -/
def lifecycleKindsExact : Prop := kindTable "" [] lifecycleTy = lifecycleKinds

/-- U11 A1 + A3: `encodeLifecycle` refuses a feed outside schema 1, else returns its canonical text
+ LF. -/
def lifecycleEncodeBytes : Prop :=
  ∀ (f : Feed) (b : ByteArray),
    encodeLifecycle f = .ok b ↔ LifecycleWF f ∧ b = (print (feedLayout f)).push 0x0A

/-- U11 A1 + A4: `encodeLifecycle` refuses with the first violation of the feed's layout: the
walk's, else the first relational one. -/
def lifecycleEncodeError : Prop :=
  ∀ (f : Feed) (e : DocError),
    encodeLifecycle f = .error e ↔
      firstViolation lifecycleTy (feedLayout f) = some e ∨
        firstViolation lifecycleTy (feedLayout f) = none ∧ (relationViolations f).head? = some e

/-- U11 A7 `lifecycleBytes`: a well-formed feed's bytes decode back to it. -/
def lifecycleBytesEncode : Prop :=
  ∀ (f : Feed) (_h : LifecycleWF f), decodeLifecycle ((print (feedLayout f)).push 0x0A) = .ok f

/-- U11 A4 + A7: `decodeLifecycle` accepts exactly the bytes whose text (one final LF removed) J
decodes to the layout of a well-formed feed, returning that feed. -/
def lifecycleBytesOk : Prop :=
  ∀ (b : ByteArray) (f : Feed),
    decodeLifecycle b = .ok f ↔ decode (withoutFinalLF b) = .ok (feedLayout f) ∧ LifecycleWF f

/-- U11 A4 + A7: a document refusal of `decodeLifecycle` = the first violation of the value J
decodes from the bytes (one final LF removed): the walk's, else the first relational one. -/
def lifecycleBytesDoc : Prop :=
  ∀ (b : ByteArray) (e : DocError),
    decodeLifecycle b = .error (.doc e) ↔
      ∃ v,
        decode (withoutFinalLF b) = .ok v ∧
          (firstViolation lifecycleTy v = some e ∨
            ∃ f,
              FeedNodeWF f ∧
                firstViolation lifecycleTy v = none ∧
                v = feedLayout f ∧ (relationViolations f).head? = some e)

/-- U11 A4 + A7: a text refusal of `decodeLifecycle` = J's refusal of the bytes (one final LF
removed). -/
def lifecycleBytesText : Prop :=
  ∀ (b : ByteArray) (j : DecodeError),
    decodeLifecycle b = .error (.text j) ↔ decode (withoutFinalLF b) = .error j

/-- U11 A2 + A7 `lifecycleExact`: `lifecycleOf` = the projection written apart (`LifecycleS`). -/
def lifecycleExact : Prop :=
  ∀ (i : IndexFile) (loc : ModuleId → EntryVersion → Option String) (f : Feed),
    lifecycleOf i loc = f ↔ LifecycleS i loc f

/-- U11 A2 + A7 `lifecycleLocator`: the transport locator = the first status row of (m, v): the
compat theorem C5 counts there (`statuses`' `counted`, the same decision that sets the edge's
status), when plain (U10 P6), spelled by its string components joined by `.`; none otherwise. -/
def lifecycleLocator : Prop :=
  ∀ (rs : List (Entry × EntryStatus)) (m : ModuleId) (v : EntryVersion) (s : String),
    locator rs m v = some s ↔ LocatorS rs m v s

end FvdepLedger.Rows.LifecycleClaims

namespace FvdepLedger.Rows.GrowTextClaims

open FvdepCore.Grow.Text FvdepAudit.Grow.Text.Spec

/-- U13 I1: `isTransportName` decides an npm transport name. -/
def transportNameExact : Prop := ∀ (s : String), isTransportName s = true ↔ TransportNameText s

/-- U13 I1: `isPkg` decides an ecosystem's package name. -/
def pkgExact : Prop := ∀ (e : Eco) (s : String), isPkg e s = true ↔ PkgText e s

/-- U13 I1: `isVersion` decides a version. -/
def versionExact : Prop := ∀ (s : String), isVersion s = true ↔ VersionText s

/-- U13 Q1: a text parses exactly when it spells well-formed parts, giving those parts. -/
def targetParseExact : Prop :=
  ∀ (s : String) (t : Target), Target.parse s = some t ↔ TargetWF t ∧ s = t.text

/-- U13 S4 `<target>`. -/
def targetExact : Prop := ∀ (s : String), isTarget s = true ↔ TargetText s

/-- U13 S4 `<pid>`. -/
def pidExact : Prop := ∀ (s : String), isPid s = true ↔ PidText s

/-- U13 S4 `<name>`. -/
def nameExact : Prop := ∀ (s : String), isName s = true ↔ GrowNameText s

/-- U13 S4 `<url>`. -/
def urlExact : Prop := ∀ (s : String), isUrl s = true ↔ UrlText s

/-- U13 S6 `<date>`. -/
def dateExact : Prop := ∀ (s : String), isDate s = true ↔ DateText s

/-- U13 S6: `end − start = 6 days`. -/
def sixDaysExact : Prop := ∀ (a b : String), sixDays a b = true ↔ SixDaysS a b

end FvdepLedger.Rows.GrowTextClaims

namespace FvdepLedger.Rows.GrowCodecClaims

open FvdepCore.Json FvdepCore.Doc FvdepCore.Grow FvdepAudit.Doc.Spec FvdepAudit.Grow.State.Spec
  FvdepAudit.Grow.Ranking.Spec
open FvdepAudit.Index.Spec (withoutFinalLF)

/-- U13 S4: a state's JSON is exactly its layout, written apart. -/
def stateEncodeExact : Prop := ∀ (s : State), s.toJson = stateLayout s

/-- U13 S4: on a J1-valid value the walk finds no violation exactly when the value is the layout of
a state whose every node is well formed. -/
def stateSchemaExact : Prop :=
  ∀ (v : Value) (_hv : FvdepAudit.Json.Spec.Valid v),
    firstViolation stateTy v = none ↔ ∃ s, StateNodeWF s ∧ v = stateLayout s

/-- U13 S4: `State.ofJson` accepts exactly the layouts of well-formed states, returning that
state. -/
def stateDecodeOk : Prop :=
  ∀ (v : Value) (_hv : FvdepAudit.Json.Spec.Valid v) (s : State),
    State.ofJson v = .ok s ↔ StateWF s ∧ v = stateLayout s

/-- U13 S4: `State.ofJson` refuses with the walk's first violation, else the first relational
one. -/
def stateDecodeError : Prop :=
  ∀ (v : Value) (_hv : FvdepAudit.Json.Spec.Valid v) (e : DocError),
    State.ofJson v = .error e ↔
      firstViolation stateTy v = some e ∨
        ∃ s,
          StateNodeWF s ∧
            firstViolation stateTy v = none ∧
            v = stateLayout s ∧ (stateViolationsS s).head? = some e

/-- U13 S4: a well-formed state's JSON is a J1-valid value. -/
def stateValid : Prop := ∀ (s : State) (_h : StateWF s), FvdepAudit.Json.Spec.Valid s.toJson

/-- U13 S4: each field's general type in the schema data = S4's, written apart. -/
def stateKindsExact : Prop := kindTable "" [] stateTy = stateKinds

/-- U13 S4: encoding refuses a state outside schema 1, else gives its canonical text + LF. -/
def stateEncodeBytes : Prop :=
  ∀ (s : State) (b : ByteArray), encodeState s = .ok b ↔ StateWF s ∧ b = stateBytes s

/-- U13 S4: encoding refuses with the first violation of the state's layout. -/
def stateEncodeError : Prop :=
  ∀ (s : State) (e : DocError),
    encodeState s = .error e ↔
      firstViolation stateTy (stateLayout s) = some e ∨
        firstViolation stateTy (stateLayout s) = none ∧ (stateViolationsS s).head? = some e

/-- U13 S4: a well-formed state's bytes decode back to it. -/
def stateBytesEncode : Prop := ∀ (s : State) (_h : StateWF s), decodeState (stateBytes s) = .ok s

/-- U13 S4: `decodeState` accepts exactly the bytes J decodes (one final LF removed) to the layout
of a well-formed state, returning that state. -/
def stateBytesOk : Prop :=
  ∀ (b : ByteArray) (s : State),
    decodeState b = .ok s ↔ decode (withoutFinalLF b) = .ok (stateLayout s) ∧ StateWF s

/-- U13 S4: a document refusal of `decodeState` = the first violation of the decoded value. -/
def stateBytesDoc : Prop :=
  ∀ (b : ByteArray) (e : DocError),
    decodeState b = .error (.doc e) ↔
      ∃ v,
        decode (withoutFinalLF b) = .ok v ∧
          (firstViolation stateTy v = some e ∨
            ∃ s,
              StateNodeWF s ∧
                firstViolation stateTy v = none ∧
                v = stateLayout s ∧ (stateViolationsS s).head? = some e)

/-- U13 S4: a text refusal of `decodeState` = J's refusal of the bytes. -/
def stateBytesText : Prop :=
  ∀ (b : ByteArray) (j : DecodeError),
    decodeState b = .error (.text j) ↔ decode (withoutFinalLF b) = .error j

/-- U13 S4: the typed read is valid exactly for the canonical bytes of a well-formed state. -/
def stateReadExact : Prop :=
  ∀ (o : FvdepCore.Project.FileObs) (s : State),
    readState o = .valid s ↔ o = .bytes (stateBytes s) ∧ StateWF s

/-- U13 S4: the typed read is absent (the empty state) for `ENOENT` alone. -/
def stateReadAbsent : Prop := ∀ (o : FvdepCore.Project.FileObs), readState o = .absent ↔ o = .absent

/-- U13 S6: a snapshot's JSON is exactly its layout, written apart. -/
def snapshotEncodeExact : Prop := ∀ (s : Snapshot), s.toJson = snapshotLayout s

/-- U13 S6: the walk finds no violation exactly on the layouts of well-formed node trees. -/
def snapshotSchemaExact : Prop :=
  ∀ (v : Value) (_hv : FvdepAudit.Json.Spec.Valid v),
    firstViolation rankingTy v = none ↔ ∃ s, SnapshotNodeWF s ∧ v = snapshotLayout s

/-- U13 S6: `Snapshot.ofJson` accepts exactly the layouts of well-formed snapshots. -/
def snapshotDecodeOk : Prop :=
  ∀ (v : Value) (_hv : FvdepAudit.Json.Spec.Valid v) (s : Snapshot),
    Snapshot.ofJson v = .ok s ↔ SnapshotWF s ∧ v = snapshotLayout s

/-- U13 S6: `Snapshot.ofJson` refuses with the walk's first violation, else the first relational
one. -/
def snapshotDecodeError : Prop :=
  ∀ (v : Value) (_hv : FvdepAudit.Json.Spec.Valid v) (e : DocError),
    Snapshot.ofJson v = .error e ↔
      firstViolation rankingTy v = some e ∨
        ∃ s,
          SnapshotNodeWF s ∧
            firstViolation rankingTy v = none ∧
            v = snapshotLayout s ∧ (snapshotViolationsS s).head? = some e

/-- U13 S6: a well-formed snapshot's JSON is a J1-valid value. -/
def snapshotValid : Prop :=
  ∀ (s : Snapshot) (_h : SnapshotWF s), FvdepAudit.Json.Spec.Valid s.toJson

/-- U13 S6: each field's general type = S6's, written apart. -/
def snapshotKindsExact : Prop := kindTable "" [] rankingTy = snapshotKinds

/-- U13 S6: encoding refuses a snapshot outside schema 1, else gives its canonical text + LF. -/
def snapshotEncodeBytes : Prop :=
  ∀ (s : Snapshot) (b : ByteArray), encodeSnapshot s = .ok b ↔ SnapshotWF s ∧ b = snapshotBytes s

/-- U13 S6: encoding refuses with the first violation of the snapshot's layout. -/
def snapshotEncodeError : Prop :=
  ∀ (s : Snapshot) (e : DocError),
    encodeSnapshot s = .error e ↔
      firstViolation rankingTy (snapshotLayout s) = some e ∨
        firstViolation rankingTy (snapshotLayout s) = none ∧ (snapshotViolationsS s).head? = some e

/-- U13 S6: a well-formed snapshot's bytes decode back to it. -/
def snapshotBytesEncode : Prop :=
  ∀ (s : Snapshot) (_h : SnapshotWF s), decodeSnapshot (snapshotBytes s) = .ok s

/-- U13 S6: `decodeSnapshot` accepts exactly the bytes J decodes to a well-formed snapshot's
layout. -/
def snapshotBytesOk : Prop :=
  ∀ (b : ByteArray) (s : Snapshot),
    decodeSnapshot b = .ok s ↔ decode (withoutFinalLF b) = .ok (snapshotLayout s) ∧ SnapshotWF s

/-- U13 S6: a document refusal of `decodeSnapshot` = the first violation of the decoded value. -/
def snapshotBytesDoc : Prop :=
  ∀ (b : ByteArray) (e : DocError),
    decodeSnapshot b = .error (.doc e) ↔
      ∃ v,
        decode (withoutFinalLF b) = .ok v ∧
          (firstViolation rankingTy v = some e ∨
            ∃ s,
              SnapshotNodeWF s ∧
                firstViolation rankingTy v = none ∧
                v = snapshotLayout s ∧ (snapshotViolationsS s).head? = some e)

/-- U13 S6: a text refusal of `decodeSnapshot` = J's refusal of the bytes. -/
def snapshotBytesText : Prop :=
  ∀ (b : ByteArray) (j : DecodeError),
    decodeSnapshot b = .error (.text j) ↔ decode (withoutFinalLF b) = .error j

/-- U13 S6: the typed read is valid exactly for the canonical bytes of a well-formed snapshot named
by their SHA-256. -/
def snapshotReadExact : Prop :=
  ∀ (sha : ByteArray → String) (name : String) (o : FvdepCore.Project.FileObs) (s : Snapshot),
    readSnapshot sha name o = .valid s ↔
      o = .bytes (snapshotBytes s) ∧ SnapshotWF s ∧ sha (snapshotBytes s) = name

/-- U13 S6: the typed read is absent for `ENOENT` alone. -/
def snapshotReadAbsent : Prop :=
  ∀ (sha : ByteArray → String) (name : String) (o : FvdepCore.Project.FileObs),
    readSnapshot sha name o = .absent ↔ o = .absent

end FvdepLedger.Rows.GrowCodecClaims

namespace FvdepLedger.Rows.GrowConfigClaims

open FvdepCore.Grow FvdepAudit.Grow.Config.Spec

/-- U13 S5: M's tree → the settings exactly when `ConfigS` describes the tree. -/
def configExact : Prop :=
  ∀ (t : FvdepCore.Scan.Toml.Value) (c : Config), configOf t = .ok c ↔ ConfigS t c

/-- U13 S5: the read gives settings exactly for an absent file (every default) or bytes M reads to a
tree `ConfigS` describes. -/
def configReadExact : Prop :=
  ∀ (path : String) (o : FvdepCore.Project.FileObs) (c : Config),
    readConfig path o = .ok c ↔
      o = .absent ∧ c = Config.defaults ∨
        ∃ b t, o = .bytes b ∧ FvdepCore.Scan.Toml.read b = .ok t ∧ ConfigS t c

/-- U13 S5: the known keys after `schema`, their least + greatest values + defaults = S5's table
(`rulesS`). -/
def configKeys : Prop := ∀ (k : String) (r : KeyRule), keyRule k = some r ↔ (k, r) ∈ rulesS

/-- U13 S5: the read is an `io` fault exactly for a link or a special file, a file past the cap, or
a fault (every other refusal = a `config` one). -/
def configReadIo : Prop :=
  ∀ (path : String) (o : FvdepCore.Project.FileObs),
    (∃ d, readConfig path o = .io d) ↔
      (∃ k, o = .nonregular k) ∨ o = .tooLarge ∨ ∃ why, o = .fault why

end FvdepLedger.Rows.GrowConfigClaims

namespace FvdepLedger.Rows.SelectClaims

open FvdepCore.Grow FvdepCore.Index FvdepAudit.Grow.Text.Spec FvdepAudit.Grow.State.Spec
  FvdepAudit.Grow.Budget.Spec FvdepAudit.Grow.Move.Spec FvdepAudit.Grow.Select.Spec

/-- U13 E5 + E6: the selection run from the command's earlier answers `memo` with the base + the
answers gives exactly the requests + outcome `SelectS` describes (E1–E5 written apart, over A1's
settled state; an earlier answer's request is not made again). -/
def selectExact : Prop :=
  ∀ {α : Type} (c : Config) (st : State) (snap : Option Snapshot) (now : Nat)
    (memo : List (Req × Answer α)) (b : IndexFile) (ans : Req → Answer α) (asks : List Req)
    (o : Out α),
    (select c st snap now memo).trace b ans = (asks, o) ↔ SelectS c st snap now memo b ans asks o

/-- U13 E5: a live attempt, B2's stop + E2's empty check decide before the base read; the selection
waits on the base only with no live attempt, a reservation B2 grants + a queue or a snapshot, and
each request's every answer leads on without another base read. -/
def selectShape : Prop :=
  ∀ {α : Type} (c : Config) (st : State) (snap : Option Snapshot) (now : Nat)
    (memo : List (Req × Answer α)),
    (∃ o, select c st snap now memo = .done o ∧ LocalS o) ∨
      liveS now st = none ∧
        (∃ r, budgetS c (st.attempts.map (settledS now)) now = .ok r) ∧
        (st.queue ≠ [] ∨ st.ranking ≠ none) ∧
        ∃ k, select c st snap now memo = .base k ∧ ∀ b, BaseFree (k b)

/-- U13 E2: the selection's requests are distinct, none among the command's earlier answers, + with
them at most `resolve_limit` when it makes one. -/
def selectAsks : Prop :=
  ∀ {α : Type} (c : Config) (st : State) (snap : Option Snapshot) (now : Nat)
    (memo : List (Req × Answer α)) (b : IndexFile) (ans : Req → Answer α),
    ((select c st snap now memo).trace b ans).1.Nodup ∧
      (∀ x ∈ ((select c st snap now memo).trace b ans).1, x ∉ memo.map Prod.fst) ∧
      (((select c st snap now memo).trace b ans).1 = [] ∨
        memo.length + ((select c st snap now memo).trace b ans).1.length ≤ c.resolveLimit)

/-- U13 E2 + I5 + A3: a candidate's target, registry request + pick = the spec's (`select` +
`pickSound` read them). -/
def candExact : Prop :=
  ∀ (c : Cand) (key : String),
    c.target = candTargetS c ∧ c.req = candReqS c ∧ c.pick key = candPickS c key

/-- U13 A3: the pick's key + source meet `start`'s premises over the same state. -/
def pickSound : Prop :=
  ∀ {α : Type} (c : Config) (st : State) (snap : Option Snapshot) (now : Nat)
    (memo : List (Req × Answer α)) (b : IndexFile) (ans : Req → Answer α) (asks : List Req)
    (skips : List (Cand × Skip)) (cand : Cand) (key : String) (r : Nat) (x : α)
    (_h : (select c st snap now memo).trace b ans = (asks, ⟨skips, .pick cand key r x⟩)),
    PickS st (cand.pick key)

end FvdepLedger.Rows.SelectClaims

namespace FvdepLedger.Rows.BudgetClaims

open FvdepCore.Grow FvdepAudit.Grow.Text.Spec FvdepAudit.Grow.State.Spec FvdepAudit.Grow.Budget.Spec
  FvdepAudit.Grow.Move.Spec

/-- U13 B1–B4: the budget check = `budgetS`, a function of the attempts, the settings + one clock
reading (a restart reads the same budget). -/
def budgetDerived : Prop :=
  ∀ (c : Config) (as : List Attempt) (now : Nat), budgetCheck c as now = budgetS c as now

/-- U13 B5: a committed start's day holds its used minutes + the new reservation within
`daily_minutes`. -/
def startCap : Prop :=
  ∀ (c : Config) (st : State) (now : Nat) (p : Pick) (base : FvdepCore.Ids.Commit)
    (ins : List Input) (st' : State) (_h : step c st now (.start p base ins) = .ok st'),
    usedS (now / 86400) st'.attempts ≤ c.daily

/-- U13 B5: under S4 a committed step adds to no day's used minutes, except a start to its own
day. -/
def settleNonincrease : Prop :=
  ∀ (c : Config) (st : State) (now : Nat) (m : Move) (st' : State) (_hw : StateWF st)
    (_h : step c st now m = .ok st') (d : Nat)
    (_hd :
      ∀ (p : Pick) (base : FvdepCore.Ids.Commit) (ins : List Input),
        m = .start p base ins → d ≠ now / 86400),
    usedS d st'.attempts ≤ usedS d st.attempts

end FvdepLedger.Rows.BudgetClaims

namespace FvdepLedger.Rows.AttemptClaims

open FvdepCore.Grow FvdepAudit.Doc.Spec FvdepAudit.Grow.Text.Spec FvdepAudit.Grow.State.Spec
  FvdepAudit.Grow.Budget.Spec FvdepAudit.Grow.Move.Spec

/-- U13 A2 + A3 + A5–A8: the commit step = `stepS` (each check in the contract's order, then the
state). -/
def stepExact : Prop :=
  ∀ (c : Config) (st : State) (now : Nat) (m : Move), step c st now m = stepS c st now m

/-- U13 A9 I1: a committed step keeps at most one open attempt. -/
def oneOpen : Prop :=
  ∀ (c : Config) (st : State) (now : Nat) (m : Move) (st' : State) (_h1 : openCount st.attempts ≤ 1)
    (_h : step c st now m = .ok st'), openCount st'.attempts ≤ 1

/-- U13 A9 I2: a committed step keeps the attempt numbers ascending + below `next`. -/
def idsAscend : Prop :=
  ∀ (c : Config) (st : State) (now : Nat) (m : Move) (st' : State)
    (_h1 : Ascending (st.attempts.map (·.n))) (_h2 : ∀ a ∈ st.attempts, a.n < st.next)
    (_h : step c st now m = .ok st'),
    Ascending (st'.attempts.map (·.n)) ∧ ∀ a ∈ st'.attempts, a.n < st'.next

/-- U13 A9 I3: under unique numbers an ended attempt's entry keeps its place + value through a
committed step, except `attach` to that attempt, ended other than `superseded`, adding files to
it. -/
def endedKept : Prop :=
  ∀ (c : Config) (st : State) (now : Nat) (m : Move) (st' : State)
    (_hnod : (st.attempts.map (·.n)).Nodup) (_h : step c st now m = .ok st') (i : Nat) (a : Attempt)
    (e : End) (_hi : st.attempts[i]? = some a) (_he : a.ended = some e),
    st'.attempts[i]? = some a ∨
      ∃ (n : Nat) (fs : List FvdepCore.Grow.Rec),
        m = .attach n fs ∧
          n = a.n ∧
          e.result ≠ .superseded ∧ st'.attempts[i]? = some { a with files := a.files ++ fs }

/-- U13 A9 I4: a committed step from an S4-valid state, at a B6 clock, with its payload in S4's
forms, leaves an S4-valid state. -/
def staysValid : Prop :=
  ∀ (c : Config) (st : State) (now : Nat) (m : Move) (st' : State) (_hw : StateWF st)
    (_hc : ClockS st now) (_hm : MoveForms m) (_h : step c st now m = .ok st'), StateWF st'

end FvdepLedger.Rows.AttemptClaims

namespace FvdepLedger.Rows.FenceClaims

open FvdepCore.Grow FvdepAudit.Grow.Text.Spec FvdepAudit.Grow.State.Spec FvdepAudit.Grow.Budget.Spec
  FvdepAudit.Grow.Move.Spec

/-- U13 A4 + A8: the fence's decision = `FenceS` (each command's use = U13-P's `fenceExact`). -/
def fenceDecision : Prop :=
  ∀ (attach : Bool) (as : List Attempt) (n now : Nat) (r : Except FenceStop Attempt),
    fence attach as n now = r ↔ FenceS attach as n now r

/-- U13 A4 `fenceInput` (`fenceExact` for `input`): a write decision of `input`'s commit follows
the fence passing at the commit's clock reading — the first attempt numbered `n` open, its lease
after `now`. -/
def fenceInput : Prop :=
  ∀ (cfg : Config) (n : Nat) (url : String) (b : ByteArray) (h : String) (d : Overview.Dirs)
    (st : State) (now : Nat) (next : State) (ops : List Op) (refs : List RefOp) (out : List String),
    Download.decide cfg n url b h d st now = .write next ops refs out →
      ∃ a, FirstN st.attempts n a ∧ a.ended = none ∧ now < a.lease

/-- U13 A4 `fenceFinish` (`fenceExact` for `finish`): a write decision of `finish`'s commit
(either end, any reason) follows the fence passing at the commit's clock reading — the first
attempt numbered `n` open, its lease after `now`. -/
def fenceFinish : Prop :=
  ∀ (cfg : Config) (why : String) (m : Finish.Mode) (n : Nat) (items : List Drop.Item)
    (d : Overview.Dirs) (st : State) (now : Nat) (next : State) (ops : List Op) (refs : List RefOp)
    (out : List String),
    (m = .decline why ∨ m = .abandon why) →
      Finish.decide cfg m n items d st now = .write next ops refs out →
      ∃ a, FirstN st.attempts n a ∧ a.ended = none ∧ now < a.lease

/-- U13 A4 + A8 `fenceAttach` (`fenceExact` for `attach`, its ended case apart): a write
decision of `attach`'s commit follows the fence passing at the commit's clock reading — the first
attempt numbered `n` open with its lease after `now`, or ended other than `superseded`. -/
def fenceAttach : Prop :=
  ∀ (cfg : Config) (n : Nat) (items : List Drop.Item) (d : Overview.Dirs) (st : State) (now : Nat)
    (next : State) (ops : List Op) (refs : List RefOp) (out : List String),
    Finish.decide cfg .attach n items d st now = .write next ops refs out →
      ∃ a,
        FirstN st.attempts n a ∧
          (a.ended = none ∧ now < a.lease ∨ ∃ e, a.ended = some e ∧ e.result ≠ .superseded)

/-- U13 A4 `fenceAdmit` (`fenceExact` for `admit`): a write decision of `admit`'s commit (a stop
or an end, any class) follows the fence passing at the commit's clock reading — the first attempt
numbered `n` open, its lease after `now`. -/
def fenceAdmit : Prop :=
  ∀ (cfg : Config) (n : Nat) (tip : FvdepCore.Ids.Commit) (c : Classify.Class) (out : List String)
    (record : ByteArray) (rh : String) (items : List Drop.Item) (d : Overview.Dirs) (st : State)
    (now : Nat) (next : State) (ops : List Op) (refs : List RefOp) (lines : List String),
    Judging.decide cfg n tip c out record rh items d st now = .write next ops refs lines →
      ∃ a, FirstN st.attempts n a ∧ a.ended = none ∧ now < a.lease

end FvdepLedger.Rows.FenceClaims

namespace FvdepLedger.Rows.AdmissionClaims

open FvdepCore FvdepCore.Admit FvdepCore.Admit.Plan FvdepAudit.Admit.Run.Spec FvdepCore.Admit.Bridge
  FvdepAudit.Grow.Admission.Spec

/-- U13 A10 `admissionBridge`: `fvdep admit`'s plan = the bridge's typed result, then its writes
(what `fvdep admit <dir> --base <rev>` prints = the result `judge` returns). -/
def admissionBridge : Prop :=
  ∀ (h : ByteArray → String) (lim : Plan.Limits) (p : Judge.VProfile) (dir : String)
    (rev : Option String), Plan.plan h lim p dir rev = (judge h lim p dir rev).bind writeJudged

/-- U13 A10 `judgeExact`: a completed run of the bridge = `JudgeRun` — the admission spec's
global stage, then its stop, or B6's entries without their writes (no target; every target idle,
each idle result; else one build + `LoopRun`'s outcomes): the result's context, profile id +
outcomes pinned. Shared: the admission spec (`GlobalRun`, `LoopRun`, `targetsS`, `idleS`). -/
def judgeExact : Prop :=
  ∀ (h : ByteArray → String) (lim : Plan.Limits) (p : Judge.VProfile) (dir : String)
    (rev : Option String) (evs : Evs) (j : Judged),
    Plan.Runs (judge h lim p dir rev) evs (some j) ↔ JudgeRun h lim p dir rev evs j

/-- U13 A10 `judgeResults`: a judged result's outcomes pair with a prefix of the targets; a
shorter list ends at an infrastructure outcome. -/
def judgeResults : Prop :=
  ∀ (h : ByteArray → String) (lim : Plan.Limits) (p : Judge.VProfile) (dir : String)
    (rev : Option String) (evs : Evs) (c : Ctx) (pid : String)
    (rs : List (Admit.Outcome × List String))
    (_h : Plan.Runs (judge h lim p dir rev) evs (some (.results c pid rs))),
    pid = p.id ∧
      rs.length ≤ (targetsS c.lists).length ∧
      (rs.length < (targetsS c.lists).length → ∃ x, rs.getLast? = some x ∧ infraS x.1 = true)

/-- U13 A10 + R4 `textExact`: the writes print `Judged.text` — its stdout lines, its stderr lines
(each through interface §1's line rule), its exit; no other effect. -/
def textExact : Prop :=
  ∀ (j : Judged) (evs : Evs) (code : UInt32) (_h : Plan.Runs (writeJudged j) evs (some code)),
    (∀ x ∈ evs, WriteS x.1) ∧
      OutS evs = FvdepAudit.Index.Command.Spec.Out (Judged.text j).1 ∧
      ErrS evs = FvdepAudit.Index.Command.Spec.Out (Judged.text j).2.1 ∧ code = (Judged.text j).2.2

end FvdepLedger.Rows.AdmissionClaims

namespace FvdepLedger.Rows.GrowClassifyClaims

open FvdepCore FvdepCore.Index FvdepAudit.Doc.Spec FvdepCore.Admit.Bridge FvdepCore.Grow.Classify
  FvdepAudit.Grow.Classify.Spec

/-- U13 R2 `classifyExact`: the classification = `ClassS` written apart (R2 (1)–(5): the first
infrastructure stop, the first refusal, the key's new entries with their outcomes by position,
`admitted` | `drafted` | the no-entry stop, the first artifact mismatch). Shared: the stop-line
helpers `cutDetail` + `escapeControls`, the admission spec's targets, outcome classes + texts. -/
def classifyExact : Prop :=
  ∀ (key : String) (base : IndexFile) (sha : String) (j : Judged) (cl : Class),
    classify key base sha j = cl ↔ ClassS key base sha j cl

/-- U13 R2 + A5 + S4 `classifyForms`: every stop text + refusal reason = an S4 `<text>` (1 to
1,024 bytes, no control character). -/
def classifyForms : Prop :=
  ∀ (key : String) (base : IndexFile) (sha : String) (j : Judged) (t : String)
    (_h :
      classify key base sha j = .growth t ∨
        classify key base sha j = .infra t ∨ classify key base sha j = .refused t),
    TextFits 1024 t

/-- U13 R2 + C2 `classifyExit`: an infrastructure stop ⇔ the admission's exit 2, a refusal ⇔ its
exit 1. -/
def classifyExit : Prop :=
  ∀ (key : String) (base : IndexFile) (sha : String) (j : Judged),
    ((∃ t, classify key base sha j = .infra t) ↔ (Judged.text j).2.2 = 2) ∧
      ((∃ t, classify key base sha j = .refused t) ↔ (Judged.text j).2.2 = 1)

end FvdepLedger.Rows.GrowClassifyClaims

namespace FvdepLedger.Rows.DeltaClaims

open FvdepCore.Grow.Delta FvdepAudit.Grow.Delta.Spec

/-- U13 G3 `deltaReadExact`: `read` accepts exactly git's measured `diff-tree -r -z --raw`
layouts of well-formed records (per record `:`, two 6-digit octal modes, two 40-digit lowercase
hex object names + a status letter `A`, `D`, `M` or `T`, space-separated, then NUL, a nonempty
path, NUL) + returns them in order. -/
def deltaReadExact : Prop :=
  ∀ (b : ByteArray) (rs : List Rec),
    FvdepCore.Grow.Delta.read b = some rs ↔ b.data.toList = layoutS rs ∧ ∀ r ∈ rs, RecWF r

/-- U13 G3 + M1 `deltaExact`: `first` = `DeltaS` written apart: `none` when every record is an
addition of a regular file (`000000` → `100644`) or a modification keeping its mode (`100644` or
`100755`) at a path inside the growth file set (a UTF-8 text in U5b L4's plain shape naming an M1
file or lying below an M1 directory), else the path of the first record that is not. -/
def deltaExact : Prop := ∀ (rs : List Rec) (o : Option (List UInt8)), first rs = o ↔ DeltaS rs o

end FvdepLedger.Rows.DeltaClaims

namespace FvdepLedger.Rows.GrowRunClaims

open FvdepCore FvdepCore.Grow FvdepAudit.Grow.Run.Spec

/-- U13 S1 `rootExact`: `rootOk` = S1's form written apart — at most 1,024 bytes, `/` before each
of one or more components, each nonempty, without `/`, neither `.` nor `..`. -/
def rootExact : Prop := ∀ s : String, FvdepCore.Grow.rootOk s = true ↔ RootS s

/-- U13 B6 `clockExact`: `clockStop` refuses nothing exactly when the reading is not before any
time the state records (every `added`, `started`, `end.at` + `at`) and not past S4's last
`<t>`. -/
def clockExact : Prop := ∀ (st : State) (now : Nat), clockStop st now = none ↔ ClockOkS st now

/-- U13 S7 `capacityExact`: `capacityStop` refuses nothing exactly when the next encoding is at
most 16 MiB, and at most 15 MiB while an attempt of the next state is open. -/
def capacityExact : Prop :=
  ∀ (next : State) (size : Nat), capacityStop next size = none ↔ CapOkS next size

/-- U13 C5 `emitExact`: a completed run of `emit o` = stdout's lines (when any), then stderr's
(when any), the exit = `o`'s. -/
def emitExact : Prop :=
  ∀ (o : Outcome) (evs : FvdepAudit.Grow.Run.Spec.Evs) (code : UInt32),
    Plan.Runs (emit o) evs (some code) ↔ Emitted o evs code

/-- U13 S1 `rootedExact`: a completed run of `rooted writing` = `RootedRun` (the setting, its
form, one `lstat`, the absent root created by a writing command alone). -/
def rootedExact : Prop :=
  ∀ (writing : Bool) (evs : FvdepAudit.Grow.Run.Spec.Evs) (r : Rooted),
    Plan.Runs (rooted writing) evs (some r) ↔ RootedRun writing evs r

/-- U13 F1 `floorExact`: `floorStop` refuses nothing for an answered `statvfs` exactly when its
free bytes reach the floor of `m` MiB. -/
def floorExact : Prop :=
  ∀ (root : String) (m f : Nat), floorStop root m (.ok f) = none ↔ FloorOkS m f

/-- U13 A2 `commitExact`: a completed run of `commit root g decide` = `CommitRun` (the state
lock, the re-read state, the clock, the decision, F1's floor at the commit when `g` names one, S7,
the publish phase, the replace, F3's sweep when `g` asks it; the lock released on every path once
held). -/
def commitExact : Prop :=
  ∀ (root : String) (g : Guard) (decide : State → Nat → Decision)
    (evs : FvdepAudit.Grow.Run.Spec.Evs) (res : Outcome),
    Plan.Runs (commit root g decide) evs (some res) ↔ CommitRun root g decide evs res

/-- U13 A2 `commitOnExact`: a completed run of `commitOn root g same changed decide` =
`CommitOnRun` (the state lock; the re-read state judged by `same` first — another read = the lock
released, then `changed`'s run (`Changed`), unless S4's read finds it damaged (`io`) —; else S4's
read, the clock, the choice, F1's floor at the commit when `g` names one, S7, the files, then the
refs, the replace, F3's sweep when `g` asks it; the lock released on every path once held). -/
def commitOnExact : Prop :=
  ∀ (root : String) (g : Guard) (same : FvdepCore.Project.FileObs → Bool) (changed : Plan Outcome)
    (decide : State → Nat → Choice) (evs : FvdepAudit.Grow.Run.Spec.Evs) (res : Outcome)
    (Changed : FvdepAudit.Grow.Run.Spec.Evs → Prop),
    (∀ rest, Plan.Runs changed rest (some res) ↔ Changed rest) →
      (Plan.Runs (commitOn root g same changed decide) evs (some res) ↔
        CommitOnRun root g same Changed decide evs res)

end FvdepLedger.Rows.GrowRunClaims

namespace FvdepLedger.Rows.GrowPinClaims

open FvdepCore FvdepCore.Grow FvdepAudit.Grow.Pin.Spec

/-- U13 C2 + C5 `refusalExact`: a refusal = its lines on stderr alone + its exit, 2 unless
named. -/
def refusalExact : Prop :=
  ∀ (ls : List String) (c : UInt32), refusal ls c = ⟨[], ls, c, []⟩ ∧ refusal ls = ⟨[], ls, 2, []⟩

/-- U13 S1 + S3 + S4 + S5 + A2 `statePins`: the default root, the state lock's path, the empty
state, the default settings (S5's order: daily, attempt, backoff, its most, the floor, the ranking's
size, the resolve limit), a commit's default options (no floor, no sweep). -/
def statePins : Prop :=
  defaultRoot = "/srv/data/fvdep/growth" ∧
    (∀ r : String, lockPath r = r ++ "/.fvdep-grow.lock") ∧
    State.empty = ⟨[], 1, 1, [], none⟩ ∧
    Config.defaults = ⟨480, 240, 24, 768, 1024, 200, 50⟩ ∧
    ({} : Guard).floor = none ∧ ({} : Guard).sweep = false

/-- U13 S4–S6 + K1 + G1 `capsExact`: the state's, the settings', a snapshot's + the candidate
file's read caps, the refs phase's output caps, a git run's time (seconds). -/
def capsExact : Prop :=
  stateCap = 16777216 ∧
    configCap = 65536 ∧
    rankingCap = 16777216 ∧
    Rank.fileCap = 1048576 ∧ refCap = 16777216 ∧ updateCap = 4096 ∧ Base.secs = 60

/-- U13 G1 `refArgsExact`: the refs phase's three argvs after G1's options — the listing of one
name, a leftover's deletion at its listed value, the creation with the expected old value none. -/
def refArgsExact : Prop :=
  ∀ name oid : String,
    refListArgs name =
        ["for-each-ref", "--format=%(objectname) %(refname)", "--end-of-options", name] ∧
      refDeleteArgs name oid = ["update-ref", "--no-deref", "-d", "--end-of-options", name, oid] ∧
      refCreateArgs name oid =
        ["update-ref", "--no-deref", "--end-of-options", name, oid,
          "0000000000000000000000000000000000000000"]

/-- U13 G1 `gitCallExact`: the growth repository's path, G1's options before a subcommand (hooks
off, the repository named), the environment = U5b L3's list for a local repository +
`GIT_NO_REPLACE_OBJECTS=1`. -/
def gitCallExact : Prop :=
  (∀ root : String, Base.repo root = root ++ "/repo.git") ∧
    (∀ (root : String) (sub : List String),
      Base.args root sub =
        ["-c", "core.hooksPath=/dev/null", "--git-dir=" ++ (root ++ "/repo.git")] ++ sub) ∧
    ∀ (repo : String) (path : Option String),
      Base.env repo path = Library.gitEnv repo repo path none none ++ ["GIT_NO_REPLACE_OBJECTS=1"]

/-- U13 G1 `endedExact`: a git run counts as ended exactly when it ended by itself within its time +
output bounds, with its exit, stdout + stderr. -/
def endedExact : Prop :=
  ∀ (o : GitObs) (n : Nat) (out err : ByteArray),
    Base.ended o = .ok (n, out, err) ↔ o = .ran (some n) false out false err

/-- U13 G2 `commitLineExact`: `rev-parse`'s stdout is read as the commit `s` exactly when it is
`s`'s 40 lowercase hexadecimal digits + LF. -/
def commitLineExact : Prop :=
  ∀ (b : ByteArray) (s : String), Base.commitLine b = some s ↔ CommitLineS b s

/-- U13 A2 + A5 `plainNameExact`: a staging or admission directory's answer passes exactly as one
plain path component — nonempty, without `/`, neither `.` nor `..`. -/
def plainNameExact : Prop :=
  ∀ u : String, Rank.plainName u = true ↔ FvdepAudit.Grow.Rank.Spec.PlainS u

/-- U13 G4 `refsSeenExact`: a ref listing's run gives refs exactly when it ended by itself with exit
0 + its stdout reads as them (`Refs.read`: `refsReadExact`). -/
def refsSeenExact : Prop :=
  ∀ (root : String) (o : GitObs) (rs : List Refs.Ref),
    Overview.refsSeen root o = .ok rs ↔
      ∃ out err, o = .ran (some 0) false out false err ∧ Refs.read out = some rs

/-- U13 I1 + I2 + I3 + I5 `registryUrlExact`: each ecosystem's registry + archive origins (I3's
guard on a package archive's URL compares with the latter), the archive's stored name; a registry
request's URL = `urlS` (npm: the name with every `/` as `%2f` + the pinned version or `latest`;
crates.io: the lower-case name's index file; PyPI: the name, the pinned version, `/json`); an
archive's identity = npm's in SHA-512, the others' in SHA-256. -/
def registryUrlExact : Prop :=
  (∀ e, Registry.origin e = originS e) ∧
    (∀ e, Registry.archiveOrigin e = archiveOriginS e) ∧
    (∀ e, Registry.file e = fileS e) ∧
    (∀ r : Req, Registry.url r = urlS r) ∧
    ∀ (sha sha512 : ByteArray → String) (e : Text.Eco) (b : ByteArray),
      Registry.identity sha sha512 e b = identityS sha sha512 e b

end FvdepLedger.Rows.GrowPinClaims

namespace FvdepLedger.Rows.GrowQueueClaims

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Queue FvdepAudit.Grow.Run.Spec
open FvdepAudit.Grow.Queue.Spec

/-- U13 Q2 `queueAddOrder`: a completed run of `queue add <t>` = `EditRun` over Q2's decision
written apart (`addS`). -/
def queueAddOrder : Prop :=
  ∀ (t : String) (evs : FvdepAudit.Grow.Run.Spec.Evs) (code : UInt32),
    Plan.Runs (addPlan t) evs (some code) ↔ EditRun (addS t) evs code

/-- U13 Q3 `queueRemoveOrder`: a completed run of `queue remove <t>` = `EditRun` over Q3's
decision written apart (`removeS`). -/
def queueRemoveOrder : Prop :=
  ∀ (t : String) (evs : FvdepAudit.Grow.Run.Spec.Evs) (code : UInt32),
    Plan.Runs (removePlan t) evs (some code) ↔ EditRun (removeS t) evs code

/-- U13 Q4 `queueListOrder`: a completed run of `queue list` = `ListRun` (no lock, no clock), its
writes the text's or `--json`'s. -/
def queueListOrder : Prop :=
  ∀ (json : Bool) (evs : FvdepAudit.Grow.Run.Spec.Evs) (code : UInt32),
    Plan.Runs (listPlan json) evs (some code) ↔ ListRun json evs code

/-- U13 N2 `queuePrefix`: an interrupted run of each queue command = a prefix of a completed one. -/
def queuePrefix : Prop :=
  (∀ (t : String) (evs : FvdepAudit.Grow.Run.Spec.Evs),
      Plan.Runs (addPlan t) evs none → ∃ rest code, EditRun (addS t) (evs ++ rest) code) ∧
    (∀ (t : String) (evs : FvdepAudit.Grow.Run.Spec.Evs),
      Plan.Runs (removePlan t) evs none → ∃ rest code, EditRun (removeS t) (evs ++ rest) code) ∧
    ∀ (json : Bool) (evs : FvdepAudit.Grow.Run.Spec.Evs),
      Plan.Runs (listPlan json) evs none → ∃ rest code, ListRun json (evs ++ rest) code

/-- U13 N2 `queueAllowed`: every effect of every run of a queue command, completed or interrupted,
is one `QueueAllowed` names (the setting, the root's `lstat` + `mkdir`, the state lock + its
release, `state.json`'s read + replace, the clock, an output). -/
def queueAllowed : Prop :=
  ∀ (p : Plan UInt32),
    ((∃ t, p = addPlan t) ∨ (∃ t, p = removePlan t) ∨ ∃ json, p = listPlan json) →
      ∀ (evs : FvdepAudit.Grow.Run.Spec.Evs) (r : Option UInt32),
        Plan.Runs p evs r → ∀ x ∈ evs, QueueAllowed x.1

/-- U13 N2 `queueAddCommit` (A2's phase order): in a completed run of `queue add <t>`, a state write
= the fourth event of its commit window — the state lock held, `state.json` read, the clock — its
reading within B6's rule, Q2's decision a write of `next`, the bytes = `next`'s encoding within
S7's rule. -/
def queueAddCommit : Prop :=
  ∀ (t : String) (evs : FvdepAudit.Grow.Run.Spec.Evs) (code : UInt32),
    Plan.Runs (addPlan t) evs (some code) →
      ∀ (r : String) (b : ByteArray) (x : FvdepCore.Response),
        (.grow (.putState r b), x) ∈ evs →
          ∃ pre post o now next out,
            evs =
                pre ++
                  (.grow (.lock (lockPath r)), .grow (.lock .held)) ::
                    (.file r "state.json" stateCap, .file o) ::
                    (.grow .now, .grow (.now now)) :: (.grow (.putState r b), x) :: post ∧
              ClockOkS (readS o) now ∧
              addS t (readS o) now = .write next [] out ∧
              encodeState next = .ok b ∧ CapOkS next b.size

/-- U13 N2 `queueRemoveCommit`: as `queueAddCommit`, Q3's decision. -/
def queueRemoveCommit : Prop :=
  ∀ (t : String) (evs : FvdepAudit.Grow.Run.Spec.Evs) (code : UInt32),
    Plan.Runs (removePlan t) evs (some code) →
      ∀ (r : String) (b : ByteArray) (x : FvdepCore.Response),
        (.grow (.putState r b), x) ∈ evs →
          ∃ pre post o now next out,
            evs =
                pre ++
                  (.grow (.lock (lockPath r)), .grow (.lock .held)) ::
                    (.file r "state.json" stateCap, .file o) ::
                    (.grow .now, .grow (.now now)) :: (.grow (.putState r b), x) :: post ∧
              ClockOkS (readS o) now ∧
              removeS t (readS o) now = .write next [] out ∧
              encodeState next = .ok b ∧ CapOkS next b.size

/-- Interface §1's line rule for the queue commands `queueLines`: every text write of every run =
lines, each ending in LF, with no Unicode `Cc` character inside a line. -/
def queueLines : Prop :=
  ∀ (p : Plan UInt32),
    ((∃ t, p = addPlan t) ∨ (∃ t, p = removePlan t) ∨ ∃ json, p = listPlan json) →
      ∀ (evs : FvdepAudit.Grow.Run.Spec.Evs) (r : Option UInt32),
        Plan.Runs p evs r →
          ∀ x ∈ evs,
            ∀ s,
              (x.1 = .out s ∨ x.1 = .err s) →
                ∃ ls : List String,
                  s = String.join (ls.map (· ++ "\n")) ∧
                    ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

end FvdepLedger.Rows.GrowQueueClaims

namespace FvdepLedger.Rows.GrowCliClaims

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Cli FvdepAudit.Grow.Cli.Spec

/-- U13 C1 `cliGrowArgs`: `parse` accepts exactly C1's lines written apart (`GrowLine`: each
command's words + operands, `<n>` = `AttemptS`). -/
def cliGrowArgs : Prop := ∀ (args : List String) (c : Cmd), parse args = some c ↔ GrowLine args c

/-- U13 C1 `cliGrowAttempt`: `<n>` = the canonical decimal of a number from 1 to 2^31. -/
def cliGrowAttempt : Prop := ∀ (s : String) (n : Nat), attemptArg s = some n ↔ AttemptS s n

/-- U13 C1 `cliGrowFixed`: every line's fixed outcome = `FixedS` (`--version`, the help texts on
stdout, exit 0; every other line = one usage line on stderr, stdout empty, exit 2). -/
def cliGrowFixed : Prop := ∀ args : List String, FixedS args (fixed args)

/-- U13 C1 `cliGrowRoutes`: a parsed queue command runs its plan, a parsed `rank` line runs K's
plan, a parsed `next` line C3's, a parsed `input` line A7's, a parsed `finish` line A6's (its mode =
the end + the reason), a parsed `attach` line A8's + a parsed `status` line C4's, each over SHA-256
(`sha`), a parsed `start` line A3's + a parsed `admit` line A5's over SHA-256 + SHA-512
(`sha512`); a line outside the grammar runs `fixed`'s outcome. -/
def cliGrowRoutes : Prop :=
  ∀ args : List String,
    (∀ t, parse args = some (.queueAdd t) → plan args = Queue.addPlan t) ∧
      (∀ t, parse args = some (.queueRemove t) → plan args = Queue.removePlan t) ∧
      (∀ j, parse args = some (.queueList j) → plan args = Queue.listPlan j) ∧
      (∀ f, parse args = some (.rank f) → plan args = Rank.plan sha f) ∧
      (∀ j, parse args = some (.next j) → plan args = Next.plan sha j) ∧
      (parse args = some .start → plan args = Start.plan sha sha512) ∧
      (∀ n u, parse args = some (.input n u) → plan args = Download.plan sha n u) ∧
      (∀ n, parse args = some (.admit n) → plan args = Judging.plan sha sha512 n) ∧
      (∀ n r,
        parse args = some (.finish n .decline r) → plan args = Finish.plan sha (.decline r) n) ∧
      (∀ n r,
        parse args = some (.finish n .abandon r) → plan args = Finish.plan sha (.abandon r) n) ∧
      (∀ n, parse args = some (.attach n) → plan args = Finish.plan sha .attach n) ∧
      (∀ j, parse args = some (.status j) → plan args = Overview.plan sha j) ∧
      (parse args = none → plan args = emit (fixed args))

end FvdepLedger.Rows.GrowCliClaims

namespace FvdepLedger.Rows.GrowRankClaims

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Rank FvdepAudit.Grow.Run.Spec
open FvdepAudit.Grow.Rank.Spec

/-- U13 K + A2 `rankOrder`: a completed run of `rank` = `RankRun` (S1's root, S5's settings, K1's
candidates, F1's floor before any staging, the staging, the fetch, the staging's removal issued,
K3's empty check, A2's commit with F1's floor + F3's sweep, the writes). -/
def rankOrder : Prop :=
  ∀ (sha : ByteArray → String) (file : Option String) (evs : FvdepAudit.Grow.Run.Spec.Evs)
    (code : UInt32), Plan.Runs (Rank.plan sha file) evs (some code) ↔ RankRun sha file evs code

/-- U13 N2 `rankPrefix`: an interrupted run of `rank` = a prefix of a completed one. -/
def rankPrefix : Prop :=
  ∀ (sha : ByteArray → String) (file : Option String) (evs : FvdepAudit.Grow.Run.Spec.Evs),
    Plan.Runs (Rank.plan sha file) evs none → ∃ rest code, RankRun sha file (evs ++ rest) code

/-- U13 N2 + I7 `rankAllowed`: every effect of every run of `rank`, completed or interrupted, is
one `RankAllowed` names — each request to one of K's two host prefixes under its own cap, into a
staging directory under a root. -/
def rankAllowed : Prop :=
  ∀ (sha : ByteArray → String) (file : Option String) (evs : FvdepAudit.Grow.Run.Spec.Evs)
    (r : Option UInt32), Plan.Runs (Rank.plan sha file) evs r → ∀ x ∈ evs, RankAllowed x.1

/-- U13 K3 + A2 `rankCommit`: a write decision of `rank`'s commit = `DecideS` — one published
file, the canonical bytes of a snapshot fetched at the commit's clock reading, named by their
digest; the next state = the re-read state with `ranking` = that digest. -/
def rankCommit : Prop :=
  ∀ (sha : ByteArray → String) (root : String) (size : Nat) (source : String) (f : Fetched)
    (st : State) (now : Nat) (next : State) (pubs : List Publish) (out : List String),
    rankDecide sha root size source f st now = .write next pubs out →
      DecideS sha root st now next pubs

/-- U13 K3 + A2 `rankWrites`: `rank`'s commit always decides one of two — the ranked snapshot
fetched at the commit's clock reading encodes = the write of exactly those bytes, named by their
digest, the next state's `ranking` = that digest; it does not = one line, exit 2. -/
def rankWrites : Prop :=
  ∀ (sha : ByteArray → String) (root : String) (size : Nat) (source : String) (f : Fetched)
    (st : State) (now : Nat),
    (∃ b out,
        encodeSnapshot (snapshotOf size source f now) = .ok b ∧
          rankDecide sha root size source f st now =
            .write { st with ranking := some (sha b) }
              [.file (root ++ "/rankings") (sha b ++ ".json") b] out) ∨
      ∃ e l,
        encodeSnapshot (snapshotOf size source f now) = .error e ∧
          rankDecide sha root size source f st now = .stop [l] 2

/-- U13 I3 + I4 + I7 `requestShape`: a completed request (`start`'s archives, `input`'s URL) =
`RequestRun`: exactly one curl run under its cap + time, then for an accepted status alone one read
of its answer; bytes exactly for a read that gives them. -/
def requestShape : Prop :=
  ∀ (cap secs : Nat) (accepts : List Nat) (dir url : String) (evs : FvdepAudit.Grow.Run.Spec.Evs)
    (r : Except String ByteArray),
    Plan.Runs (Rank.request cap secs accepts dir url) evs (some r) →
      RequestRun cap secs accepts dir url evs r

/-- U13 K1 + K2 + I7 `fetchAllowed`: every effect of every run of `rank`'s fetch, completed or
interrupted, = one `FetchS` names — the monotonic clock, a request to one of K's hosts under its cap
into the staging directory, an answer's read there: no lock, state write or publish before the
commit. -/
def fetchAllowed : Prop :=
  ∀ (dir : String) (size : Nat) (src : Cands) (evs : FvdepAudit.Grow.Run.Spec.Evs)
    (r : Option (Except Outcome Fetched)),
    Plan.Runs (Rank.fetch dir size src) evs r → ∀ x ∈ evs, FetchS dir x.1

/-- Interface §1's line rule for `rank` `rankLines`: every text write of every run = lines, each
ending in LF, with no Unicode `Cc` character inside a line. -/
def rankLines : Prop :=
  ∀ (sha : ByteArray → String) (file : Option String) (evs : FvdepAudit.Grow.Run.Spec.Evs)
    (r : Option UInt32),
    Plan.Runs (Rank.plan sha file) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

end FvdepLedger.Rows.GrowRankClaims

namespace FvdepLedger.Rows.NextClaims

open FvdepCore FvdepCore.Grow FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Next.Spec

/-- U13 C3 `nextOrder`: a completed run of `next` = `NextRun` over G2's base read (S1's root — an
absent one = the empty state with every default, nothing created —, S4's state, S5's settings, S6's
snapshot, B6's clock, E5's local result before any base read, else the base read + the selection
from no earlier answer over the run's answers, its requests in one staging directory, the staging's
removal issued, then the lines). -/
def nextOrder : Prop :=
  ∀ (sha : ByteArray → String) (json : Bool) (evs : FvdepAudit.Grow.Run.Spec.Evs) (code : UInt32),
    Plan.Runs (Next.plan sha json) evs (some code) ↔ NextRun json sha Base.read evs code

/-- U13 N2 `nextPrefix`: an interrupted run of `next` = a prefix of a completed one. -/
def nextPrefix : Prop :=
  ∀ (sha : ByteArray → String) (json : Bool) (evs : FvdepAudit.Grow.Run.Spec.Evs),
    Plan.Runs (Next.plan sha json) evs none →
      ∃ rest code, NextRun json sha Base.read (evs ++ rest) code

/-- U13 N2 + C3 `nextAllowed`: every effect of every run of `next`, completed or interrupted, is
one `NextAllowed` names — read-only (no lock, root creation, state write, publish, sweep, floor or
monotonic clock), each registry request to its ecosystem's origin (16 MiB, 60 s) into a
staging directory under a root, each git run one of G2's three reads under G1's options. -/
def nextAllowed : Prop :=
  ∀ (sha : ByteArray → String) (json : Bool) (evs : FvdepAudit.Grow.Run.Spec.Evs)
    (r : Option UInt32), Plan.Runs (Next.plan sha json) evs r → ∀ x ∈ evs, NextAllowed x.1

/-- Interface §1's line rule for `next` `nextLines`: every text write of every run = lines, each
ending in LF, with no Unicode `Cc` character inside a line. -/
def nextLines : Prop :=
  ∀ (sha : ByteArray → String) (json : Bool) (evs : FvdepAudit.Grow.Run.Spec.Evs)
    (r : Option UInt32),
    Plan.Runs (Next.plan sha json) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

/-- U13 G1 + G2 `baseAllowed`: every effect of every run of a base read, completed or
interrupted, whatever its continuation (`next`'s index alone, `start`'s commit + index), = one of
G2's three git reads under G1's options at the read's own root. -/
def baseAllowed : Prop :=
  ∀ {α : Type} (root : String) (k : String → FvdepCore.Index.IndexFile → α)
    (evs : FvdepAudit.Grow.Run.Spec.Evs) (r : Option (Except FvdepCore.Grow.Outcome α)),
    Plan.Runs (FvdepCore.Grow.Base.readWith root k) evs r → ∀ x ∈ evs, GitReadAt root x.1

/-- U13 C3 + C2 `nextReport`: the result's lines = `nextLinesS` — a fault = its line on stderr
alone, exit 2; else the expired open attempt's, the skips', the result's on stdout, exit 0. -/
def nextReport : Prop :=
  ∀ (st : State) (now : Nat) (o : Out Registry.Doc), Next.report st now o = nextLinesS st now o

/-- U13 I2 + I5 + I7 `fetchShape`: a completed registry request = `AnswerRun`: exactly one curl run
(16 MiB, 60 s), then for status 200 or 404 alone one read of its answer, typed by
`Registry.answerOf`; any other end = a fault. -/
def fetchShape : Prop :=
  ∀ (dir : String) (r : Req) (evs : FvdepAudit.Grow.Run.Spec.Evs) (a : Answer Registry.Doc),
    Plan.Runs (Next.fetchAnswer dir r) evs (some a) → AnswerRun dir r evs a

/-- U13 I1 + I5 + I7 `registryRequest`: every registry request's URL lies under its registry's
origin (`RegistryUrlS`: npm's registry, crates.io's index, PyPI's JSON API); its cap = 16 MiB, its
time = 60 s, its accepted statuses = 200 + 404; a 404 answers unavailable whatever its bytes. -/
def registryRequest : Prop :=
  (∀ r : FvdepCore.Grow.Req, RegistryUrlS (FvdepCore.Grow.Registry.url r)) ∧
    FvdepCore.Grow.Registry.cap = 16777216 ∧
    FvdepCore.Grow.Registry.secs = 60 ∧
    FvdepCore.Grow.Registry.accepts = [200, 404] ∧
    ∀ (r : FvdepCore.Grow.Req) (b : ByteArray),
      FvdepCore.Grow.Registry.answerOf r 404 b = .unavailable

end FvdepLedger.Rows.NextClaims

namespace FvdepLedger.Rows.StartClaims

open FvdepCore FvdepCore.Grow FvdepCore.Ids FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Start.Spec
open FvdepAudit.Grow.Move.Spec FvdepAudit.Grow.Select.Spec

/-- U13 A3 `startOrder`: a completed run of `start` = `StartRun` (S1's root, created when absent; at
most two rounds — S4's state (the round's premise), `next` = 2^31 = exhausted before any other
effect, S5's settings, S6's snapshot, B6's clock, E5's local result before any base read, else G2's
base read + the selection from the round's earlier answers, F1's floor, one staging directory, the
requests, the pick's archives (I3), the staging's removal issued, then A2's commit over the premise:
another read = the second round from the first one's answers, whose own change = `busy` —; then the
lines). -/
def startOrder : Prop :=
  ∀ (sha sha512 : ByteArray → String) (evs : FvdepAudit.Grow.Run.Spec.Evs) (code : UInt32),
    Plan.Runs (Start.plan sha sha512) evs (some code) ↔ StartRun sha sha512 evs code

/-- U13 N2 `startPrefix`: an interrupted run of `start` = a prefix of a completed one. -/
def startPrefix : Prop :=
  ∀ (sha sha512 : ByteArray → String) (evs : FvdepAudit.Grow.Run.Spec.Evs),
    Plan.Runs (Start.plan sha sha512) evs none → ∃ rest code, StartRun sha sha512 (evs ++ rest) code

/-- U13 N2 + A3 + I7 `startAllowed`: every effect of every run of `start`, completed or interrupted,
is one `StartAllowed` names — G2's git reads, each registry request (16 MiB, 60 s) or archive
request (256 MiB, 300 s; the registry's tarball or a GitHub source archive) into a staging
directory under a root, the commit step's lock, reads, replace + sweep, attempt `<n>`'s files
under `<root>/attempts/<n>` + G1's refs phase at `refs/heads/attempt/<n>`. -/
def startAllowed : Prop :=
  ∀ (sha sha512 : ByteArray → String) (evs : FvdepAudit.Grow.Run.Spec.Evs) (r : Option UInt32),
    Plan.Runs (Start.plan sha sha512) evs r → ∀ x ∈ evs, StartAllowed x.1

/-- U13 A3 + A2 `startCommit`: a write decision of `start`'s commit (over the re-read state `st` at
the commit's clock reading `now`, the staged inputs of the pick's request, document, package
archive + source) = `CommitS`: attempt `st.next` opened as A3's change at `now` (`next` below
2^31, no live open attempt, B2 at `now`, the pick's premises), the settled attempts + the opened
one, `next` + 1; attempt `st.next`'s files; its ref created at the base. -/
def startCommit : Prop :=
  ∀ (sha : ByteArray → String) (root : String) (cfg : Config) (p : Pick) (base : Commit) (r : Req)
    (doc : Registry.Doc) (pkg : ByteArray) (src : SrcS) (st : State) (now : Nat) (next : State)
    (ops : List Op) (refs : List RefOp) (out : List String),
    Start.decide root cfg p base (stagedS sha r doc pkg src) st now = .write next ops refs out →
      CommitS sha cfg p base r doc pkg src st now next ops refs

/-- Interface §1's line rule for `start` `startLines`: every text write of every run = lines, each
ending in LF, with no Unicode `Cc` character inside a line. -/
def startLines : Prop :=
  ∀ (sha sha512 : ByteArray → String) (evs : FvdepAudit.Grow.Run.Spec.Evs) (r : Option UInt32),
    Plan.Runs (Start.plan sha sha512) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

/-- U13 E6 `nextStartAgree`: the selection's pick (from any earlier answers, over the base + the
answers) = the attempt `start`'s commit opens over the same state + clock — an attempt number
available (`next` < 2^31), A3's change succeeds with the pick's reservation + premises. -/
def nextStartAgree : Prop :=
  ∀ {α : Type} (c : Config) (st : State) (snap : Option Snapshot) (now : Nat)
    (memo : List (Req × Answer α)) (b : FvdepCore.Index.IndexFile) (ans : Req → Answer α)
    (asks : List Req) (skips : List (Cand × Skip)) (cand : Cand) (key : String) (r : Nat) (x : α)
    (base : Commit) (ins : List Input),
    (select c st snap now memo).trace b ans = (asks, ⟨skips, .pick cand key r x⟩) →
      st.next < 2147483648 →
      step c st now (.start (cand.pick key) base ins) =
        .ok
          { st with
            attempts :=
              st.attempts.map (settledS now) ++ [openedS st now r (candPickS cand key) base ins]
            next := st.next + 1 }

/-- U13 E5 + C2 `startReport`: a round's lines = `startLinesS` — a fault or a live open attempt =
its line on stderr alone, exit 2; else the skips' + the result's on stdout, exit 0. -/
def startReport : Prop :=
  ∀ (now : Nat) (o : Out Registry.Doc), Start.report now o = startLinesS now o

/-- U13 I3 + I7 `archiveRequest`: an archive request = one `Rank.request` of 256 MiB, 300 s, status
200 alone; a source archive's URL lies under `https://codeload.github.com/` or PyPI's file host. -/
def archiveRequest : Prop :=
  Start.archiveCap = 268435456 ∧
    Start.archiveSecs = 300 ∧
    Start.archiveAccepts = [200] ∧
    (∀ dir url : String, Start.archive dir url = Rank.request 268435456 300 [200] dir url) ∧
    ∀ (e : Text.Eco) (ms : List (String × FvdepCore.Json.Value)) (u : String),
      Source.sourceOf e ms = .ok u →
        ∃ q,
          u = "https://codeload.github.com/" ++ q ∨
            u = "https://files.pythonhosted.org/packages/" ++ q

end FvdepLedger.Rows.StartClaims

namespace FvdepLedger.Rows.InputClaims

open FvdepCore FvdepCore.Grow FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Download.Spec

/-- U13 A7 `inputOrder`: a completed run of `input <n> <url>` = `InputRun` (S1's root, created when
absent; S4's state, S5's settings, B6's clock, then attempt `n` open + live at that reading with a
free input slot — a refusal = its line, no request —; F3's listings of the attempt's `inputs/`,
`record/` + `record/files/`, F1's floor, one staging directory, I4's request, the staging's removal
issued, then A2's commit, every read its premise; then the lines). -/
def inputOrder : Prop :=
  ∀ (sha : ByteArray → String) (n : Nat) (url : String) (evs : FvdepAudit.Grow.Run.Spec.Evs)
    (code : UInt32),
    Plan.Runs (Download.plan sha n url) evs (some code) ↔ InputRun sha n url evs code

/-- U13 N2 `inputPrefix`: an interrupted run of `input <n> <url>` = a prefix of a completed one. -/
def inputPrefix : Prop :=
  ∀ (sha : ByteArray → String) (n : Nat) (url : String) (evs : FvdepAudit.Grow.Run.Spec.Evs),
    Plan.Runs (Download.plan sha n url) evs none →
      ∃ rest code, InputRun sha n url (evs ++ rest) code

/-- U13 N2 + A7 + I4 + I7 `inputAllowed`: every effect of every run of `input <n> <url>`,
completed or interrupted, is one `InputAllowed` names — the one request to `url` (64 MiB, 300 s)
into a staging directory under a root + its answer's read there, attempt `n`'s three listings,
the commit step's lock, read, replace + sweep, a removal of one name in attempt `n`'s `inputs/`,
`record/` or `record/files/`, its `inputs/` ensured + a file put there. -/
def inputAllowed : Prop :=
  ∀ (sha : ByteArray → String) (n : Nat) (url : String) (evs : FvdepAudit.Grow.Run.Spec.Evs)
    (r : Option UInt32),
    Plan.Runs (Download.plan sha n url) evs r → ∀ x ∈ evs, InputAllowed n url x.1

/-- U13 A7 + A2 `inputCommit`: a write decision of `input`'s commit (over the re-read state `st` at
the commit's clock reading `now`, the bytes `b`, their SHA-256 `h`, the listings `d`) =
`InputCommitS`: attempt `n` open + live at `now` with fewer than 16 inputs + the name new to
them; every attempt numbered `n` with the input appended (stored at `now`, the URL whole); the
attempt's unnamed files removed, `inputs/` ensured, the input put; no ref; A7's line. -/
def inputCommit : Prop :=
  ∀ (cfg : Config) (n : Nat) (url : String) (b : ByteArray) (h : String) (d : Overview.Dirs)
    (st : State) (now : Nat) (next : State) (ops : List Op) (refs : List RefOp) (out : List String),
    Download.decide cfg n url b h d st now = .write next ops refs out →
      InputCommitS n url b h d st now next ops refs out

/-- Interface §1's line rule for `input` `inputLines`: every text write of every run = lines, each
ending in LF, with no Unicode `Cc` character inside a line. -/
def inputLines : Prop :=
  ∀ (sha : ByteArray → String) (n : Nat) (url : String) (evs : FvdepAudit.Grow.Run.Spec.Evs)
    (r : Option UInt32),
    Plan.Runs (Download.plan sha n url) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

/-- U13 I4 + I7 `inputRequest`: an input request's cap = 64 MiB, its time = 300 s, its accepted
status = 200 alone. -/
def inputRequest : Prop :=
  Download.inputCap = 67108864 ∧ Download.inputSecs = 300 ∧ Download.inputAccepts = [200]

end FvdepLedger.Rows.InputClaims

namespace FvdepLedger.Rows.FinishClaims

open FvdepCore FvdepCore.Grow FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Finish.Spec

/-- U13 A6 + A8 `finishOrder`: a completed run of `finish <n> --decline|--abandon <reason>` (mode
`.decline` | `.abandon` with the reason) | `attach <n>` (mode `.attach`) = `FinishRun` (S1's
root, created when absent; S4's state, S5's settings, B6's clock, then A4's fence at that reading
— a refusal = its line —; F3's listings of the attempt's directories, R3's intake of its
`drop/`, then A2's commit with F1's floor + F3's sweep, every read its premise; then the
lines). -/
def finishOrder : Prop :=
  ∀ (sha : ByteArray → String) (m : Finish.Mode) (n : Nat) (evs : FvdepAudit.Grow.Run.Spec.Evs)
    (code : UInt32), Plan.Runs (Finish.plan sha m n) evs (some code) ↔ FinishRun sha m n evs code

/-- U13 N2 `finishPrefix`: an interrupted run of `finish` | `attach` = a prefix of a completed
one. -/
def finishPrefix : Prop :=
  ∀ (sha : ByteArray → String) (m : Finish.Mode) (n : Nat) (evs : FvdepAudit.Grow.Run.Spec.Evs),
    Plan.Runs (Finish.plan sha m n) evs none → ∃ rest code, FinishRun sha m n (evs ++ rest) code

/-- U13 N2 + A6 + A8 + R3 `finishAllowed`: every effect of every run of `finish` | `attach`,
completed or interrupted, is one `FinishAllowed` names — attempt `n`'s four listings, a read of
one of its drop files (64 MiB), the commit step's lock, read, replace + sweep, a removal of one
name in attempt `n`'s `inputs/`, `record/` or `record/files/`, its `record/files/` ensured + a
copy put there; no request, no git call. -/
def finishAllowed : Prop :=
  ∀ (sha : ByteArray → String) (m : Finish.Mode) (n : Nat) (evs : FvdepAudit.Grow.Run.Spec.Evs)
    (r : Option UInt32), Plan.Runs (Finish.plan sha m n) evs r → ∀ x ∈ evs, FinishAllowed n x.1

/-- U13 A6 + A8 + A2 + R3 `finishCommit`: a write decision of the commit (over the re-read state
`st` at the commit's clock reading `now`, the drop's items, the listings `d`) =
`FinishCommitS`: A4's fence passing at `now`; the drop's new items (a recorded name with other
bytes = the batch refused), at least one for `attach`; the mode's change (`finish`: the end at
`now` with the new files recorded; `attach`: the new files appended); the attempt's unnamed
files removed + the new files copied into `record/files/`; no ref; the mode's lines. -/
def finishCommit : Prop :=
  ∀ (cfg : Config) (m : Finish.Mode) (n : Nat) (items : List Drop.Item) (d : Overview.Dirs)
    (st : State) (now : Nat) (next : State) (ops : List Op) (refs : List RefOp) (out : List String),
    Finish.decide cfg m n items d st now = .write next ops refs out →
      FinishCommitS cfg m n items d st now next ops refs out

/-- U13 A8 `attachKeep`: nothing written at the commit = an `attach` whose drop holds no new
file for an attempt passing A4's `attach` fence; no line. -/
def attachKeep : Prop :=
  ∀ (cfg : Config) (m : Finish.Mode) (n : Nat) (items : List Drop.Item) (d : Overview.Dirs)
    (st : State) (now : Nat) (out : List String),
    Finish.decide cfg m n items d st now = .keep out → KeepS m n items st now out

/-- Interface §1's line rule for `finish` + `attach` `finishLines`: every text write of every
run = lines, each ending in LF, with no Unicode `Cc` character inside a line. -/
def finishLines : Prop :=
  ∀ (sha : ByteArray → String) (m : Finish.Mode) (n : Nat) (evs : FvdepAudit.Grow.Run.Spec.Evs)
    (r : Option UInt32),
    Plan.Runs (Finish.plan sha m n) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

end FvdepLedger.Rows.FinishClaims

namespace FvdepLedger.Rows.GrowDropClaims

open FvdepCore FvdepCore.Grow

/-- U13 R3 `dropIntake`: the intake of an attempt's `drop/`, whatever continues it, runs exactly
as `DropS` (the listing without following a link, the entries checked in name-byte order, the
count + the batch's listed bytes, then each file read once within the caps), the continuation's
runs following with the items read. -/
def dropIntake : Prop :=
  ∀ (sha : ByteArray → String) (root : String) (n : Nat) (k : List Drop.Item → Plan Outcome)
    (evs : FvdepAudit.Grow.Run.Spec.Evs) (res : Outcome)
    (P : List Drop.Item → FvdepAudit.Grow.Run.Spec.Evs → Prop),
    (∀ items rest, Plan.Runs (k items) rest (some res) ↔ P items rest) →
      (Plan.Runs (Drop.intake sha root n k) evs (some res) ↔
        FvdepAudit.Grow.Drop.Spec.DropS sha root n evs res P)

/-- U13 R3 `dropFresh`: at the commit the items meet the attempt's recorded files as `freshS`: a
recorded name with the same size + SHA-256 = nothing, with others = the batch refused, a new name
kept. -/
def dropFresh : Prop :=
  ∀ (fs : List Rec) (is : List Drop.Item), Drop.fresh fs is = FvdepAudit.Grow.Drop.Spec.freshS fs is

end FvdepLedger.Rows.GrowDropClaims

namespace FvdepLedger.Rows.GrowAdmitClaims

open FvdepCore FvdepCore.Grow FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Judging.Spec

/-- U13 A5 `growAdmitOrder`: a completed run of `admit <n>` = `GrowAdmitRun` (S1's root, created
when absent; S4's state, S5's settings, B6's clock, then A4's fence at that reading — a refusal =
its line —; the admit lock, released on every path past it; attempt `n`'s leftover admission
directories' removal issued; R0, the ancestry, G3's delta — a refused path = R2's growth stop
committed at once —; the base's `index.json` (G2's reads at the base, shared: `Base.indexAt`); the
stored inputs re-hashed; F3's listings, R3's intake, F1's floor; one admission directory, R0's clone
+ checkout, the admission's cache; the admission = the runs of A10's bridge `Admit.Bridge.judge`
under `fvdep admit`'s own arguments (shared: `judgeExact` states it); its stderr lines at once; the
directory's removal issued; R2 = `Classify.classify` (shared: `classifyExact`); A2's commit with
F1's floor + F3's sweep, every read its premise, deciding `decideS`; C2's exit for a written state;
then the lines). -/
def growAdmitOrder : Prop :=
  ∀ (sha sha512 : ByteArray → String) (n : Nat) (evs : FvdepAudit.Grow.Run.Spec.Evs)
    (code : UInt32),
    Plan.Runs (Judging.plan sha sha512 n) evs (some code) ↔ GrowAdmitRun sha sha512 n evs code

/-- U13 N2 `growAdmitPrefix`: an interrupted run of `admit <n>` = a prefix of a completed one. -/
def growAdmitPrefix : Prop :=
  ∀ (sha sha512 : ByteArray → String) (n : Nat) (evs : FvdepAudit.Grow.Run.Spec.Evs),
    Plan.Runs (Judging.plan sha sha512 n) evs none →
      ∃ rest code, GrowAdmitRun sha sha512 n (evs ++ rest) code

/-- U13 N2 + A5 + A10 `growAdmitAllowed`: every effect of every run of `admit <n>`, completed or
interrupted, is one `GrowAdmitAllowed` names — attempt `n`'s admit lock, its leftovers' removal,
its git calls (R0's `rev-parse`, the ancestry, the delta, G2's listing + blob reads, a clone into
an admission directory + its checkout), its stored inputs' reads, its listings + drop reads,
`statvfs`, one admission directory + its removal, the admission's cache, an admission effect, the
commit step's lock, read, replace + sweep, attempt `n`'s removals, `record/` + `admission.txt`,
the copies, the refs phase at `refs/heads/admitted/<n>`, an output. -/
def growAdmitAllowed : Prop :=
  ∀ (sha sha512 : ByteArray → String) (n : Nat) (evs : FvdepAudit.Grow.Run.Spec.Evs)
    (r : Option UInt32),
    Plan.Runs (Judging.plan sha sha512 n) evs r → ∀ x ∈ evs, GrowAdmitAllowed n x.1

/-- U13 A5 + A2 + R1–R4 `growAdmitCommit`: a write decision of the commit (over the re-read state
`st` at the commit's clock reading `now`; the class, the admission's stdout lines, the record + its
digest, the drop's items, the listings `d`) = `GrowAdmitCommitS`: A4's fence passing at `now`; a
stop = its `stops` entry, no file, no ref; an end = the drop's new files (a recorded name with
other bytes = the batch refused), the end with them, the attempt's unnamed files removed,
`record/` + `admission.txt`, the copies, `admitted/<n>` = the tip for `admitted` + `drafted`; the
admission's lines + A5's line. -/
def growAdmitCommit : Prop :=
  ∀ (cfg : Config) (n : Nat) (tip : FvdepCore.Ids.Commit) (c : Classify.Class) (out : List String)
    (record : ByteArray) (rh : String) (items : List Drop.Item) (d : Overview.Dirs) (st : State)
    (now : Nat) (next : State) (ops : List Op) (refs : List RefOp) (lines : List String),
    Judging.decide cfg n tip c out record rh items d st now = .write next ops refs lines →
      GrowAdmitCommitS cfg n tip c out record rh items d st now next ops refs lines

/-- U13 A5 + I2 + I3 `growAdmitPackage`: the package a re-hash holds the archive to = the registry
answer read for the target's ecosystem, name + version, that answer naming exactly this version;
the identity = the one it publishes. -/
def growAdmitPackage : Prop :=
  ∀ (t : String) (b : ByteArray) (e : Text.Eco) (h : String),
    Judging.packageOf t b = some (e, h) →
      ∃ x v d,
        Text.Target.parse t = some x ∧
          x.ver = some v ∧
          Registry.answerOf ⟨x.eco, x.pkg, x.ver⟩ 200 b = .found v d ∧ e = x.eco ∧ h = d.digest

/-- Interface §1's line rule for `admit` `growAdmitLines`: every text write of every run = lines,
each ending in LF, with no Unicode `Cc` character inside a line. -/
def growAdmitLines : Prop :=
  ∀ (sha sha512 : ByteArray → String) (n : Nat) (evs : FvdepAudit.Grow.Run.Spec.Evs)
    (r : Option UInt32),
    Plan.Runs (Judging.plan sha sha512 n) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

end FvdepLedger.Rows.GrowAdmitClaims

namespace FvdepLedger.Rows.GrowStatusClaims

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Overview FvdepAudit.Grow.Run.Spec
open FvdepAudit.Grow.Overview.Spec FvdepAudit.Grow.Refs.Spec

/-- U13 C4 `growStatusOrder`: a completed run of `status` = `StatusRun` (S1's root — an absent one
= its one line, exit 0, nothing created —, S4's state, S5's settings, S6's snapshot, B6's clock, the
free space, G4's repository reads, F3's listings, then the report's lines + its exit: 2 while a
record is damaged, else 0). -/
def growStatusOrder : Prop :=
  ∀ (sha : ByteArray → String) (json : Bool) (evs : FvdepAudit.Grow.Run.Spec.Evs) (code : UInt32),
    Plan.Runs (Overview.plan sha json) evs (some code) ↔ StatusRun json sha evs code

/-- U13 N2 `growStatusPrefix`: an interrupted run of `status` = a prefix of a completed one. -/
def growStatusPrefix : Prop :=
  ∀ (sha : ByteArray → String) (json : Bool) (evs : FvdepAudit.Grow.Run.Spec.Evs),
    Plan.Runs (Overview.plan sha json) evs none → ∃ rest code, StatusRun json sha (evs ++ rest) code

/-- U13 N2 + C4 `growStatusAllowed`: every effect of every run of `status`, completed or
interrupted, is one `StatusAllowed` names — read-only (no lock, root creation, state write,
publish, sweep, staging, request or monotonic clock), each git run one of G4's three reads under
G1's options, each listing F3's. -/
def growStatusAllowed : Prop :=
  ∀ (sha : ByteArray → String) (json : Bool) (evs : FvdepAudit.Grow.Run.Spec.Evs)
    (r : Option UInt32), Plan.Runs (Overview.plan sha json) evs r → ∀ x ∈ evs, StatusAllowed x.1

/-- Interface §1's line rule for `status` `growStatusLines`: every text write of every run = lines,
each ending in LF, with no Unicode `Cc` character inside a line. -/
def growStatusLines : Prop :=
  ∀ (sha : ByteArray → String) (json : Bool) (evs : FvdepAudit.Grow.Run.Spec.Evs)
    (r : Option UInt32),
    Plan.Runs (Overview.plan sha json) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

/-- U13 C4 + G4 + F2 + F3 `growStatusReport`: the report `status` prints = `reportS` — B1's used
minutes, the open attempt + its lost ref, the 10 latest ends, G4's verdicts + lines, the oldest
unmerged age, F3's orphans + damaged records. -/
def growStatusReport : Prop :=
  ∀ (cfg : Config) (st : State) (snap : Option Snapshot) (s : Seen),
    FvdepCore.Grow.Overview.judge cfg st snap s = reportS cfg st snap s

/-- U13 G4 `refsReadExact`: `for-each-ref`'s output is read exactly — git's measured layout of
well-formed refs (40 lowercase hex, SP, a `refs/heads/` name of bytes above the space but DEL, LF),
in input order (no sort check); anything outside the layout refused. -/
def refsReadExact : Prop :=
  ∀ (b : ByteArray) (rs : List Refs.Ref),
    Refs.read b = some rs ↔ b.data.toList = layoutS rs ∧ ∀ r ∈ rs, RefWF r

/-- U13 F3 `refsDecimalExact`: an attempt directory's or ref's number = exactly the canonical
digits of a number ≥ 1. -/
def refsDecimalExact : Prop :=
  ∀ (s : List UInt8) (n : Nat), Refs.decimal s = some n ↔ s = FvdepCore.Library.digits n ∧ 0 < n

/-- U13 F3 + G4 `refsOursExact`: growth's ref names = exactly `refs/heads/attempt/<n>` +
`refs/heads/admitted/<n>`, `<n>` the canonical digits of a number ≥ 1. -/
def refsOursExact : Prop :=
  ∀ (name : List UInt8) (k : Refs.Kind) (n : Nat),
    Refs.ours name = some (k, n) ↔ name = familyS k ++ FvdepCore.Library.digits n ∧ 0 < n

end FvdepLedger.Rows.GrowStatusClaims

namespace FvdepLedger.Rows.RecordClaims

open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc FvdepCore.Lifecycle FvdepAudit.Doc.Spec
  FvdepAudit.Lifecycle.Spec FvdepAudit.Lifecycle.Record.Spec
open FvdepAudit.Index.Spec (withoutFinalLF)

/-- U11 L2: a record's JSON is exactly its layout, written apart. -/
def recordEncodeExact : Prop := ∀ (r : Record), r.toJson = recordLayout r

/-- U11 L2 + L7: on a J1-valid value the D5 walk finds no violation exactly when the value is the
layout of a record whose every node is well formed. -/
def recordSchemaExact : Prop :=
  ∀ (v : Value) (_hv : FvdepAudit.Json.Spec.Valid v),
    firstViolation recordTy v = none ↔ ∃ r, RecordNodeWF r ∧ v = recordLayout r

/-- U11 L3: on a J1-valid value, `Record.ofJson key` accepts exactly the layouts of records well
formed for the store `key` (`RecordWellFormed`), returning that record. -/
def recordDecodeOk : Prop :=
  ∀ (key : String) (v : Value) (_hv : FvdepAudit.Json.Spec.Valid v) (r : Record),
    Record.ofJson key v = .ok r ↔ RecordWF key r ∧ v = recordLayout r

/-- U11 L3: `Record.ofJson key` refuses with the walk's first violation, else the first relational
violation (the document's, the observed notices', the unobserved document notices', the source's,
in order). -/
def recordDecodeError : Prop :=
  ∀ (key : String) (v : Value) (_hv : FvdepAudit.Json.Spec.Valid v) (e : DocError),
    Record.ofJson key v = .error e ↔
      firstViolation recordTy v = some e ∨
        ∃ r,
          RecordNodeWF r ∧
            firstViolation recordTy v = none ∧
            v = recordLayout r ∧ (recordViolations key r).head? = some e

/-- U11 L2: a well-formed record's JSON is a J1-valid value. -/
def recordValid : Prop :=
  ∀ (key : String) (r : Record) (_h : RecordWF key r), FvdepAudit.Json.Spec.Valid r.toJson

/-- U11 L2: each record field's general type in the schema data = L2's, written apart. -/
def recordKindsExact : Prop := kindTable "" [] recordTy = recordKinds

/-- U11 L2 + L4: `encodeRecord` refuses a record outside `RecordWellFormed` for its own source,
else returns its canonical text + LF. -/
def recordEncodeBytes : Prop :=
  ∀ (r : Record) (b : ByteArray), encodeRecord r = .ok b ↔ RecordWF r.source r ∧ b = recordBytes r

/-- U11 L4: `encodeRecord` refuses with the first violation of the record's layout: the walk's,
else the first relational one. -/
def recordEncodeError : Prop :=
  ∀ (r : Record) (e : DocError),
    encodeRecord r = .error e ↔
      firstViolation recordTy (recordLayout r) = some e ∨
        firstViolation recordTy (recordLayout r) = none ∧
          (recordViolations r.source r).head? = some e

/-- U11 L7 `recordExact`: a well-formed record's bytes decode back to it. -/
def recordBytesEncode : Prop :=
  ∀ (key : String) (r : Record) (_h : RecordWF key r), decodeRecord key (recordBytes r) = .ok r

/-- U11 L3 + L7: `decodeRecord key` accepts exactly the bytes whose text (one final LF removed) J
decodes to the layout of a record well formed for `key`, returning that record. -/
def recordBytesOk : Prop :=
  ∀ (key : String) (b : ByteArray) (r : Record),
    decodeRecord key b = .ok r ↔ decode (withoutFinalLF b) = .ok (recordLayout r) ∧ RecordWF key r

/-- U11 L3 + L7: a document refusal of `decodeRecord key` = the first violation of the value J
decodes from the bytes (one final LF removed): the walk's, else the first relational one. -/
def recordBytesDoc : Prop :=
  ∀ (key : String) (b : ByteArray) (e : DocError),
    decodeRecord key b = .error (.doc e) ↔
      ∃ v,
        decode (withoutFinalLF b) = .ok v ∧
          (firstViolation recordTy v = some e ∨
            ∃ r,
              RecordNodeWF r ∧
                firstViolation recordTy v = none ∧
                v = recordLayout r ∧ (recordViolations key r).head? = some e)

/-- U11 L3 + L7: a text refusal of `decodeRecord key` = J's refusal of the bytes (one final LF
removed). -/
def recordBytesText : Prop :=
  ∀ (key : String) (b : ByteArray) (j : DecodeError),
    decodeRecord key b = .error (.text j) ↔ decode (withoutFinalLF b) = .error j

/-- U11 L3 + L7: L3's typed read is valid exactly for the bytes fvdep writes — the canonical
printing of a record well formed for the store, read from a regular file within the read's cap —,
returning that record. -/
def recordReadExact : Prop :=
  ∀ (key : String) (o : FvdepCore.Project.FileObs) (r : Record),
    readRecord key o = .valid r ↔ o = .bytes (recordBytes r) ∧ RecordWF key r

/-- U11 L3: L3's typed read is absent (never fetched) for `ENOENT` alone; every other observation
is valid (`recordReadExact`) or damaged. -/
def recordReadAbsent : Prop :=
  ∀ (key : String) (o : FvdepCore.Project.FileObs), readRecord key o = .absent ↔ o = .absent

/-- U11 L4 + L7 `observedMonotone`: the prior observed notices (none: `[]`) are a prefix of the
new record's. -/
def observedMonotone : Prop :=
  ∀ (key : String) (prev : Option Record) (doc : Feed) (c : Commit) (t : String),
    (prev.map (·.observed)).getD [] <+: (afterFetch key prev doc c t).observed

/-- U11 L4 + L7 `observedCovers`: every notice of the fetched document is in the new record's
observed list. -/
def observedCovers : Prop :=
  ∀ (key : String) (prev : Option Record) (doc : Feed) (c : Commit) (t : String),
    ∀ n ∈ doc.notices, n ∈ (afterFetch key prev doc c t).observed

/-- U11 L4 + L7 `transitionExact`: over a prior record well formed for the store (or none), a
well-formed document, a digest key + a UTC time, the transition = the record written apart
(`afterFetchS`) with its canonical bytes, or the cap's refusal when those bytes pass 4 MiB. -/
def transitionExact : Prop :=
  ∀ (key : String) (prev : Option Record) (doc : Feed) (c : Commit) (t : String)
    (_hp : ∀ p, prev = some p → RecordWF key p) (_hd : LifecycleWF doc) (_hk : DigestText key)
    (_ht : UtcText t),
    transition key prev doc c t =
      if (recordBytes (afterFetchS key prev doc c t)).size ≤ 4194304 then
        .write (afterFetchS key prev doc c t) (recordBytes (afterFetchS key prev doc c t))
      else .overCap

end FvdepLedger.Rows.RecordClaims

namespace FvdepLedger.Rows.PackageGrammarClaims

open FvdepAudit.Package.Grammar.Spec

/-- U10 I3: `nameText` on a name of string components = those components (`compsS`, written
apart) joined by `.`. -/
def nameTextPlain : Prop :=
  ∀ (n : Lean.Name) (cs : List String),
    compsS n = some cs → FvdepCore.Package.Grammar.nameText n = ".".intercalate cs

/-- U10 P2: `isPackageId` decides the profile id grammar, written apart. -/
def packageIdExact : Prop :=
  ∀ (s : String), FvdepCore.Package.Grammar.isPackageId s = true ↔ PackageIdText s

/-- U10 P5: `isOpName` decides the operation name grammar. -/
def opNameExact : Prop := ∀ (s : String), FvdepCore.Package.Grammar.isOpName s = true ↔ OpNameText s

/-- U10 P5: `isDevName` decides the deviation name grammar. -/
def devNameExact : Prop :=
  ∀ (s : String), FvdepCore.Package.Grammar.isDevName s = true ↔ DevNameText s

/-- U10 P6: `isPlainText` decides a plain name (T3's components joined by `.`, ≤ 1,024 bytes). -/
def plainNameExact : Prop :=
  ∀ (s : String), FvdepCore.Package.Grammar.isPlainText s = true ↔ PlainNameText s

/-- U10 P10: `isRuntime` decides `<name> <version>`. -/
def runtimeExact : Prop :=
  ∀ (s : String), FvdepCore.Package.Grammar.isRuntime s = true ↔ RuntimeText s

/-- U10 P10: `isOption` decides `<key>=<value>`'s syntax + sizes (P10's `Cc` exclusion = its
callers': `validate`'s P10 row + I3's `ProfileRowWF`). -/
def optionExact : Prop := ∀ (s : String), FvdepCore.Package.Grammar.isOption s = true ↔ OptionText s

/-- U10 P10: an option's key = the characters before its first `=`. -/
def optionKeyExact : Prop := ∀ (s : String), FvdepCore.Package.Grammar.keyOf s = optKey s

/-- U10 P10: `isArtifact` decides an artifact digest. -/
def artifactExact : Prop :=
  ∀ (s : String), FvdepCore.Package.Grammar.isArtifact s = true ↔ ArtifactText s

/-- U10 R3: `isProfileModule` decides a profile entry module's form (the area left to the row). -/
def profileModuleExact : Prop :=
  ∀ (s : String), FvdepCore.Package.Grammar.isProfileModule s = true ↔ ProfileModuleText s

/-- T3's component check, copied (the grammar module cannot import the manifest module): the same
function. -/
def componentSame : Prop := FvdepCore.Package.Grammar.isComp = FvdepCore.Manifest.isComponent

end FvdepLedger.Rows.PackageGrammarClaims

namespace FvdepLedger.Rows.ProfileTargetClaims

open FvdepAudit.Package.Grammar.Spec

/-- U10 C1 `targetExact`: `ProfileRef.parse` accepts exactly a P2 id (`PackageIdText`), alone or
followed by `@` + a canonical entry version, each back to its reference — print ∘ parse = id on
accepted text, parse ∘ print = id on every reference with a P2 id. -/
def targetExact : Prop :=
  ∀ (s : String) (r : FvdepCore.Package.ProfileRef),
    FvdepCore.Package.ProfileRef.parse s = some r ↔
      PackageIdText r.id ∧ s = r.version.elim r.id fun v => r.id ++ "@" ++ toString v

end FvdepLedger.Rows.ProfileTargetClaims

namespace FvdepLedger.Rows.RegistryClaims

open Lean FvdepCore.Index.Registry FvdepAudit.Registry.Spec

/-- U4 C2 + C8 `RegistryDecodeExact` (U10 R4: through registry module `reg`): the walk reads `e` as
`f` (under `let` values `env`, unfolding `p` + `reg`'s definitions) to `v` exactly when the
accepted-forms relation, written apart, relates them. -/
def registryDecodeExact : Prop :=
  ∀ (F : Facts) (reg : Name) (f : Form) (e : Expr) (env : List Expr) (p : List Name) (v : Val),
    decode F reg f e env p = .ok v ↔ Denotes F reg f e env p v

/-- U4 C2 + U10 R4: the registry lists as read (`readRaw`), mapped to their records
(`Lists.ofRaw`), are `r` exactly when the registry list constants denote `r`'s records (their
layouts, written apart): `modules`, `profiles`, `notices` + `removed` through `Fvdep.Registry`, the
preview `profiles` through `FvdepPreview.Registry` when that module is observed, else none. -/
def registryReadExact : Prop :=
  ∀ (F : Facts) (r : Lists), (readRaw F).map Lists.ofRaw = .ok r ↔ RegistryDenotes F r

/-- U4 C2 + C5: `readProofs` returns `pr` exactly when the proof registry constant denotes `pr`'s
layout. -/
def registryProofsExact : Prop :=
  ∀ (F : Facts) (c : Name) (pr : Proofs), readProofs F c = .ok pr ↔ ProofsAt F c pr

/-- U4 C2 + U10 R1: the shipped record forms = `Fvdep.Registry.Types.V1`'s +
`Fvdep.Registry.ProfileTypes.V1`'s field order, written apart. -/
def registryFormsExact : Prop :=
  moduleForm = moduleFormSpec ∧
    noticeForm = noticeFormSpec ∧
    removedForm = removedFormSpec ∧
    proofsForm = proofsFormSpec ∧
    profileForm = profileFormSpec ∧
    operationForm = operationFormSpec ∧ deviationForm = deviationFormSpec

/-- U4 C2 + C8 `ReencodeExact`: a list literal decodes back to the values written, over plain forms
(no `entry`/`any` position: `Plain`) + values of their shape (`Fits`). -/
def registryReencodeExact : Prop :=
  ∀ (F : Facts) (reg : Name) (f : Form) (vs : List Val) (env : List Expr) (p : List Name)
    (_hp : Plain f) (_hv : ∀ v ∈ vs, Fits f v),
    decode F reg (.list f) (listLiteral f vs) env p = .ok (listVal vs)

/-- U10 R4 + U4 C-registry: the certificate's lists = `certificateS` (written apart): `modules` +
the root `profiles` (entry annotations dropped), the preview `profiles` exactly when its module is
observed, `notices`, `removed`, each with its constant + element form. -/
def registryCertificateSelect : Prop := ∀ (r : RawLists), certificate r = certificateS r

/-- U4 C2 + C8 `ReencodeExact` (the certificate; U10 R4): every list `certificate` writes back —
`modules`' + both profile lists' records (entry annotations dropped; the preview list when its
module is observed), `notices`, `removed` — decodes from its literal to exactly the values
written. -/
def registryCertificateExact : Prop :=
  ∀ (F : Facts) (reg : Name) (r : RawLists) (env : List Expr) (p : List Name)
    (_h : readRaw F = .ok r) (c : Name) (f : Form) (vs : List Val)
    (_hc : (c, f, vs) ∈ certificate r),
    decode F reg (.list f) (listLiteral f vs) env p = .ok (listVal vs)

end FvdepLedger.Rows.RegistryClaims

namespace FvdepLedger.Rows.BudgetClaims

open Lean FvdepCore.Index.Registry FvdepAudit.Index.Budget.Spec

/-- U7 B5 `decodeBudget`: a walk's countdown = its expanded size against the budget — every node at
every use (a `let` value at each of its variables, an `<M>.entry` value or a registry-module
definition at each reference, once per path as C2 unfolds): the budget left, or `none` past it (a
refusal only with the budget spent). -/
def decodeBudget : Prop :=
  ∀ (F : Facts) (reg : Name) (k : Nat) (e : Expr) (env : List Expr) (p : List Name),
    withinF F reg k e env p =
      if sizeF F reg e env p ≤ k then some (k - sizeF F reg e env p) else none

end FvdepLedger.Rows.BudgetClaims

namespace FvdepLedger.Rows.ByNameClaims

open FvdepCore.Index

/-- U4 C8 `byNameFind`: an indexed lookup under a condition = the list's first match. -/
def byNameFind : Prop :=
  ∀ (α : Type) (key : α → Lean.Name) (xs : List α) (i : ByName key xs) (n : Lean.Name)
    (p : α → Bool), i.find? n p = xs.find? fun x => key x == n && p x

/-- U4 C8 `byNameFirst`: an indexed lookup by name alone = the list's first match. -/
def byNameFirst : Prop :=
  ∀ (α : Type) (key : α → Lean.Name) (xs : List α) (i : ByName key xs) (n : Lean.Name),
    i.first? n = xs.find? fun x => key x == n

end FvdepLedger.Rows.ByNameClaims

namespace FvdepLedger.Rows.ObserveClaims

open Lean FvdepCore.Admit FvdepCore.Index.Registry FvdepCore.Index.Rules

/-- U7 B4a `abiAdapter`: V5 over the observed class's facts slot = V5 over the facts of the kernel's
inferred type the class stands for (the driver answers `AbiType.classOf`; the join stores
`toFacts`). -/
def abiAdapter : Prop :=
  ∀ (F G : Facts) (a spec : Name) (t : Option Expr),
    abiTypeOf? F a spec = some (AbiType.classOf t).toFacts →
      abiTypeOf? G a spec = some t → abiTypeCheck F a spec = abiTypeCheck G a spec

/-- U7 B4a `questionsRead`: a well-formed request's canonical text reads back exactly (the driver's
intake of the supervisor's questions). -/
def questionsRead : Prop :=
  ∀ (q : Questions) (_h : q.ok = true), readQuestions (FvdepCore.Json.print q.toJson) = some q

/-- U7 B4a `questionsExact`: whatever `readQuestions` accepts is the canonical text of a well-formed
request. -/
def questionsExact : Prop :=
  ∀ (b : ByteArray) (q : Questions) (_h : readQuestions b = some q),
    q.ok = true ∧ FvdepCore.Json.print q.toJson = b

/-- U7 B4a `answersRead`: well-formed answers' canonical text reads back exactly (the driver's
printed document, as the supervisor reads it). -/
def answersRead : Prop :=
  ∀ (a : Answers) (_h : a.ok = true), readAnswers (FvdepCore.Json.print a.toJson) = some a

/-- U7 B4a `answersExact`: whatever `readAnswers` accepts is the canonical text of well-formed
answers (another spelling of the same value is refused). -/
def answersExact : Prop :=
  ∀ (b : ByteArray) (a : Answers) (_h : readAnswers b = some a),
    a.ok = true ∧ FvdepCore.Json.print a.toJson = b

/-- U7 B4a `literalTable`: a certificate literal's node table denotes that very literal (the driver
checks the literal fvdep decoded, never another). -/
def literalTable : Prop :=
  ∀ (e : Expr) (ns : List Node) (_h : table e = some ns), literal ns = some e

/-- U7 B4a `observeIntake`: the intake accepts exactly the canonical, well-formed answers to this
very request — its digest echoed + one answer per question of each kind. -/
def observeIntake : Prop :=
  ∀ (q : Questions) (d : String) (b : ByteArray) (a : Answers),
    observeRead q d b = .ok a ↔
      readAnswers b = some a ∧
        a.request = d ∧
        a.names.length = q.names.length ∧
        a.abi.length = q.abi.length ∧
        a.compat.length = q.compat.length ∧
        a.certificate.length = q.certificate.length ∧ a.records.length = q.records.length

end FvdepLedger.Rows.ObserveClaims

namespace FvdepLedger.Rows.ObserveClaims

open Lean FvdepCore.Admit FvdepCore.Export FvdepCore.Judge FvdepCore.Index FvdepCore.Index.Registry
  FvdepCore.Index.Rules FvdepCore.Index.Command FvdepAudit.Judge.Statement.Spec
  FvdepAudit.Admit.Observe.Spec

/-- U7 B4a (a)–(e) `questionsAsked` (reviewer-26 J8 + J10; reviewer-27 A1-2): a request always
exists; it asks about each constant of e1 in the reader's order (the join's positions: answer `i`
belongs to constant `i`), none else, each entry's (ABI shape, spec), each compat entry's (spec, the
first listed target's spec), each certificate literal (its table denotes that literal) + the six
record types (U10 R4). -/
def questionsAsked : Prop :=
  ∀ (t : Tables) (r : RawLists),
    ∃ q,
      questionsOf (e1Names t) r = some q ∧
        q.names = (constsS t).map Prod.fst ∧
        (∀ n, n ∈ q.names ↔ ∃ e, Named t n e) ∧
        (∀ x, x ∈ q.abi ↔ AbiAsked (Lists.ofRaw r) x) ∧
        (∀ x, x ∈ q.compat ↔ CompatAsked (Lists.ofRaw r) x) ∧
        q.certificate.map (fun y => (y.1, literal y.2)) =
          (certificate r).map (fun x => (x.1, some (listLiteral x.2.1 x.2.2))) ∧
        q.records = recordTypesS

/-- B4a's wire kind table: `DKind.toDecl` = `declKindS` (written apart) on every kind. -/
def kindTable : Prop := ∀ (k : DKind), k.toDecl = declKindS k

/-- B4a's wire safety table: `DSafety.toDecl` = `safetyS` (written apart) on every mark. -/
def safetyTable : Prop := ∀ (s : DSafety), s.toDecl = safetyS s

/-- U7 B5 `joinExact` (reviewer-26 J11 + J11-2): on answers of the request's length, a successful
join holds, for each e1 constant at its position, the declaration its own answer makes with e1's
type, value + universe parameters (`mainS`) and the companion it names (`compS`) — every real row
before any synthetic companion, a companion an e1 row already declares dropped
(`withCompanionsS`) —, the modules + entry files as given, no axiom list, and each ABI, compat,
record + certificate answer paired with its own question by position. -/
def joinExact : Prop :=
  ∀ (t : Tables) (q : Questions) (a : Answers) (mods : List ModFacts) (files : List String)
    (o : Observed) (_hlen : a.names.length = (constsS t).length)
    (_h : observed t q a mods files = .ok o),
    (∃ ps : List (Registry.Decl × List Registry.Decl),
        o.facts.decls = withCompanionsS (ps.map (·.1)) (ps.flatMap (·.2)) ∧
          ps.length = (constsS t).length ∧
          ∀ i n e,
            (constsS t)[i]? = some (n, e) →
              ∃ x ty lps,
                AnsweredAt t a i n e x ty lps ∧ ps[i]? = some (mainS t n e x ty lps, compS n x)) ∧
      o.facts.modules = mods ∧
      o.facts.entryFiles = files ∧
      o.axioms = [] ∧
      o.facts.abiType = (q.abi.zip a.abi).map (fun x => (x.1, x.2.toFacts)) ∧
      o.facts.specDefeq = (q.compat.zip a.compat).filterMap (fun x => x.2.map (x.1, ·)) ∧
      o.fields = q.records.zip a.records ∧
      o.certified = (q.certificate.zip a.certificate).map fun x => (x.1.1, x.2)

end FvdepLedger.Rows.ObserveClaims

namespace FvdepLedger.Rows.CheckClaims

open Lean FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Judge
  FvdepCore.Index FvdepCore.Workflow FvdepCore.Workflow.Check FvdepAudit.Workflow.Check.Spec
open FvdepCore.Doc.Answer (jsonLine)

/-- U8 C2–C11 `checkOrder`: a completed run of `fvdep check` = exactly a run written apart
(`CheckRun`): C2's order (the project, the manifest + the requested ids, the lock, W1's cache
check, the pinned snapshot + its toolchain + `index.json`, the library source's lifecycle record
(U11 S1 + S3: the store, L3's read; damaged = `io`), the Lake pin's line, the one capture +
T1 + K4 + the library's rows for a request holding a proof entry, T1 alone for one holding
differential entries alone), then each requested entry in manifest order (a proof entry: C3's row +
discovery + coherence + digests + projection, C4's barrier, C5's view + E3 export + spec + ABI
shape + checks + key, C6's phases + the exports re-hashed + S → G → A + K once + E5; a differential
entry, C7: the row + discovery + coherence + `spec_closure`, its view + E3's + E4's exports, C9's
requests, the oracle's V2 staging + V3 step + V4 merge, the adapter step, E7 over `pair`'s
observations under the key — the frame's digest, statement `""`), the clock once, then C8's writes
over the typed report (`Finished`: text = stdout, then stderr when it holds a line; `--json` = that
stderr, then the envelope, the last write; C11's exit); each preflight stop = `Stopped` (its line,
exit 2; `--json`: then its envelope). Shared with the plan as tested presentation (reviewer-29
R5.3): each message's wording, C4's reason text (`refusedReason`'s fragment + location) +
`refusalCause`, the text renderer `present` over the report (the lock line, P5's
`disagreementText`, the retraction + trust lines); the reason code = `refusalCode`; the report's
typed selection = `checkResults` (R8); the envelope = `jsonResults`. -/
def checkOrder : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs) (code : UInt32),
    Plan.Runs (Check.plan h lim a) evs (some code) ↔ CheckRun h lim a evs code

/-- U8 C3–C6 + U11 T (U11 close) `entryProofExact`: a completed run of one proof entry's stage =
exactly a run written apart (`ProofRun`: C3's row, U11 T's transport, K2's discovery + E2's
coherence + the digests + the projection, C4's barrier, C5's view + exports, C6's phases + the
judge), ending in the module's outcome (`ModOut`: a stop, a barrier refusal — unkeyed —, or a
judged result under its challenge key). -/
def entryProofExact : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry)
    (evs : Evs) (o : ModOut),
    Plan.Runs (entryProof h lim c i e) evs (some o) ↔ ProofRun h lim c i e evs o

/-- U8 C2 `checkPrefix`: an interrupted run of `fvdep check` = a prefix of a complete one. -/
def checkPrefix : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs),
    Plan.Runs (Check.plan h lim a) evs none → ∃ rest code, CheckRun h lim a (evs ++ rest) code

/-- U8 C2 `checkNoWrite`: every effect of every run of `fvdep check`, completed or interrupted, is
the project's selection, a file read (a project file, the library store's `lifecycle.json`: U11 S1,
or the pinned tree's `lifecycle-v1.json`: U11 T3), Lake's parse, the snapshot, a workflow effect
`checkWf` names (W1's destinations, U11 S1's store query, the capture, T1 + K4, the rows, K2's
discovery, the barrier, views, exports, the phases, the kernels, a differential module's view,
exports + oracle and adapter steps, the clock — none writes a project file) or an output; no
`replace`, no writer lock, store lock, feed or record write, no `build-lib` effect. -/
def checkNoWrite : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs) (r : Option UInt32),
    Plan.Runs (Check.plan h lim a) evs r → ∀ x ∈ evs, Allowed x.1

/-- Interface §1's line rule for `fvdep check`, its structural half: every text write of every run
(`out` + `err`) = lines, each ending in LF, with no Unicode `Cc` character inside a line, each
message spelled by `escapeExact`; which message each line carries = shared tested presentation
(reviewer-29 R10). `--json`'s envelope = the one `outBytes` write,
outside this premise: J's canonical text (U3 J4: no raw LF, C0 escaped; U4 C: JSON keeps J4's
escaping) + LF — `checkOrder` + `jsonResults`. -/
def checkLines : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs) (r : Option UInt32),
    Plan.Runs (Check.plan h lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

/-- U8 C3 `checkBarrierFirst`: in every run of `fvdep check`, a later effect of entry `i` (its
view, export, phases or kernels) comes after `i`'s barrier answered accepted (U6 B1's order on
the plan; the phases' internal order = U5's claims + residue). A differential entry's view +
exports = effects of their own kind (`diffView`, `diffExport`: C7, no barrier, no consumer Lean),
outside `EntryLater`. -/
def checkBarrierFirst : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs) (r : Option UInt32),
    Plan.Runs (Check.plan h lim a) evs r →
      ∀ pre x post, evs = pre ++ x :: post → ∀ i, EntryLater i x.1 → ∃ y ∈ pre, BarrierOk h y i

/-- U11 T5 + T6 `transportLineage`: the theorem phase 2's judge checks + its extra sources are a
function of the transport (its descriptor + selected library proof sources) + the manifest's + E3's
names alone — written apart (`transportedS`): none = the manifest's proof + no extra source; a
transport = `FvdepTransport.proof` + the selected sources + `FvdepTransport` (T5's text), or
`schema` naming the first of spec_v + the ABI shape in use that is no plain name. The request, S0's
template + the key built around it: `checkOrder`'s `ResolvedRun` (the key the stage returns:
`entryProofExact`). -/
def transportLineage : Prop :=
  ∀ (tr : Option FvdepCore.Lifecycle.Transport) (implC proofC : String) (spec : Lean.Name)
    (shape : Option Lean.Name),
    FvdepCore.Workflow.Check.transported tr implC proofC spec shape =
      FvdepAudit.Workflow.Check.Spec.transportedS tr implC proofC spec shape

/-- U8 C2 + C3 `captureLineage` (reviewer-29 R7): in every run of `fvdep check`, completed or
interrupted, the capture is issued at most once; and either no event is a barrier or a phases
request, or the run splits after its preflight (`PreflightRun` over the run's own answers, reaching
the context `c`) such that entry `i`'s barrier checks exactly `c`'s `i`-th requested entry's
implementation projection of the capture under the request printed from that projection's names +
digests, `c`'s library rows, the profile limits + T1's fingerprint (its fields: `requestLayout`),
and its phases request compiles that same projection + builds the entry's proof projection, first,
alone without a `proof_for` (U11 T6: a transport adds the selected library proof sources + the
generated module after it: `checkOrder`'s `TransportRun` + `ResolvedRun`). The
key's digests (H3's frames over the same projections) + the exports (the phases' attributed
digests): `checkOrder`'s `ProofRun`; the report's receipt = U2 P3 over that key (`checkResults`,
R8). -/
def captureLineage : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs) (r : Option UInt32),
    Plan.Runs (Check.plan h lim a) evs r →
      (∀ pre x post,
          evs = pre ++ x :: post →
            ∀ d ms,
              x.1 = .workflow (.capture d ms) →
                ∀ y ∈ pre, ∀ d' ms', y.1 ≠ .workflow (.capture d' ms')) ∧
        ((∀ x ∈ evs,
            (∀ i rb fs, x.1 ≠ .workflow (.barrier i rb fs)) ∧
              ∀ i q, x.1 ≠ .workflow (.phases i q)) ∨
          ∃ pre rest c,
            evs = pre ++ rest ∧
              PreflightRun lim a pre (.ok c) ∧
              ∀ x ∈ rest,
                (∀ i rb fs,
                    x.1 = .workflow (.barrier i rb fs) →
                      ∃ e,
                        c.entries[i]? = some e ∧
                          projS c.files e.implModules = some fs ∧
                          rb =
                            FvdepCore.Json.print
                              (FvdepCore.Profile.requestOf .consumer c.rows lim.profile
                                  (fs.map fun y => (y.1, h y.2)) c.fp).toJson) ∧
                  ∀ i q,
                    x.1 = .workflow (.phases i q) →
                      ∃ e,
                        c.entries[i]? = some e ∧
                          projS c.files e.implModules = some q.impl ∧
                          ∃ p,
                            projS c.files e.proofModules = some p ∧
                              p <+: q.proof ∧ (e.proofFor = none → q.proof = p))

/-- U6 P5a (reviewer-29 R7.2): the request the barrier's bytes print, field by field against its
layout written apart — the library rows + the batch modules each a permutation of the given ones
ascending by module name, each module's path = its file (S2), its digest the one given beside its
name; the limits, profile id, role's recipe, role + fingerprint as given. -/
def requestLayout : Prop :=
  ∀ (role : FvdepCore.Profile.Role) (library : List FvdepCore.Profile.LibModule)
    (limits : FvdepCore.Profile.Limits) (mods : List (String × String)) (toolchain : String),
    (FvdepCore.Profile.requestOf role library limits mods toolchain).library.Perm library ∧
      ((FvdepCore.Profile.requestOf role library limits mods toolchain).library.map fun x =>
            x.module).Pairwise
        (· ≤ ·) ∧
      ((FvdepCore.Profile.requestOf role library limits mods toolchain).modules.map fun x =>
            (x.module, x.sha256)).Perm
        mods ∧
      ((FvdepCore.Profile.requestOf role library limits mods toolchain).modules.map fun x =>
            x.module).Pairwise
        (· ≤ ·) ∧
      (∀ x ∈ (FvdepCore.Profile.requestOf role library limits mods toolchain).modules,
        x.path = FvdepCore.Profile.modulePath x.module) ∧
      (FvdepCore.Profile.requestOf role library limits mods toolchain).limits = limits ∧
      (FvdepCore.Profile.requestOf role library limits mods toolchain).profile =
        FvdepCore.Profile.profileId ∧
      (FvdepCore.Profile.requestOf role library limits mods toolchain).recipe = role.recipe ∧
      (FvdepCore.Profile.requestOf role library limits mods toolchain).role = role ∧
      (FvdepCore.Profile.requestOf role library limits mods toolchain).toolchain = toolchain

/-- U8 C4's reason code (reviewer-29 R5.3): U6's typed refusal classed by its rule as written apart
(`refusalCodeS`); the reason's text (the frozen fragment + location) + the cause line = tested
presentation. -/
def refusalCode : Prop :=
  ∀ (impl : List (String × ByteArray)) (f : FvdepCore.Profile.Refusal),
    (refusedReason impl f).code = refusalCodeS f

/-- U8 C8 + C11 + J2 `checkResults` (reviewer-29 R8): the plan's typed report = the report written
apart (`reportS`): each module with a block + object in manifest order — none for an exit-2 module
without negatives —, its verdict + reasons (U2's result; an infrastructure result's negatives),
§5's failed policy clauses (`retracted`, `policy_proof_required`: `required` alone), U2 P1's
policy, P8's retraction from the status snapshot (U11 S1: `snapshotS`), P9's lock state (the lock's
first entry for the module vs the fresh receipt = U2 P3's `receiptOf` over the module's key, the
pin, `verification`, the policy + the clock), the exit-2 causes in manifest order, P5's first
disagreement over a present lock, a PROVEN block, the status head (U11 S2: `statusHeadS`) + C11's
exit (U2's `checkExit` over the fresh results with P8); the text path's exit = the report's; §5's
clauses explain U2 P1 (J2): a verdict meets the saved policy exactly when it is PROVEN or MATCHED
with no failed clause. The text over the report (`present`: the lines' wording) = tested
presentation; `checkOrder`'s `Finished` writes it (+ the envelope) from the report alone. -/
def checkResults : Prop :=
  (∀ (c : Ctx) (t : String) (outs : List (FvdepCore.Manifest.Entry × ModOut)),
      report c t outs = reportS c t outs) ∧
    (∀ r : Report, (present r).2.2 = r.exit.code) ∧
    ∀ (p : Policy) (v : Verdict) (rs : List Reason) (ret : Option Retraction),
      meets p (.verdict v rs) ret = true ↔ (v = .proven ∨ v = .matched) ∧ policyS p v ret = []

/-- U11 S1 + S2 `snapshotExact`: a judging command's one status snapshot = the one written apart
(`snapshotS`: the record's observed operation notices — none without a record: never fetched —,
then the pinned snapshot's, each in order; P8 reads the first match; over a context
`ctxSnapshotS`: the record's, then the context's `prior` notices — `upgrade`'s original pin's
after the pin moved, none for every other command —, then the pinned snapshot's) + its head
(`statusHeadS`: the record's head commit + fetch time, else the pin) — what P8, P9, the report,
`status` + `build-lib` read (`checkResults`, `lockResults`, `statusResults`, `BuildLibRun`,
`upgradeResults`). -/
def snapshotExact : Prop :=
  (∀ (rec : Option FvdepCore.Lifecycle.Record) (i : IndexFile),
      snapshotOf rec i = snapshotS rec i) ∧
    ∀ c : Ctx, c.status = ctxSnapshotS c ∧ c.head = statusHeadS c

/-- U8 J1 + J2 `jsonResults`: a report's envelope is always well-formed (U3 D6: `error` present
exactly at exit 2, `result` within J1's profile, a fetch time in D2's UTC alone) + = J2's layout
written apart
(`envelopeS`: `check`, the exit, the first exit-2 cause, the module objects (§6), nothing written,
no pin move, the status snapshot's head (U11 S2: `headStateS`), the trusted base with a PROVEN
block) whenever that layout is well-formed + every receipt the report carries is within D2 + D3
(`ReceiptsWF`, U3's `ReceiptWF`); else fvdep's own fault — `check`, exit 2, the code `internal`, the
default `result`, no trusted base, the head's state with a UTC fetch time kept (`fallbackS`), no
fetch error (its detail's wording = tested presentation; unreached in every tested run: D1 + the
manifest's + the index's caps bound its strings, the clock's answer is refused outside D2's UTC, the
digests = SHA-256 hex — no theorem bounds it); a stop's envelope = its layout (`stopEnvelopeS`: exit
2, the stop's code + detail, the default `result`) + well-formed; the written-apart report's `error`
is present exactly when its exit is 2. -/
def jsonResults : Prop :=
  (∀ r : Report,
      (envelope r).wellFormed = true ∧
        ((envelopeS r).wellFormed = true ∧ ReceiptsWF r → envelope r = envelopeS r) ∧
        (¬((envelopeS r).wellFormed = true ∧ ReceiptsWF r) →
          (envelope r).command = .check ∧
            (envelope r).exit = .failure ∧
            (envelope r).error.map (·.code) = some .internal ∧
            (envelope r).result = emptyResultS ∧
            (envelope r).trusted = [] ∧ (envelope r).status = fallbackS r.head)) ∧
    (∀ (pin : Option Commit) (st : Stop),
      stopEnvelope pin st = stopEnvelopeS pin st ∧ (stopEnvelope pin st).wellFormed = true) ∧
    ∀ (c : Ctx) (t : String) (outs : List (FvdepCore.Manifest.Entry × ModOut)),
      (envelopeS (reportS c t outs)).error.isSome = ((reportS c t outs).exit == .failure)

/-- U8 C5 (U4 V5a; reviewer-29 R9): the ABI stage yields `r` exactly when `<M>.entry` is a
definition with a value within the budget that C2 reads (no read-through facts) as a record whose
`abi` field is absent (`r = none`) or a name `P.<x>` whose namespace prefix `P` (fvdep's import
reading, not the declaring module: contract C5) lies in `M`'s closure (`r = some (P, P.<x>)`). -/
def entryAbiExact : Prop :=
  ∀ (budget : Nat) (m : ModuleId) (v : EntryVersion) (mods : List Name)
    (ds : List FvdepCore.Export.Decl) (r : Option (Name × Name)),
    FvdepCore.Oracle.entryAbi budget m v mods ds = .ok r ↔
      FvdepAudit.Oracle.Resolve.Spec.AbiOk budget m v mods ds r

/-- U8 C5 + U5b E5: the ABI stage's budget refusal exactly when `<M>.entry` is a definition with a
value whose expanded size passes the budget. -/
def entryAbiBudget : Prop :=
  ∀ (budget : Nat) (m : ModuleId) (v : EntryVersion) (mods : List Name)
    (ds : List FvdepCore.Export.Decl),
    FvdepCore.Oracle.entryAbi budget m v mods ds = .error .budget ↔
      FvdepAudit.Oracle.Resolve.Spec.EntryOver budget m v ds

/-- U8 C5: every other refusal of the ABI stage = the snapshot contradicting itself
(`inconsistent`; its text = tested presentation). -/
def entryAbiRefuses : Prop :=
  ∀ (budget : Nat) (m : ModuleId) (v : EntryVersion) (mods : List Name)
    (ds : List FvdepCore.Export.Decl) (w : FvdepCore.Oracle.Why),
    FvdepCore.Oracle.entryAbi budget m v mods ds = .error w → w = .budget ∨ ∃ s, w = .inconsistent s

/-- U8 Q1: the project's typed stop = the table written apart. -/
def filesProject : Prop := ∀ (c : FvdepCore.Project.Choice), projectDir c = projectS c

/-- U8 Q3 before Lake's parse: the manifest's text or its typed stop = the table written apart. -/
def filesManifestText : Prop :=
  ∀ (dir : String) (o : FvdepCore.Project.FileObs), manifestText dir o = manifestTextS dir o

/-- U8 Q3 after Lake's parse: `validate`'s manifest or its typed stop = the table written apart. -/
def filesManifestOf : Prop :=
  ∀ (dir : String) (r : Except FvdepCore.Manifest.ParseError FvdepCore.Manifest.Tree),
    manifestOf dir r = manifestOfS dir r

/-- U8 Q4: the lock or its typed stop = the table written apart. -/
def filesLock : Prop :=
  ∀ (dir : String) (o : FvdepCore.Project.FileObs), lockOf dir o = lockOfS dir o

/-- U8 Q5: the toolchain check + `index.json` or the typed stop = the table written apart. -/
def filesLibrary : Prop := ∀ (s : FvdepCore.Oracle.Snap), libraryOf s = libraryOfS s

/-- U8 Q5: L's typed refusal = the command's stop as written apart (`Fetch failed` = `fetch_failed`,
a store fault = `io`; never a rendered line read back). -/
def filesSnapshot : Prop := ∀ (r : FvdepCore.Library.Refusal), snapStop r = snapStopS r

/-- U8 Q6: the Lake pin's line = the table written apart. -/
def filesLake : Prop :=
  ∀ (pin : String) (o : FvdepCore.Project.FileObs), lakeLine pin o = lakeLineS pin o

/-- U8 J1 (reviewer-30 M3): an envelope's stdout line = the canonical J text (U3 J4) of its D6
layout + LF — the one wrapper `check` + `lock` write their envelopes through, pinned apart. -/
def jsonLineExact : Prop :=
  ∀ e : FvdepCore.Doc.Envelope,
    (jsonLine e).data.toList =
      FvdepAudit.Json.Spec.canonical (FvdepAudit.Doc.Spec.envelopeLayout e) ++ [10]

/-- U8 K1 + U3 D4 (reviewer-30 L3): `fvdep.lock`'s bytes = the canonical J text of the lock's D4
layout; the read + write cap = 1 MiB. -/
def encodeLockExact : Prop :=
  (∀ l : FvdepCore.Status.Lock,
      (FvdepCore.Doc.encodeLock l).data.toList =
        FvdepAudit.Json.Spec.canonical (FvdepAudit.Doc.Spec.lockLayout l)) ∧
    FvdepCore.Workflow.lockBytes = 1048576

/-- U2 P5 + P6 + U8 C8 (reviewer-30 M1): the selections the report shares with U2 — a module's lock
entries = the lock's receipts naming it, in lock order (P9 compares the first); the manifest P5
reads = the pin + the declarations in manifest order. -/
def selectionsExact : Prop :=
  (∀ (lk : FvdepCore.Status.Lock) (m : FvdepCore.Ids.ModuleId),
      FvdepCore.Status.entriesFor lk m =
        lk.entries.filter fun rc => rc.common.request.decl.module = m) ∧
    ∀ mf : FvdepCore.Manifest.ManifestFile, mf.manifest = ⟨mf.library, mf.modules.map (·.decl)⟩

end FvdepLedger.Rows.CheckClaims

namespace FvdepLedger.Rows.LockClaims

open Lean FvdepCore FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow FvdepCore.Workflow.Check
  FvdepAudit.Workflow.Check.Spec FvdepAudit.Workflow.Lock.Spec

/-- U8 K1 + K2 `lockOrder`: a completed run of `fvdep lock` = exactly a run written apart
(`LockRun`): Q1's project, the writer lock's guard (another writer, a node that is no regular file
or a fault = a stop before any project file is read: `guardStopS`), C2's chain from the project
directory over every manifest module (`ManifestRun`, `LoopRun`: `check`'s), the clock once, the
commit step (`CommitRun`: every fresh result meets the saved policy, else nothing is written; each
module's receipt, the lock = the pin + the receipts, ids ascending, within schema 1 + 1 MiB, else a
stop; one `replace` of `fvdep.lock` with its canonical bytes, a failed one = `commit_io` + §2's
line), then the writes (`Finished`: text = stdout, then stderr when it holds a line; `--json` = that
stderr, then the envelope, the last write); each stop = `Stopped` (its line, exit 2; `--json`: then
its envelope). Shared with the plan: `check`'s pieces + their claims, the writes' layouts
(`lockResults`), each message's wording (tested presentation). -/
def lockOrder : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Lock.Args) (evs : Evs)
    (code : UInt32),
    Plan.Runs (FvdepCore.Workflow.Lock.plan h lim a) evs (some code) ↔ LockRun h lim a evs code

/-- U8 K1 `lockPrefix`: an interrupted run of `fvdep lock` = a prefix of a complete one. -/
def lockPrefix : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Lock.Args) (evs : Evs)
    (_hr : Plan.Runs (FvdepCore.Workflow.Lock.plan h lim a) evs none),
    ∃ rest code, LockRun h lim a (evs ++ rest) code

/-- U8 K1 `lockWriteSet`: every effect of every run of `fvdep lock`, completed or interrupted, is
one `check` may issue (`Allowed`: `checkWf`'s workflow effects, none a project write), the writer
lock's guard or a `replace` of `fvdep.lock` (`LockAllowed`: no other file, no manifest write); a
run holds at most one `replace`. -/
def lockWriteSet : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Lock.Args) (evs : Evs)
    (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Lock.plan h lim a) evs r →
      (∀ x ∈ evs, LockAllowed x.1) ∧
        ∀ pre x post,
          evs = pre ++ x :: post →
            (∃ f b, x.1 = .replace f b) → ∀ y, y ∈ pre ∨ y ∈ post → ∀ f b, y.1 ≠ .replace f b

/-- U8 K1 + K2 `lockNoWriteBeforeDecision`: in every run of `fvdep lock`, completed or interrupted,
the events before a `replace` are exactly Q1's project, the guard answered held, C2's chain to a
context, every entry + the clock; every fresh result meets the saved policy; the `replace` names
`fvdep.lock` + carries the canonical bytes of the lock made of the pin + each module's fresh
receipt, ids ascending, within schema 1 + 1 MiB (`Decided`) ⇒ a refusal, an earlier stop or an
interruption before that point replaces nothing. -/
def lockNoWriteBeforeDecision : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Lock.Args) (evs : Evs)
    (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Lock.plan h lim a) evs r →
      ∀ pre x post, evs = pre ++ x :: post → ∀ f b, x.1 = .replace f b → Decided h lim a pre x.1

/-- Interface §1's line rule for `fvdep lock`, its structural half: every text write of every run
(`out` + `err`) = lines, each ending in LF, with no Unicode `Cc` character inside a line (each
message's spelling = `escapeExact`'s); `--json`'s envelope = the one
`outBytes` write, outside this premise (`lockOrder` + `lockResults`). -/
def lockLines : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Lock.Args) (evs : Evs)
    (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Lock.plan h lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

/-- U8 K1 + K2 + J1 + J2 `lockResults`: `lock`'s text after the commit step = its layout written
apart (`textsS`: P9 refused = `check`'s text over the report; a commit = its blocks + §3's `Wrote
fvdep.lock (<n> modules)`; a stop inside the step = the blocks, the causes + the stop's line, exit
2); its envelope is always well-formed + = J2's layout under `lock` (`envelopeLS`: `check`'s module
objects; `wrote` = `fvdep.lock` for a commit `.wrote`; a stop inside the step = exit 2 + its code +
detail) whenever that layout is well-formed + every receipt the report carries is within D2 + D3
(`ReceiptsWF`), else fvdep's own fault (`lock`, exit 2, `internal`, the default `result`, no trusted
base, the head's state with a UTC fetch time kept: `fallbackS`) — over every report + commit
outcome; on `lock`'s own runs (`LockRun`) the report = `reportS { c with lock := none }` (each
module's `lock` field null) + a `.wrote` only after an acknowledged replace (`CommitRun`); a stop's
envelope = its layout (`stopEnvelopeLS`) + well-formed; the guard's stop = its table (`guardStopS`:
held = none, another writer = `busy` + §2's line, a node that is no regular file or a fault = `io`
naming the lock file). The blocks' + causes' wording (`present`) = tested presentation. -/
def lockResults : Prop :=
  (∀ (r : Report) (k : FvdepCore.Workflow.Lock.Commit),
      FvdepCore.Workflow.Lock.texts r k = textsS r k) ∧
    (∀ (r : Report) (k : FvdepCore.Workflow.Lock.Commit),
      (FvdepCore.Workflow.Lock.envelope r k).wellFormed = true ∧
        ((envelopeLS r k).wellFormed = true ∧ ReceiptsWF r →
          FvdepCore.Workflow.Lock.envelope r k = envelopeLS r k) ∧
        (¬((envelopeLS r k).wellFormed = true ∧ ReceiptsWF r) →
          (FvdepCore.Workflow.Lock.envelope r k).command = .lock ∧
            (FvdepCore.Workflow.Lock.envelope r k).exit = .failure ∧
            (FvdepCore.Workflow.Lock.envelope r k).error.map (·.code) = some .internal ∧
            (FvdepCore.Workflow.Lock.envelope r k).result = emptyResultS ∧
            (FvdepCore.Workflow.Lock.envelope r k).trusted = [] ∧
            (FvdepCore.Workflow.Lock.envelope r k).status = fallbackS r.head)) ∧
    (∀ st : Stop,
      FvdepCore.Workflow.Lock.stopEnvelope st = stopEnvelopeLS st ∧
        (FvdepCore.Workflow.Lock.stopEnvelope st).wellFormed = true) ∧
    ∀ (dir : String) (g : GuardObs), FvdepCore.Workflow.Lock.guardStop dir g = guardStopS dir g

end FvdepLedger.Rows.LockClaims

namespace FvdepLedger.Rows.StatusPlanClaims

open Lean FvdepCore FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow
  FvdepAudit.Workflow.Status.Spec
open FvdepAudit.Workflow.Check.Spec (fallbackS)
open FvdepCore.Workflow.Check (Ctx Limits)
open FvdepCore.Workflow.Status (ModIn Report)
open FvdepAudit.Workflow.Check.Spec (Evs)

/-- U8 S1 `statusOrder`: a completed run of `fvdep status` = exactly a run written apart
(`StatusRun`): Q1 through Q6 (`PreflightRunWith`: `check`'s chain, ending at the context — no
capture stage, no T1, no rows), then an absent lock (every manifest module `no lock entry`, exit 1;
an empty manifest: 0), U2 P5's disagreement (every module not delivered with it, exit 1, nothing
else read), or the one capture of the modules whose lock receipt names the current verification
profile (none: no capture), each module (an older receipt: no effect; a proof entry: `InputsRun`; a
differential one: `DiffInputsRun` — C7's row + discovery + coherence + `spec_closure` + the
adapter frame, no run), the report = U2 P6's reason over each module's
inputs + the status snapshot (U11 S1: `snapshotS`), U2 P7's exit (2 with an exit-2 cause)
(`statusReportS`), then the writes (`Finished`: stderr = each exit-2 cause's line; text = the
report's lines on stdout + the report's exit, `--json` = the envelope + its exit); a stop before the
report (Q1–Q6, the capture) = `Stopped`; a module's exit-2 cause = its stderr line, the module
absent from stdout + `modules`. -/
def statusOrder : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Status.Args) (evs : Evs)
    (code : UInt32),
    Plan.Runs (FvdepCore.Workflow.Status.plan h lim a) evs (some code) ↔ StatusRun h lim a evs code

/-- U8 S1 `statusPrefix`: an interrupted run of `fvdep status` = a prefix of a complete one. -/
def statusPrefix : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Status.Args) (evs : Evs)
    (_hr : Plan.Runs (FvdepCore.Workflow.Status.plan h lim a) evs none),
    ∃ rest code, StatusRun h lim a (evs ++ rest) code

/-- U8 S1 `statusNoBuild`: every effect of every run of `fvdep status`, completed or interrupted,
is one `StatusAllowed` names — the project's selection, a file read (a project file, the library
store's `lifecycle.json`: U11 S1, or the pinned tree's `lifecycle-v1.json`: U11 T3), Lake's parse,
the snapshot, W1's destinations, U11 S1's store query, the one capture, K2's discovery (+ a
`proof_for` entry's transport discovery: U11 T4), an output: no step, view, fill, compile, kernel,
adapter, `replace`, writer lock or clock. -/
def statusNoBuild : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Status.Args) (evs : Evs)
    (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Status.plan h lim a) evs r → ∀ x ∈ evs, StatusAllowed x.1

/-- Interface §1's line rule for `fvdep status`, its structural half: every text write of every
run (`out` + `err`) = lines, each ending in LF, with no Unicode `Cc` character inside a line (each
message's spelling = `escapeExact`'s); `--json`'s envelope = the one
`outBytes` write, outside this premise (`statusOrder` + `statusResults`). -/
def statusLines : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Status.Args) (evs : Evs)
    (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Status.plan h lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

/-- U8 J1 + J2 under `status`: the report's envelope is always well-formed + = J2's status layout
written apart (`statusEnvelopeS`: the first exit-2 cause, P5's first disagreement, each module's
object — `delivered`, the reason's §6 code: an older profile + changed inputs = `stale_receipt`, a
retraction = `retracted`, the rest = `not_delivered` —, the status head (U11 S2), the trusted base
with `lock-receipts` when a module is delivered; each reason's `detail` + the disagreement = D1's
clip of its composed text) whenever that layout is well-formed, else fvdep's `internal` fault (exit
2, the default `result`, no trusted base, the head kept: `fallbackS`); a stop's envelope = its
layout (`statusStopEnvelopeS`) + well-formed. The texts (`present`, each reason's wording) = tested
presentation. -/
def statusResults : Prop :=
  (∀ r : Report,
      (FvdepCore.Workflow.Status.envelope r).wellFormed = true ∧
        ((statusEnvelopeS r).wellFormed = true →
          FvdepCore.Workflow.Status.envelope r = statusEnvelopeS r) ∧
        ((statusEnvelopeS r).wellFormed = false →
          (FvdepCore.Workflow.Status.envelope r).command = .status ∧
            (FvdepCore.Workflow.Status.envelope r).exit = .failure ∧
            (FvdepCore.Workflow.Status.envelope r).error.map (·.code) = some .internal ∧
            (FvdepCore.Workflow.Status.envelope r).result = statusEmptyS ∧
            (FvdepCore.Workflow.Status.envelope r).trusted = [] ∧
            (FvdepCore.Workflow.Status.envelope r).status = fallbackS r.head)) ∧
    ∀ st : Stop,
      FvdepCore.Workflow.Status.stopEnvelope st = statusStopEnvelopeS st ∧
        (FvdepCore.Workflow.Status.stopEnvelope st).wellFormed = true

/-- U8 S1 `inputsExact`: a module's current inputs without a build (`check`'s C3 before its
barrier) = `InputsRun`: the active index row, U11 T's transport (a `proof_for` entry: the pinned
tree's `lifecycle-v1.json` read + its discovery), K2's discovery + E2's coherence, the request key =
the declaration + the H3 digests of the entry closure + the module's captured implementation + proof
files (+ T4's selected sources + descriptor with a transport), the pin, `verification`'s id. -/
def inputsExact : Prop :=
  ∀ (h : ByteArray → String) (c : Ctx) (files : List (String × ByteArray)) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (evs : Evs) (o : ModIn),
    Plan.Runs (FvdepCore.Workflow.Status.entryInputs h c files i e) evs (some o) ↔
      InputsRun h c files i e evs o

/-- U5b E2 + U8 C3: K2's discovery read as facts — `factsOf`, shared by `check`'s C3, `status`'s
inputs + the oracle's coherence — = `factsOfS` written apart over the discovered sources' fields
(each source's name + imports by `.`-separated components, its bytes as the module's file, nothing
else). -/
def factsOfExact : Prop :=
  ∀ srcs : List FvdepCore.Oracle.Src,
    FvdepCore.Oracle.factsOf srcs = FvdepAudit.Oracle.Resolve.Spec.factsOfS srcs

end FvdepLedger.Rows.StatusPlanClaims

namespace FvdepLedger.Rows.InitPlanClaims

open Lean FvdepCore FvdepCore.Status FvdepCore.Workflow FvdepAudit.Workflow.Init.Spec
open FvdepCore.Workflow.Check (Limits)
open FvdepAudit.Workflow.Check.Spec (Evs)

/-- U8 I1 `initOrder`: a completed run of `fvdep init` = exactly a run written apart (`InitRun`):
the directory (`--project <dir>` or the working directory), K1's guard (an absent or unwritable
directory = its `io` fault), Q2 on `fvdep.toml` (any entry = I1's `usage` refusal, a fault =
`io`), the cache's place (fvdep's cache destinations: a cache directory at or below
`<dir>/fvdep.toml` or `<dir>/fvdep.lock` = `io`), the head fetched now (L6's fallback = its
`Fetch failed` line, `fetch_failed`), the toolchain check, then one `replace` of `fvdep.toml`
with the canonical bytes of (the head, the policy, no module) + `Created fvdep.toml (…)`; each
stop = its line, exit 2. -/
def initOrder : Prop :=
  ∀ (lim : Limits) (a : FvdepCore.Workflow.Init.Args) (evs : Evs) (code : UInt32),
    Plan.Runs (FvdepCore.Workflow.Init.plan lim a) evs (some code) ↔ InitRun lim a evs code

/-- U8 I1 `initPrefix`: an interrupted run of `fvdep init` = a prefix of a complete one. -/
def initPrefix : Prop :=
  ∀ (lim : Limits) (a : FvdepCore.Workflow.Init.Args) (evs : Evs)
    (_hr : Plan.Runs (FvdepCore.Workflow.Init.plan lim a) evs none),
    ∃ rest code, InitRun lim a (evs ++ rest) code

/-- U8 I1 `initAllowed`: every effect of every run of `fvdep init`, completed or interrupted, is
one `InitAllowed` names — the project observation, the guard, the read of `fvdep.toml`, the
cache's destinations, the snapshot, a `replace` of `fvdep.toml`, an output: no lock read,
capture, step, build, kernel or clock. -/
def initAllowed : Prop :=
  ∀ (lim : Limits) (a : FvdepCore.Workflow.Init.Args) (evs : Evs) (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Init.plan lim a) evs r → ∀ x ∈ evs, InitAllowed x.1

/-- Interface §1's line rule for `fvdep init`: every text write of every run (`out` + `err`) =
lines, each ending in LF, with no Unicode `Cc` character inside a line. -/
def initLines : Prop :=
  ∀ (lim : Limits) (a : FvdepCore.Workflow.Init.Args) (evs : Evs) (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Init.plan lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

end FvdepLedger.Rows.InitPlanClaims

namespace FvdepLedger.Rows.FetchPlanClaims

open FvdepCore FvdepCore.Status FvdepCore.Workflow FvdepCore.Lifecycle
  FvdepAudit.Workflow.Fetch.Spec
open FvdepAudit.Workflow.Check.Spec (Evs)

/-- U11 F4 `refreshExact`: a completed run of `refresh` = exactly a run written apart
(`RefreshRun`): the source's store (a fault = `io`), its lock (still held by another process past
`lockSeconds` or a fault = `io`), L3's prior record under the lock (damaged = `io`, before any
network), F1's feed (a failure or a document outside schema 1 = `Fetch failed: …` naming the prior
record's last fetch, `fetch_failed`), the clock (not D2's UTC = `io`, nothing written), L4's
transition (the cap = `io`, the old record kept), the replace (a fault = `io`), the unlock after
every outcome once the lock is held: the new record, F3's failure (its reason + the prior record) or
the stop, bound to the acquired commit + blob, the clock's answer + the prior record. -/
def refreshExact : Prop :=
  ∀ (lim : FvdepCore.Library.Limits) (evs : Evs) (res : FvdepCore.Workflow.Fetch.Refreshed),
    Plan.Runs (FvdepCore.Workflow.Fetch.refresh lim) evs (some res) ↔ RefreshRun lim evs res

/-- U11 F4 `fetchOrder`: a completed run of `fvdep fetch` = exactly a run written apart
(`FetchRun`): `refresh`, then `Fetched library status at <commit> (<UTC>)` on stdout, exit 0,
after the acknowledged replace alone, or the stop's line on stderr, exit 2. -/
def fetchOrder : Prop :=
  ∀ (lim : FvdepCore.Workflow.Check.Limits) (evs : Evs) (code : UInt32),
    Plan.Runs (FvdepCore.Workflow.Fetch.plan lim) evs (some code) ↔ FetchRun lim evs code

/-- U11 F4 `fetchPrefix`: an interrupted run of `fvdep fetch` = a prefix of a complete one. -/
def fetchPrefix : Prop :=
  ∀ (lim : FvdepCore.Workflow.Check.Limits) (evs : Evs)
    (_hr : Plan.Runs (FvdepCore.Workflow.Fetch.plan lim) evs none),
    ∃ rest code, FetchRun lim (evs ++ rest) code

/-- U11 F4 `fetchAllowed`: every effect of every run of `fvdep fetch`, completed or interrupted,
is one `FetchAllowed` names — the store, its lock + its release, the feed, the record's read +
replace, the clock, an output: no project read, writer lock, snapshot, capture, step or build. -/
def fetchAllowed : Prop :=
  ∀ (lim : FvdepCore.Workflow.Check.Limits) (evs : Evs) (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Fetch.plan lim) evs r → ∀ x ∈ evs, FetchAllowed x.1

/-- U11 F2 + F3 (U11 close): `fetch`'s two lines written apart — a failure's line = its reason + the
prior record's last successful fetch time (`never` without a record); a success's line = the
fetched head commit + its fetch time. -/
def fetchTextsExact : Prop :=
  (∀ (why : String),
      FvdepCore.Workflow.Fetch.failedLine why none =
        "Fetch failed: " ++ why ++ ". Last successful fetch: " ++ "never" ++ ".") ∧
    (∀ (why : String) (r : FvdepCore.Lifecycle.Record),
      FvdepCore.Workflow.Fetch.failedLine why (some r) =
        "Fetch failed: " ++ why ++ ". Last successful fetch: " ++ r.fetched ++ ".") ∧
    ∀ (r : FvdepCore.Lifecycle.Record),
      FvdepCore.Workflow.Fetch.fetchedLine r =
        "Fetched library status at " ++ toString r.commit ++ " (" ++ r.fetched ++ ")"

/-- Interface §1's line rule for `fvdep fetch`: every text write of every run (`out` + `err`) =
lines, each ending in LF, with no Unicode `Cc` character inside a line. -/
def fetchLines : Prop :=
  ∀ (lim : FvdepCore.Workflow.Check.Limits) (evs : Evs) (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Fetch.plan lim) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

end FvdepLedger.Rows.FetchPlanClaims

namespace FvdepLedger.Rows.ClassifyClaims

open FvdepCore.Ids FvdepCore.Lifecycle

/-- U11 T2 `classifyExact`: `classify` = T2's relation written apart (`ClassS`): two versions joined
by a path of proven steps — a version's first row naming a listed older version through a
`proven` compat edge, in either direction — = `same`; else one major version = `notStated`; else
`major`. -/
def classifyExact : Prop :=
  ∀ (ns : List Node) (u v : EntryVersion) (r : Relation),
    classify ns u v = r ↔ FvdepAudit.Lifecycle.Classify.Spec.ClassS ns u v r

end FvdepLedger.Rows.ClassifyClaims

namespace FvdepLedger.Rows.TransportClaims

open FvdepCore.Ids FvdepAudit.Lifecycle.Transport.Spec
open FvdepAudit.Workflow.Check.Spec (infraS)

/-- U11 T2 `pathExact`: `transportPath` = the unique simple path of an id's compat forest written
apart (`PathS`: both versions listed; a walk along forest edges — a version's first row naming a
listed older version as its compat version, any status — `up` from a version to its parent, `down`
from a parent to its child, visiting no version twice); none exactly when no such path exists. -/
def pathExact : Prop :=
  ∀ (ns : List FvdepCore.Lifecycle.Node) (u v : EntryVersion) (ss : List FvdepCore.Lifecycle.Step),
    FvdepCore.Lifecycle.transportPath ns u v = some ss ↔ PathS ns u v ss

/-- U11 T3 `descriptorExact` (its first stop): `proof_for`'s version passes T3's origin check
exactly when it is an operation of the pinned snapshot's `index.json`. -/
def originExact : Prop :=
  ∀ (i : FvdepCore.Index.IndexFile) (pin : Commit) (m : ModuleId) (u : EntryVersion),
    FvdepCore.Lifecycle.originStop i pin m u = none ↔ ∃ o ∈ i.operations, o.id = m ∧ o.version = u

/-- U11 T3 (U11 close) `originCode`: T3's origin stop is a `schema` stop (`infraS`: the
infrastructure stop written apart, its line `infra schema: <detail>`). -/
def originCode : Prop :=
  ∀ (i : FvdepCore.Index.IndexFile) (pin : Commit) (m : ModuleId) (u : EntryVersion)
    (st : FvdepCore.Workflow.Stop),
    FvdepCore.Lifecycle.originStop i pin m u = some st → ∃ msg, st = infraS .schema msg

/-- U11 T3 (U11 close) `descriptorCode`: T3's descriptor refusal is an `io` stop for an unreadable
`lifecycle-v1.json` (a link or special file, a read fault) + a `schema` stop for every other
refusal (`infraS`, written apart). -/
def descriptorCode : Prop :=
  ∀ (i : FvdepCore.Index.IndexFile) (pin : Commit) (tree : String) (e : FvdepCore.Manifest.Entry)
    (u : EntryVersion),
    (∀ k,
        ∃ msg,
          FvdepCore.Lifecycle.descriptorOf i pin tree e u (.nonregular k) =
            .error (infraS .io msg)) ∧
      (∀ r,
        ∃ msg,
          FvdepCore.Lifecycle.descriptorOf i pin tree e u (.fault r) = .error (infraS .io msg)) ∧
      ∀ (o : FvdepCore.Project.FileObs) (st : FvdepCore.Workflow.Stop),
        (∀ k, o ≠ .nonregular k) →
          (∀ r, o ≠ .fault r) →
          FvdepCore.Lifecycle.descriptorOf i pin tree e u o = .error st →
          ∃ msg, st = infraS .schema msg

/-- U11 T4 (U11 close) `selectionCode`: a refused selection is a `schema` stop exactly when K2's
discovery is incomplete (`CompleteS` fails), else an `io` stop (S1's caps; `infraS`, written
apart). -/
def selectionCode : Prop :=
  ∀ (pin : Commit) (roots : List String) (srcs : List FvdepCore.Oracle.Src)
    (st : FvdepCore.Workflow.Stop),
    FvdepCore.Lifecycle.selection pin roots srcs = .error st →
      ((∃ msg, st = infraS .schema msg) ∧ ¬CompleteS roots srcs) ∨
        ((∃ msg, st = infraS .io msg) ∧ CompleteS roots srcs)

/-- U11 T3 `descriptorExact` (soundness): a descriptor T3 accepts comes from the pinned tree's
`lifecycle-v1.json`, decoded, + is one it supports (`DescOkS`: coherent with `index.json` — the
toolchain + each operation's id, version, compat version + status in order —, the steps = the
simple path from `proof_for`'s version to the entry's version, each step's compat locator, every
manifest name plain, the id + both versions, the proof modules sorted by name bytes). The stops'
texts + order = tested presentation (`lake test` TransportT; tester-14's
`transport.descriptor-*`). -/
def descriptorSound : Prop :=
  ∀ (i : FvdepCore.Index.IndexFile) (pin : Commit) (tree : String) (e : FvdepCore.Manifest.Entry)
    (u : EntryVersion) (o : FvdepCore.Project.FileObs) (d : FvdepCore.Lifecycle.Descriptor),
    FvdepCore.Lifecycle.descriptorOf i pin tree e u o = .ok d →
      ∃ b f, o = .bytes b ∧ FvdepCore.Lifecycle.decodeLifecycle b = .ok f ∧ DescOkS i e u f d

/-- U11 T3 `descriptorExact` (completeness): whenever the decoded feed + the manifest entry
support a descriptor (`DescOkS`), T3 accepts one. -/
def descriptorComplete : Prop :=
  ∀ (i : FvdepCore.Index.IndexFile) (pin : Commit) (tree : String) (e : FvdepCore.Manifest.Entry)
    (u : EntryVersion) (b : ByteArray) (f : FvdepCore.Lifecycle.Feed)
    (d : FvdepCore.Lifecycle.Descriptor),
    FvdepCore.Lifecycle.decodeLifecycle b = .ok f →
      DescOkS i e u f d → ∃ d', FvdepCore.Lifecycle.descriptorOf i pin tree e u (.bytes b) = .ok d'

/-- U11 T3 + T4 `descriptorExact` (bytes): a descriptor's canonical bytes = U3 J4's text of its
layout written apart (`descLayoutS`: `from`, `id`, `proof_modules`, `recipe`
`fvdep/transport/1`, `steps` — each `direction`, `theorem`, `version` —, `to`) + LF. -/
def descriptorBytes : Prop :=
  ∀ d : FvdepCore.Lifecycle.Descriptor, d.bytes = (FvdepCore.Json.print (descLayoutS d)).push 0x0A

/-- U11 T4 `proofInputsExact` (selection): the library proof sources selected from K2's discovery
over the steps' registry modules = `SelOkS`'s — complete (each root + each `FvdepProofs` import of a
discovered `FvdepProofs` module discovered), within S1's caps (each ≤ 1 MiB, together ≤ 16 MiB), the
`FvdepProofs` sources in discovery order; any other outcome is a stop (its texts: tested). -/
def selectionExact : Prop :=
  ∀ (pin : Commit) (roots : List String) (srcs : List FvdepCore.Oracle.Src)
    (sel : List (String × ByteArray)),
    FvdepCore.Lifecycle.selection pin roots srcs = .ok sel ↔ SelOkS roots srcs sel

/-- U11 T4 `proofInputsExact` (files): the files `proof_sources`' frame binds — without a transport
the proof files alone (every earlier receipt's digest unchanged); with one, + the selected library
proof sources + the descriptor's canonical bytes at `.fvdep/transport`. -/
def proofFilesExact : Prop :=
  ∀ (proof : List (String × ByteArray)) (t : FvdepCore.Lifecycle.Transport),
    FvdepCore.Lifecycle.proofFiles proof none = FvdepCore.Phase.sourceFiles proof ∧
      FvdepCore.Lifecycle.proofFiles proof (some t) =
        FvdepCore.Phase.sourceFiles proof ++ FvdepCore.Phase.sourceFiles t.library ++
          [(".fvdep/transport", (FvdepCore.Json.print (descLayoutS t.descriptor)).push 0x0A)]

/-- U11 T5 `transportSourceExact`: the generated `FvdepTransport.lean` = T5's text written apart
(`sourceS`: an `import` line per proof module then per registry module, a blank line, the theorem
`FvdepTransport.proof` stating the target statement over root-qualified names, its term `Eq.trans`
of the manifest's proof + the steps' terms — `congrArg` of the ABI shape for `abi`). -/
def transportSourceExact : Prop :=
  ∀ (d : FvdepCore.Lifecycle.Descriptor) (impl proof spec : String) (abi : Option String),
    FvdepCore.Lifecycle.transportSource d impl proof spec abi = sourceS d impl proof spec abi

end FvdepLedger.Rows.TransportClaims

namespace FvdepLedger.Rows.OutdatedPlanClaims

open FvdepCore FvdepCore.Ids FvdepCore.Status FvdepCore.Workflow FvdepCore.Lifecycle
  FvdepAudit.Workflow.Outdated.Spec
open FvdepAudit.Workflow.Check.Spec (Evs)

/-- U11 O2 `outdatedRows`: a manifest module's row = O2's row written apart (`RowS`): the latest
candidate in U2's order (a version the view lists for the id that P8 over the snapshot leaves
unretracted; none = no unretracted version) + its classification against the pinned version (equal
= `upToDate` after a successful refresh, `cachedEqual` after a failed one; else T2's relation over
the view's compat edges of the id), P8's retraction of the pinned version. -/
def outdatedRows : Prop :=
  ∀ (v : Feed) (s : Snapshot) (fresh : Bool) (m : ModuleId) (p : EntryVersion)
    (r : FvdepCore.Workflow.Outdated.Row),
    FvdepCore.Workflow.Outdated.outdatedRow v s fresh m p = r ↔ RowS v s fresh m p r

/-- U11 O1 `outdatedOrder`: a completed run of `fvdep outdated` = exactly a run written apart
(`OutdatedRun`): Q1's project, Q3's manifest (no lock, no Lake pin), U8 I1's narrowed W1 before the
fetch, F2's `refresh`, the pin's tree + its `lifecycle-v1.json` (absent = its `index.json`'s
projection), the view (the record after the refresh, else the pin's metadata), S1's snapshot, one
row per manifest module, the lines or the envelope; F3's failure = its line on stderr first, then
the pin's read: the rows over the prior record's document, else over the pin's metadata, exit 2 (a
pin stop = no rows); a stop after the refresh keeps the record's head + F3's reason (O5). -/
def outdatedOrder : Prop :=
  ∀ (lim : FvdepCore.Workflow.Check.Limits) (a : FvdepCore.Workflow.Outdated.Args) (evs : Evs)
    (code : UInt32),
    Plan.Runs (FvdepCore.Workflow.Outdated.plan lim a) evs (some code) ↔ OutdatedRun lim a evs code

/-- U11 O1 `outdatedPrefix`: an interrupted run of `fvdep outdated` = a prefix of a complete
one. -/
def outdatedPrefix : Prop :=
  ∀ (lim : FvdepCore.Workflow.Check.Limits) (a : FvdepCore.Workflow.Outdated.Args) (evs : Evs)
    (_hr : Plan.Runs (FvdepCore.Workflow.Outdated.plan lim a) evs none),
    ∃ rest code, OutdatedRun lim a (evs ++ rest) code

/-- U11 O6 `outdatedAllowed`: every effect of every run of `fvdep outdated`, completed or
interrupted, is one `OutdatedAllowed` names — `fetch`'s, the project, `fvdep.toml`'s read + Lake's
parse, W1's destinations, the pin's snapshot + its `lifecycle-v1.json`, an output: no writer lock,
project write, capture, step or build. -/
def outdatedAllowed : Prop :=
  ∀ (lim : FvdepCore.Workflow.Check.Limits) (a : FvdepCore.Workflow.Outdated.Args) (evs : Evs)
    (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Outdated.plan lim a) evs r → ∀ x ∈ evs, OutdatedAllowed x.1

/-- Interface §1's line rule for `fvdep outdated`: every text write of every run (`out` + `err`) =
lines, each ending in LF, with no Unicode `Cc` character inside a line. -/
def outdatedLines : Prop :=
  ∀ (lim : FvdepCore.Workflow.Check.Limits) (a : FvdepCore.Workflow.Outdated.Args) (evs : Evs)
    (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Outdated.plan lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

/-- U11 O4 + O5 `outdatedResults`: the rows' envelope + a stop's = J2's layout written apart
(`rowsEnvelopeS`: exit 0 after a successful refresh, else F3's `fetch_failed` with its line, one
object per row, the status head + F3's reason; `stopEnvelopeS`: the earliest cause, no rows, the
record's head + F3's reason) whenever that layout is well-formed, else fvdep's `internal` fault
(exit 2, no rows, no trusted base, the status kept: `CheckedS`); either way well-formed. -/
def outdatedResults : Prop :=
  (∀ (rec : Option FvdepCore.Lifecycle.Record) (why : Option String)
      (head : FvdepCore.Workflow.Check.StatusHead) (rows : List FvdepCore.Workflow.Outdated.Row),
      CheckedS (rowsEnvelopeS rec why head rows)
        (FvdepCore.Workflow.Outdated.checked
          (FvdepCore.Workflow.Outdated.rowsEnvelope rec why head rows))) ∧
    ∀ (rec : Option FvdepCore.Lifecycle.Record) (why : Option String)
      (st : FvdepCore.Workflow.Stop),
      CheckedS (stopEnvelopeS rec why st)
        (FvdepCore.Workflow.Outdated.checked (FvdepCore.Workflow.Outdated.stopEnvelope rec why st))

end FvdepLedger.Rows.OutdatedPlanClaims

namespace FvdepLedger.Rows.UpgradePlanClaims

open Lean FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow
  FvdepCore.Workflow.Check
open FvdepAudit.Workflow.Check.Spec (Evs ReceiptsWF emptyResultS fallbackS)
open FvdepAudit.Workflow.Upgrade.Spec (UpgradeRun UpgradeAllowed Decided replacedS Targets TargetsS
  UpgradedS pinNoticesS ChoiceS MovesS doneLineS textsUS envelopeUS stopEnvelopeUS ReachableS)

/-- U11 U1 `upgradeOrder`: a completed run of `fvdep upgrade` = exactly a run written apart
(`UpgradeRun`): Q1's project, K1's writer lock (its refusal a stop before any project file is read),
Q3 (every id a manifest module), Q4, W1, Q5's pinned snapshot, the targets (a `--to` version that a
pinned snapshot of this toolchain lists reads no head; else F2's `refresh` + each target over its
record, the pin moved to exactly the record's commit when the pinned snapshot is on another
toolchain or lacks a target), T9's `proof_for` per target over the final tree's feed, M′, `check`'s
chain over M′ (the status record — L3's read without a refresh, else the refresh's record —, Q6
against the final pin, the capture, every module), the clock once, P9's decision, the decided bytes
(the lock, M′'s printed bytes read back, J2's layout over every reachable outcome), the replaces
(the lock, then the manifest when it changed), the writes. -/
def upgradeOrder : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Upgrade.Args) (evs : Evs)
    (code : UInt32),
    Plan.Runs (FvdepCore.Workflow.Upgrade.plan h lim a) evs (some code) ↔
      UpgradeRun h lim a evs code

/-- U11 U1 `upgradePrefix`: an interrupted run of `fvdep upgrade` = a prefix of a complete one. -/
def upgradePrefix : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Upgrade.Args) (evs : Evs)
    (_hr : Plan.Runs (FvdepCore.Workflow.Upgrade.plan h lim a) evs none),
    ∃ rest code, UpgradeRun h lim a (evs ++ rest) code

/-- U11 U4 `upgradeWriteSet`: every effect of every run of `fvdep upgrade`, completed or
interrupted, is one `UpgradeAllowed` names (`check`'s, F2's, the writer lock's guard, a `replace` of
`fvdep.lock` or `fvdep.toml`); the files a run replaces, in order = a prefix of `fvdep.lock`, then
`fvdep.toml`. -/
def upgradeWriteSet : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Upgrade.Args) (evs : Evs)
    (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Upgrade.plan h lim a) evs r →
      (∀ x ∈ evs, UpgradeAllowed x.1) ∧ replacedS evs <+: [.lock, .manifest]

/-- U11 U1 + U2 `upgradeNoWriteBeforeDecision`: in every run of `fvdep upgrade`, completed or
interrupted, a `replace` comes after the guard held, the target, M′'s chain, every module, the
clock, P9's commit + the decided bytes, after the acknowledged replaces of the files before it, with
its file's decided bytes (`Decided`) ⇒ a refusal or an earlier stop replaces nothing. -/
def upgradeNoWriteBeforeDecision : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Upgrade.Args) (evs : Evs)
    (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Upgrade.plan h lim a) evs r →
      ∀ pre x post, evs = pre ++ x :: post → ∀ f b, x.1 = .replace f b → Decided h lim a pre x.1

/-- Interface §1's line rule for `fvdep upgrade`: every text write of every run (`out` + `err`) =
lines, each ending in LF, with no Unicode `Cc` character inside a line; `--json`'s envelope
(`outBytes`) = J's canonical text + LF, outside this premise. -/
def upgradeLines : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Upgrade.Args) (evs : Evs)
    (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Upgrade.plan h lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

/-- U11 U1 + U3 + J `upgradeResults`: `upgrade`'s text after the commit step = its layout written
apart (`textsUS`); its envelope is always well-formed + = J2's layout under `upgrade` (`envelopeUS`)
whenever that layout is + every receipt it carries is within D2 + D3, else fvdep's `internal` fault
(`upgrade`, exit 2, the default `result`, no trusted base, S2's fallback status: the head's commit +
a UTC fetch time kept, `fallbackS`); a stop's envelope = its layout + well-formed; J2's check before
the first replace = every receipt within D2 + D3 + the layout of every outcome the commit step can
reach well-formed. -/
def upgradeResults : Prop :=
  (∀ (r : Report) (k : FvdepCore.Workflow.Upgrade.Outcome) (done : List String),
      FvdepCore.Workflow.Upgrade.texts r k done = textsUS r k done) ∧
    (∀ (r : Report) (k : FvdepCore.Workflow.Upgrade.Outcome) (moved : Option (Commit × Commit)),
      (FvdepCore.Workflow.Upgrade.envelope r k moved).wellFormed = true ∧
        ((envelopeUS r k moved).wellFormed = true ∧ ReceiptsWF r →
          FvdepCore.Workflow.Upgrade.envelope r k moved = envelopeUS r k moved) ∧
        (¬((envelopeUS r k moved).wellFormed = true ∧ ReceiptsWF r) →
          (FvdepCore.Workflow.Upgrade.envelope r k moved).command = .upgrade ∧
            (FvdepCore.Workflow.Upgrade.envelope r k moved).exit = .failure ∧
            (FvdepCore.Workflow.Upgrade.envelope r k moved).error.map (·.code) = some .internal ∧
            (FvdepCore.Workflow.Upgrade.envelope r k moved).result = emptyResultS ∧
            (FvdepCore.Workflow.Upgrade.envelope r k moved).trusted = [] ∧
            (FvdepCore.Workflow.Upgrade.envelope r k moved).status = fallbackS r.head)) ∧
    (∀ st : Stop,
      FvdepCore.Workflow.Upgrade.stopEnvelope st = stopEnvelopeUS st ∧
        (FvdepCore.Workflow.Upgrade.stopEnvelope st).wellFormed = true) ∧
    ∀ (r : Report) (moved : Option (Commit × Commit)) (fs : List ProjectFile),
      FvdepCore.Workflow.Upgrade.layoutOk r moved fs = true ↔
        ReceiptsWF r ∧ ∀ k, ReachableS fs k → (envelopeUS r k moved).wellFormed = true

/-- U11 U1 + S1 `upgradeTarget`: the targets over the refresh's record = U1's written apart
(`TargetsS`): one per requested entry, in order, each `TargetS` — `--to w` = `w` when the record's
document lists it, else `usage` naming the head commit; without `--to`, the latest version the
document lists that P8 over the record's observed notices, then the original pin's, leaves
unretracted, none = `usage` —, the first refusal = the stop; M′ = the manifest with each moved
module's version + `proof_for` set + the pin moved, every other entry + field kept (`UpgradedS`);
S1's original-pin notices = the pin's operation notices (`pinNoticesS`). -/
def upgradeTarget : Prop :=
  (∀ (es : List FvdepCore.Manifest.Entry) (i : FvdepCore.Index.IndexFile) (to : Option EntryVersion)
      (r : FvdepCore.Lifecycle.Record),
      TargetsS es i to r (FvdepCore.Workflow.Upgrade.targetsOf es i to r)) ∧
    (∀ (mf : FvdepCore.Manifest.ManifestFile) (ms : List FvdepCore.Workflow.Upgrade.Move)
      (pin : Commit), UpgradedS mf ms pin (FvdepCore.Workflow.Upgrade.upgraded mf ms pin)) ∧
    ∀ i : FvdepCore.Index.IndexFile, FvdepCore.Workflow.Upgrade.pinNotices i = pinNoticesS i

/-- U11 T9 `transportChoiceExact`: `upgrade`'s `proof_for` = T9's written apart (`ChoiceS`): the
entry's origin (its `proof_for`, else its version) when the entry is a proof entry, the origin
differs from the target + the final feed joins them by T2's simple path whose every step's compat
edge is proven with a locator; else none; per target, in order (`MovesS`): the entry's module, the
target, that choice (none when no feed was read). -/
def transportChoiceExact : Prop :=
  (∀ (f : FvdepCore.Lifecycle.Feed) (e : FvdepCore.Manifest.Entry) (w : EntryVersion),
      ChoiceS f e w (FvdepCore.Workflow.Upgrade.transportChoice f e w)) ∧
    ∀ (f : Option FvdepCore.Lifecycle.Feed) (ts : Targets),
      MovesS f ts (FvdepCore.Workflow.Upgrade.movesOf f ts)

/-- U1 + U4 (U11 close) `upgradeTextsExact`: `upgrade`'s target + result texts written apart — an
unlisted `--to` version's usage line, the usage line for no unretracted version, the moved pin's
disagreement line, the last lines, one per target in order (`doneLineS`): `<id> is already at <w>`
when its version stays, else `Upgraded <id> from <old> to <w>`; then the pin's move (the first 12
characters of each commit) when the pin moved. -/
def upgradeTextsExact : Prop :=
  (∀ (m : ModuleId) (w : EntryVersion) (c : Commit),
      FvdepCore.Workflow.Upgrade.unlistedText m w c =
        toString m ++ "@" ++ toString w ++ " is no operation of library commit " ++ toString c) ∧
    (∀ (m : ModuleId) (c : Commit),
      FvdepCore.Workflow.Upgrade.noneText m c =
        toString m ++ " has no unretracted version at library commit " ++ toString c) ∧
    (∀ (c : Commit),
      FvdepCore.Workflow.Upgrade.disagreeText c =
        "library commit " ++ toString c ++ "'s lifecycle-v1.json disagrees with its index.json") ∧
    ∀ (ts : Targets) (moved : Option (Commit × Commit)),
      FvdepCore.Workflow.Upgrade.doneLines ts moved = ts.map (doneLineS moved)

end FvdepLedger.Rows.UpgradePlanClaims

namespace FvdepLedger.Rows.DiffPlanClaims

open Lean FvdepCore FvdepCore.Status FvdepCore.Workflow FvdepAudit.Workflow.Report.Spec
open FvdepCore.Workflow.Check (Limits)
open FvdepCore.Workflow.Report (DiffArgs)
open FvdepAudit.Workflow.Check.Spec (Evs)

/-- U11 D1 `diffOrder`: a completed run of `fvdep diff` = exactly a run written apart
(`DiffRun`): a malformed id or version, or two equal versions = `usage` before any read; R1's
snapshot (`SelectRun`: no project option, so the nearest project's pin, else the head); both
versions' membership (a listed operation or a removed record of the id; an unknown version = R3's
unknown line, exit 2) before any resolution; each listed version through R3's resolution in its
own run namespace (module index 0, then 1: `SideRun` over `ResolveRun`); then one stdout write:
the relation's line (`DiffHeadS`: T2's relation over the snapshot's index written apart, `ClassS`),
each version's lines, each version's notices, exit 0. -/
def diffOrder : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : DiffArgs) (evs : Evs) (code : UInt32),
    Plan.Runs (FvdepCore.Workflow.Report.diffPlan h lim a) evs (some code) ↔
      DiffRun h lim a evs code

/-- U11 D1 `diffPrefix`: an interrupted run of `fvdep diff` = a prefix of a complete one. -/
def diffPrefix : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : DiffArgs) (evs : Evs)
    (_hr : Plan.Runs (FvdepCore.Workflow.Report.diffPlan h lim a) evs none),
    ∃ rest code, DiffRun h lim a (evs ++ rest) code

/-- U11 D3 `diffAllowed`: every effect of every run of `fvdep diff`, completed or interrupted, is
one `DiffAllowed` names — `show`'s at module index 0 or 1: no writer lock, capture, barrier,
phase, kernel, clock or replace. -/
def diffAllowed : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : DiffArgs) (evs : Evs) (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Report.diffPlan h lim a) evs r → ∀ x ∈ evs, DiffAllowed x.1

/-- Interface §1's line rule for `fvdep diff`: every text write of every run (`out` + `err`) =
lines, each ending in LF, with no Unicode `Cc` character inside a line. -/
def diffLines : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : DiffArgs) (evs : Evs) (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Report.diffPlan h lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

end FvdepLedger.Rows.DiffPlanClaims

namespace FvdepLedger.Rows.BuildLibPlanClaims

open Lean FvdepCore FvdepCore.Status FvdepCore.Workflow FvdepAudit.Workflow.BuildLib.Spec
open FvdepAudit.Workflow.Deliver.Spec
open FvdepCore.Workflow.Check (Limits)
open FvdepAudit.Workflow.Check.Spec (Evs)
open FvdepAudit.Index.Command.Spec (Out)

/-- U9 B2 `buildLibOrder`: a completed run of `fvdep build-lib` = exactly a run written apart
(`BuildLibRun`): Q1's project, Q3's manifest + the id's membership, D1 (a proof entry of shape
`abi`, else `NOT BUILT`, exit 1), Q4's lock, W1's cache, O1's `--out` (overlap with the cache, a
link or non-directory = `io`), Q5's snapshot + Q6's Lake pin, D2 = `status`'s judgment of the
module alone (no lock, P5's disagreement, an older receipt — no source read —, one capture of its
sources, C3's inputs over one entry discovery — with `proof_for`, the pinned feed's read + the
transport discovery before it: U11 T3 + T4 —, U2 P6: not delivered = `NOT BUILT … not delivered
(<reason>)`, exit 1), P1's fingerprint + P2's pins + the closed view (`toolchain`), U6's barrier
over the captured implementation files (a refusal = `NOT BUILT` with `check`'s reason), C5's
resolution, phase 1 alone (its `failed` = `NOT BUILT`; its export ≠ the receipt's =
`the implementation changed`, exit 1), Q4's result class (none = `NOT BUILT`), R3's lineage over
the implementation's + the view's `.c` (each against its record), Q's binding, C's step + C3's
verdict, the clock, the header + the record (each field from its source), then O2 in `--out` as
requested (else `<project>/fvdep-build`: made, locked — another holder = `busy` —, the old record
removed, the header, the module library, the helper, the record last, each under A2's literal
name) + O5's lines (S1's host line among them), exit 0; every stop = its stderr line, exit 2. -/
def buildLibOrder : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.BuildLib.Args) (evs : Evs)
    (code : UInt32),
    Plan.Runs (FvdepCore.Workflow.BuildLib.plan h lim a) evs (some code) ↔
      BuildLibRun h lim a evs code

/-- U9 B2 `buildLibPrefix`: an interrupted run of `fvdep build-lib` = a prefix of a complete one. -/
def buildLibPrefix : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.BuildLib.Args) (evs : Evs)
    (_hr : Plan.Runs (FvdepCore.Workflow.BuildLib.plan h lim a) evs none),
    ∃ rest code, BuildLibRun h lim a (evs ++ rest) code

/-- U9 B2 `buildLibAllowed`: every effect of every run of `fvdep build-lib`, completed or
interrupted, is of a kind `BuildLibAllowed` names (a whitelist of effect constructors: their
destinations + arguments are `buildLibOrder`'s) — `status`'s reads (U11 S1's store query + record
read included), R's build effects, P2's closed view, the clock, O2's effects, an output: no phase
2, kernel, adapter, `replace` of a project file or writer lock. -/
def buildLibAllowed : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.BuildLib.Args) (evs : Evs)
    (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.BuildLib.plan h lim a) evs r → ∀ x ∈ evs, BuildLibAllowed x.1

/-- U9 B2 + O2 `buildLibNoWriteBeforeBuilt`: in every run of `fvdep build-lib`, completed or
interrupted, the events before an O2 effect hold the C step of the requested module answered built
(C3's verdict passes: exactly the helper + the module library framed) + the clock answered in UTC
⇒ every refusal, stop or interruption before them issues no O2 effect (`--out` keeps its files
where O1's paths stay stable + the cache's writes stay inside its resolved root: B2's premise). -/
def buildLibNoWriteBeforeBuilt : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.BuildLib.Args) (evs : Evs)
    (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.BuildLib.plan h lim a) evs r →
      ∀ pre x post, evs = pre ++ x :: post → OutWrite x.1 → BuiltBefore a.id pre

/-- Interface §1's line rule for `fvdep build-lib`: every text write of every run (`out` + `err`) =
lines, each ending in LF, with no Unicode `Cc` character inside a line. -/
def buildLibLines : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.BuildLib.Args) (evs : Evs)
    (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.BuildLib.plan h lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

/-- U9 E `buildLibExit`: a completed run of `fvdep build-lib` exits 0, 1 or 2 — 0 = the record's
replace answered + a nonempty stdout write last (its lines = O5's: `buildLibOrder`); 1 = the
`NOT BUILT` line last + no O2 effect; 2 = a nonempty stderr write last. -/
def buildLibExit : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.BuildLib.Args) (evs : Evs)
    (code : UInt32),
    Plan.Runs (FvdepCore.Workflow.BuildLib.plan h lim a) evs (some code) →
      (code = 2 ∧ ∃ pre l ls, evs = pre ++ [(.err (Out (l :: ls)), .done)]) ∨
        (code = 1 ∧
          (∀ x ∈ evs, ¬OutWrite x.1) ∧
          ∃ pre,
            ∃ s r : String,
              ∃ ds, evs = pre ++ [(.out (Out (s!"NOT BUILT {s}: {r}" :: ds)), .done)]) ∨
        code = 0 ∧
          (∃ o b,
            (.workflow (.outPut o "fvdep-build.json" b), .workflow (.written (.ok ()))) ∈ evs) ∧
          ∃ pre l ls, evs = pre ++ [(.out (Out (l :: ls)), .done)]

end FvdepLedger.Rows.BuildLibPlanClaims

namespace FvdepLedger.Rows.BuildWasmPlanClaims

open Lean FvdepCore FvdepCore.Ids FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.BuildWasm (Held union)
open FvdepCore.Workflow.Deliver (byId)
open FvdepAudit.Workflow.Deliver.Spec FvdepAudit.Workflow.BuildWasm.Spec
open FvdepCore.Workflow.Check (Limits)
open FvdepAudit.Workflow.Check.Spec (Evs)
open FvdepAudit.Index.Command.Spec (Out)

/-- U21 B3 `buildWasmOrder`: a completed run of `fvdep build-wasm` = exactly a run written apart
(`BuildWasmRun`): Q1's project, Q3's manifest + the ids' membership in the line's order, D1 of each
entry (a proof entry of shape `abi`, else `NOT BUILT`, exit 1), the entries by their ids' texts from
here on (`byIdExact`), Q4's lock, W1's cache, O1's `--out`, Q5's snapshot + Q6's Lake pin, D2 =
`status`'s judgment of each module alone, one after the other (its place = its effects' namespace),
P1's fingerprint + P2's pins + the closed view once, then of each module U6's barrier, C5, phase 1
alone + its export against the receipt, Q2's form of its shape, R3's lineage, Q1's binding; then
over the modules' parts (one per module: the slice + the exports read by M take their row `rowS`
from it, the loader + the record their fields) R4 (`unionExact`), `requestExact`'s names (a file of
another form ends the run here), step T asked for them, S6's one decision (`sliceExact`,
`sliceStops`) over every C file, the C step + C3's verdict, M1 over the module's bytes for exactly
the modules' exports, the clock, H1's record (each field from its source, each digest over the bytes
written), O2 in `--out` as requested (else `<project>/fvdep-build`) — the module, the loader, the
types, the record last — + O5's lines, exit 0; every stop = its line + exit code. -/
def buildWasmOrder : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.BuildWasm.Args) (evs : Evs)
    (code : UInt32),
    Plan.Runs (FvdepCore.Workflow.BuildWasm.plan h lim a) evs (some code) ↔
      BuildWasmRun h lim a evs code

/-- U21 B3 `buildWasmPrefix`: an interrupted run of `fvdep build-wasm` = a prefix of a complete one.
-/
def buildWasmPrefix : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.BuildWasm.Args) (evs : Evs)
    (_hr : Plan.Runs (FvdepCore.Workflow.BuildWasm.plan h lim a) evs none),
    ∃ rest code, BuildWasmRun h lim a (evs ++ rest) code

/-- U21 B3 `buildWasmAllowed`: every effect of every run of `fvdep build-wasm`, completed or
interrupted, is of a kind `BuildWasmAllowed` names (a whitelist of effect constructors: their
destinations + arguments are `buildWasmOrder`'s) — the stages shared with `build-lib`, step T, the C
step, the clock, O2's effects, an output: no phase 2, kernel, adapter, `replace` of a project file
or writer lock. -/
def buildWasmAllowed : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.BuildWasm.Args) (evs : Evs)
    (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.BuildWasm.plan h lim a) evs r → ∀ x ∈ evs, BuildWasmAllowed x.1

/-- U21 B3 + O2 `buildWasmNoWriteBeforeBuilt`: in every run of `fvdep build-wasm` for at least one
id (B1), completed or interrupted, the events before an O2 effect hold the C step answered built
(C3's verdict passes: the module file framed alone), its bytes read by M1 as a module that imports
nothing + exports the calls of the line's ids alone (`moduleExact`), + the clock answered in UTC →
every refusal, stop or interruption before them issues no O2 effect (`--out` keeps its files under
U9 B2's premises). -/
def buildWasmNoWriteBeforeBuilt : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.BuildWasm.Args) (evs : Evs)
    (r : Option UInt32),
    a.ids ≠ [] →
      Plan.Runs (FvdepCore.Workflow.BuildWasm.plan h lim a) evs r →
      ∀ pre x post, evs = pre ++ x :: post → OutWrite x.1 → BuiltBefore a.name a.ids pre

/-- Interface §1's line rule for `fvdep build-wasm`: every text write of every run (`out` + `err`) =
lines, each ending in LF, with no Unicode `Cc` character inside a line. -/
def buildWasmLines : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.BuildWasm.Args) (evs : Evs)
    (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.BuildWasm.plan h lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

/-- U21 E `buildWasmExit`: a completed run of `fvdep build-wasm` exits 0, 1 or 2 — 0 = the record's
replace answered + a nonempty stdout write last (its lines = O5's: `buildWasmOrder`); 1 = the
`NOT BUILT` line last + no O2 effect; 2 = a nonempty stderr write last. -/
def buildWasmExit : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.BuildWasm.Args) (evs : Evs)
    (code : UInt32),
    Plan.Runs (FvdepCore.Workflow.BuildWasm.plan h lim a) evs (some code) →
      (code = 2 ∧ ∃ pre l ls, evs = pre ++ [(.err (Out (l :: ls)), .done)]) ∨
        (code = 1 ∧
          (∀ x ∈ evs, ¬OutWrite x.1) ∧
          ∃ pre,
            ∃ s r : String,
              ∃ ds, evs = pre ++ [(.out (Out (s!"NOT BUILT {s}: {r}" :: ds)), .done)]) ∨
        code = 0 ∧
          (∃ o b,
            (.workflow (.outPut o (a.name ++ ".wasm.json") b), .workflow (.written (.ok ()))) ∈
              evs) ∧
          ∃ pre l ls, evs = pre ++ [(.out (Out (l :: ls)), .done)]

/-- U21 R4 `unionExact`: the files of all modules together = every path once, in the order of the
paths' texts, with the one content that every module holding it has; else the first such path with
two contents, the first id that holds it + the first after it whose bytes differ. -/
def unionExact : Prop :=
  ∀ fs : List Held,
    (∀ files, union fs = .ok files → UnionS fs files) ∧
      ∀ path one two, union fs = .error (path, one, two) → DiffersS fs path one two

/-- U21 B2 `byIdExact`: the entries that every stage after the membership walks = the requested
ones, none lost, none added, by their ids' texts; which ones are requested depends on the ids alone,
never on their order in the line. -/
def byIdExact : Prop :=
  (∀ es : List FvdepCore.Manifest.Entry,
      (byId es).Perm es ∧
        (byId es).Pairwise fun a b => toString a.decl.module ≤ toString b.decl.module) ∧
    ∀ (mf : FvdepCore.Manifest.ManifestFile) (ids other : List ModuleId)
      (es : List FvdepCore.Manifest.Entry),
      ids ≠ [] →
        (∀ m, m ∈ other ↔ m ∈ ids) →
        FvdepCore.Workflow.Check.requested mf ids = .ok es →
        FvdepCore.Workflow.Check.requested mf other = .ok es

end FvdepLedger.Rows.BuildWasmPlanClaims

namespace FvdepLedger.Rows.PhaseResultClaims

open FvdepCore.Phase

/-- U5 R8 `helperExitExact`: the step helper's exit code for its child (`Child.helperExit`) — the
child's own exit code when it exited, 128 + the signal when a signal ended it (R5, R8), 127 when it
never started (R8). -/
def helperExitExact : Prop :=
  (∀ n : Nat, (Child.exited n).helperExit = n) ∧
    (∀ n : Nat, (Child.signaled n).helperExit = 128 + n) ∧
    ∀ r : String, (Child.notStarted r).helperExit = 127

end FvdepLedger.Rows.PhaseResultClaims

namespace FvdepLedger.Rows.ListPlanClaims

open Lean FvdepCore FvdepCore.Status FvdepCore.Workflow FvdepAudit.Workflow.Report.Spec
open FvdepCore.Workflow.Check (Limits)
open FvdepCore.Workflow.Report (ListArgs)
open FvdepAudit.Workflow.Check.Spec (Evs)

/-- U8 R2 `listOrder`: a completed run of `fvdep list` = exactly a run written apart (`ListRun`):
R1's snapshot (`SelectRun`: no project = the head, a project = Q3's manifest read, Lake's parse +
validation, then its pin, a refusal = Q1's stop; L's notice first; Q5's `libraryOf`; the commit),
then R2's writes over the shipped `rows` + U10 C2's `currentRows` (text = the rows' lines, then the
current profile entries' lines, exit 0; `--json` = the envelope, its exit); each stop = its line,
exit 2 (`--json`: then its envelope). -/
def listOrder : Prop :=
  ∀ (lim : Limits) (a : ListArgs) (evs : Evs) (code : UInt32),
    Plan.Runs (FvdepCore.Workflow.Report.listPlan lim a) evs (some code) ↔ ListRun lim a evs code

/-- U8 R2 `listPrefix`: an interrupted run of `fvdep list` = a prefix of a complete one. -/
def listPrefix : Prop :=
  ∀ (lim : Limits) (a : ListArgs) (evs : Evs)
    (_hr : Plan.Runs (FvdepCore.Workflow.Report.listPlan lim a) evs none),
    ∃ rest code, ListRun lim a (evs ++ rest) code

/-- U8 R2 `listAllowed`: every effect of every run of `fvdep list`, completed or interrupted, is one
`ListAllowed` names — the project observation, the read of `fvdep.toml`, Lake's parse, the
snapshot, an output: no writer lock, capture, step, build, kernel, clock or replace. -/
def listAllowed : Prop :=
  ∀ (lim : Limits) (a : ListArgs) (evs : Evs) (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Report.listPlan lim a) evs r → ∀ x ∈ evs, ListAllowed x.1

/-- Interface §1's line rule for `fvdep list`: every text write of every run (`out` + `err`) =
lines, each ending in LF, with no Unicode `Cc` character inside a line. -/
def listLines : Prop :=
  ∀ (lim : Limits) (a : ListArgs) (evs : Evs) (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Report.listPlan lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

/-- U8 R2 `listRows`: over the index `decodeIndex` returns, `rows` = R2 written apart (`RowsS`:
ids strictly ascending, every id present, each row its id's operation that no operation of its id
exceeds, with that operation's proven + total obligation counts). -/
def listRows : Prop :=
  ∀ (b : ByteArray) (i : FvdepCore.Index.IndexFile),
    FvdepCore.Index.decodeIndex b = .ok i →
      RowsS i.operations (FvdepCore.Workflow.Report.rows i.operations)

/-- U10 C2 `listProfiles`: over the index `decodeIndex` returns, `currentRows` = U10 P4 + C2 written
apart (`CurrentS`: each selected row its id + area's latest version, shown only when that latest
version lists an operation — never an earlier one —, a preview only under `--previews`; every such
row selected; ids ascending, the published entry before the preview of one id); each row's text line
= `profileLine`, shared tested presentation. -/
def listProfiles : Prop :=
  ∀ (b : ByteArray) (i : FvdepCore.Index.IndexFile) (previews : Bool),
    FvdepCore.Index.decodeIndex b = .ok i →
      CurrentS previews (i.profiles.getD [])
        (FvdepCore.Workflow.Report.currentRows previews (i.profiles.getD []))

/-- U8 J1 + J2 under `list`: the envelope of the rows + the current profile entries is always
well-formed + = J2's layout written apart (`listEnvelopeS`: interface §6's `profiles` included)
whenever that layout is, else fvdep's `internal` fault (`SealedS`: exit 2, the default `result`, no
trusted base, the served commit kept, never fetched); a stop's envelope = its layout
(`listStopEnvelopeS`) + well-formed. The texts (`Row.line`, `profileLine`) = tested presentation. -/
def listResults : Prop :=
  (∀ (c : Ids.Commit) (rs : List FvdepCore.Workflow.Report.Row)
      (ps : List FvdepCore.Index.ProfileRow),
      FvdepAudit.Doc.Answer.Spec.SealedS listEmptyS (listEnvelopeS c rs ps)
        (FvdepCore.Workflow.Report.envelope c rs ps)) ∧
    ∀ st : Stop,
      FvdepCore.Workflow.Report.stopEnvelope st = listStopEnvelopeS st ∧
        (FvdepCore.Workflow.Report.stopEnvelope st).wellFormed = true

end FvdepLedger.Rows.ListPlanClaims

namespace FvdepLedger.Rows.ShowPlanClaims

open Lean FvdepCore FvdepCore.Status FvdepCore.Workflow FvdepAudit.Workflow.Report.Spec
open FvdepCore.Workflow.Check (Limits)
open FvdepCore.Workflow.Report (TargetArgs)
open FvdepAudit.Workflow.Check.Spec (Evs)

/-- U8 R3 `showOrder`: a completed run of `fvdep show` = exactly a run written apart (`ShowRun`):
a malformed target = `usage` before any read; R1's snapshot (`SelectRun`); then the lookup (an
active operation = T1, K2's discovery + E2's coherence, the view, E3's export of the registry entry,
the spec export, then its lines; a removed record = its lines; an unknown operation target = its
`usage` stop; a profile target = U10 C3's entries from `index.json` alone, then their lines (each
with its notices: U11 B7), else its removed record + notices (B7), none = the unknown-target
`usage` stop), each stop = its line, exit 2. -/
def showOrder : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : TargetArgs) (evs : Evs) (code : UInt32),
    Plan.Runs (FvdepCore.Workflow.Report.showPlan h lim a) evs (some code) ↔
      ShowRun h lim a evs code

/-- U8 R3 `showPrefix`: an interrupted run of `fvdep show` = a prefix of a complete one. -/
def showPrefix : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : TargetArgs) (evs : Evs)
    (_hr : Plan.Runs (FvdepCore.Workflow.Report.showPlan h lim a) evs none),
    ∃ rest code, ShowRun h lim a (evs ++ rest) code

/-- U8 R3 `showAllowed`: every effect of every run of `fvdep show`, completed or interrupted, is one
`ShowAllowed` names — R1's, T1 without kernel pins, K2's discovery, the view, an export, an output
(`--json`'s envelope included): no writer lock, capture, barrier, phase, kernel, clock or replace.
-/
def showAllowed : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : TargetArgs) (evs : Evs) (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Report.showPlan h lim a) evs r → ∀ x ∈ evs, ShowAllowed x.1

/-- U10 C3 `showProfiles`: over the index `decodeIndex` returns, `profileShown` = C3 written apart
(`ShownS`: a version = the rows of that id + version, either area; none = the current entries of
the id, both areas, as `CurrentS`). -/
def showProfiles : Prop :=
  ∀ (b : ByteArray) (i : FvdepCore.Index.IndexFile) (r : FvdepCore.Package.ProfileRef),
    FvdepCore.Index.decodeIndex b = .ok i →
      ShownS (i.profiles.getD []) r (FvdepCore.Workflow.Report.profileShown (i.profiles.getD []) r)

/-- U11 B7 `showProfilesRemoved`: over the index `decodeIndex` returns, `profileFind` = B7 written
apart (`FoundS`: the entries `ShownS` selects, else the profile id's removed record — the given
version's, or (no version) one no removed record of the id exceeds —, else nothing) + each
entry's notices = `NoticesS` (every notice of that profile id + version, registry order). -/
def showProfilesRemoved : Prop :=
  ∀ (b : ByteArray) (i : FvdepCore.Index.IndexFile) (r : FvdepCore.Package.ProfileRef),
    FvdepCore.Index.decodeIndex b = .ok i →
      FoundS i r (FvdepCore.Workflow.Report.profileFind i r) ∧
        ∀ (id : String) (v : FvdepCore.Ids.EntryVersion),
          NoticesS i id v (FvdepCore.Workflow.Report.profileNotices i id v)

/-- Interface §1's line rule for `fvdep show`: every text write of every run (`out` + `err`) =
lines, each ending in LF, with no Unicode `Cc` character inside a line. -/
def showLines : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : TargetArgs) (evs : Evs) (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Report.showPlan h lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

/-- U8 J1 + J2 under `show` (interface §6): the envelope of an answer's data (`showOrder` names each
run's: `shownS`, `removedS`, `profilesS`, `removedProfileS`) is always well-formed + = J2's layout
over `index.json`'s own objects (`showResultS`) + the served commit whenever that layout is, else
fvdep's `internal` fault; a stop's envelope = its layout + well-formed. -/
def showResults : Prop :=
  (∀ (c : FvdepCore.Ids.Commit) (d : FvdepCore.Workflow.Report.ShowDoc),
      FvdepAudit.Doc.Answer.Spec.SealedS showEmptyS
        (FvdepAudit.Doc.Answer.Spec.answerS .«show» .ok (some c) (showResultS d))
        (FvdepCore.Workflow.Report.showEnvelope c d)) ∧
    ∀ st : Stop,
      FvdepCore.Workflow.Report.showStopEnvelope st =
          FvdepAudit.Doc.Answer.Spec.stopS .«show» showEmptyS st.code st.detail ∧
        (FvdepCore.Workflow.Report.showStopEnvelope st).wellFormed = true

end FvdepLedger.Rows.ShowPlanClaims

namespace FvdepLedger.Rows.BriefPlanClaims

open Lean FvdepCore FvdepCore.Status FvdepCore.Workflow FvdepAudit.Workflow.Report.Spec
open FvdepCore.Workflow.Check (Limits)
open FvdepCore.Workflow.Report (TargetArgs)
open FvdepAudit.Workflow.Check.Spec (Evs)

/-- U8 R4 `briefOrder`: a completed run of `fvdep brief` = exactly a run written apart (`BriefRun`):
a target outside U2's `ModuleRef` = `usage` before any read; R1's snapshot (`SelectRun`); then the
lookup (an active operation = R3's resolution, then its lines; a removed record or an unknown target
= its `usage` stop), each stop = its line, exit 2. -/
def briefOrder : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : TargetArgs) (evs : Evs) (code : UInt32),
    Plan.Runs (FvdepCore.Workflow.Report.briefPlan h lim a) evs (some code) ↔
      BriefRun h lim a evs code

/-- U8 R4 `briefPrefix`: an interrupted run of `fvdep brief` = a prefix of a complete one. -/
def briefPrefix : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : TargetArgs) (evs : Evs)
    (_hr : Plan.Runs (FvdepCore.Workflow.Report.briefPlan h lim a) evs none),
    ∃ rest code, BriefRun h lim a (evs ++ rest) code

/-- U8 R4 `briefAllowed`: every effect of every run of `fvdep brief`, completed or interrupted, is
one `BriefAllowed` names (= `show`'s: R1's, T1 without kernel pins, K2's discovery, the view, an
export, an output: no writer lock, capture, barrier, phase, kernel, clock or replace). -/
def briefAllowed : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : TargetArgs) (evs : Evs) (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Report.briefPlan h lim a) evs r → ∀ x ∈ evs, BriefAllowed x.1

/-- Interface §1's line rule for `fvdep brief`: every text write of every run (`out` + `err`) =
lines, each ending in LF, with no Unicode `Cc` character inside a line. -/
def briefLines : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : TargetArgs) (evs : Evs) (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Report.briefPlan h lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

end FvdepLedger.Rows.BriefPlanClaims

namespace FvdepLedger.Rows.ProfileCheckClaims

open FvdepCore FvdepCore.Workflow FvdepAudit.Workflow.ProfileCheck.Spec
open FvdepCore.Workflow.Check (Limits)
open FvdepAudit.Workflow.Check.Spec (Evs)

/-- U10 C5 `profileOrder`: a completed run of `fvdep profile … --check` = exactly a run written
apart (`ProfileCheckRun`): R1's snapshot, C1's single entry, the emptied + no-adapter stops, K2's
discovery + E2's coherence, T1 without kernel pins, the view, E3's export + entry, the plain
references, the models' export, per operation the sample step, the reader, the requests, the
adapter step + `pair` folded, the final writes — each effect with its parameters. -/
def profileOrder : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : ProfileCheck.Args) (evs : Evs) (code : UInt32),
    Plan.Runs (ProfileCheck.plan h lim a) evs (some code) ↔ ProfileCheckRun h lim a evs code

/-- U10 C5 `profilePrefix`: an interrupted run = a prefix of a complete one. -/
def profilePrefix : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : ProfileCheck.Args) (evs : Evs)
    (_hr : Plan.Runs (ProfileCheck.plan h lim a) evs none),
    ∃ rest code, ProfileCheckRun h lim a (evs ++ rest) code

/-- U10 C5 `profileAllowed`: every effect of every run, completed or interrupted, is one
`ProfileAllowed` names — R1's, T1 without kernel pins, K2's discovery, the view, an export, a
sample step, an adapter step, a text write: no writer lock, capture, barrier, phase, kernel, clock,
replace or stdin. -/
def profileAllowed : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : ProfileCheck.Args) (evs : Evs) (r : Option UInt32),
    Plan.Runs (ProfileCheck.plan h lim a) evs r → ∀ x ∈ evs, ProfileAllowed x.1

/-- Interface §1's line rule for `fvdep profile … --check`: every text write of every run =
lines, each ending in LF, with no Unicode `Cc` character inside a line. -/
def profileLines : Prop :=
  ∀ (h : ByteArray → String) (lim : Limits) (a : ProfileCheck.Args) (evs : Evs) (r : Option UInt32),
    Plan.Runs (ProfileCheck.plan h lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

/-- U10 C1 `checkTargetExact`: the single entry = C1 written apart (`TargetS`). -/
def checkTargetExact : Prop :=
  ∀ (rs : List FvdepCore.Index.ProfileRow) (r : FvdepCore.Package.ProfileRef),
    TargetS rs r (ProfileCheck.checkTarget rs r)

/-- U10 C5 `profileVerdict`: one operation's fold = C5 written apart (`OpOutS`: the supported
comparisons before the first infrastructure observation, counted by position; their first
mismatch; the first infrastructure observation). -/
def profileVerdict : Prop :=
  ∀ (op : String) (obs : List Evidence.Obs), OpOutS op obs (ProfileCheck.opOut op obs)

/-- U8 J2 under `profile … --check` (interface §6): every envelope the plan prints (`profileOrder`
names each: `resultS`'s layout) = its layout whenever that is well-formed, else fvdep's `internal`
fault. -/
def profileResults : Prop :=
  ∀ e : FvdepCore.Doc.Envelope,
    FvdepAudit.Doc.Answer.Spec.SealedS emptyS e (ProfileCheck.sealedCheck e)

/-- U10 C6 + P6 `plainRefsExact`: the plain-name guard = every samples + witness name plain. -/
def plainRefsExact : Prop :=
  ∀ ops : List FvdepCore.Index.Registry.ProfileOp,
    ProfileCheck.plainRefs ops = true ↔ PlainRefsS ops

/-- U10 C5 `requestsBound`: the request check = C5 written apart (`RequestsS` over `StreamS`: each
record's §8 object as J's canonical text + LF). -/
def requestsBound : Prop :=
  ∀ (sig : Protocol.Sig) (cap : Nat) (reqs : List (List Protocol.Val)),
    RequestsS sig cap reqs (ProfileCheck.requests sig cap reqs)

end FvdepLedger.Rows.ProfileCheckClaims

namespace FvdepLedger.Rows.AdapterClaims

open FvdepCore FvdepCore.Protocol
open FvdepCore.Workflow.Adapter (AdapterReply ReplyFault)

/-- U8 C10: a reply line's reading = exactly `ReplyOf` (over 1 MiB = `overCap`; outside C10's reply
profile = `notJson`; a value in no §8 form = `notReply`; else its form, an `ok` value read at the
result type). -/
def decodeReplyExact : Prop :=
  ∀ (sig : Sig) (line : ByteArray) (r : Except ReplyFault AdapterReply),
    FvdepCore.Workflow.Adapter.decodeReply sig line = r ↔
      FvdepAudit.Workflow.Adapter.Spec.ReplyOf sig line.data.toList r

/-- U8 C9: every request of a differential check decodes back to its tuple; the requests are
distinct. -/
def requestsExact : Prop :=
  ∀ sig : Sig,
    (∀ xs ∈ FvdepCore.Workflow.Adapter.of sig,
        decodeRequest sig (FvdepCore.Workflow.Adapter.requestBytes sig xs) = .ok xs) ∧
      (FvdepCore.Workflow.Adapter.of sig).Nodup

/-- U8 C10 + E7 (consultant-19 Q2): the adapter's run → its typed observations = exactly
`PairRun` (written apart: the named files changed, replies past 8 MiB, then `Pairs` over the reply
lines — one constructor per sentence of C10 — + the no-supported-reply rule). -/
def pairExact : Prop :=
  ∀ (sig : Sig) (reqs : List (List Val)) (oracle : List Reply) (o : FvdepCore.Workflow.AdapterObs)
    (ps : List FvdepCore.Workflow.Differential.Paired),
    FvdepCore.Workflow.Differential.paired sig reqs oracle o = ps ↔
      FvdepAudit.Workflow.Differential.Spec.PairRun sig reqs oracle o ps

/-- U8 E7: a comparison's verdict — matched ↔ equal `ok` values, or the adapter's rejection beside
the oracle's refusal; unsupported ↔ the adapter's `unsupported` (or an `invalid` reply, which
`Pairs` never compares). -/
def compareVerdict : Prop :=
  ∀ (a : AdapterReply) (w : Reply),
    (FvdepCore.Workflow.Differential.compareOne a w = .matched ↔
        (∃ v, a = .ok v ∧ w = .ok v) ∨ (a = .err ∧ ∀ v, w ≠ .ok v)) ∧
      (FvdepCore.Workflow.Differential.compareOne a w = .unsupported ↔
        a = .unsupported ∨ ∃ s, a = .invalid s)

/-- U8 C10 + E7: `pair`'s observations = `paired`'s, each as `render` prints it (E7 reads these). -/
def pairRendered : Prop :=
  ∀ (sig : Sig) (argv : List String) (reqs : List (List Val)) (oracle : List Reply)
    (o : FvdepCore.Workflow.AdapterObs),
    FvdepCore.Workflow.Differential.pair sig argv reqs oracle o =
      (FvdepCore.Workflow.Differential.paired sig reqs oracle o).map
        (FvdepCore.Workflow.Differential.render sig argv o)

/-- U8 C10 + E7: `render`'s typed choices (its fault texts aside) — a comparison = E7's `compare`
under the frame's digest + the op, its input's display text = `inputTextS` (the request's `args` as
canonical J text — `valLayout` + `printExact` claimed —, §1-escaped + cut at J4's cap by the shared
helpers `escapeControls` + `cutDetail`, both spelled apart: `escapeExact`, `cutExact`; E7's
comparison key, so two requests share a key only when these texts agree), its
verdict = `compareOne`'s; an adapter's fault = infra `adapter`; the oracle's shortfall = infra
`io`. -/
def renderKind : Prop :=
  ∀ (sig : Sig) (argv : List String) (o : FvdepCore.Workflow.AdapterObs)
    (p : FvdepCore.Workflow.Differential.Paired),
    (∀ r a w,
        p = .cmp r a w →
          FvdepCore.Workflow.Differential.render sig argv o p =
            .compare o.frame sig.op (FvdepAudit.Workflow.Differential.Spec.inputTextS r)
              (FvdepCore.Workflow.Differential.compareOne a w)) ∧
      (∀ f,
        p = .fault f →
          ∃ d, FvdepCore.Workflow.Differential.render sig argv o p = .infra .adapter d) ∧
      (p = .oracleShort → ∃ d, FvdepCore.Workflow.Differential.render sig argv o p = .infra .io d)

end FvdepLedger.Rows.AdapterClaims

namespace FvdepLedger.Rows.AdmitClaims

open Lean FvdepCore FvdepCore.Admit FvdepCore.Admit.Plan FvdepCore.Evidence FvdepCore.Judge
  FvdepCore.Export FvdepCore.Index FvdepCore.Index.Registry FvdepCore.Index.Rules
  FvdepCore.Index.Statuses FvdepAudit.Admit.Run.Spec

/-- U7 B1–B10 + U10 B `admitOrder`: a completed run of `fvdep admit` = exactly a run written apart
(`AdmitRun`): B1's order (destinations, the base, tools, the capture + toolchain, the barrier,
phase 1, B5, one proof build, each target — the operation entries, the published profiles, the
previews —, the results), each stop's lines + exit, no fill/view/compile before the barrier
accepts, no phase 2 before B5 passes, an entry's kernels only after its statements' S/G/A, the
first failure deciding an operation or published-profile entry; a preview's mapped claims each
through S → G → A (none ending the preview), K once iff at least one claim is mapped and every
mapped claim passed, a claim proven ⇔ mapped ∧ its S/G/A passed ∧ every mapped claim's passed ∧
the kernels accepted (`PreExported2`, `PreKerneled`, `resultsS`). Shared with the plan by name:
B4's provisional facts (`factsWith`: e1a's tables as declarations). -/
def admitOrder : Prop :=
  ∀ (h : ByteArray → String) (lim : Plan.Limits) (p : VProfile) (dir : String) (rev : Option String)
    (evs : Evs) (code : UInt32),
    Plan.Runs (Plan.plan h lim p dir rev) evs (some code) ↔ AdmitRun h lim p dir rev evs code

end FvdepLedger.Rows.AdmitClaims

namespace FvdepLedger.Rows.AdmitClaims

open Lean FvdepCore FvdepCore.Admit FvdepCore.Admit.Plan FvdepAudit.Admit.Run.Spec

/-- U2 X5 for `fvdep admit`: an interrupted run performed a prefix of a complete run written
apart. -/
def admitPrefix : Prop :=
  ∀ (h : ByteArray → String) (lim : Plan.Limits) (p : FvdepCore.Judge.VProfile) (dir : String)
    (rev : Option String) (evs : Evs) (_hr : Plan.Runs (Plan.plan h lim p dir rev) evs none),
    ∃ rest code, AdmitRun h lim p dir rev (evs ++ rest) code

/-- U7 B8 + U10 B2 `admitResults`: the results' rendering = B8 written apart (stdout = each
outcome's lines in order, a preview's `PREVIEW` line + one detail line per unproven claim; stderr
= the warnings, the scope line, the first infrastructure outcome's line; exit 2 > 1 > 0, a preview
never 1). -/
def admitResults : Prop :=
  ∀ (digest pid : String) (rs : List (Admit.Outcome × List String)),
    Rendered digest pid rs (render digest pid rs)

end FvdepLedger.Rows.AdmitClaims

namespace FvdepLedger.Rows.AdmitClaims

/-- U7 B10 `admitNoWrite`: every effect of every run of `fvdep admit` = an admission effect or an
output write — no project-file read or replace (the admission effects' writes = the interpreter's,
under fvdep's cache: tested residue). -/
def admitNoWrite : Prop :=
  ∀ (h : ByteArray → String) (lim : FvdepCore.Admit.Plan.Limits) (p : FvdepCore.Judge.VProfile)
    (dir : String) (rev : Option String) (evs : List (FvdepCore.Eff × FvdepCore.Response))
    (r : Option UInt32),
    FvdepCore.Plan.Runs (FvdepCore.Admit.Plan.plan h lim p dir rev) evs r →
      ∀ x ∈ evs, (∃ a, x.1 = .admit a) ∨ (∃ s, x.1 = .out s) ∨ ∃ s, x.1 = .err s

/-- Interface §1's line rule for `fvdep admit`: every output write of every run = lines, each
ending in LF, with no Unicode `Cc` character inside a line (the partition; each message's own
spelling = `escapeExact`'s). -/
def admitLines : Prop :=
  ∀ (h : ByteArray → String) (lim : FvdepCore.Admit.Plan.Limits) (p : FvdepCore.Judge.VProfile)
    (dir : String) (rev : Option String) (evs : List (FvdepCore.Eff × FvdepCore.Response))
    (r : Option UInt32),
    FvdepCore.Plan.Runs (FvdepCore.Admit.Plan.plan h lim p dir rev) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

/-- U7 B2 `frozenShared`: in every run of `fvdep admit`, once the capture answered Σ (its modules
`ms`), the barrier + the fills read exactly Σ's phase-1 projection and the proof build exactly its
phase-2 projection, byte for byte (with `sigmaPreserves`: those bytes = the captured ones; one
capture per run = `admitOrder` + `admitPrefix`; C4's digest inputs = U4's `closureFiles` over the
join's facts for an operation entry, I1's `closureFilesIn` over `Fvdep` + `FvdepPreview` for a
profile — their files, the algebra's bytes + the digests: `admitOrder`'s `withFilesS` +
`profileDigestS`, not this claim — reviewer-27 A19). -/
def frozenShared : Prop :=
  ∀ (h : ByteArray → String) (lim : FvdepCore.Admit.Plan.Limits) (p : FvdepCore.Judge.VProfile)
    (dir : String) (rev : Option String) (evs : List (FvdepCore.Eff × FvdepCore.Response))
    (r : Option UInt32),
    FvdepCore.Plan.Runs (FvdepCore.Admit.Plan.plan h lim p dir rev) evs r →
      ∀ (d : String) (σ : FvdepCore.Admit.Sigma) (ms : List (String × String × ByteArray)),
        (FvdepCore.Eff.admit (.capture d), FvdepCore.Response.admit (.capture (.ok σ))) ∈ evs →
          FvdepCore.Admit.sigmaModules σ = .ok ms →
          ∀ x ∈ evs,
            (∀ rb fs, x.1 = .admit (.barrier rb fs) → fs = FvdepCore.Admit.phase1 ms) ∧
              (∀ fs, x.1 = .admit (.fill fs) → fs = FvdepCore.Admit.phase1 ms) ∧
              ∀ v fs, x.1 = .admit (.compile v fs) → fs = FvdepCore.Admit.phase2 ms

end FvdepLedger.Rows.AdmitClaims

/-! `--json` past the reports: the shared writes, `admit`, `trust` (interface §6). -/

namespace FvdepLedger.Rows.JsonClaims

open FvdepCore FvdepCore.Admit.Bridge FvdepAudit.Doc.Answer.Spec

/-- U8 J1 `documentExact`: `--json`'s writes = the stderr lines (when any), then the envelope, the
last write, its exit. -/
def documentExact : Prop :=
  ∀ (err : List String) (e : FvdepCore.Doc.Envelope) (evs : Evs) (code : UInt32),
    Plan.Runs (FvdepCore.Doc.Answer.document err e) evs (some code) ↔ Document err e evs code

/-- U8 J2 `sealedExact`: the shared layout check over a default result within the envelope's depth =
`SealedS` (well-formed always; the envelope itself whenever that is well-formed, else fvdep's
`internal` fault). -/
def sealedExact : Prop :=
  ∀ (empty : List (String × FvdepCore.Json.Value)) (_he : FvdepCore.Doc.fits 31 (.obj empty) = true)
    (e : FvdepCore.Doc.Envelope), SealedS empty e (FvdepCore.Doc.Answer.sealed empty e)

/-- U7 Part B B8 `admitJsonOrder`: a completed run of `fvdep admit … --json` = the admission's
judging written apart (`JudgeRun`: the text run without its writes), then the text's stderr lines +
the envelope of the result. -/
def admitJsonOrder : Prop :=
  ∀ (h : ByteArray → String) (lim : FvdepCore.Admit.Plan.Limits) (p : FvdepCore.Judge.VProfile)
    (dir : String) (rev : Option String) (evs : FvdepAudit.Admit.Run.Spec.Evs) (code : UInt32),
    Plan.Runs (jsonPlan h lim p dir rev) evs (some code) ↔
      FvdepAudit.Admit.Json.Spec.AdmitJsonRun h lim p dir rev evs code

/-- U2 X5 for `fvdep admit … --json`: an interrupted run performed a prefix of a complete run
written apart. -/
def admitJsonPrefix : Prop :=
  ∀ (h : ByteArray → String) (lim : FvdepCore.Admit.Plan.Limits) (p : FvdepCore.Judge.VProfile)
    (dir : String) (rev : Option String) (evs : FvdepAudit.Admit.Run.Spec.Evs)
    (_hr : Plan.Runs (jsonPlan h lim p dir rev) evs none),
    ∃ rest code, FvdepAudit.Admit.Json.Spec.AdmitJsonRun h lim p dir rev (evs ++ rest) code

/-- U7 Part B `admitJsonShared`: every run of `fvdep admit … --json`, completed or interrupted = a
run of the text plan (so `admitNoWrite` + `frozenShared` hold of it), then output writes alone
(escaped stderr lines, the envelope). -/
def admitJsonShared : Prop :=
  ∀ (h : ByteArray → String) (lim : FvdepCore.Admit.Plan.Limits) (p : FvdepCore.Judge.VProfile)
    (dir : String) (rev : Option String) (evs : FvdepAudit.Admit.Run.Spec.Evs) (r : Option UInt32)
    (_hr : Plan.Runs (jsonPlan h lim p dir rev) evs r),
    ∃ evs₁ evs₂,
      evs = evs₁ ++ evs₂ ∧
        Plan.Runs (FvdepCore.Admit.Plan.plan h lim p dir rev) evs₁ none ∧
        ∀ x ∈ evs₂, FvdepAudit.Admit.Json.Spec.JsonWriteS x.1

/-- U8 J2 under `admit` `admitJsonResults`: for a profile id within J's string cap, the printed
envelope is well-formed always + = interface §6's layout (`envelopeS`) whenever that layout is, else
fvdep's `internal` fault. -/
def admitJsonResults : Prop :=
  ∀ (pid : String) (_hp : pid.utf8ByteSize ≤ FvdepCore.Json.maxStringBytes) (j : Judged),
    SealedS (FvdepAudit.Admit.Json.Spec.resultS pid none [])
      (FvdepAudit.Admit.Json.Spec.envelopeS pid j) (envelope pid j)

/-- U7 Part B B8 `admitJsonExit`: the layout's exit = the text's (2 > 1 > 0); the printed
envelope's = the text's while that layout is well-formed, else 2. -/
def admitJsonExit : Prop :=
  ∀ (pid : String) (j : Judged),
    (FvdepAudit.Admit.Json.Spec.envelopeS pid j).exit.code = j.text.2.2 ∧
      (pid.utf8ByteSize ≤ FvdepCore.Json.maxStringBytes →
        (envelope pid j).exit.code =
          if (FvdepAudit.Admit.Json.Spec.envelopeS pid j).wellFormed then j.text.2.2 else 2)

/-- U7 Part B B·T `trustJsonDocument`: `fvdep trust --json`'s plan = the shared envelope write of
its document. -/
def trustJsonDocument : Prop :=
  ∀ p : FvdepCore.Judge.VProfile,
    FvdepCore.Trust.jsonPlan p = FvdepCore.Doc.Answer.document [] (FvdepCore.Trust.envelope p)

/-- U7 Part B B·T `trustJsonOrder`: a completed run of `fvdep trust --json` = the envelope's one
write + its exit. -/
def trustJsonOrder : Prop :=
  ∀ (p : FvdepCore.Judge.VProfile) (evs : Evs) (code : UInt32),
    Plan.Runs (FvdepCore.Trust.jsonPlan p) evs (some code) ↔
      Document [] (FvdepCore.Trust.envelope p) evs code

/-- U8 J2 under `trust` `trustJsonResults`: the printed envelope is well-formed always + = its
layout (the profile's persisted form, each residue with its reason) whenever that layout is, else
fvdep's `internal` fault. -/
def trustJsonResults : Prop :=
  ∀ p : FvdepCore.Judge.VProfile,
    SealedS FvdepAudit.Trust.Json.emptyS (answerS .trust .ok none (FvdepAudit.Trust.Json.resultS p))
      (FvdepCore.Trust.envelope p)

end FvdepLedger.Rows.JsonClaims

namespace FvdepLedger.Rows.AdmitStageClaims

open Lean FvdepCore FvdepCore.Admit FvdepCore.Admit.Plan FvdepCore.Evidence FvdepCore.Judge
  FvdepCore.Export FvdepCore.Index FvdepCore.Index.Registry FvdepCore.Index.Rules
  FvdepCore.Index.Statuses FvdepAudit.Admit.Run.Spec

/-- U7 B5: the candidate index = the declarations' countdown, then B5's pipeline written apart
(`candidateS`). -/
def candidateIndexExact : Prop :=
  ∀ (k : Nat) (h : ByteArray → String) (tc : String) (o : Observed) (prov : RawLists),
    candidateIndex k h tc o prov =
      (largeS k o.facts).elim (candidateS k h tc o prov) fun c =>
        .error
          (.refused "library"
            (toString c ++ " passes its decode budget of " ++ toString k ++ " nodes"))

/-- U7 B5: the tree countdown = `k` minus the tree size, `none` past `k`. -/
def withinTreeExact : Prop :=
  ∀ (k : Nat) (e : Expr), withinTree k e = if treeSize e ≤ k then some (k - treeSize e) else none

/-- U7 B4 + B5: the registry read = each list's countdown, then C2's read (`readS`) — the result +
the refusal's priority; that C2's uncharged decode never starts before every countdown passed = the
code's own `match` (reviewed: no pure statement observes evaluation — reviewer-27 A6). -/
def budgetedRawExact : Prop := ∀ (k : Nat) (F : Facts), budgetedRaw k F = readS k F

/-- U7 B4: the candidate roots = each entry's names in registry order, each at its first
occurrence with its entry (`candS`). -/
def candidateRootsExact : Prop := ∀ (r : RawLists), candidateRoots r = candS r

/-- U7 B4 + B6 (3): the name bound = the first name outside the grammar or past 1 MiB of argv
(`badS`). -/
def firstBadNameExact : Prop :=
  ∀ (acc : Nat) (xs : List (String × Name)), firstBadName acc xs = badS acc xs

/-- U7 B6 (2): P_E's map under the countdown, then each statement's theorem in order
(`mappingS`). -/
def mappingExact : Prop :=
  ∀ (k : Nat) (F : Facts) (P : Name) (ss : List Stmt), mapping k F P ss = mappingS k F P ss

/-- U7 B7 (an operation or published-profile entry; a preview's claims = `admitOrder`'s
`PreExported2`): every statement's S → G → A in order; the first that stops (no kernel phase) ends
the entry — the first result + the kernel gating; that the later statements' stages never run = the
code's recursion (reviewed — reviewer-27 A10). -/
def preAllExact : Prop :=
  ∀ (f : Request → Pre) (items : List Admit.Item),
    preAll f items =
      ((items.map fun y => (y.1, f y.2)).find? fun y => !y.2.kernels).elim
        (.ok (items.map fun y => (y.1, f y.2))) .error

/-- U7 B7: a statement's outcome = U2 E5 under its key over its observations in E6's order
(`outcomeS`, the kernels' observations written apart) — its detail lines = at most one per listed
reason, in order; each reason's own capped cause = J4's tested producer (reviewer-27 A11). -/
def verdictExact : Prop :=
  ∀ (s : String) (d1 d2 : Digest) (k : Option ChallengeKey) (pre : Pre)
    (ks : List (Kernel × KResult)) (extra : List Obs) (lines : List String),
    verdict s d1 d2 k pre ks extra lines = outcomeS s k d1 d2 pre ks extra lines

/-- U7 B7 (an operation or published-profile entry): after K, the first statement not PROVEN
decides, else ADMITTED (`verdictsS`). -/
def judgedExact : Prop :=
  ∀ (s : String) (d1 d2 : Digest) (ps : List (Option ChallengeKey × Pre))
    (ks : List (Kernel × KResult)) (lines : List String),
    judged s d1 d2 ps ks lines = verdictsS s d1 d2 ks lines ps

/-- U7 B4 + B6 (3) `plainNameExact` (reviewer-27 A8): the name grammar `firstBadName` reads
(U10 P6's `isPlainName`) = P4/T3's plain name written apart (`PlainS`: string components, at least
one, each T3's `Component`, printed with `.` between them in ≤ 1,024 UTF-8 bytes). -/
def plainNameExact : Prop :=
  ∀ (n : Name), FvdepCore.Package.Grammar.isPlainName n = true ↔ FvdepAudit.Admit.Run.Proof.PlainS n

/-- U7 B2 `sigmaPreserves` (reviewer-27 A19): Σ's modules keep each captured (path, bytes) in path
order — the bytes every consumer's projection reads are the captured ones; each module's spelling =
`moduleOfPath` of its path (C1's path grammar, shared with the code: no path ↔ module relation is
restated here — reviewer-27 A19-2). -/
def sigmaPreserves : Prop :=
  ∀ (s : Sigma) (ms : List (String × String × ByteArray)) (_h : sigmaModules s = .ok ms),
    ms.map (fun x => (x.1, x.2.2)) = s.files ∧ ∀ x ∈ ms, moduleOfPath x.1 = some x.2.1

/-- U10 B1: the profiles' candidate roots = per listed profile (published, then preview) each
operation's record constants + its contract's spec with the profile naming them, then P0's
constants under P0's subject (`profileRootsS`; the inventory of P0's constants = the shared pinned
literal `algebraConsts`: this claim proves the assembly + order around it, not its contents). -/
def profileRootsExact : Prop := ∀ (r : RawLists), profileRoots r = profileRootsS r

/-- U10 B2 (ii): a preview's map under the countdown, then each claim's theorem — an unmapped claim
allowed, two pairs or a shared theorem = mapped twice (`preMappingS`). -/
def previewMappingExact : Prop :=
  ∀ (k : Nat) (F : Facts) (P : Name) (cs : List Name),
    previewMapping k F P cs = preMappingS k F P cs

/-- U10 B1: a published profile's carrier = `carrierS` (written apart: id `profile.p`, the SHA-256
hex of `<area>:<profile>@<version>`, the entry's version, its claims as obligations — `claimsS` —,
no ABI shape, no compat). -/
def carrierExact : Prop :=
  ∀ (h : ByteArray → String) (pre : Bool) (pe : ProfileEntry), carrier h pre pe = carrierS h pre pe

/-- U10 B1 `profileKey`: a profile claim's challenge key = the carrier's (id `profile.p` + the
SHA-256 hex of `<area>:<profile>@<version>`, the entry's version: `carrierS`) with the entry's own
C4 digest (`profileDigestS`), Σ's digests, the synthetic commit, the profile + the claim's
template (`keyS`). -/
def profileKeyExact : Prop :=
  ∀ (h : ByteArray → String) (p : VProfile) (c : Ctx) (pre : Bool) (pe : ProfileEntry)
    (t cl : Name),
    ((keyBase h p c (h (FvdepCore.Index.Assemble.profileFrame c.facts pe.module))).bind fun b =>
        keyOf h b (carrier h pre pe) t (templateOf (carrier h pre pe).spec t (.prop cl))) =
      keyS h p c (carrierS h pre pe) (profileDigestS h c pe) t (.prop cl)

end FvdepLedger.Rows.AdmitStageClaims

namespace FvdepLedger.Rows.RulesClaims

open Lean FvdepCore.Index.Registry FvdepCore.Index.Rules FvdepAudit.Index.Rules.Spec

/-- U4 C3 + C8 `ValidateExact` (acceptance): `validate` accepts exactly the registries for which
every row of C9's order holds — C3's rules, C4's file check + the load observations, written apart
(`specChecks`). -/
def validateAccepts : Prop := ∀ (F : Facts) (l : Lists), validate F l = none ↔ RegistryValid F l

/-- U4 C9 + C8 `ValidateExact` (order): a refusal is what the first failing row of C9's order may
report (a reason with several offenders: V3, V7 + C4 its least by printed name, V4 its first in
entry order). -/
def validateFirst : Prop :=
  ∀ (F : Facts) (l : Lists) (f : Found) (_h : validate F l = some f), FirstFail (specChecks F l) f

/-- U4 C4 + C8 `ClosureExact`: `closure F M` holds exactly the modules reachable from `M` through
the import edges of `M` + the `Fvdep` modules it reaches (`M` included), each once. -/
def closureExact : Prop :=
  ∀ (F : Facts) (M m : Name), (m ∈ closure F M ↔ ImportReach F M m) ∧ (closure F M).Nodup

/-- U4 C3 V3: `reach` holds exactly the checked constants — the library constants reached from the
roots through library definition values. -/
def reachExact : Prop :=
  ∀ (F : Facts) (roots : List Name) (c : Name),
    c ∈ reach F roots ↔ ConstReach F roots c ∧ libDecl? F c ≠ none

/-- U10 P6 + P9: `closureIn F libs M` holds exactly the modules reachable from `M` through the
import edges of `M` + the modules of `libs` it reaches (`M` included), each once. -/
def closureInExact : Prop :=
  ∀ (F : Facts) (libs : List Name) (M m : Name),
    (m ∈ closureIn F libs M ↔ ImportReachIn F libs M m) ∧ (closureIn F libs M).Nodup

/-- U10 P6: `reachIn` holds exactly the constants of `libs` reached from the roots through their
definition values. -/
def reachInExact : Prop :=
  ∀ (F : Facts) (libs roots : List Name) (c : Name),
    c ∈ reachIn F libs roots ↔ ConstReachIn F libs roots c ∧ libDeclIn? F libs c ≠ none

end FvdepLedger.Rows.RulesClaims

namespace FvdepLedger.Rows.PackageStatementClaims

open Lean FvdepCore.Index.Registry FvdepCore.Package.Statement FvdepAudit.Package.Statement.Spec

/-- U10 S1 `exactBuild`: a built exact claim = A2's form (`ExactS`, written apart) over P7's arity
clauses. -/
def exactBuild : Prop :=
  ∀ (o : ProfileOp) (spec : Name) (mt st e : Expr) (ws : List Expr)
    (_h : build o spec mt st = some (e, ws)),
    ∃ xs y as b, ArityOk mt st xs y as b ∧ e = ExactS xs y as b o spec

/-- U10 S1 `witnessBuild`: one witness claim per deviation, deviation `i`'s = A2's form
(`WitnessS`: its earlier deviations as `before`). -/
def witnessBuild : Prop :=
  ∀ (o : ProfileOp) (spec : Name) (mt st e : Expr) (ws : List Expr)
    (_h : build o spec mt st = some (e, ws)),
    ∃ xs y as b,
      ArityOk mt st xs y as b ∧
        ws.length = o.deviations.length ∧
        ∀ i d, o.deviations[i]? = some d → ws[i]? = some (WitnessS xs y as b o spec i d)

/-- U10 P7: each role constant's required type = `rolesS` (written apart) on a shape of one or two
arguments (`roles`' list = the P7 row's input). -/
def rolesExact : Prop :=
  ∀ (s : FvdepCore.Package.Statement.Shape) (o : ProfileOp),
    (s.xs.length = 1 ∨ s.xs.length = 2) →
      (s.as.length = 1 ∨ s.as.length = 2) →
      FvdepCore.Index.Rules.roles s o = rolesS s.xs s.y s.as s.b o

/-- U10 S1 `buildTotal`: the statements are built exactly when P7's arity clauses hold. -/
def buildTotal : Prop :=
  ∀ (o : ProfileOp) (spec : Name) (mt st : Expr),
    (build o spec mt st).isSome = true ↔ ∃ xs y as b, ArityOk mt st xs y as b

end FvdepLedger.Rows.PackageStatementClaims

namespace FvdepLedger.Rows.StatusesClaims

open Lean FvdepCore.Index.Registry FvdepCore.Index.Rules FvdepCore.Index.Statuses
open FvdepAudit.Index.Rules.Spec FvdepAudit.Index.Statuses.Spec

/-- U10 R3: a profile entry's proof registry name = its module's string components (`compsS`,
written apart) with the first replaced by `FvdepProofs` (a preview's: `FvdepProofs`, `Preview`),
then `proofs` — the registry I2's obligation rule reads per area. -/
def profileProofsNameExact : Prop :=
  ∀ (pre : Bool) (M : Name) (r : String) (cs : List String),
    FvdepAudit.Package.Grammar.Spec.compsS M = some (r :: cs) →
      FvdepAudit.Package.Grammar.Spec.compsS (profileProofsName pre M) =
        some ((if pre then ["FvdepProofs", "Preview"] else ["FvdepProofs"]) ++ cs ++ ["proofs"])

/-- U4 C4 + U10 I1: the file path of a module of string components = those components (`compsS`,
written apart) joined by `/` + `.lean`. -/
def modulePathPlain : Prop :=
  ∀ (m : Name) (cs : List String),
    FvdepAudit.Package.Grammar.Spec.compsS m = some cs →
      modulePath m = "/".intercalate cs ++ ".lean"

/-- U4 C5 + C9 + C8 `StatusExact`: after `validate` accepted the lists, `statuses` returns exactly
the entries' statuses written apart (`StatusesSpec`: per entry in `modules` order, each obligation's
status + axioms, the compat edge, C9's warnings in order); with no such statuses (a counted theorem
without an observed axiom list) it refuses. -/
def statusesExact : Prop :=
  ∀ (F : Facts) (ax : List (Name × List Name)) (l : Lists) (_h : validate F l = none)
    (rs : List (Entry × EntryStatus)), statuses F ax l = .ok rs ↔ StatusesSpec F ax l rs

/-- U10 I2: `profileStatuses` returns exactly every profile entry's claim statuses written apart
(`ProfileStatusesSpec`: the published list, then the previews; per operation its claims in R2's
statement order judged by C5's obligation rule under the area's proof registry, C9's `claim`
warnings in that order, then a mapped compat theorem's `ignored`); with no such statuses (a claim's
theorem without an observed axiom list) it refuses — the theorem + profile the refusal names = a
tested diagnostic (Decisions U4 C-registry's C9 ruling). -/
def profileStatusesExact : Prop :=
  ∀ (F : Facts) (ax : List (Name × List Name)) (l : Lists)
    (ps : List (ProfileEntry × Bool × ProfileStatus)),
    profileStatuses F ax l = .ok ps ↔ ProfileStatusesSpec F ax l ps

/-- U4 C4 + U10 I1: `closureFilesIn F libs M` holds exactly the closure modules' over `libs`
(canonical path, observed bytes). -/
def closureFilesInExact : Prop :=
  ∀ (F : Facts) (libs : List Name) (M : Name) (p : String) (b : ByteArray),
    (p, b) ∈ closureFilesIn F libs M ↔
      ∃ m,
        ImportReachIn F libs M m ∧ modulePath m = p ∧ ∃ x, modFacts? F m = some x ∧ x.file = some b

/-- U4 C4 + U10 I1: `closureFilesIn`'s paths are distinct when every closure module is plain. -/
def closureFilesInDistinct : Prop :=
  ∀ (F : Facts) (libs : List Name) (M : Name) (_h : ∀ m, ImportReachIn F libs M m → PlainModule m),
    ((closureFilesIn F libs M).map fun x => x.1).Nodup

/-- U4 C4: `closureFiles F M` holds exactly the closure modules' (canonical path, observed
bytes). -/
def closureFilesExact : Prop :=
  ∀ (F : Facts) (M : Name) (p : String) (b : ByteArray),
    (p, b) ∈ closureFiles F M ↔
      ∃ m, ImportReach F M m ∧ modulePath m = p ∧ ∃ x, modFacts? F m = some x ∧ x.file = some b

/-- U4 C4: `closureFiles`' paths are distinct when every closure module is plain (the frame's path
premise, `FrameDomain`). -/
def closureFilesDistinct : Prop :=
  ∀ (F : Facts) (M : Name) (_h : ∀ m, ImportReach F M m → PlainModule m),
    ((closureFiles F M).map fun x => x.1).Nodup

end FvdepLedger.Rows.StatusesClaims

namespace FvdepLedger.Rows.AssembleClaims

open Lean FvdepCore.Json FvdepCore.Index.Registry FvdepCore.Index.Rules FvdepCore.Index.Statuses
open FvdepCore.Index.Assemble FvdepAudit.Index.Assemble.Spec

/-- U4 C4 + C6 + C9 + C8 `AssembleExact`: after `validate` accepted the lists, `assemble` returns
exactly the index value + warnings written apart (`AssembleSpec`: the entries' statuses, the
operations = those entries strictly ascending in C6's (id, version) order with their digests `h` of
the H3 `fvdep/entry/1` frame, notices + removed records in registry order, the trimmed toolchain,
C9's warnings in `modules` order, then U10 I2's profile warnings; schema 2's `profiles` rows: U10
I3's `ProfileRowV`, their names spelled by `nameText` = `nameTextPlain`'s join); with no such
statuses it refuses. -/
def assembleExact : Prop :=
  ∀ (F : Facts) (ax : List (Name × List Name)) (l : Lists) (raw : String) (h : ByteArray → String)
    (_h : validate F l = none) (v : Value) (ws : List Warning),
    assemble F ax l raw h = .ok (v, ws) ↔ AssembleSpec F ax l raw h v ws

/-- U11 close: after `validate` accepted the lists, the value `assemble` returns holds every
object's keys in ascending order (J1's member order: the premise of the index decode claims, on the
value `fvdep index` decodes). -/
def assembleKeysAscend : Prop :=
  ∀ (F : Facts) (ax : List (Name × List Name)) (l : Lists) (raw : String) (h : ByteArray → String)
    (_h : validate F l = none) (v : Value) (ws : List Warning),
    assemble F ax l raw h = .ok (v, ws) → FvdepAudit.Json.Spec.keysAscend v = true

end FvdepLedger.Rows.AssembleClaims

namespace FvdepLedger.Rows.HistoryClaims

open FvdepCore.Index FvdepCore.Index.History FvdepAudit.Index.History.Spec

/-- U4 C7 + C9 + C8 `HistoryExact`: `history` returns exactly the violations written apart, in C9's
order — the parents' divergence, then HEAD's lines, then each parent's (per baseline: its operations
in index order, ≤ 1 line each by C9's check order with C7's first-removal witness rule, then its
profile rows (U10 I5 + U11 B5: keyed by (area, id, version) across schemas 1 + 2, a changed digest,
a vanished row, a removal without a toolchain change or the first removal's witness), then its
removed records' + notices' extension), then (U11 B5, when some baseline decodes) each working-tree
removed record no decoded baseline lists or holds; an undecodable index = its one line). -/
def historyExact : Prop :=
  ∀ (work : Except String (Option IndexFile)) (head : Baseline) (parents : List Baseline),
    history work head parents = HistorySpec work head parents

end FvdepLedger.Rows.HistoryClaims

namespace FvdepLedger.Rows.SandboxClaims

open FvdepCore.Sandbox FvdepAudit.Sandbox.Spec

/-- R1: bwrap (as `bwrapRead` models its argument reading) reads `bwrapArgs s` as exactly `ops s`,
then the helper + the step's argv verbatim. -/
def argsRead : Prop := ∀ (s : Spec), bwrapRead (bwrapArgs s) = some (ops s, helper :: s.argv)

/-- R1: a step's operations open with the isolation — every namespace unshared (no network), no
user namespace inside, death with the parent, a new session, every capability dropped. -/
def isolationFirst : Prop :=
  ∀ (s : Spec),
    ∃ rest : List Op,
      ops s =
        [.unshareAll, .unshareUser, .disableUserns, .dieWithParent, .newSession, .capDropAll] ++
          rest

/-- R1 (f): the storage the sandbox keeps writable = the two sized tmpfs, at `/fvdep/work` + `/tmp`.
-/
def writableExact : Prop :=
  ∀ (s : Spec),
    (ops s).filter writableStorage =
      [.sizedTmpfs s.workBytes "/fvdep/work", .sizedTmpfs s.tmpBytes "/tmp"]

/-- R1 (c): the environment operations = clear, then exactly the spec's variables in order. -/
def envExact : Prop :=
  ∀ (s : Spec), (ops s).filter isEnv = .clearenv :: s.env.map fun e => .setenv e.1 e.2

/-- R1 (f): the operations end with `/` + `/dev` remounted read-only, the cwd + the status
descriptor; no remount before them. -/
def remountLast : Prop :=
  ∀ (s : Spec),
    ∃ pre,
      ops s = pre ++ [.remountRo "/", .remountRo "/dev", .chdir "/fvdep/src", .jsonStatusFd 3] ∧
        ∀ o ∈ pre, ∀ d, o ≠ .remountRo d

/-- R1 (e): every destination an operation names lies in the layout. -/
def destInLayout : Prop := ∀ (s : Spec), ∀ o ∈ ops s, ∀ d, dest? o = some d → d ∈ layout

/-- R6: the outcome precedence: one exit-code line → exited; two or more → protocol; none → timedOut
when killed, else setupFailed with bwrap's first stderr line. -/
def outcomeExact : Prop :=
  ∀ (lines : List StatusLine) (killed : Bool) (e : String),
    (∀ n, classify lines killed e = .exited n ↔ lines.filterMap exitCodeOf = [n]) ∧
      (classify lines killed e = .protocol ↔ 2 ≤ (lines.filterMap exitCodeOf).length) ∧
      (classify lines killed e = .timedOut ↔ lines.filterMap exitCodeOf = [] ∧ killed = true) ∧
      ∀ d,
        classify lines killed e = .setupFailed d ↔
          lines.filterMap exitCodeOf = [] ∧ killed = false ∧ d = e

/-- U5 T3 + U7 part B L1: the limits check passes exactly on usable effective bounds. -/
def limitsCheck : Prop := ∀ (l : Limits), l.check = none ↔ LimitsValid l

/-- U8 C10: bwrap (as `bwrapRead` models it) reads `adapterArgs s` as exactly `adapterOps s`, then
the helper + its arguments verbatim. -/
def adapterArgsRead : Prop :=
  ∀ (s : AdapterSpec), bwrapRead (adapterArgs s) = some (adapterOps s, helper :: s.argv)

/-- U8 C10: the adapter step's operations open with R1's isolation — every namespace unshared (no
network), no user namespace inside, death with the parent, a new session, every capability dropped.
-/
def adapterIsolation : Prop :=
  ∀ (s : AdapterSpec),
    ∃ rest : List Op,
      adapterOps s =
        [.unshareAll, .unshareUser, .disableUserns, .dieWithParent, .newSession, .capDropAll] ++
          rest

/-- U8 C10: the adapter step's host binds, in order, all read-only: `/usr`, each `PATH` directory at
its own path, the project at its own path, the staged requests at `/fvdep/in/requests`, the step
helper's directory at `/fvdep/step`. -/
def adapterBinds : Prop :=
  ∀ (s : AdapterSpec),
    (adapterOps s).filter isRoBind =
      [.roBind "/usr" "/usr"] ++ s.pathDirs.map (fun d => .roBind d d) ++
        [.roBind s.project s.project, .roBind s.requests "/fvdep/in/requests",
          .roBind s.step "/fvdep/step"]

/-- U8 C10: the adapter step's writable storage = the two sized tmpfs, at `/fvdep/work` + `/tmp`.
-/
def adapterWritable : Prop :=
  ∀ (s : AdapterSpec),
    (adapterOps s).filter writableStorage =
      [.sizedTmpfs s.workBytes "/fvdep/work", .sizedTmpfs s.tmpBytes "/tmp"]

/-- U8 C10: the adapter step's environment = cleared, then `PATH` = the bound directories + `HOME`
= `/tmp`. -/
def adapterEnvExact : Prop :=
  ∀ (s : AdapterSpec),
    (adapterOps s).filter isEnv =
      [.clearenv, .setenv "PATH" (String.intercalate ":" s.pathDirs), .setenv "HOME" "/tmp"]

/-- U8 C10: the adapter step's operations end with `/` + `/dev` read-only, the cwd = the project,
the status descriptor; no remount before them. -/
def adapterFinish : Prop :=
  ∀ (s : AdapterSpec),
    ∃ pre,
      adapterOps s = pre ++ [.remountRo "/", .remountRo "/dev", .chdir s.project, .jsonStatusFd 3] ∧
        ∀ o ∈ pre, ∀ d, o ≠ .remountRo d

/-- U8 C10: both tmpfs mounts precede every host-path bind but `/usr`'s. -/
def adapterTmpfsFirst : Prop :=
  ∀ (s : AdapterSpec),
    ∃ pre post,
      adapterOps s = pre ++ post ∧
        .sizedTmpfs s.workBytes "/fvdep/work" ∈ pre ∧
        .sizedTmpfs s.tmpBytes "/tmp" ∈ pre ∧
        ∀ o ∈ pre, ∀ a b, o = .roBind a b → a = "/usr" ∧ b = "/usr"

end FvdepLedger.Rows.SandboxClaims

namespace FvdepLedger.Rows.BuildClaims

open FvdepCore.Build FvdepAudit.Build.Spec

/-- K2: a planned order is a valid build order of the closure (each reached module once, a node,
after all its imports). -/
def planValid : Prop :=
  ∀ (nodes : List Node) (roots order : List String) (_h : plan nodes roots = .ok order),
    ValidOrder nodes roots order

/-- K2: a duplicate refusal names a module two nodes share. -/
def planDuplicate : Prop :=
  ∀ (nodes : List Node) (roots : List String) (n : String)
    (_h : plan nodes roots = .error (.duplicate n)), 2 ≤ (nodes.map (·.name)).count n

/-- K2: a missing refusal names a reached module no node provides + a reached module importing it
(none: a root). -/
def planMissing : Prop :=
  ∀ (nodes : List Node) (roots : List String) (a : Option String) (t : String)
    (_h : plan nodes roots = .error (.missing a t)),
    Reach nodes roots t ∧
      t ∉ nodes.map (·.name) ∧
      (∀ x, a = some x → Reach nodes roots x ∧ Imports nodes x t) ∧ (a = none → t ∈ roots)

/-- K2: a stuck refusal names reached modules, nonempty, each importing another of them. -/
def planStuck : Prop :=
  ∀ (nodes : List Node) (roots ms : List String) (_h : plan nodes roots = .error (.stuck ms)),
    ms ≠ [] ∧ ∀ m ∈ ms, Reach nodes roots m ∧ ∃ i, Imports nodes m i ∧ i ∈ ms

/-- K2: a missing or stuck refusal ⇒ no valid build order exists. -/
def planRefuses : Prop :=
  ∀ (nodes : List Node) (roots : List String) (r : Refusal) (_h : plan nodes roots = .error r)
    (_hr : ∀ n, r ≠ .duplicate n), ¬∃ order, ValidOrder nodes roots order

end FvdepLedger.Rows.BuildClaims

namespace FvdepLedger.Rows.BuildClaims

open FvdepCore.Build FvdepAudit.Build.Spec

/-- K1: within the JSON profile's bounds, distinct key inputs have distinct preimages (keys collide
only through SHA-256). -/
def preimageInjective : Prop :=
  ∀ (a b : KeyInput) (_ha : Bounded a) (_hb : Bounded b) (_h : preimage a = preimage b), a = b

end FvdepLedger.Rows.BuildClaims

namespace FvdepLedger.Rows.BuildClaims

open FvdepCore.Build FvdepAudit.Build.Spec

/-- K5: eviction takes, from the unpinned entries in (used, key) order, the shortest prefix bringing
the charged total to the target or under it — all when none does. -/
def evictExact : Prop :=
  ∀ (entries : List Entry) (target : Nat),
    ∃ cands : List Entry,
      cands.Perm (entries.filter (!·.pinned)) ∧
        cands.Pairwise LruBefore ∧
        ∃ n,
          evictPlan entries target = (cands.take n).map (·.key) ∧
            (n = cands.length ∨ charged entries - charged (cands.take n) ≤ target) ∧
            ∀ j < n, target < charged entries - charged (cands.take j)

/-- K6: `validate` accepts exactly the valid entries. -/
def validateExact : Prop :=
  ∀ (h : ByteArray → String) (dir : String) (m : Manifest) (files : List FileRec),
    validate h dir m files = true ↔ EntryValid h dir m files

end FvdepLedger.Rows.BuildClaims

namespace FvdepLedger.Rows.PhaseClaims

open FvdepCore.Phase FvdepCore.Sandbox FvdepAudit.Phase.Spec

/-- P5: a step passes exactly when bwrap reports exit 0, the frame is complete + records the child
exiting 0, + no size cap was hit. -/
def verdictPass : Prop :=
  ∀ (s : Step) (r : StepResult),
    stepVerdict s r = .pass ↔
      r.outcome = Outcome.exited 0 ∧ r.frame = Frame.ok (Child.exited 0) true ∧ r.exhausted = false

/-- P5: a step fails on its input exactly when bwrap + the frame agree that its child exited with
code `c`, no size cap was hit, + `c` ≠ 0 (Lean refusing the input; never a library root) or `c` = 0
with an incomplete artifact family. -/
def verdictFailed : Prop :=
  ∀ (s : Step) (r : StepResult),
    (∃ reason, stepVerdict s r = .failed reason) ↔
      ∃ c complete,
        r.outcome = Outcome.exited c ∧
          r.frame = Frame.ok (Child.exited c) complete ∧
          r.exhausted = false ∧ ((c ≠ 0 ∧ s ≠ .libraryRoots) ∨ (c = 0 ∧ complete = false))

/-- P8: the driver executes exactly the steps up to + including the first that does not pass, in
order, + returns it with its verdict; every step passing ⇒ all run + none. -/
def driveTrace : Prop :=
  ∀ (answer : Step → StepResult),
    ∀ (steps acc : List Step),
      ((∀ s ∈ steps, stepVerdict s (answer s) = .pass) →
          (drive (record answer) steps).run acc = (none, acc ++ steps)) ∧
        ∀ pre s post,
          steps = pre ++ s :: post →
            (∀ p ∈ pre, stepVerdict p (answer p) = .pass) →
            stepVerdict s (answer s) ≠ .pass →
            (drive (record answer) steps).run acc =
              (some (s, stepVerdict s (answer s)), acc ++ pre ++ [s])

/-- K2 + P5: an import is the consumer's own refusal (`absent`) exactly when it names no listed
module, no phase-1 module, no toolchain module + no module the library holds a source for (claim
at U5-D3). -/
def importAbsent : Prop :=
  ∀ (listed built : List String) (present : String → Bool) (m : String),
    importClass listed built present m = .absent ↔
      m ∉ listed ∧ m ∉ built ∧ FvdepCore.Build.toolchainModule m = false ∧ present m = false

/-- K2 + P5: an import reads the library exactly when it names no listed, phase-1 or toolchain
module + the library holds its source (claim at U5-D3). -/
def importLibrary : Prop :=
  ∀ (listed built : List String) (present : String → Bool) (m : String),
    importClass listed built present m = .library ↔
      m ∉ listed ∧ m ∉ built ∧ FvdepCore.Build.toolchainModule m = false ∧ present m = true

/-- S1: the snapshot reads a component exactly when it is the module's file, a regular file within
the per-file cap + the remaining total, under the smaller of the two caps (claim at U5-D3). -/
def snapReads : Prop :=
  ∀ (l : SourceLimits) (used : Nat) (leaf : Bool) (o : Opened) (cap : Nat),
    snapDecide l used leaf o = .read cap ↔
      leaf = true ∧
        ∃ size,
          o = .file .regular size ∧
            size ≤ l.fileBytes ∧
            used + size ≤ l.totalBytes ∧ cap = min l.fileBytes (l.totalBytes - used)

/-- S1: the snapshot descends exactly into a directory on the way (claim at U5-D3). -/
def snapDescends : Prop :=
  ∀ (l : SourceLimits) (used : Nat) (leaf : Bool) (o : Opened),
    snapDecide l used leaf o = .descend ↔ leaf = false ∧ ∃ size, o = .file .directory size

/-- S1: a leaf read is accepted exactly when it stayed within its cap (claim at U5-D3). -/
def snapReadAccepts : Prop :=
  ∀ (l : SourceLimits) (used cap n total : Nat),
    snapRead l used cap n = .ok total ↔ n ≤ cap ∧ total = used + n

/-- S1: the names pass exactly when every listed name is dot-separated U3 T3 components + none is
listed twice (claim at U5-D3). -/
def snapNamesNone : Prop :=
  ∀ (ms : List String),
    snapNames ms = none ↔
      (∀ m ∈ ms, ((m.splitOn ".").all fun c => FvdepCore.Manifest.isComponent c.toList) = true) ∧
        ms.Nodup

/-- P5 + P8: phase 1's observation = `ok e1` exactly when its driver passed every step, `failed r`
exactly when the stopping step failed with `r`, the stopping step's infrastructure otherwise. -/
def observe1Exact : Prop :=
  ∀ (o : Option (Step × Verdict)) (e1 : String),
    (observe1 o e1 = .phase1 (.ok e1) ↔ o = none) ∧
      (∀ r, observe1 o e1 = .phase1 (.failed r) ↔ ∃ s, o = some (s, .failed r)) ∧
      ∀ (c : FvdepCore.Evidence.Infra) (d : String) (s : Step),
        o = some (s, .infra c d) → observe1 o e1 = .infra c d

/-- P5 + P8 for phase 2, bound to the e1 it was built on. -/
def observe2Exact : Prop :=
  ∀ (o : Option (Step × Verdict)) (e1 e2 : String),
    (observe2 e1 o e2 = .phase2 e1 (.ok e2) ↔ o = none) ∧
      (∀ r, observe2 e1 o e2 = .phase2 e1 (.failed r) ↔ ∃ s, o = some (s, .failed r)) ∧
      ∀ (c : FvdepCore.Evidence.Infra) (d : String) (s : Step),
        o = some (s, .infra c d) → observe2 e1 o e2 = .infra c d

/-- P6: phase 2 runs on `e1` exactly when phase 1 observed `ok e1` (`check` hands `handoff`'s
result to phase 2, whose observations name it: `observe2Exact`). -/
def handoffExact : Prop :=
  ∀ (o : FvdepCore.Evidence.Obs) (e1 : String), handoff o = some e1 ↔ o = .phase1 (.ok e1)

/-- P8: the driver never stops on a passing step (the outcome `observe1` + `observe2` read). -/
def driveStopsNotPass : Prop :=
  ∀ (answer : Step → StepResult) (steps acc : List Step) (s : Step) (v : Verdict) (t : List Step),
    (drive (record answer) steps).run acc = (some (s, v), t) → v ≠ .pass

/-- P1: the deadline window = each compile in K2's order, then the roots check, then the export. -/
def stepsPlan : Prop :=
  ∀ (order : List String), steps order = order.map Step.compile ++ [.consumerRoots, .exportStep]

/-- P2: a module's artifact family — `.olean`, `.ilean`, `.c`, + under a `module` header
`.olean.server`, `.olean.private`, `.ir`, `.ir.sig`. -/
def familyExact : Prop :=
  ∀ (isModule : Bool) (m f : String),
    f ∈ family isModule m ↔
      f = stem m ++ ".olean" ∨
        isModule = true ∧
          (f = stem m ++ ".olean.server" ∨
            f = stem m ++ ".olean.private" ∨ f = stem m ++ ".ir" ∨ f = stem m ++ ".ir.sig") ∨
        f = stem m ++ ".ilean" ∨ f = stem m ++ ".c"

/-- S2 → H3: distinct module names without `/` frame distinct paths. -/
def sourceFilesDistinct : Prop :=
  ∀ (ms : List (String × ByteArray)),
    (ms.map (·.1)).Nodup → (∀ m ∈ ms, '/' ∉ m.1.toList) → ((sourceFiles ms).map (·.1)).Nodup

/-- K2: an import is this phase's own module exactly when listed (first match). -/
def importListed : Prop :=
  ∀ (listed built : List String) (present : String → Bool) (m : String),
    importClass listed built present m = .listed ↔ m ∈ listed

/-- K2: an import is phase 1's module exactly when not listed + built. -/
def importBuilt : Prop :=
  ∀ (listed built : List String) (present : String → Bool) (m : String),
    importClass listed built present m = .built ↔ m ∉ listed ∧ m ∈ built

/-- K2: an import is the toolchain's exactly when neither listed nor built + a toolchain module. -/
def importToolchain : Prop :=
  ∀ (listed built : List String) (present : String → Bool) (m : String),
    importClass listed built present m = .toolchain ↔
      m ∉ listed ∧ m ∉ built ∧ FvdepCore.Build.toolchainModule m = true

/-- S1: a leaf read past its cap (the cap `snapReads` supplies) is refused by the cap that bound it:
the remaining total when smaller, the per-file cap when smaller. -/
def snapReadRefuses : Prop :=
  ∀ (l : SourceLimits) (used n : Nat),
    min l.fileBytes (l.totalBytes - used) < n →
      (l.totalBytes - used < l.fileBytes →
          snapRead l used (min l.fileBytes (l.totalBytes - used)) n =
            .error (.grewTotal l.totalBytes)) ∧
        (l.fileBytes < l.totalBytes - used →
          snapRead l used (min l.fileBytes (l.totalBytes - used)) n =
            .error (.grewFile l.fileBytes)) ∧
        (l.fileBytes = l.totalBytes - used →
          snapRead l used (min l.fileBytes (l.totalBytes - used)) n =
              .error (.grewFile l.fileBytes) ∨
            snapRead l used (min l.fileBytes (l.totalBytes - used)) n =
              .error (.grewTotal l.totalBytes))

/-- S1: a refused name list names an actual offender: a listed name, `notModuleName` only for a name
outside the grammar, `listedTwice` only for a name listed at least twice. -/
def snapNamesSome : Prop :=
  ∀ (ms : List String) (m : String) (r : Refusal),
    snapNames ms = some (m, r) →
      m ∈ ms ∧
        (r = .notModuleName ∧
            ((m.splitOn ".").all fun c => FvdepCore.Manifest.isComponent c.toList) = false ∨
          r = .listedTwice ∧ 2 ≤ ms.count m)

/-- P2: a family lists each artifact once (the frame check compares its length). -/
def familyNodup : Prop := ∀ (isModule : Bool) (m : String), (family isModule m).Nodup

/-- S2 → H3: the framed source files = each module's `A/B.lean` path with exactly its bytes. -/
def sourceFilesExact : Prop :=
  ∀ (ms : List (String × ByteArray)) (p : String) (b : ByteArray),
    (p, b) ∈ sourceFiles ms ↔ ∃ m, (m, b) ∈ ms ∧ p = stem m ++ ".lean"

/-- P1: phase 1's plan = its library roots check, then the window; phase 2's = the window alone. -/
def phasePlanFirst : Prop :=
  ∀ (order : List String),
    phasePlan 1 order = .libraryRoots :: steps order ∧ phasePlan 2 order = steps order

/-- T2 + P1 + S2: a module's path stem = its dot-separated components joined by `/` (`A.B` →
`A/B`), for components without a dot. -/
def stemComponents : Prop :=
  ∀ (cs : List String), (∀ c ∈ cs, '.' ∉ c.toList) → stem (".".intercalate cs) = "/".intercalate cs

/-- S2: distinct module names without `/` have distinct path stems (U3 T3's names have none). -/
def stemInjective : Prop :=
  ∀ (a b : String) (_ha : '/' ∉ a.toList) (_hb : '/' ∉ b.toList) (_h : stem a = stem b), a = b

/-- T2 + P1: a module's compile argv = the contract's template — `lean --json -j 4 -R /fvdep/src`,
`-D <name>=<value>` per recipe option (`consumer/1`: none, Lean's defaults; `library/1`: the
library's `libraryOptions`), the three outputs under `/fvdep/work/out`, the source as `./A/B.lean`
last (never read as an option). -/
def compileArgvExact : Prop :=
  ∀ (rel fp m : String),
    compileArgv (FvdepCore.Build.consumer rel fp) m =
        ["lean", "--json", "-j", "4", "-R", "/fvdep/src", "-o",
          "/fvdep/work/out/" ++ stem m ++ ".olean", "-i", "/fvdep/work/out/" ++ stem m ++ ".ilean",
          "-c", "/fvdep/work/out/" ++ stem m ++ ".c", "./" ++ stem m ++ ".lean"] ∧
      compileArgv (FvdepCore.Build.library rel fp) m =
        ["lean", "--json", "-j", "4", "-R", "/fvdep/src"] ++
          FvdepCore.Build.libraryOptions.flatMap (fun o => ["-D", o.1 ++ "=" ++ o.2]) ++
          ["-o", "/fvdep/work/out/" ++ stem m ++ ".olean", "-i",
            "/fvdep/work/out/" ++ stem m ++ ".ilean", "-c", "/fvdep/work/out/" ++ stem m ++ ".c",
            "./" ++ stem m ++ ".lean"]

/-- T2: `consumer/1`'s every field (the record each key + P record carries: Lean's default options,
4 threads, the search path `/fvdep/lib:/fvdep/prior` = the library view, then the check's consumer
modules built so far), `library/1` = it with the library's options, + each recipe's step environment
(`stepEnv`: the compile environment + that `LEAN_PATH`). -/
def recipesExact : Prop :=
  ∀ (rel fp : String),
    FvdepCore.Build.consumer rel fp =
        { id := "consumer/1"
          release := rel
          fingerprint := fp
          argv := ["lean"]
          leanPath := ["/fvdep/lib", "/fvdep/prior"]
          env :=
            [("PATH", "/fvdep/sysroot/bin:/usr/bin"), ("HOME", "/fvdep/work"), ("TMPDIR", "/tmp"),
              ("LC_ALL", "C")]
          options := []
          threads := 4 } ∧
      FvdepCore.Build.library rel fp =
        { FvdepCore.Build.consumer rel fp with
          id := "library/1"
          options := FvdepCore.Build.libraryOptions.map fun o => o.1 ++ "=" ++ o.2 } ∧
      FvdepCore.Build.stepEnv (FvdepCore.Build.consumer rel fp) =
        [("PATH", "/fvdep/sysroot/bin:/usr/bin"), ("HOME", "/fvdep/work"), ("TMPDIR", "/tmp"),
          ("LC_ALL", "C"), ("LEAN_PATH", "/fvdep/lib:/fvdep/prior")] ∧
      FvdepCore.Build.stepEnv (FvdepCore.Build.library rel fp) =
        [("PATH", "/fvdep/sysroot/bin:/usr/bin"), ("HOME", "/fvdep/work"), ("TMPDIR", "/tmp"),
          ("LC_ALL", "C"), ("LEAN_PATH", "/fvdep/lib:/fvdep/prior")]

end FvdepLedger.Rows.PhaseClaims

namespace FvdepLedger.Rows.StepClaims

open FvdepCore.Step FvdepCore.Phase FvdepCore.Hash FvdepCore.Json FvdepAudit.Step.Spec
  FvdepAudit.Hash.Spec

/-- R8: the supervisor reads back exactly the status + the files the helper framed (files in path
order), when the status fits J's profile, the frame lies in H2's domain + every file path is
safe. -/
def frameRead : Prop :=
  ∀ (s : Status) (files : List (String × ByteArray)) (_hs : StatusFits s)
    (_hdom : FrameDomain Tag.step.spelling (("", print s.toJson) :: files))
    (_hsafe : ∀ f ∈ files, safePath f.1 = true), read (frameOf s files) = some ⟨s, byPath files⟩

/-- R8: the supervisor accepts only the helper's frames: whatever `read` accepts lies in
`frameRead`'s domain + is `frameOf` of the status + files it returns (a status entry in another
JSON spelling of the same value is refused); with `frameRead`, `read` accepts exactly them. -/
def frameExact : Prop :=
  ∀ (b : ByteArray) (o : Output) (_h : read b = some o),
    StatusFits o.status ∧
      FrameDomain Tag.step.spelling (("", print o.status.toJson) :: o.files) ∧
      (∀ f ∈ o.files, safePath f.1 = true) ∧ frameOf o.status o.files = b

/-- R8 `--args`: the helper reads back exactly the words the supervisor staged, in order, when
each fits J's string bound (64 KiB). -/
def argsRead : Prop :=
  ∀ (ws : List String) (_h : ∀ w ∈ ws, w.utf8ByteSize ≤ FvdepAudit.Json.Spec.maxStringBytes),
    readArgs (argsText ws) = some ws

end FvdepLedger.Rows.StepClaims

namespace FvdepLedger.Rows.ExportClaims

open FvdepCore.Json FvdepCore.Export FvdepAudit.Export.Spec FvdepAudit.Protocol.Spec

/-- X1–X4 + X6: `read` accepts exactly the exports whose run over X1's lines (line 1 the header,
then records against X2's tables from `initial`) stays in the profile, + returns the final tables'
declarations in line order. -/
def readAccepts : Prop :=
  ∀ (githash version : String) (b : ByteArray) (ds : List Decl),
    read githash version b = .ok ds ↔
      ∃ t, Run githash version 1 initial (linesSpec b.data.toList) (.ok t) ∧ ds = t.decls.toList

/-- U7 X6: `readTables` returns exactly the final tables of a run that stays in the profile (the
judge reads their `rawExprs` + `rawDecls`). -/
def readTablesAccepts : Prop :=
  ∀ (githash version : String) (b : ByteArray) (t : Tables),
    readTables githash version b = .ok t ↔
      Run githash version 1 initial (linesSpec b.data.toList) (.ok t)

/-- X5 + X6: `read` refuses at line `k` with class `c` exactly when line `k` is the run's first
violation, of class `c` (the reason text = tested presentation). -/
def readFirst : Prop :=
  ∀ (githash version : String) (b : ByteArray) (k : Nat) (c : Class),
    (∃ why, read githash version b = .error ⟨k, c, why⟩) ↔
      Run githash version 1 initial (linesSpec b.data.toList) (.error (k, c))

end FvdepLedger.Rows.ExportClaims

namespace FvdepLedger.Rows.JudgeClaims

open FvdepCore.Export FvdepCore.Judge FvdepAudit.Judge.Spec

/-- U7 X7: on two exports the reader accepts, `eqExpr` within its budget decides the pair's meaning
(U4's alpha-equivalence of the denoted expressions: `.equal` ⇒ equivalent, `.differ` ⇒ not) + keeps
a sound memo sound. -/
def eqExprExact : Prop :=
  ∀ (githash version : String) (b1 b2 : ByteArray) (t1 t2 : Tables) (i j fuel : Nat)
    (seen : Std.HashSet Pair) (r : Cmp × Nat × Std.HashSet Pair),
    readTables githash version b1 = .ok t1 →
      readTables githash version b2 = .ok t2 →
      (∀ p, seen.contains p = true → PairEq t1 t2 p) →
      eqExpr t1 i t2 j fuel seen = r →
      (r.1 = .equal → PairEq t1 t2 (.expr i j) ∧ ∀ p, r.2.2.contains p = true → PairEq t1 t2 p) ∧
        (r.1 = .differ → ¬PairEq t1 t2 (.expr i j))

/-- U7 X7: on two exports the reader accepts, `declEq` within its budget decides two constants'
field-by-field equality (`EntryEq`: names one name, expressions alpha-equivalent, every other field
exactly) + keeps a sound memo sound. -/
def declEqExact : Prop :=
  ∀ (githash version : String) (b1 b2 : ByteArray) (t1 t2 : Tables) (e e' : Entry) (fuel : Nat)
    (seen : Std.HashSet Pair) (r : Cmp × Nat × Std.HashSet Pair),
    readTables githash version b1 = .ok t1 →
      readTables githash version b2 = .ok t2 →
      (∀ p, seen.contains p = true → PairEq t1 t2 p) →
      declEq t1 e t2 e' fuel seen = r →
      (r.1 = .equal → EntryEq t1 t2 e e' ∧ ∀ p, r.2.2.contains p = true → PairEq t1 t2 p) ∧
        (r.1 = .differ → ¬EntryEq t1 t2 e e')

end FvdepLedger.Rows.JudgeClaims

namespace FvdepLedger.Rows.StatementClaims

open FvdepCore.Export FvdepCore.Judge FvdepAudit.Judge.Spec FvdepAudit.Judge.Statement.Spec

/-- U7 X6 + X8: on an export the reader accepts, the name index finds exactly the constant of a
name. -/
def viewLookup : Prop :=
  ∀ (githash version : String) (b : ByteArray) (t : Tables) (n : Lean.Name) (e : Entry),
    readTables githash version b = .ok t → ((viewOf t).byName[n]? = some e ↔ Named t n e)

/-- U7 S1–S4 + Part B B7: on two exports the reader accepts, a sound memo in: `statement` reports
infrastructure exactly without the trusted data (part A: the target type; part B: the kind's roots
in e1); `.matched` ⇒ the template holds (the memo out sound); when it holds, the step fails only by
exhausting its budget; part B: a present root of another form = the mismatch at every fuel. -/
def statementExact : Prop :=
  ∀ (githash version : String) (b1 b2 : ByteArray) (t1 t2 : Tables) (r : Request) (fuel : Nat)
    (seen : Std.HashSet Pair) (o : Outcome × Nat × Std.HashSet Pair),
    readTables githash version b1 = .ok t1 →
      readTables githash version b2 = .ok t2 →
      (∀ p, seen.contains p = true → PairEq t1 t2 p) →
      statement (viewOf t1) (viewOf t2) r fuel seen = o →
      ((∃ c, o.1 = .infra c) ↔ ¬Trusted t1 r) ∧
        (o.1 = .matched → Holds t1 t2 r ∧ ∀ p, o.2.2.contains p = true → PairEq t1 t2 p) ∧
        (Holds t1 t2 r → o.1 = .matched ∨ o.1 = .exhausted) ∧
        (r.kind ≠ .eq → Trusted t1 r → (¬∃ T, Target t1 r T) → ∃ c, o.1 = .mismatch c)

/-- U7 S0: the challenge key's statement digest hashes exactly the template's bytes (its
separation = the hash's collision resistance over them, never premised). -/
def statementDigestExact : Prop :=
  ∀ (h : ByteArray → String) (x : Template), statementDigest h x = h (templateBytes x)

/-- U7 S0: on names within J's string bound, the template's canonical bytes determine the request
(shape, names, ABI shape, kind, a compat's target). -/
def templateInjective : Prop :=
  ∀ (x y : Template),
    (∀ s ∈ x.abi.toList ++ [x.impl, x.spec, x.proof] ++ x.target.toList, s.utf8ByteSize ≤ 65536) →
      (∀ s ∈ y.abi.toList ++ [y.impl, y.spec, y.proof] ++ y.target.toList, s.utf8ByteSize ≤ 65536) →
      templateBytes x = templateBytes y → x = y

/-- U7 S0: the template bytes = the canonical J text of six members — `abi` (the ABI shape
constant, or null), `form` = the kind's tag (`fvdep/statement/1` = part A's equation,
`fvdep/statement/prop/1` = an obligation, `fvdep/statement/compat/1` = a compat), `impl`, `proof`,
`shape` (`fn` | `abi`), `spec` — + `target` when given (a compat's target `<id>@<version>`), over
the names as written. -/
def templateLayout : Prop :=
  ∀ (x : Template),
    templateBytes x =
      FvdepCore.Json.print
        (.obj
          ([("abi", x.abi.elim .null .str),
              ("form",
                .str
                  (if x.kind = .eq then "fvdep/statement/1"
                  else
                    if x.kind = .prop then "fvdep/statement/prop/1"
                    else "fvdep/statement/compat/1")),
              ("impl", .str x.impl), ("proof", .str x.proof),
              ("shape", .str (if x.shape = .fn then "fn" else "abi")), ("spec", .str x.spec)] ++
            x.target.toList.map fun t => ("target", .str t)))

/-- U7 X7 + S4: `statement` reports `exhausted` only with no work unit left. -/
def statementStop : Prop :=
  ∀ (v1 v2 : View) (r : Request) (fuel : Nat) (seen : Std.HashSet Pair)
    (o : Outcome × Nat × Std.HashSet Pair),
    statement v1 v2 r fuel seen = o → o.1 = .exhausted → o.2.1 = 0

/-- U7 X10: whatever the exports + the memo, `statement` under `statementWork` units (one + the
pairs every pair of the two tables' records can add) never reports `exhausted`. -/
def statementSufficient : Prop :=
  ∀ (v1 v2 : View) (r : Request) (fuel : Nat) (seen : Std.HashSet Pair),
    FvdepDev.Work.statementWork v1 v2 ≤ fuel → (statement v1 v2 r fuel seen).1 ≠ .exhausted

end FvdepLedger.Rows.StatementClaims

namespace FvdepLedger.Rows.GraphClaims

open FvdepCore.Export FvdepCore.Judge FvdepAudit.Judge.Spec FvdepAudit.Judge.Statement.Spec
  FvdepAudit.Judge.Graph.Spec

/-- U7 G1–G6: on two exports the reader accepts, a sound memo in: `graph` matches ⇒ e1's closure
of G1's roots is declared in e2 field for field, reaches no opaque outside the reviewed list, the
proof's closure in e2 is declared + the axioms returned = exactly the reached ones, once each (the
memo out sound); infrastructure ⇒ e1 lacks a reached name; when all three hold, the step fails only
by exhausting its budget. -/
def graphExact : Prop :=
  ∀ (githash version : String) (b1 b2 : ByteArray) (t1 t2 : Tables) (r : Request)
    (opaques : List Lean.Name) (fuel : Nat) (seen : Std.HashSet Pair)
    (o : Outcome × List Lean.Name × Nat × Std.HashSet Pair),
    readTables githash version b1 = .ok t1 →
      readTables githash version b2 = .ok t2 →
      (∀ p, seen.contains p = true → PairEq t1 t2 p) →
      graph (viewOf t1) (viewOf t2) r opaques fuel seen = o →
      (o.1 = .matched →
          GraphHolds t1 t2 r ∧
            OpaqueHolds t1 r opaques ∧
            ProofHolds t2 r ∧
            (∀ c, c ∈ o.2.1 ↔ ReachedAxiom t2 r c) ∧
            o.2.1.Nodup ∧ ∀ p, o.2.2.2.contains p = true → PairEq t1 t2 p) ∧
        (∀ d, o.1 = .infra d → ∃ c, Reach t1 (graphRoots r) c ∧ ∀ e, ¬Named t1 c e) ∧
        (GraphHolds t1 t2 r →
          OpaqueHolds t1 r opaques → ProofHolds t2 r → o.1 = .matched ∨ o.1 = .exhausted)

/-- U7 A2: an axiom's text is an allowlisted string exactly when its structured name is one of the
standard three (no other name renders as one: NanoDa #37 flattens names). -/
def axiomTextExact : Prop :=
  ∀ (n : Lean.Name),
    axiomText n ∈ ["propext", "Classical.choice", "Quot.sound"] ↔ n ∈ FvdepCore.Index.Statuses.std

/-- U7 X7 + G3 + G6: `graph` reports `exhausted` only with no work unit left. -/
def graphStop : Prop :=
  ∀ (v1 v2 : View) (r : Request) (opaques : List Lean.Name) (fuel : Nat) (seen : Std.HashSet Pair)
    (o : Outcome × List Lean.Name × Nat × Std.HashSet Pair),
    graph v1 v2 r opaques fuel seen = o → o.1 = .exhausted → o.2.2.1 = 0

/-- U7 X10: whatever the exports + the memo, `graph` under `graphWork` units (the roots, each
constant's pairs + uses, the tables' pairs, each expression's scan) never reports `exhausted`. -/
def graphSufficient : Prop :=
  ∀ (v1 v2 : View) (r : Request) (opaques : List Lean.Name) (fuel : Nat) (seen : Std.HashSet Pair),
    FvdepDev.Work.graphWork v1 v2 r ≤ fuel → (graph v1 v2 r opaques fuel seen).1 ≠ .exhausted

/-- U7 X10: under `runWork` units, `statement` from an empty memo, then `graph` from the fuel + memo
it leaves (the judge's run), never report `exhausted`. -/
def runSufficient : Prop :=
  ∀ (v1 v2 : View) (r : Request) (opaques : List Lean.Name) (fuel : Nat),
    FvdepDev.Work.runWork v1 v2 r ≤ fuel →
      (statement v1 v2 r fuel {}).1 ≠ .exhausted ∧
        ∀ (f : Nat) (memo : Std.HashSet Pair),
          statement v1 v2 r fuel {} = (.matched, f, memo) →
            (graph v1 v2 r opaques f memo).1 ≠ .exhausted

/-- U7 G3: on two exports the reader accepts, a sound memo in: when every reached constant e1
declares agrees with e2 field for field and a reached name is missing in e1, `graph` reports
infrastructure or `exhausted` — a trusted-side fault is never the solution's mismatch. -/
def graphInfra : Prop :=
  ∀ (githash version : String) (b1 b2 : ByteArray) (t1 t2 : Tables) (r : Request)
    (opaques : List Lean.Name) (fuel : Nat) (seen : Std.HashSet Pair)
    (o : Outcome × List Lean.Name × Nat × Std.HashSet Pair),
    readTables githash version b1 = .ok t1 →
      readTables githash version b2 = .ok t2 →
      (∀ p, seen.contains p = true → PairEq t1 t2 p) →
      graph (viewOf t1) (viewOf t2) r opaques fuel seen = o →
      (∀ c,
        Reach t1 (graphRoots r) c →
          ∀ e1, Named t1 c e1 → ∃ e2, Named t2 c e2 ∧ EntryEq t1 t2 e1 e2) →
      (∃ c, Reach t1 (graphRoots r) c ∧ ∀ e, ¬Named t1 c e) →
      (∃ d, o.1 = .infra d) ∨ o.1 = .exhausted

end FvdepLedger.Rows.GraphClaims

namespace FvdepLedger.Rows.KernelClaims

open FvdepCore.Evidence FvdepCore.Phase FvdepCore.Sandbox FvdepCore.Judge
  FvdepAudit.Judge.Kernel.Spec

/-- U7 K2: the status of one kernel step = the table, whatever its two measures — accept exactly on
a clean exit whose code + whole streams are the kernel's accept, reject + decline on theirs,
infrastructure exactly on `IsInfra`, a timeout exactly at the deadline (crash = every other
outcome). -/
def kernelStatusExact : Prop :=
  ∀ (k : Kernel) (r : KernelRun) (ms kib : Nat),
    let s := (kernelStatus k r.deadline (observationOf k r ms kib)).shape
    (s = .accept ↔ ∃ c, Exited r c ∧ r.whole = true ∧ Accepts k c r.stdout r.stderr) ∧
      (s = .reject ↔ ∃ c, Exited r c ∧ Rejects k c r.stdout r.stderr) ∧
      (s = .decline ↔ ∃ c, Exited r c ∧ Declines k c r.stderr) ∧
      (∀ code, s = .infra code ↔ IsInfra r code) ∧
      ∀ t, s = .timeout t ↔ r.outcome = .timedOut ∧ t = r.deadline

/-- U7 K2 `attemptExact`: under kernel `k`'s rules, what the package answers for an attempt over any
observation = `kernelStatus` of it, which reads neither measure (K5's hit hands back a recorded
observation with both zeroed: the recorded answer). -/
def attemptExact : Prop :=
  ∀ (k : Kernel) (inv : FvaRecheck.Invocation) (sha : String)
    (pins : List (String × String × String)) (deadline : Nat) (o : FvaRecheck.Observation),
    inv.kernel.rules = rulesOf k →
      attemptResult deadline (FvaRecheck.toAttempt inv sha pins (.ok o)) =
          some (kernelStatus k deadline o) ∧
        ∀ (ms : Nat) (records : ByteArray),
          kernelStatus k deadline
              { o with
                wallMs := ms, statusRecords := records } =
            kernelStatus k deadline o

/-- U7 K2: the package's classifier meets the package's own specification of it. -/
def classifierExact : Prop :=
  ∀ (re : FvaRecheck.Search) (rules : List FvaRecheck.Rule) (o : FvaRecheck.Obs),
    FvaRecheck.Classify re rules o (FvaRecheck.classifyWhy re rules o).1

/-- U7 K2: a rule matches exactly when its exit code + every test hold. -/
def ruleExact : Prop :=
  ∀ (re : FvaRecheck.Search) (o : FvaRecheck.Obs) (n : Nat) (r : FvaRecheck.Rule),
    r.matches re o n = true ↔ r.Matches re o n

/-- U7 K1 + K3 `requestExact`: one request = the export at its frozen digest, every kernel selected
in U2's order; each kernel described with K2's rules, its arguments + config rendered over the
package's guest paths = K1's command + K3's bytes, its executable under K4's pin (D3's stub:
under its own digest); every selected kernel must accept (`Policy.fvdep`), nothing is answered from
a canary cache, one kernel runs at a time. -/
def requestExact : Prop :=
  ∀ (p : VProfile) (sys work e2 digest : String) (stubs : List (Kernel × String × String))
    (bin : String) (k : Kernel),
    let q := request p sys work e2 digest stubs
    q.exportFile = some ⟨e2, digest⟩ ∧
      q.selected = kernels.map kernelId ∧
      q.policy = .fvdep ∧
      q.canaries = none ∧
      q.profile.proofJobs = 1 ∧
      q.mode = .full ∧
      q.profile.kernels.map (·.id) = q.selected ∧
      ∃ x ∈ q.profile.kernels,
        x.id = kernelId k ∧
          x.rules = rulesOf k ∧
          bin :: x.argv.map (FvaRecheck.render e2Path nanodaPath) =
            kernelArgvAt bin (p.kernel k).threads k ∧
          (x.config.map fun c => (FvaRecheck.render e2Path nanodaPath c).toUTF8) =
            (if k = .nanoda then some (nanodaConfig p.allowlist p.nanoda.threads) else none) ∧
          x.pins = [(x.exe, (x.pins.head?.map (·.2)).getD "")] ∧
          (stubs.lookup k = none →
            x.pins = [(.sysroot ("bin/" ++ kernelBin k), (p.kernel k).sha256)]) ∧
          ∀ path sha, stubs.lookup k = some (path, sha) → x.pins = [(.absolute path, sha)]

/-- U7 K4: the pins hold exactly when T1's fingerprint is the profile's + every kernel binary hashed
(a stub's `none` skipped) has the profile's SHA-256. -/
def pinCheckExact : Prop :=
  ∀ (p : VProfile) (f : String) (d : Kernel → Option String),
    pinCheck p f d = none ↔
      f = p.fingerprint ∧ ∀ k ∈ kernels, ∀ h, d k = some h → h = (p.kernel k).sha256

/-- U7 V2: the challenge profile U2 judges by (E1) = `verification`'s id + exactly the standard
three axioms (A2's allowlisted strings). -/
def profileBridge : Prop :=
  verification.evidence = ⟨"fvdep/verification/6", ["propext", "Classical.choice", "Quot.sound"]⟩

end FvdepLedger.Rows.KernelClaims

namespace FvdepLedger.Rows.JudgeReuseClaims

open FvdepCore.Judge FvdepAudit.Judge.Reuse.Spec

/-- U7 part B K5: a lookup = the first recordable answer (the spec's `recordableS`: a completed
status) the run events gave under that key. -/
def reuseExact : Prop :=
  ∀ (es : List (ReuseKey × Answer)) (k : ReuseKey),
    (Memo.ofEvents es).lookup k = (es.find? fun e => e.1 == k && recordableS e.2.1).map (·.2)

/-- U7 part B K5 `recordStep`: one more run event = that event recorded into the earlier ones' memo
(the live memo, recorded miss by miss, = the trace's). -/
def recordStep : Prop :=
  ∀ (es : List (ReuseKey × Answer)) (e : ReuseKey × Answer),
    Memo.ofEvents (es ++ [e]) = (Memo.ofEvents es).record e.1 e.2

/-- U7 part B K5b `keptLocal`: one file answers one key — a file kept for another invocation, kernel
or e2 never answers. -/
def keptLocal : Prop :=
  ∀ (k k' : ReuseKey) (b : ByteArray) (o o' : FvaRecheck.Observation),
    keptRead k b = some o → keptRead k' b = some o' → k = k'

/-- U7 part B K5b `keptAccepts`: a file's answer = an observation K2's table accepts for that key's
kernel under its deadline. -/
def keptAccepts : Prop :=
  ∀ (k : ReuseKey) (b : ByteArray) (o : FvaRecheck.Observation),
    keptRead k b = some o → kernelStatus k.kernel k.invocation.limits.deadline o = .status .accept

/-- U7 part B K5b `keptWritten`: a file is written for an accept alone, + answers its key. -/
def keptWritten : Prop :=
  ∀ (k : ReuseKey) (o : FvaRecheck.Observation) (b : ByteArray),
    keptWrite k o = some b →
      kernelStatus k.kernel k.invocation.limits.deadline o = .status .accept ∧
        ∃ o', keptRead k b = some o'

end FvdepLedger.Rows.JudgeReuseClaims

namespace FvdepLedger.Rows.JudgePlanClaims

open FvdepCore.Evidence FvdepCore.Export FvdepCore.Judge FvdepAudit.Judge.Spec
  FvdepAudit.Judge.Statement.Spec FvdepAudit.Judge.Graph.Spec

/-- U7 J1: the kernel phase is reached only on two read + parsed exports whose statement, graph +
proof closure hold, every reached axiom allowlisted; the stages then observed exactly the
statement, the graph + the axioms, the axiom names being exactly the reached axioms' texts. -/
def stagesSound : Prop :=
  ∀ (p : VProfile) (githash version : String) (r : Request) (d1 d2 : Digest) (e1 e2 : Read),
    (stages p githash version r d1 d2 e1 e2).kernels = true →
      ∃ b1 b2 t1 t2 names,
        e1 = .ok b1 ∧
          e2 = .ok b2 ∧
          readTables githash version b1 = .ok t1 ∧
          readTables githash version b2 = .ok t2 ∧
          Holds t1 t2 r ∧
          GraphHolds t1 t2 r ∧
          OpaqueHolds t1 r p.opaques ∧
          ProofHolds t2 r ∧
          (stages p githash version r d1 d2 e1 e2).obs =
            [.statement d1 d2 true, .graph d1 d2 true, .axioms d2 names] ∧
          (∀ a, a ∈ names ↔ ∃ c, ReachedAxiom t2 r c ∧ axiomText c = a) ∧
          (∀ a ∈ names, a ∈ p.allowlist) ∧ ∀ c, ReachedAxiom t2 r c → axiomText c ∈ p.allowlist

/-- U7 J1: on two parsed exports whose statement, graph + proof closure hold with every reached
axiom allowlisted, the kernel phase is reached unless S ran out of W, or S matched + G ran out of
the units S left. -/
def stagesComplete : Prop :=
  ∀ (p : VProfile) (githash version : String) (r : Request) (d1 d2 : Digest) (b1 b2 : ByteArray)
    (t1 t2 : Tables),
    readTables githash version b1 = .ok t1 →
      readTables githash version b2 = .ok t2 →
      Holds t1 t2 r →
      GraphHolds t1 t2 r →
      OpaqueHolds t1 r p.opaques →
      ProofHolds t2 r →
      (∀ c, ReachedAxiom t2 r c → axiomText c ∈ p.allowlist) →
      (stages p githash version r d1 d2 (.ok b1) (.ok b2)).kernels = true ∨
        (statement (viewOf t1) (viewOf t2) r p.work {}).1 = .exhausted ∨
        ∃ fuel memo,
          statement (viewOf t1) (viewOf t2) r p.work {} = (.matched, fuel, memo) ∧
            (graph (viewOf t1) (viewOf t2) r p.opaques fuel memo).1 = .exhausted

end FvdepLedger.Rows.JudgePlanClaims

namespace FvdepLedger.Rows.LibraryClaims

open FvdepCore.Json FvdepCore.Library FvdepCore.Project FvdepAudit.Library.Spec

/-- P3 + U8 Q1: the project choice, its refusal typed = the table: `--project` decides alone, else
the nearest candidate whose manifest is not absent (a regular file, a link, a special file or an
`lstat` fault), else none. -/
def selectProjectExact : Prop := ∀ (s : Seen) (c : Choice), selectProject s = c ↔ ProjectSpec s c

/-- L6 before a fetch: a published pin is served; an unpublished pin is fetched; no project fetches
the head. -/
def startExact : Prop :=
  ∀ (pin : Option String) (published : Bool) (s : Start),
    start pin published = s ↔ StartSpec pin published s

/-- L6 after a pin fetch: its tree, or a refusal on any failure (a pin never falls back). -/
def pinExact : Prop :=
  ∀ (pin : String) (f : Fetch) (v : Verdict), verdict (afterPin pin f) = v ↔ PinSpec pin f v

/-- L6 after a head fetch: its tree; a transport failure serves the last fetched head with a
notice (no record or a damaged one refuses); every other failure refuses. -/
def headSelectExact : Prop :=
  ∀ (s : HeadState) (f : Fetch) (v : Verdict), verdict (afterHead s f) = v ↔ HeadSpec s f v

/-- L6 + U8 Q5: a pin fetch's refusal = `Fetch failed` with the failure's reason. -/
def pinRefusalExact : Prop :=
  ∀ (pin : String) (f : Fetch) (r : Refusal), afterPin pin f = .refuse r ↔ PinRefused f r

/-- L6 + U8 Q5: a head fetch's refusal: a transport failure with no head record = `never`, with a
damaged record = that store fault; any other failure = `Fetch failed` with its reason. -/
def headRefusalExact : Prop :=
  ∀ (s : HeadState) (f : Fetch) (r : Refusal), afterHead s f = .refuse r ↔ HeadRefused s f r

/-- L1: the key = `h` of exactly the anchored spelling's UTF-8 bytes, and unequal spellings have
unequal bytes: a shared key on unequal sources = a collision of `h` (SHA-256 in IO) on two named
inputs; no injectivity premise (SHA-256 is not injective). -/
def sourceKeyExact : Prop :=
  ∀ (h : ByteArray → String) (s t : String),
    sourceKey h s = h s.toUTF8 ∧ (s ≠ t → s.toUTF8 ≠ t.toUTF8)

/-- L7: the served tree passes exactly when its trimmed `lean-toolchain` equals fvdep's. -/
def toolchainExact : Prop :=
  ∀ (commit theirs ours : String),
    toolchainRefusal commit theirs ours = none ↔ FvdepCore.Index.Assemble.trimText theirs = ours

/-- L5: `headOf` reads back exactly the well-formed records' `head.json` bytes. -/
def headExact : Prop := ∀ (b : ByteArray) (h : Head), headOf b = some h ↔ HeadWF h ∧ b = headBytes h

/-- L4: `planTree` accepts exactly the listings the policy allows; its plan = their blobs in
listing order. -/
def planTreeExact : Prop :=
  ∀ (caps : Caps) (es : List TreeEntry) (bs : List Blob),
    planTree caps es = .ok bs ↔ Policy caps es ∧ bs = blobsOf es

/-- L4: `parseTree` accepts exactly the NUL-terminated `ls-tree -z -l` layouts of well-formed
entries + returns them in order. -/
def treeExact : Prop :=
  ∀ (b : ByteArray) (es : List TreeEntry),
    parseTree b = some es ↔ b.data.toList = listing es ∧ ∀ e ∈ es, EntryWF e

/-- L4: `parseBatch` accepts exactly the `cat-file --batch -Z` replies to the planned blobs +
returns their contents in plan order. -/
def batchExact : Prop :=
  ∀ (plan : List Blob) (b : ByteArray) (cs : List ByteArray),
    parseBatch plan b = some cs ↔
      cs.length = plan.length ∧
        (∀ p ∈ plan.zip cs, p.2.size = p.1.size) ∧ b.data.toList = batchLayout plan cs

/-- U11 F1: `feedEntry` accepts exactly the one regular blob record at `lifecycle-v1.json` whose
listed size is within the cap, + returns its path, object id + size (`FeedBlob`, written apart). -/
def feedEntryExact : Prop :=
  ∀ (commit : String) (cap : Nat) (es : List TreeEntry) (b : Blob),
    feedEntry commit cap es = .ok b ↔ FeedBlob cap es b

end FvdepLedger.Rows.LibraryClaims

namespace FvdepLedger.Rows.WireClaims

open FvdepCore.Protocol FvdepCore.Oracle FvdepAudit.Oracle.Wire.Spec Fvdep.Semver.Version.V1_0_0

/-- W4: a request line reads as `xs` exactly when `xs` has the argument types `ts` + the line is
`xs`'s W1 layout. -/
def argsExact : Prop :=
  ∀ (ts : List Ty) (s : String) (xs : List Val),
    Wire.decodeArgs ts s = some xs ↔ xs.map Val.ty = ts ∧ s = argsLayout xs

/-- W4: `encodeArgs` writes W1's layout. -/
def encodeArgsLayout : Prop := ∀ (xs : List Val), Wire.encodeArgs xs = argsLayout xs

/-- W4: a result line reads as `r` exactly when the result type admits `r` + the line is `r`'s W2
layout. -/
def resultExact : Prop :=
  ∀ (rt : RTy) (s : String) (r : Reply),
    Wire.parseResult rt s = some r ↔ Typed rt r ∧ s = resultLayout r

/-- W4: `printResult` writes W2's layout of `ok v`. -/
def printResultLayout : Prop := ∀ (v : Val), Wire.printResult v = resultLayout (.ok v)

/-- W4: `printNone` writes W2's `err`. -/
def printNoneLayout : Prop := Wire.printNone = resultLayout .err

/-- W4 `nativeExact`: `List UInt8` (`ofVal v = some x` exactly when `v = toVal x`). -/
def nativeBytes : Prop :=
  ∀ (v : Val) (x : List UInt8),
    (Wire.Native.ofVal v : Option (List UInt8)) = some x ↔ v = Wire.Native.toVal x

/-- W4 `nativeExact`: `ByteArray`. -/
def nativeByteArray : Prop :=
  ∀ (v : Val) (x : ByteArray),
    (Wire.Native.ofVal v : Option ByteArray) = some x ↔ v = Wire.Native.toVal x

/-- W4 `nativeExact`: `List Char`. -/
def nativeText : Prop :=
  ∀ (v : Val) (x : List Char),
    (Wire.Native.ofVal v : Option (List Char)) = some x ↔ v = Wire.Native.toVal x

/-- W4 `nativeExact`: `List UInt16`. -/
def nativeUtf16 : Prop :=
  ∀ (v : Val) (x : List UInt16),
    (Wire.Native.ofVal v : Option (List UInt16)) = some x ↔ v = Wire.Native.toVal x

/-- W4 `nativeExact`: `Nat`. -/
def nativeNat : Prop :=
  ∀ (v : Val) (x : Nat), (Wire.Native.ofVal v : Option Nat) = some x ↔ v = Wire.Native.toVal x

/-- W4 `nativeExact`: `Int`. -/
def nativeInt : Prop :=
  ∀ (v : Val) (x : Int), (Wire.Native.ofVal v : Option Int) = some x ↔ v = Wire.Native.toVal x

/-- W4 `nativeExact`: `Ordering`. -/
def nativeOrdering : Prop :=
  ∀ (v : Val) (x : Ordering),
    (Wire.Native.ofVal v : Option Ordering) = some x ↔ v = Wire.Native.toVal x

/-- W4 `nativeExact`: `Version`. -/
def nativeVersion : Prop :=
  ∀ (v : Val) (x : Version),
    (Wire.Native.ofVal v : Option Version) = some x ↔ v = Wire.Native.toVal x

/-- W4 `nativeExact`: each served representation's values carry its protocol type. -/
def nativeTys : Prop :=
  (∀ x : List UInt8, (Wire.Native.toVal x).ty = Wire.Native.ty (List UInt8)) ∧
    (∀ x : ByteArray, (Wire.Native.toVal x).ty = Wire.Native.ty ByteArray) ∧
    (∀ x : List Char, (Wire.Native.toVal x).ty = Wire.Native.ty (List Char)) ∧
    (∀ x : List UInt16, (Wire.Native.toVal x).ty = Wire.Native.ty (List UInt16)) ∧
    (∀ x : Nat, (Wire.Native.toVal x).ty = Wire.Native.ty Nat) ∧
    (∀ x : Int, (Wire.Native.toVal x).ty = Wire.Native.ty Int) ∧
    (∀ x : Ordering, (Wire.Native.toVal x).ty = Wire.Native.ty Ordering) ∧
    ∀ x : Version, (Wire.Native.toVal x).ty = Wire.Native.ty Version

/-- W3 + W4 `nativeValues`: each representation's value is its protocol value (bytes, characters +
code units in order, the number, the ordering, the version itself). -/
def nativeValues : Prop :=
  (∀ x : List UInt8, Wire.Native.toVal x = Val.bytes x) ∧
    (∀ x : ByteArray, Wire.Native.toVal x = Val.bytes x.data.toList) ∧
    (∀ x : List Char, Wire.Native.toVal x = Val.text x) ∧
    (∀ x : List UInt16, Wire.Native.toVal x = Val.utf16 x) ∧
    (∀ x : Nat, Wire.Native.toVal x = Val.nat x) ∧
    (∀ x : Int, Wire.Native.toVal x = Val.int x) ∧
    (∀ x : Ordering, Wire.Native.toVal x = Val.ordering x) ∧
    ∀ x : Version, Wire.Native.toVal x = Val.version x

end FvdepLedger.Rows.WireClaims

namespace FvdepLedger.Rows.ServeClaims

open FvdepCore.Protocol FvdepCore.Oracle FvdepAudit.Oracle.Wire.Spec

/-- W5 `answer`: on a line that is the W1 layout of values of `f`'s argument types, `answer f` =
`f`'s served call on those values (`malformed` where it gives none); on any other line,
`malformed`. -/
def answerExact : Prop :=
  ∀ {F : Type} [Wire.Serve F] (f : F) (line : String),
    (∀ xs : List Val,
        xs.map Val.ty = Wire.Serve.args F →
          line = argsLayout xs → Wire.answer f line = (Wire.Serve.call f xs).getD "malformed") ∧
      ((∀ xs : List Val, ¬(xs.map Val.ty = Wire.Serve.args F ∧ line = argsLayout xs)) →
        Wire.answer f line = "malformed")

/-- W5 `resultServe`: no argument types, its answer's result type; applied to no value = its line,
to any value = none. -/
def serveResult : Prop :=
  ∀ {β : Type} [Wire.Answer β] (b : β) (vs : List Val) (s : String),
    Wire.Serve.args β = [] ∧
      Wire.Serve.rty β = Wire.Answer.rty β ∧
      (Wire.Serve.call b vs = some s ↔ vs = [] ∧ s = Wire.Answer.line b)

/-- W5 `argServe`, its argument's conversions exact: its argument's type before the rest's;
applied to `v :: vs` = `f x` applied to `vs` exactly when `v` is `x`'s value; to no value = none. -/
def serveArg : Prop :=
  ∀ {α β : Type} [Wire.Native α] [Wire.Serve β],
    (∀ (v : Val) (x : α), Wire.Native.ofVal v = some x ↔ v = Wire.Native.toVal x) →
      ∀ (f : α → β) (v : Val) (vs : List Val) (s : String),
        Wire.Serve.args (α → β) = Wire.Native.ty α :: Wire.Serve.args β ∧
          Wire.Serve.rty (α → β) = Wire.Serve.rty β ∧
          Wire.Serve.call f [] = none ∧
          (Wire.Serve.call f (v :: vs) = some s ↔
            ∃ x, v = Wire.Native.toVal x ∧ Wire.Serve.call (f x) vs = some s)

/-- W2 + W5 `plainAnswer`: its type = `.plain` of its representation's; its line = W2's layout of
`ok` its value. -/
def answerPlain : Prop :=
  ∀ {β : Type} [Wire.Native β] (b : β),
    Wire.Answer.rty β = .plain (Wire.Native.ty β) ∧
      Wire.Answer.line b = resultLayout (.ok (Wire.Native.toVal b))

/-- W2 + W5 `optionAnswer`: its type = `.option` of its representation's; `some b`'s line = W2's
layout of `ok` its value, `none`'s = W2's `err`. -/
def answerOption : Prop :=
  ∀ {β : Type} [Wire.Native β] (b : β),
    Wire.Answer.rty (Option β) = .option (Wire.Native.ty β) ∧
      Wire.Answer.line (some b) = resultLayout (.ok (Wire.Native.toVal b)) ∧
      Wire.Answer.line (none : Option β) = resultLayout .err

end FvdepLedger.Rows.ServeClaims

namespace FvdepLedger.Rows.SampleClaims

open FvdepCore.Protocol FvdepCore.Oracle FvdepAudit.Oracle.Wire.Spec

/-- U10 C6 `oneArg`: a unary model's input = its one value. -/
def argsOne : Prop :=
  ∀ {α : Type} [Wire.Native α] (x : α), Sample.Args.vals x = [Wire.Native.toVal x]

/-- U10 C6 `pairArgs`: a binary model's input = its pair's two components, in order. -/
def argsPair : Prop :=
  ∀ {α β : Type} [Wire.Native α] [Wire.Native β] (x : α × β),
    Sample.Args.vals x = [Wire.Native.toVal x.1, Wire.Native.toVal x.2]

/-- U10 C6 `emit`: the canonical decimal of the sample count + LF, then per input of `xs ++ ws`
in order its W1 arguments line + LF + the served call's line (`malformed` where it gives none) +
LF. -/
def emitExact : Prop :=
  ∀ {X F : Type} [Sample.Args X] [Wire.Serve F] (f : F) (xs ws : List X),
    Sample.emit f xs ws =
      String.ofList (dec xs.length) ++ "\n" ++
        String.join
          ((xs ++ ws).map fun x =>
            argsLayout (Sample.Args.vals x) ++ "\n" ++
              (Wire.Serve.call f (Sample.Args.vals x)).getD "malformed" ++
              "\n")

end FvdepLedger.Rows.SampleClaims

namespace FvdepLedger.Rows.SampleReadClaims

open FvdepCore.Protocol FvdepCore.Oracle FvdepAudit.Oracle.Spec FvdepAudit.Oracle.SampleRead.Spec

/-- U10 C6 `sampleReadExact`: the reader returns `rs` exactly when the bytes frame the count line
of some s ∈ 1–4,096 + the s + w records' lines (each record's values of the argument types, its
reply one the result type admits), every line LF-free. -/
def sampleReadExact : Prop :=
  ∀ (sig : Sig) (w : Nat) (b : ByteArray) (rs : List (List Val × Reply)),
    SampleRead.read sig w b = .ok rs ↔
      ∃ s : Nat,
        1 ≤ s ∧
          s ≤ 4096 ∧
          rs.length = s + w ∧
          (∀ r ∈ rs, RecordOk sig r) ∧
          b.data.toList = framed (outLines s rs) ∧ ∀ l ∈ outLines s rs, 0x0A ∉ l

/-- U10 C6 `emissionRead`: a model serving each of 1–4,096 samples + each witness with an admitted
reply → the reader returns from its emission's bytes exactly those inputs' values + replies, the
samples then the witnesses. -/
def emissionRead : Prop :=
  ∀ {X F : Type} [Sample.Args X] [Wire.Serve F] (op : String) (f : F) (xs ws : List X)
    (r : X → Reply),
    1 ≤ xs.length →
      xs.length ≤ 4096 →
      (∀ x ∈ xs ++ ws, Serves f x (r x)) →
      SampleRead.read ⟨op, Wire.Serve.args F, Wire.Serve.rty F⟩ ws.length
          (Sample.emit f xs ws).toUTF8 =
        .ok ((xs ++ ws).map fun x => (Sample.Args.vals x, r x))

/-- U10 C6 `modelServed`: over lawful representations a model of each served shape (one argument or
a pair's two, a plain or an optional result) serves every input with its own value's reply. -/
def modelServed : Prop :=
  ∀ {α β γ : Type} [Wire.Native α] [Wire.Native β] [Wire.Native γ],
    Lawful α →
      Lawful β →
      Lawful γ →
      (∀ (f : α → γ) (x : α), Serves f x (.ok (Wire.Native.toVal (f x)))) ∧
        (∀ (f : α → Option γ) (x : α), Serves f x (optReply (f x))) ∧
        (∀ (f : α → β → γ) (p : α × β), Serves f p (.ok (Wire.Native.toVal (f p.1 p.2)))) ∧
        ∀ (f : α → β → Option γ) (p : α × β), Serves f p (optReply (f p.1 p.2))

/-- U10 C6 `servedLawful`: every served representation is lawful. -/
def servedLawful : Prop :=
  Lawful (List UInt8) ∧
    Lawful ByteArray ∧
    Lawful (List Char) ∧
    Lawful (List UInt16) ∧
    Lawful Nat ∧ Lawful Int ∧ Lawful Ordering ∧ Lawful Fvdep.Semver.Version.V1_0_0.Version

end FvdepLedger.Rows.SampleReadClaims

namespace FvdepLedger.Rows.OracleClaims

open FvdepCore.Protocol FvdepCore.Oracle FvdepAudit.Oracle.Spec FvdepAudit.Oracle.Wire.Spec

/-- V5 `trace`: the merge returns `out` exactly when the step's bytes frame LF-free lines that
`Merged` pairs with the requests (a refused request's `invalid` reply where it stands; a valid one's
admitted reply whose W2 line is the next line; one line per valid request). -/
def trace : Prop :=
  ∀ (rt : RTy) (reqs : List Req) (b : ByteArray) (out : List Reply),
    merge rt reqs b = .ok out ↔
      ∃ ls : List (List UInt8),
        b.data.toList = framed ls ∧ (∀ l ∈ ls, 0x0A ∉ l) ∧ Merged rt reqs ls out

/-- V5 `wireLink`: the typed arguments `encodeArgs` writes read back in order; an admitted reply's
result line parses back to it. -/
def wireLink : Prop :=
  (∀ xs : List Val, Wire.decodeArgs (xs.map Val.ty) (Wire.encodeArgs xs) = some xs) ∧
    ∀ (rt : RTy) (r : Reply), Typed rt r → Wire.parseResult rt (Wire.resultLine r) = some r

end FvdepLedger.Rows.OracleClaims

namespace FvdepLedger.Rows.PartsClaims

open FvdepCore FvdepCore.Protocol FvdepCore.Oracle FvdepAudit.Oracle.Parts.Spec

/-- U10 C4: the dispatch decides a line naming the first listed signature `s` of its name (index
`k`) as `decodeRequest s` decides it, at `k`; a line naming no listed signature is refused as
`decodeRequest` refuses it under any signature of another name. -/
def dispatchExact : Prop :=
  ∀ (sigs : List Sig) (l : ByteArray),
    (∀ (k : Nat) (s : Sig),
        FirstOp sigs k s →
          Names l s.op → decodeAmong sigs l = (decodeRequest s l).map fun x => (k, x)) ∧
      ∀ s : Sig,
        (∀ t ∈ sigs, ¬Names l t.op) →
          ¬Names l s.op → decodeAmong sigs l = (decodeRequest s l).map fun x => (0, x)

/-- U10 C4: over one signature, the dispatch = `decodeRequest` (its reasons included), at index
0. -/
def dispatchSingle : Prop :=
  ∀ (sig : Sig) (l : ByteArray), decodeAmong [sig] l = (decodeRequest sig l).map fun x => (0, x)

/-- U10 C4: once each partition holds one reply per request of it, the merge = the replies
`Interleaved` places: one per request, a refused request's `invalid` reply where it stands, each
partition's replies at its requests' positions in order. -/
def interleaveExact : Prop :=
  ∀ (ss : List Slot) (qs : List (List Reply)) (out : List Reply),
    (∀ k, (qs[k]?.getD []).length = ss.count (.valid k)) →
      (interleave ss qs = out ↔ Interleaved ss qs out)

end FvdepLedger.Rows.PartsClaims

namespace FvdepLedger.Rows.ResolveClaims

open Lean FvdepCore FvdepCore.Ids FvdepCore.Index FvdepCore.Index.Registry FvdepCore.Index.Rules
open FvdepCore.Index.Assemble FvdepCore.Oracle FvdepAudit.Oracle.Resolve.Spec

/-- E1: an operation target = exactly the printed `<id>@<x.y.z>` (U2 I4's canonical reference). -/
def targetOp : Prop :=
  ∀ (s : String) (m : ModuleId) (v : EntryVersion),
    Target.parse s = some (.op m v) ↔ toString (⟨m, some v⟩ : ModuleRef) = s

/-- E1: a row the stage returns is the target's operation of `index.json`. -/
def rowListed : Prop :=
  ∀ (i : IndexFile) (m : ModuleId) (v : EntryVersion) (o : Operation),
    rowOf i m v = some o → Listed i m v o

/-- E1: no row exactly when `index.json` lists no operation with the target's id + version. -/
def rowAbsent : Prop :=
  ∀ (i : IndexFile) (m : ModuleId) (v : EntryVersion), rowOf i m v = none ↔ ∀ o, ¬Listed i m v o

/-- E2: the stage finds no failure exactly when the snapshot is coherent for the row: every module
of the entry module's C4 closure discovered with its source, `index.json`'s toolchain = the tree's
trimmed, the row's digest = `h` of C4's entry frame over that closure. -/
def coherenceExact : Prop :=
  ∀ (h : ByteArray → String) (tc : String) (i : IndexFile) (o : Operation) (M : Name)
    (srcs : List Src), coherence h tc i o M srcs = none ↔ Coherent h tc i o M srcs

/-- E5: the countdown = the spec's expanded size against the budget: the budget left, or `none` past
it. -/
def withinExact : Prop :=
  ∀ (k : Nat) (e : Expr) (env : List Expr),
    within k e env = if size e env ≤ k then some (k - size e env) else none

/-- E3 + E5: the entry stage yields `spec` exactly when `<M>.entry` is a definition with a value
within the budget that C2 reads (no read-through facts) as a record naming the target's id + version
+ `S.<fn>`, `S` in `M`'s closure. -/
def entryExact : Prop :=
  ∀ (budget : Nat) (m : ModuleId) (v : EntryVersion) (mods : List Name) (ds : List Export.Decl)
    (spec : Name), entrySpec budget m v mods ds = .ok spec ↔ EntryOk budget m v mods ds spec

/-- E5: the entry stage's budget refusal exactly when `<M>.entry` is a definition with a value whose
expanded size passes the budget. -/
def entryBudget : Prop :=
  ∀ (budget : Nat) (m : ModuleId) (v : EntryVersion) (mods : List Name) (ds : List Export.Decl),
    entrySpec budget m v mods ds = .error .budget ↔ EntryOver budget m v ds

/-- E4: the signature stage yields `sig` exactly when the spec is a definition whose type `sigOf`
reads as `sig`'s arguments + result, `sig.op` = the spec's last component. -/
def sigExact : Prop :=
  ∀ (spec : Name) (ds : List Export.Decl) (sig : Protocol.Sig),
    specSig spec ds = .ok sig ↔ SigOk spec ds sig

/-- E4: the type refusal exactly when the spec is a definition whose type `sigOf` refuses. -/
def sigRefused : Prop :=
  ∀ (spec : Name) (ds : List Export.Decl),
    specSig spec ds = .error .cannotCarry ↔ SigRefused spec ds

/-- U10 C1 + C4: a profile target = exactly a text no operation reference reads, printed as a P2 id
+ `@` + a canonical entry version. -/
def targetProfile : Prop :=
  ∀ (s p : String) (v : EntryVersion),
    Target.parse s = some (.profile p v) ↔
      ModuleRef.parse s = none ∧
        FvdepAudit.Package.Grammar.Spec.PackageIdText p ∧ s = p ++ "@" ++ toString v

/-- U10 C4: a row the stage returns is the target's profile entry in `index.json`. -/
def profileRowListed : Prop :=
  ∀ (i : IndexFile) (p : String) (v : EntryVersion) (r : ProfileRow),
    profileRowOf i p v = some r → ProfileListed i p v r

/-- U10 C4: no row exactly when `index.json` lists no profile entry with the target's id + entry
version (schema 1: none). -/
def profileRowAbsent : Prop :=
  ∀ (i : IndexFile) (p : String) (v : EntryVersion),
    profileRowOf i p v = none ↔ ∀ r, ¬ProfileListed i p v r

/-- U10 C4's E2: the stage finds no failure exactly when the snapshot is coherent for the profile
row: every module of the entry module's I1 closure (`Fvdep` + `FvdepPreview`) discovered with its
source, `index.json`'s toolchain = the tree's trimmed, the row's digest = `h` of I1's frame over
that closure. -/
def profileCoherenceExact : Prop :=
  ∀ (h : ByteArray → String) (tc : String) (i : IndexFile) (r : ProfileRow) (M : Name)
    (srcs : List Src), profileCoherence h tc i r M srcs = none ↔ ProfileCoherent h tc i r M srcs

/-- U10 C4's E3: the projection check holds exactly when the decoded entry's represented fields =
the row's (`EntrySame`, written apart: the entry module's spelling — the module itself comes from
the row's locator —, the identity texts, every operation's fields + deviations in order,
`uncovered`; each represented payload name plain + spelled as the row's). -/
def sameEntryExact : Prop :=
  ∀ (r : ProfileRow) (e : ProfileEntry), sameEntry r e = true ↔ EntrySame r e

/-- U10 C4's E3 + E5: the profile entry stage yields `e` exactly when `<M>.entry` is a definition
with a value within the budget that C2 reads (`profileForm`, no read-through facts) as the record
`e` whose projection = the row. -/
def profileEntryExact : Prop :=
  ∀ (budget : Nat) (r : ProfileRow) (M : Name) (ds : List Export.Decl) (e : ProfileEntry),
    profileEntry budget r M ds = .ok e ↔ ProfileEntryOk budget r M ds e

/-- U10 C4's E5: the budget refusal exactly when `<M>.entry` is a definition with a value whose
expanded size passes the budget (`ProfileEntryOver`, written apart). -/
def profileEntryBudget : Prop :=
  ∀ (budget : Nat) (r : ProfileRow) (M : Name) (ds : List Export.Decl),
    profileEntry budget r M ds = .error (.why .budget) ↔ ProfileEntryOver budget M ds

/-- U10 C4's E3: the incoherence refusal exactly when the entry decodes to a record whose projection
differs from the row. -/
def profileEntryIncoherent : Prop :=
  ∀ (budget : Nat) (r : ProfileRow) (M : Name) (ds : List Export.Decl),
    profileEntry budget r M ds = .error .incoherent ↔
      ∃ payload, ProfileDecoded budget M ds payload ∧ ¬EntrySame r (profileOf (.entry M payload))

/-- U10 C4: every operation's partition (record order) exactly when, pairwise, the operation's model
is a definition of the models' export whose type `sigOf` reads as the partition's signature (`op` =
the operation's name), applied by the step. -/
def modelPartsExact : Prop :=
  ∀ (ds : List Export.Decl) (ops : List ProfileOp) (parts : List Part),
    modelParts ds ops = .ok parts ↔ Pairwise2 (PartOk ds) ops parts

/-- U10 C4: the partitions' refusal exactly when the first operation (record order) whose model is
absent from the models' export, no definition, or of a type `sigOf` cannot read refuses, naming its
model, every earlier operation's partition built (`PartsRefused`, written apart). -/
def modelPartsRefused : Prop :=
  ∀ (ds : List Export.Decl) (ops : List ProfileOp) (w : ProfileWhy),
    modelParts ds ops = .error w ↔ PartsRefused ds ops w

/-- U10 C4: the models export's roots = every operation's model at its first occurrence, in record
order (`firstOccS`, written apart). -/
def modelRootsExact : Prop :=
  ∀ (ops : List ProfileOp), modelRoots ops = firstOccS [] (ops.map (·.model))

end FvdepLedger.Rows.ResolveClaims

namespace FvdepLedger.Rows.OracleRunClaims

open Lean FvdepCore FvdepCore.Ids FvdepCore.Index FvdepCore.Protocol FvdepCore.Oracle
open FvdepCore.Oracle.Command FvdepAudit.Oracle.Command.Spec

/-- U10 C4 + C5: the steps' spelling of a name of string components (each module + root parameter)
= those components (`compsS`, written apart) joined by `.`: the shipped `dotted` (the workflow
relations, `ProfileCheckRun` included, read it directly) + `OracleRun`'s copy. -/
def dottedPlain : Prop :=
  ∀ (n : Name) (cs : List String),
    FvdepAudit.Package.Grammar.Spec.compsS n = some cs →
      FvdepCore.Oracle.Command.dotted n = ".".intercalate cs ∧
        FvdepAudit.Oracle.Command.Spec.dotted n = ".".intercalate cs

/-- U5b O3 `oracleExact`: a completed run of `fvdep oracle` = exactly a run written apart
(`OracleRun`): every stage's effect + parameters in E1's order, each refusal = its line on stderr +
exit 2 with no effect after it, the replies in one stdout write after every check. -/
def oracleExact : Prop :=
  ∀ (h : ByteArray → String) (lim : FvdepCore.Oracle.Command.Limits) (t : FvdepCore.Oracle.Target)
    (explicit : Option String) (evs : List (Eff × Response)) (code : UInt32),
    Plan.Runs (FvdepCore.Oracle.Command.plan h lim t explicit) evs (some code) ↔
      OracleRun h lim t explicit evs code

/-- U2 X5 for `fvdep oracle`: an interrupted run performed a prefix of a completed run written
apart. -/
def oraclePrefix : Prop :=
  ∀ (h : ByteArray → String) (lim : FvdepCore.Oracle.Command.Limits) (t : FvdepCore.Oracle.Target)
    (explicit : Option String) (evs : List (Eff × Response)),
    Plan.Runs (FvdepCore.Oracle.Command.plan h lim t explicit) evs none →
      ∃ rest code, OracleRun h lim t explicit (evs ++ rest) code

/-- U5b O1: no run of `fvdep oracle`, completed or interrupted, writes a project file or reads one
through the generic project-file effects (the selected project's `fvdep.toml` arrives through U8
Q2's `file` effect alone: `oracleExact`). -/
def oracleFiles : Prop :=
  ∀ (h : ByteArray → String) (lim : FvdepCore.Oracle.Command.Limits) (t : FvdepCore.Oracle.Target)
    (explicit : Option String) (evs : List (Eff × Response)) (r : Option UInt32),
    Plan.Runs (FvdepCore.Oracle.Command.plan h lim t explicit) evs r →
      ∀ x ∈ evs, (∀ f, x.1 ≠ .read f) ∧ ∀ f b, x.1 ≠ .replace f b

/-- Interface §1's line rule for `fvdep oracle`, structurally: every text write of every run = one
or more lines, each ending in LF, with no Unicode `Cc` character inside a line (the
spelling = `escapeExact`'s, bound to each message by `oracleExact`). -/
def oracleLines : Prop :=
  ∀ (h : ByteArray → String) (lim : FvdepCore.Oracle.Command.Limits) (t : FvdepCore.Oracle.Target)
    (explicit : Option String) (evs : List (Eff × Response)) (r : Option UInt32),
    Plan.Runs (FvdepCore.Oracle.Command.plan h lim t explicit) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              ls ≠ [] ∧
                s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

end FvdepLedger.Rows.OracleRunClaims

namespace FvdepLedger.Rows.CommandClaims

open FvdepCore FvdepAudit.Index.Command.Spec

/-- U4 C1 + C9 + C8 `IndexExact` (+ U11 A3): a completed run of `fvdep index [--check]` = exactly a
run written apart (`IndexRun`): the presence probe, the toolchain, the observations + the registry's
judgment in C9's order (build, load, registry form, certificate, entry rules), the replay, the
statuses, warnings + the schema, U10 I4's 1 MiB cap on the encoded bytes (final LF included, both
modes), then the lifecycle feed (A2's projection, schema 1, its 1 MiB cap), then `--check`'s
reads + comparisons (`index.json` first, the feed only when it is equal) or the replaces of
`index.json`, then `lifecycle-v1.json`, by the decided bytes, then the result line (`<n>`
entries = operations + profile rows); each refusal = its messages on stderr + exit 2. -/
def indexExact : Prop :=
  ∀ (h : ByteArray → String) (check : Bool) (evs : List (Eff × Response)) (code : UInt32),
    Plan.Runs (Index.Command.plan h check) evs (some code) ↔ IndexRun h check evs code

/-- U2 X5 for `fvdep index`: an interrupted run performed a prefix of a completed run written
apart. -/
def indexPrefix : Prop :=
  ∀ (h : ByteArray → String) (check : Bool) (evs : List (Eff × Response)),
    Plan.Runs (Index.Command.plan h check) evs none →
      ∃ rest code, IndexRun h check (evs ++ rest) code

/-- U4 C1 + U11 A3: every run, completed or interrupted, reads `index.json` + `lifecycle-v1.json`
alone + only with `--check`, and replaces them alone + only without it (their order: `IndexRun`). -/
def indexFiles : Prop :=
  ∀ (h : ByteArray → String) (check : Bool) (evs : List (Eff × Response)) (r : Option UInt32),
    Plan.Runs (Index.Command.plan h check) evs r →
      ∀ x ∈ evs,
        (∀ f, x.1 = .read f → (f = .index ∨ f = .lifecycle) ∧ check = true) ∧
          ∀ f b, x.1 = .replace f b → (f = .index ∨ f = .lifecycle) ∧ check = false

/-- Interface §1's line rule for `fvdep index`: every output write of every run = one or more
lines, each ending in LF, with no Unicode `Cc` character inside a line. -/
def indexLines : Prop :=
  ∀ (h : ByteArray → String) (check : Bool) (evs : List (Eff × Response)) (r : Option UInt32),
    Plan.Runs (Index.Command.plan h check) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              ls ≠ [] ∧
                s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

/-- `fvdep index [--check]` runs the index plan with SHA-256 hex digests. -/
def indexCli : Prop :=
  Cli.plan ["index"] = Index.Command.plan Cli.sha false ∧
    Cli.plan ["index", "--check"] = Index.Command.plan Cli.sha true

end FvdepLedger.Rows.CommandClaims

namespace FvdepLedger.Rows.ProfileClaims

open FvdepCore.Profile
open FvdepCore.Json (print)

/-- P5b: every well-formed record's canonical J text reads back exactly (the child's record, as
the supervisor reads it). -/
def recordRead : Prop := ∀ (r : Record) (_h : r.ok = true), readRecord (print r.toJson) = some r

/-- P5b: whatever `readRecord` accepts is the canonical J text of a well-formed record (another
spelling of the same value is refused); with `recordRead`, it accepts exactly those texts. -/
def recordExact : Prop :=
  ∀ (b : ByteArray) (r : Record) (_h : readRecord b = some r), r.ok = true ∧ print r.toJson = b

/-- P5a: every well-formed request's canonical J text reads back exactly (the supervisor's request,
as the child reads it). -/
def requestRead : Prop := ∀ (r : Request) (_h : r.ok = true), readRequest (print r.toJson) = some r

/-- P5a: whatever `readRequest` accepts is the canonical J text of a well-formed request; with
`requestRead`, it accepts exactly those texts. -/
def requestExact : Prop :=
  ∀ (b : ByteArray) (r : Request) (_h : readRequest b = some r), r.ok = true ∧ print r.toJson = b

/-- P5b: the supervisor's intake of the record bytes = the spec's: an unreadable record is
malformed, a read one fails at its first failing binding check in P5b's order (profile, request
digest, recipe, module count, each name, each digest, a refusal's module inside the batch), else
it is accepted. -/
def intakeExact : Prop :=
  ∀ (profile : String) (req : Request) (digest : String) (b : ByteArray),
    intake profile req digest b = FvdepAudit.Profile.Spec.intake profile req digest b

/-- P3: every module's grammar list opens with `Init` (the implicit import, whatever the
closure). -/
def grammarInit : Prop :=
  ∀ (imports : String → List String) (fuel : Nat) (m : String),
    (grammar imports fuel m).head? = some "Init"

/-- T: `cutDetail`'s output stays within 1,024 UTF-8 bytes (applied to every recorded detail:
`outcomeDetails`). -/
def detailBytes : Prop := ∀ (s : String), (cutDetail s).utf8ByteSize ≤ detailMax

/-- T at the producer boundary: every detail of a refusal the batch records is within the cap — a
walk finding's and a parse or cap event's alike (`outcomeOf` cuts each). -/
def outcomeDetails : Prop :=
  ∀ (m : String) (e : Event) (r : Refusal) (_h : outcomeOf m e = .refused r),
    ∀ d ∈ r.detail, d.utf8ByteSize ≤ detailMax

/-- C1 + P5: the batch concludes `accepted` only when its observations name the request's modules in
order + every header was observed with no event + every body met its input's end with no event (an
unobserved module or a stage stopped short never reads as clean). -/
def concludeAccepts : Prop :=
  ∀ (req : Request) (obs : List Observed) (gs : List (List String))
    (_h : conclude req obs = some (.accepted, gs)),
    obs.map (·.module) = req.modules.map (·.module) ∧
      ∀ o ∈ obs,
        (∃ i,
            o.head = some i ∧
              headEvent req.role (req.library.map (·.module)) (req.modules.map (·.module)) o.module
                  i =
                none) ∧
          o.state.event = none ∧ o.ended = true

/-- P5c + P5b + B3: the supervisor's verdict is `accepted r` exactly when P5c's disposition yields
the record's bytes, P5b's intake under this profile binds them to the request as `r` + `r`'s outcome
is accepted. -/
def judgeAccepts : Prop :=
  ∀ (req : Request) (digest : String) (seconds frameBytes : Nat) (run : Run) (r : Record),
    judge req digest seconds frameBytes run = .accepted r ↔
      ∃ b,
        disposition seconds frameBytes run = .ok b ∧
          intake profileId req digest b = .ok r ∧ r.outcome = .accepted

/-- C1 + K0 + K0' + P4 + I2 + I3 + K4: a command's first finding = the head of the spec's findings
in C1's total order (pre-order over the tree's occurrences, then rule order at each: node rules,
the atom rule, the identifier rules), each rule restated from the contract over the occurrence's
ancestor chain (owner, identifier role, location). -/
def walkFirst : Prop :=
  ∀ (s : Subject) (ns : List String) (start : Pos) (t : Tree),
    walk s ns start none none [] t = (FvdepAudit.Profile.Walk.Spec.findings s ns start t).head?

/-- C1: the walk accepts a command exactly when no rule fires at any occurrence of its tree. -/
def walkAccepts : Prop :=
  ∀ (s : Subject) (ns : List String) (start : Pos) (t : Tree),
    walk s ns start none none [] t = none ↔
      ∀ o ∈ FvdepAudit.Profile.Walk.Spec.occsOf [] t,
        FvdepAudit.Profile.Walk.Spec.findingsAt s ns start o = []

/-- C1: a module body's event = the spec's: its items in source order, each command's first finding
(`Walk.Spec.findings`) under the namespace of the scope stack the earlier clean commands built
(C1's transitions restated), a parse or cap stop = the event at its item. -/
def bodyFirst : Prop :=
  ∀ (s : Subject) (items : List Item),
    (items.foldl (step s) State.init).event = FvdepAudit.Profile.Stage.Spec.bodyEvent s [] items

/-- C1 + I1 + I2 + I3 (a) + K0': a module's header finding = the head of the spec's header findings
in C1's order: its own name, the header's layout, `module`, `prelude`, then each import (its
layout, its modifier, its name, I3 (a) on the name). -/
def headerFirst : Prop :=
  ∀ (role : Role) (lib batch : List String) (self : String) (h : Tree),
    header role lib batch self h =
      (FvdepAudit.Profile.Stage.Spec.headerRules role lib batch self h).head?

/-- P5c + P5b + B3: the supervisor's verdict = the spec's — P5c's first failure of the parse step's
run (one ordered list) as infrastructure, else P5b's intake of the record bytes + B3's outcome
mapping (accepted → the compile may start, refused → NOT PROVEN at the record's cause, an
unreadable or mis-bound record or the batch cap → infrastructure). -/
def judgeExact : Prop :=
  ∀ (req : Request) (digest : String) (seconds frameBytes : Nat) (run : Run),
    judge req digest seconds frameBytes run =
      FvdepAudit.Profile.Barrier.Spec.judgeSpec req digest seconds frameBytes run

/-- P5c: the verdict spec's last arm is unreachable — a run no failure condition holds for carries
`results.json` (that exit 0 + exactly that file is the only way to a record's verdict is
`judgeExact`'s order; the frame's file uniqueness = the frame codec's). -/
def judgeRecord : Prop :=
  ∀ (seconds frameBytes : Nat) (run : Run)
    (_h : FvdepAudit.Profile.Barrier.Spec.failures seconds frameBytes run = []),
    (FvdepAudit.Profile.Barrier.Spec.recordBytes run).isSome = true

/-- C1 + P5b: the batch's outcome = the spec's — the observations name the request's modules in
batch order, the header stage's first event over every module (each header's findings from
`Stage.Spec.headerRules`), else the body stage's (each module's observed event), else accepted;
every module's grammar once the header stage is clean. -/
def concludeFirst : Prop :=
  ∀ (req : Request) (obs : List Observed),
    conclude req obs = FvdepAudit.Profile.Barrier.Spec.concludeSpec req obs

/-- P5c: the parse step's run → its disposition (the IO's step answer, `FvdepIO.Admit.barrierIn`:
`check`'s + `admit`'s barrier) = the spec's: P5c's first failure, in P5c's order, as the error;
no failure + the run's record bytes `b` ⇒ `ok b` (`judgeRecord`: no failure ⇒ the run carries
the record ⇒ every run's disposition is fixed). -/
def dispositionExact : Prop :=
  ∀ (seconds frameBytes : Nat) (run : Run),
    (∀ e,
        (FvdepAudit.Profile.Barrier.Spec.failures seconds frameBytes run).head? = some e →
          disposition seconds frameBytes run = .error e) ∧
      ∀ b,
        FvdepAudit.Profile.Barrier.Spec.failures seconds frameBytes run = [] →
          FvdepAudit.Profile.Barrier.Spec.recordBytes run = some b →
          disposition seconds frameBytes run = .ok b

/-- P5b + B3: the record's bytes → the verdict (`check`'s + `admit`'s plans) = the spec's: P5b's
intake under this profile, then B3's outcome mapping (accepted → the compile may start, refused →
NOT PROVEN at the record's cause, an unreadable or mis-bound record or the batch cap →
infrastructure). -/
def verdictOfExact : Prop :=
  ∀ (req : Request) (digest : String) (b : ByteArray),
    verdictOf req digest b = FvdepAudit.Profile.Barrier.Spec.outcomeVerdict req digest b

/-- U6 T + U7 J4: a recorded cause (`cutDetail`) = the text whole within 1,024 UTF-8 bytes, else its
longest prefix within 1,021 bytes (whole characters) + `...`. -/
def cutExact : Prop := ∀ (s : String), FvdepCore.Profile.cutDetail s = FvdepAudit.Line.Spec.cut s

end FvdepLedger.Rows.ProfileClaims

/-! The text rules every printed line meets. -/

namespace FvdepLedger.Rows.LineClaims

/-- Interface §1's line rule: a message's text (`escapeControls`) = its characters' spellings in
order — TAB, LF + CR = `\t`, `\n` + `\r`, each other Unicode `Cc` character = `\u00` + its two
uppercase hexadecimal digits, every other character as is. -/
def escapeExact : Prop :=
  ∀ (s : String), FvdepCore.Doc.escapeControls s = FvdepAudit.Line.Spec.escape s

end FvdepLedger.Rows.LineClaims

namespace FvdepLedger.Rows.CLibClaims

open Lean FvdepCore FvdepCore.Ids FvdepCore.CLib FvdepAudit.CLib.Spec

/-- U9 S7: a module's C name stem = its id with `.` → `_` (the contract's text), injective. -/
def stemExact : Prop :=
  (∀ m : ModuleId, stem m = stemS m) ∧ ∀ a b : ModuleId, stem a = stem b → a = b

/-- U9 Q1–Q5: the binding = the spec's (one declaring file, the direct name + the initializer
exactly once, the boxed wrapper when defined, else the direct function, each in its exact line
form), every other input refused; Q4's result class = the table. -/
def qualifyExact : Prop :=
  (∀ (impl : Name) (files : List (Name × ByteArray)) (b : FvdepCore.CLib.Binding),
      qualify impl files = .ok b ↔ QualifyS impl files b) ∧
    ∀ n : Name, ResultClassS n (resultClass n)

/-- U9 H2: `fvdep-build.json`'s bytes = the canonical J text of interface §6's object + LF; those
bytes decode back to the object when every field is within J's string cap. -/
def buildRecordExact : Prop :=
  (∀ r : FvdepCore.CLib.Record,
      (encodeRecord r).data.toList = FvdepAudit.Json.Spec.canonical (recordLayout r) ++ [10]) ∧
    ∀ r : FvdepCore.CLib.Record,
      RecordFitsS r → FvdepCore.Json.decode (encodeRecord r) = .ok (recordLayout r)

/-- U9 P1 + P2: the fingerprint refusal exactly when it differs; the native pins pass exactly when
the observations are as many as the pins + each = its pin's digest; with no more observations than
pins, a refusal names the first differing pin. -/
def clibPinExact : Prop :=
  (∀ (p : FvdepCore.Judge.VProfile) (fp : String),
      fingerprintStop p fp = none ↔ fp = p.fingerprint) ∧
    (∀ (pins : List NativeFile) (seen : List (Option String)),
      nativeStop pins seen = none ↔ NativeOkS pins seen) ∧
    ∀ (pins : List NativeFile) (seen : List (Option String)),
      seen.length ≤ pins.length → ∀ p, nativeStop pins seen = some p → NativeFirstS pins seen p

end FvdepLedger.Rows.CLibClaims

namespace FvdepLedger.Rows.WasmClaims

open Lean FvdepCore.Ids FvdepCore.Wasm FvdepAudit.Wasm.Spec

/-- U21 B1, Q2: a build's name = the contract's rule; the ABI constants with a WebAssembly form =
the contract's three. -/
def wasmNamesExact : Prop :=
  (∀ s : String, nameOk s = true ↔ NameS s) ∧
    (∀ (asked : Option String) (ids : List ModuleId) (n : String),
      buildName asked ids = some n ↔ BuildNameS asked ids n) ∧
    ∀ (n : Name) (s : Shape), shapeOf n = some s ↔ (n, s) ∈ shapesS

/-- U21 H1: `<name>.wasm.json`'s bytes = the canonical J text of interface §6's object + LF; those
bytes decode back to the object when every field is within J's string cap. -/
def wasmRecordExact : Prop :=
  (∀ r : Record,
      (encodeRecord r).data.toList = FvdepAudit.Json.Spec.canonical (recordLayout r) ++ [10]) ∧
    ∀ r : Record, RecordFitsS r → FvdepCore.Json.decode (encodeRecord r) = .ok (recordLayout r)

end FvdepLedger.Rows.WasmClaims

namespace FvdepLedger.Rows.WasmTextClaims

open FvdepCore.Wasm.CText FvdepAudit.Wasm.CText.Spec

/-- U21 S1, S2 c + e: a file that the reader accepts = the emitter's fixed lines around its items,
each whole; the names found in a text = the words that stand in it; an initializer that is read does
nothing but the listed lines. -/
def itemsExact : Prop :=
  (∀ (file : ByteArray) (is : List Item), FvdepCore.Wasm.CText.read file = .ok is → FileS file is) ∧
    (∀ n l : Bytes, n ∈ runs l ↔ OccursS n l) ∧
    ∀ (text : Bytes) (i : Init), readInit text = some i → InitS text i.constants

end FvdepLedger.Rows.WasmTextClaims

namespace FvdepLedger.Rows.SliceClaims

open FvdepCore.Wasm.CText (Bytes)
open FvdepCore.Wasm.Slice FvdepAudit.Wasm.Slice.Spec

/-- U21 S1, S2, S5, T3: an accepted slice holds, for each program, what it reaches in its own files,
each name with one definition, its bytes unchanged + nothing else; every kept constant has its
value; every other function that a file declares for it is one that fvdep's runtime has. -/
def sliceExact : Prop :=
  ∀ (table : Table) (found : List Bytes) (files : List File) (rows : List FvdepCore.Wasm.Slice.Row)
    (s : Cut),
    cut table found files rows = .ok s →
      ∃ sources,
        SourcesS files sources ∧ SliceS table found sources rows s ∧ DeclarationsS sources rows s

/-- U21 S2 f: in the start each constant stands after every other one of the start that the code of
its initializer reaches. -/
def sliceOrder : Prop :=
  ∀ (table : Table) (found : List Bytes) (files : List File) (rows : List FvdepCore.Wasm.Slice.Row)
    (s : Cut), cut table found files rows = .ok s → OrderS s

/-- U21 S6: what each refusal says is so, all that comes before it in the contract's order holds, +
it is the first of its kind; one of the C's form makes no claim. -/
def sliceStops : Prop :=
  ∀ (table : Table) (found : List Bytes) (files : List File) (rows : List FvdepCore.Wasm.Slice.Row)
    (e : Stop),
    cut table found files rows = .error e →
      (∃ p w, e = .form p w) ∨ ∃ sources, SourcesS files sources ∧ StopS table found sources rows e

/-- U21 S1, W: the C text of a slice + the entry's lines = the contract's layout. -/
def sliceText : Prop := ∀ s : Cut, s.text = textS s ∧ s.entries = entriesS s

/-- U21 T1 `requestExact`: the names that step T is asked for = exactly those that a program uses,
that its files declare + that none of them defines, each once, read from the same reading of the
files (`readSource`) that the slice is cut from; its one stop = a file's form (S4). -/
def requestExact : Prop :=
  ∀ (files : List File) (rows : List FvdepCore.Wasm.Slice.Row),
    (∀ ns,
        request files rows = .ok ns →
          ∃ sources,
            files.mapM readSource = .ok sources ∧
              SourcesS files sources ∧ RequestS sources rows ns) ∧
      ∀ e, request files rows = .error e → ∃ path what, e = .form path what

end FvdepLedger.Rows.SliceClaims

namespace FvdepLedger.Rows.WasmModuleClaims

open FvdepCore.Wasm.Module FvdepAudit.Wasm.Module.Spec

/-- U21 M1: bytes that the module reader accepts have the contract's form in the binary format of
the WebAssembly specification: whole sections without an import among them, one bounded memory,
exactly the contract's exports, each once. What the table, global, element, data + code sections
hold = the engine's to read. -/
def moduleExact : Prop :=
  ∀ (calls : List String) (file : Bytes), stop calls file = none → ModuleS calls file

end FvdepLedger.Rows.WasmModuleClaims

namespace FvdepLedger.Rows.WasmNumberClaims

open FvdepCore.Wasm.Number FvdepAudit.Wasm.Number.Spec

/-- U27 F2: the measure of the long division = the number that the bytes spell, the lowest first. -/
def numberExact : Prop := ∀ (b : ByteArray), number b = spells b

/-- U27 F4: what an entry gets = bytes whose highest is not 0, at most 2^31 - 16 of them. -/
def bigExact : Prop := ∀ b : ByteArray, (∃ a : Big, a.bytes = b) ↔ Top b ∧ b.size + 16 ≤ 2 ^ 31

/-- U27 N `of`: the bytes of a machine word, whatever room is asked for. -/
def ofExact : Prop := ∀ (room : USize) (n : UInt64), spells (of room n) = n.toNat ∧ Top (of room n)

/-- U27 N `low`: a number modulo 2^64. -/
def lowExact : Prop := ∀ a : Big, (low a).toNat = spells a.bytes % 2 ^ 64

/-- U27 N `compare`: the order of the numbers. -/
def compareExact : Prop :=
  ∀ a b : Big, FvdepCore.Wasm.Number.compare a b = Ord.compare (spells a.bytes) (spells b.bytes)

/-- U27 N `add`: the sum. -/
def addExact : Prop :=
  ∀ a b : Big, spells (add a b) = spells a.bytes + spells b.bytes ∧ Top (add a b)

/-- U27 N `sub`: the difference of `Nat`, 0 where the second is larger. -/
def subExact : Prop :=
  ∀ a b : Big, spells (sub a b) = spells a.bytes - spells b.bytes ∧ Top (sub a b)

/-- U27 N `mul`: the product. -/
def mulExact : Prop :=
  ∀ a b : Big, spells (mul a b) = spells a.bytes * spells b.bytes ∧ Top (mul a b)

/-- U27 N `divide`: quotient + rest of `Nat`, those of the divisor 0 among them. -/
def divideExact : Prop :=
  ∀ a b : Big,
    (spells (divide a b).quotient = spells a.bytes / spells b.bytes ∧ Top (divide a b).quotient) ∧
      spells (divide a b).rest = spells a.bytes % spells b.bytes ∧ Top (divide a b).rest

/-- U27 N `up`: a number times 2^s, for every count that a memory of 2^31 bytes can hold. -/
def upExact : Prop :=
  ∀ (a : Big) (s : UInt64),
    s.toNat < 2 ^ 34 → spells (up a s) = spells a.bytes * 2 ^ s.toNat ∧ Top (up a s)

/-- U27 N `down`: a number divided by 2^t, whatever the size of t. -/
def downExact : Prop :=
  ∀ a t : Big, spells (down a t) = spells a.bytes / 2 ^ spells t.bytes ∧ Top (down a t)

/-- U27 N `land`: the bits that stand in both. -/
def landExact : Prop :=
  ∀ a b : Big, spells (land a b) = spells a.bytes &&& spells b.bytes ∧ Top (land a b)

/-- U27 N `lor`: the bits that stand in one or both. -/
def lorExact : Prop :=
  ∀ a b : Big, spells (lor a b) = spells a.bytes ||| spells b.bytes ∧ Top (lor a b)

/-- U27 N `xor`: the bits that stand in one alone. -/
def xorExact : Prop :=
  ∀ a b : Big, spells (xor a b) = spells a.bytes ^^^ spells b.bytes ∧ Top (xor a b)

/-- U27 N `log2`: the place of the highest one bit, 0 for 0. -/
def log2Exact : Prop := ∀ a : Big, (log2 a).toNat = (spells a.bytes).log2

/-- U27 N `trailing`: the zeros below the lowest one bit, 0 for 0. -/
def trailingExact : Prop := ∀ a : Big, (trailing a).toNat = (spells a.bytes).trailingZeros

/-- U27 Z1 `power`: a power modulo m; the power itself where m = 0. -/
def powerExact : Prop := ∀ (a : Nat) (e : Big) (m : Nat), power a e m = a ^ spells e.bytes % m

/-- U27 Z1 `gcd`: the greatest common divisor. -/
def gcdExact : Prop := ∀ a b : Nat, FvdepCore.Wasm.Number.gcd a b = Nat.gcd a b

/-- U27 Z1 `decimal`: the number that decimal digits spell; no digit = 0. -/
def decimalExact : Prop :=
  ∀ s : ByteArray,
    s.size + 16 ≤ 2 ^ 31 →
      (∀ c ∈ s.data.toList, 48 ≤ c.toNat ∧ c.toNat ≤ 57) → decimal s = spelled s.data.toList

/-- U27 Z2 `iadd`: the sum of two integers, each a sign + an amount. -/
def iaddExact : Prop :=
  ∀ (x : Bool) (a : Nat) (y : Bool) (b : Nat), meaning (iadd x a y b) = signed x a + signed y b

/-- U27 Z2 `isub`: their difference. -/
def isubExact : Prop :=
  ∀ (x : Bool) (a : Nat) (y : Bool) (b : Nat), meaning (isub x a y b) = signed x a - signed y b

/-- U27 Z2 `ineg`: an integer's negation. -/
def inegExact : Prop := ∀ (x : Bool) (a : Nat), meaning (ineg x a) = -signed x a

/-- U27 Z2 `imul`: the product. -/
def imulExact : Prop :=
  ∀ (x : Bool) (a : Nat) (y : Bool) (b : Nat), meaning (imul x a y b) = signed x a * signed y b

/-- U27 Z2 `itdiv`: the quotient rounded towards 0; by 0 = 0. -/
def itdivExact : Prop :=
  ∀ (x : Bool) (a : Nat) (y : Bool) (b : Nat),
    meaning (itdiv x a y b) = (signed x a).tdiv (signed y b)

/-- U27 Z2 `itmod`: its rest, whatever the divisor's sign. -/
def itmodExact : Prop :=
  ∀ (x : Bool) (a : Nat) (y : Bool) (b : Nat),
    meaning (itmod x a b) = (signed x a).tmod (signed y b)

/-- U27 Z2 `iediv`: the quotient whose rest is not negative; by 0 = 0 (the rest is the dividend). -/
def iedivExact : Prop :=
  ∀ (x : Bool) (a : Nat) (y : Bool) (b : Nat), meaning (iediv x a y b) = signed x a / signed y b

/-- U27 Z2 `iemod`: the rest that is not negative, whatever the divisor's sign; by 0 = the dividend.
-/
def iemodExact : Prop :=
  ∀ (x : Bool) (a : Nat) (y : Bool) (b : Nat), meaning (iemod x a b) = signed x a % signed y b

/-- U27 Z2 `icompare`: the order of two integers; both signs of 0 = 0. -/
def icompareExact : Prop :=
  ∀ (x : Bool) (a : Nat) (y : Bool) (b : Nat),
    icompare x a y b = Ord.compare (signed x a) (signed y b)

/-- U27 Z2 `ilow`: an integer modulo 2^64. -/
def ilowExact : Prop :=
  ∀ (x : Bool) (d : Big), ((ilow x d).toNat : Int) = signed x (spells d.bytes) % 2 ^ 64

end FvdepLedger.Rows.WasmNumberClaims

namespace FvdepLedger.Rows.ScanTomlClaims

open FvdepCore.Scan.Toml FvdepAudit.Scan.Toml FvdepAudit.Scan.Toml.Spec

/-- U12 M (`tomlExact`): M's reader returns a tree exactly when M's relation written apart
(`Spec.Doc`: strict UTF-8, no byte order mark, TOML 1.0's grammar restricted as M1–M3 state, B2's
depth, M4's table rules, M5's tree) derives that tree from the bytes. -/
def tomlExact : Prop :=
  ∀ (b : ByteArray) (t : Value), FvdepCore.Scan.Toml.read b = .ok t ↔ Spec.Doc b t

/-- U12 B2 (`tomlBound`): an accepted file's tree holds at most one node per input byte + 1
(`nodes`) + at most 127 nested collections (`vdepth`: the root table counts 1; an array of
tables' path component adds two tree levels, one of B2's). -/
def tomlBound : Prop :=
  ∀ (b : ByteArray) (t : Value),
    FvdepCore.Scan.Toml.read b = .ok t → nodes t ≤ b.size + 1 ∧ vdepth t ≤ 127

end FvdepLedger.Rows.ScanTomlClaims

namespace FvdepLedger.Rows.ScanRegexClaims

open FvdepAudit.Scan.Yaml.Spec FvdepAudit.Scan.Yaml.Proof

/-- U12 Y5 (`fullMatchExact`): the matcher accepts a text exactly when the spec's matching relation
written apart (`Matches`) derives it from the expression, carried over constructor for constructor
(`toSpec`). -/
def fullMatchExact : Prop :=
  ∀ (e : FvdepCore.Scan.Regex.Re) (cs : List Char),
    FvdepCore.Scan.Regex.fullMatch e cs = true ↔ Matches (toSpec e) cs

end FvdepLedger.Rows.ScanRegexClaims

namespace FvdepLedger.Rows.ScanYamlClaims

open FvdepCore.Scan.Yaml (Node)
open FvdepAudit.Scan.Yaml FvdepAudit.Scan.Yaml.Spec

/-- U12 Y (`yamlExact`): Y's reader returns the documents exactly when Y's relation written apart
(`Spec.Doc`: strict UTF-8, no byte order mark, Y1's lines, Y2's stream, Y3's block structure, Y4's
values + keys, Y5's typed keys + unique keys, B2's depth + scalar size) derives them from the
bytes. -/
def yamlExact : Prop :=
  ∀ (b : ByteArray) (docs : List (List (String × Node))),
    FvdepCore.Scan.Yaml.read b = .ok docs ↔ Spec.Doc b docs

/-- U12 B2 (`yamlBound`): an accepted file's documents hold at most one node per input byte + 1 in
all (`nodes`) + each at most 64 nested collections (`vdepth`: the root mapping counts 1). -/
def yamlBound : Prop :=
  ∀ (b : ByteArray) (docs : List (List (String × Node))),
    FvdepCore.Scan.Yaml.read b = .ok docs →
      (docs.map fun d => nodes (.map d)).sum ≤ b.size + 1 ∧ ∀ d ∈ docs, vdepth (.map d) ≤ 64

end FvdepLedger.Rows.ScanYamlClaims

namespace FvdepLedger.Rows.ScanModelClaims

open FvdepCore.Scan FvdepAudit.Scan.Model.Spec

/-- U12 L1 + L2 (`textsExact`): each ecosystem + each class has its own text (the report's
`ecosystem`, K2's profile-id match, O1's `not covered (<class>)`, L8's class key) — the
contract's words: L1's `npm`, `crates`, `pypi`, `lake`; L2's eight class names (`localTree` =
`local`). -/
def textsExact : Prop :=
  ((∀ a b : Eco, a.text = b.text → a = b) ∧ ∀ a b : Class, a.text = b.text → a = b) ∧
    [Eco.npm, .crates, .pypi, .lake].map Eco.text = ["npm", "crates", "pypi", "lake"] ∧
    [Class.registry, .url, .file, .git, .patched, .bundled, .runtime, .localTree].map Class.text =
      ["registry", "url", "file", "git", "patched", "bundled", "runtime", "local"]

/-- U12 L3–L5 + L7 (`scopeExact`): an occurrence of the recorded graph exactly when L5's relation
written apart (`OccS`) derives it — a reached identity of a class other than `local`, direct iff a
non-root target of a root's edge. -/
def scopeExact : Prop := ∀ (g : Lock) (o : Occurrence), o ∈ g.occurrences ↔ OccS g o

/-- U12 K4 (`sriExact`): an SRI text parses to its (algorithm, hex digest) pairs exactly when K4's
syntax written apart (`SriS`: tokens split on spaces, each `<alg>-<base64>` with RFC 4648 §4's
canonical padded encoding of a 20/32/48/64-byte digest of sha1/256/384/512) derives them. -/
def sriExact : Prop :=
  ∀ (s : String) (outs : List (String × String)), Sri.parse s = some outs ↔ SriS s outs

/-- U12 K4 (`artifactExact`): the artifact fact = K4's relation written apart (`ArtifactS`). -/
def artifactExact : Prop :=
  ∀ (a : String) (f : Facts) (r : Fact), artifactFact a f = r ↔ ArtifactS a f r

/-- U12 K1–K7 (`classifyExact`): over a decoded index's profile rows, the verdict of an occurrence
= K written apart (`ClassifyS`: K1's candidates, K2's applicability, K3's facts, K5's best class +
least id, K6's suggestions, K7). -/
def classifyExact : Prop :=
  ∀ (b : ByteArray) (i : FvdepCore.Index.IndexFile) (ns : List FvdepCore.Index.Notice)
    (o : Occurrence) (v : Verdict),
    FvdepCore.Index.decodeIndex b = .ok i →
      (classify (cands (FvdepCore.Workflow.Report.currentRows true (i.profiles.getD [])) ns) o = v ↔
        ClassifyS (i.profiles.getD []) ns o v)

/-- U12 L8 (`rowsExact`): over occurrences whose rows' objects are J-valid, one lock file's rows =
the merged rows (classes + objects equal but for `scope`: one row, direct iff one is), each once,
strictly in L8's order (`RowsS`). -/
def rowsExact : Prop :=
  ∀ (v : Occurrence → Verdict) (file : String) (occs : List Occurrence)
    (rs : List FvdepCore.Scan.Row),
    (∀ o ∈ occs, FvdepAudit.Json.Spec.Valid (rowJsonS (rowOfS v file o))) →
      (rows v file occs = rs ↔ RowsS v file occs rs)

/-- U12 L8 + B4 (`rowsMember`): on every input, no validity premise, a row of `rows` = one of L8's
merged rows (`MergedS`: an occurrence's row, direct when a twin's is) and back ⇒ B4's checks over
`rows` see every occurrence's strings + counts (an over-cap string = `report_too_large`, never a
clipped row). -/
def rowsMember : Prop :=
  ∀ (v : Occurrence → Verdict) (file : String) (occs : List Occurrence) (r : FvdepCore.Scan.Row),
    r ∈ rows v file occs ↔ MergedS v file occs r

/-- U12 B4 (`budgetExact`): the report's budget = B4 written apart over the `scan` result
(`budgetS`: a string over J's cap, else an integer outside J, else its canonical bytes past
64 MiB). -/
def budgetExact : Prop := ∀ rs : List FvdepCore.Scan.Row, budget rs = budgetS rs

end FvdepLedger.Rows.ScanModelClaims

namespace FvdepLedger.Rows.ScanPlanClaims

open FvdepCore FvdepCore.Workflow FvdepAudit.Workflow.Scan.Spec
open FvdepCore.Workflow.Check (Limits StatusHead)
open FvdepCore.Workflow.Scan (Args)
open FvdepAudit.Workflow.Check.Spec (Evs)

/-- U12 A3 `scanOrder`: a completed run of `fvdep scan` = exactly a run written apart (`ScanRun`):
E1's observation of the scanned directory (a fault = its stop), E1 (b) + (c) (the cache root at or
below a lock file's path, then the directory inside the cache), R1's selection (`SelectRun`), E2's
status snapshot, A3's reads in their order (each through its format's reader: a refusal =
`lockfile`, a link, special file, fault or past B1 = `io`), no lock file = `no_lockfile`, then K +
L8 + B4 (`report_too_large`) + O's writes; each stop = its line, exit 2 (`--json`: then its
envelope). -/
def scanOrder : Prop :=
  ∀ (lim : Limits) (a : Args) (evs : Evs) (code : UInt32),
    Plan.Runs (FvdepCore.Workflow.Scan.plan lim a) evs (some code) ↔ ScanRun lim a evs code

/-- U12 A3 `scanPrefix`: an interrupted run of `fvdep scan` = a prefix of a complete one. -/
def scanPrefix : Prop :=
  ∀ (lim : Limits) (a : Args) (evs : Evs)
    (_hr : Plan.Runs (FvdepCore.Workflow.Scan.plan lim a) evs none),
    ∃ rest code, ScanRun lim a (evs ++ rest) code

/-- U12 A2 `scanAllowed`: every effect of every run of `fvdep scan`, completed or interrupted, is
one `ScanAllowed` names — E1's observation, R1's (the project, the read of `fvdep.toml`, Lake's
parse, the snapshot), E2's (the store, the read of `lifecycle.json`), a lock file's read (one of
A3's names under B1's cap), an output: no writer lock, capture, step, build, kernel, clock or
replace. -/
def scanAllowed : Prop :=
  ∀ (lim : Limits) (a : Args) (evs : Evs) (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Scan.plan lim a) evs r → ∀ x ∈ evs, ScanAllowed x.1

/-- U12 T `scanSnapshot`: every run of `fvdep scan`, completed or interrupted, reads at most one
library snapshot (R1's) + at most one lifecycle record (E2's): every row's candidates + notices
come from that one `index.json` + that one status snapshot (`scanOrder` names how). -/
def scanSnapshot : Prop :=
  ∀ (lim : Limits) (a : Args) (evs : Evs) (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Scan.plan lim a) evs r →
      evs.countP snapshotEv ≤ 1 ∧ evs.countP recordEv ≤ 1

/-- Interface §1's line rule for `fvdep scan`, its structural half: every text write of every run
(`out` + `err`) = lines, each ending in LF, with no Unicode `Cc` character inside a line, each
message spelled by `escapeExact`; which message each line carries = shared tested presentation
(as `checkLines`). -/
def scanLines : Prop :=
  ∀ (lim : Limits) (a : Args) (evs : Evs) (r : Option UInt32),
    Plan.Runs (FvdepCore.Workflow.Scan.plan lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

/-- U12 O2 `scanResults`: the rows' envelope is always well-formed + = its layout written apart
(`envelopeS`: interface §6's `scan` result, E2's head) whenever that layout is, else fvdep's
`internal` fault (exit 2, no rows, no trusted base, the head's commit + a UTC fetch time kept); a
stop's envelope = its layout (`stopEnvelopeS`: no rows, status null) + well-formed. The texts
(`lineOf`, `altLines`, the status line) = tested presentation. -/
def scanResults : Prop :=
  (∀ (head : StatusHead) (rs : List FvdepCore.Scan.Row),
      (FvdepCore.Workflow.Scan.envelope head rs).wellFormed = true ∧
        ((envelopeS head rs).wellFormed = true →
          FvdepCore.Workflow.Scan.envelope head rs = envelopeS head rs) ∧
        ((envelopeS head rs).wellFormed = false →
          (FvdepCore.Workflow.Scan.envelope head rs).command = .scan ∧
            (FvdepCore.Workflow.Scan.envelope head rs).exit = .failure ∧
            (FvdepCore.Workflow.Scan.envelope head rs).error.map (·.code) = some .internal ∧
            (FvdepCore.Workflow.Scan.envelope head rs).result = [("dependencies", .arr [])] ∧
            (FvdepCore.Workflow.Scan.envelope head rs).trusted = [] ∧
            (FvdepCore.Workflow.Scan.envelope head rs).status =
              ⟨(stateS head).commit, (stateS head).fetched.filter FvdepCore.Doc.isUtc, none⟩)) ∧
    ∀ st : Stop,
      FvdepCore.Workflow.Scan.stopEnvelope st = stopEnvelopeS st ∧
        (FvdepCore.Workflow.Scan.stopEnvelope st).wellFormed = true

/-- U12 B4 → L8 `scanRows`: when the report's rows pass B4 (`budget` = none), each lock file's rows
= L8 written apart (`RowsS`): B4's string + integer checks give `rowsExact`'s premise. -/
def scanRows : Prop :=
  ∀ (v : FvdepCore.Scan.Occurrence → FvdepCore.Scan.Verdict)
    (files : List (String × List FvdepCore.Scan.Occurrence)),
    FvdepCore.Scan.budget (files.flatMap fun x => FvdepCore.Scan.rows v x.1 x.2) = none →
      ∀ x ∈ files, FvdepAudit.Scan.Model.Spec.RowsS v x.1 x.2 (FvdepCore.Scan.rows v x.1 x.2)

end FvdepLedger.Rows.ScanPlanClaims

namespace FvdepLedger.Rows.ScanCargoClaims

open FvdepCore.Scan FvdepAudit.Scan.Cargo.Spec

/-- U12 F3 (`cargoExact`): F3's reader returns occurrences exactly when F3's relation written apart
(`CargoS`: M's tree, C1–C7's layout, B3's bounds, C4's repeated identities, C5's edge resolution,
L3–L5 + L7's occurrences over C6's roots) relates the bytes to them; a refusal = its negation. -/
def cargoExact : Prop :=
  ∀ (b : ByteArray) (occs : List Occurrence), FvdepCore.Scan.Cargo.read b = .ok occs ↔ CargoS b occs

end FvdepLedger.Rows.ScanCargoClaims

namespace FvdepLedger.Rows.ScanUvClaims

open FvdepCore.Scan FvdepAudit.Scan.Uv.Spec

/-- U12 F4 (`uvExact`): F4's reader returns occurrences exactly when F4's relation written apart
(`UvS`: M's tree, U1–U5's layout, B3's bounds, U5's identities + edge resolution, U6's project
record, U7's walk states, L5 + L7's occurrences with U8's alternatives) relates the bytes to them; a
refusal = its negation. -/
def uvExact : Prop :=
  ∀ (b : ByteArray) (occs : List Occurrence), FvdepCore.Scan.Uv.read b = .ok occs ↔ UvS b occs

end FvdepLedger.Rows.ScanUvClaims

namespace FvdepLedger.Rows.ScanLakeClaims

open FvdepCore.Scan FvdepAudit.Scan.Lake.Spec

/-- U12 F5 (`lakeExact`): F5's reader returns occurrences exactly when F5's relation written apart
(`LakeS`: J's value, V1–V2's layout, V3's names as a grammar, B3's count + V3's unique names, V4's
occurrences) relates the bytes to them; a refusal = its negation. -/
def lakeExact : Prop :=
  ∀ (b : ByteArray) (occs : List Occurrence), FvdepCore.Scan.Lake.read b = .ok occs ↔ LakeS b occs

/-- U12 F5 apart from L5 (`lakeScopeExact`): an occurrence of a manifest's entries = a git entry's,
direct exactly when its `inherited` is false (no reach relation: `ScopeS`). -/
def lakeScopeExact : Prop :=
  ∀ (es : List FvdepCore.Scan.Lake.Entry) (o : Occurrence),
    o ∈ FvdepCore.Scan.Lake.occurrences es ↔ ScopeS es o

end FvdepLedger.Rows.ScanLakeClaims

namespace FvdepLedger.Rows.ScanNpmClaims

open FvdepCore.Scan FvdepAudit.Scan.Npm.Spec

/-- U12 F2 (`npmExact`): F2's reader returns occurrences exactly when F2's relation written apart
(`NpmS`: J's value, P1–P4's layout, B3's counts, P5's resolve walk through links + L6's unresolved
root declarations, then L3–L7's occurrences) relates the bytes to them; a refusal = its negation. -/
def npmExact : Prop :=
  ∀ (b : ByteArray) (occs : List Occurrence), FvdepCore.Scan.Npm.read b = .ok occs ↔ NpmS b occs

end FvdepLedger.Rows.ScanNpmClaims

namespace FvdepLedger.Rows.ScanPnpmClaims

open FvdepCore.Scan FvdepAudit.Scan.Pnpm.Spec

/-- U12 F1 (`pnpmExact`): F1's reader returns occurrences exactly when F1's relation written apart
(`PnpmS`: Y's documents, N1–N5's layout over Y5's slots, N4's keys + exact SemVer, N5's groups, N6's
references through the importer paths, B3's counts over both documents, then L3–L7's occurrences)
relates the bytes to them; a refusal = its negation. -/
def pnpmExact : Prop :=
  ∀ (b : ByteArray) (occs : List Occurrence), FvdepCore.Scan.Pnpm.read b = .ok occs ↔ PnpmS b occs

end FvdepLedger.Rows.ScanPnpmClaims

namespace FvdepLedger.Rows.ScanTrieClaims

open FvdepAudit.Scan.Trie.Proof

/-- U12 F1 + F2 (`emptyInv`): the trie of the root alone holds the trie's invariant (`TrieInv`: the
parent + label arrays align, node 0 = the root labelled `r`, each non-root node's parent precedes
it, `next` maps exactly each non-root node's (parent, label) to it). -/
def emptyInv : Prop :=
  ∀ {L : Type} [BEq L] [Hashable L] (r : L), TrieInv r (FvdepCore.Scan.Trie.empty r)

/-- U12 F1 + F2 (`insertFromSpec`): inserting a label path from node `i` keeps the invariant +
returns the node whose path = `i`'s path ++ the labels; every older node keeps its path, every new
node's path = `i`'s path ++ a prefix of the labels. -/
def insertFromSpec : Prop :=
  ∀ {L : Type} [BEq L] [Hashable L] [LawfulBEq L] [Inhabited L] {r : L} (p : List L)
    (t : FvdepCore.Scan.Trie L) (i : Nat),
    TrieInv r t →
      i < t.par.size →
      TrieInv r (t.insertFrom i p).1 ∧
        (t.insertFrom i p).2 < (t.insertFrom i p).1.par.size ∧
        path (t.insertFrom i p).1 (t.insertFrom i p).2 = path t i ++ p ∧
        t.par.size ≤ (t.insertFrom i p).1.par.size ∧
        (∀ a < t.par.size, path (t.insertFrom i p).1 a = path t a) ∧
        ∀ a,
          t.par.size ≤ a →
            a < (t.insertFrom i p).1.par.size →
            ∃ q, q <+: p ∧ path (t.insertFrom i p).1 a = path t i ++ q

/-- U12 F1 + F2 (`pathInj`): under the invariant, two nodes with one path are one node. -/
def pathInj : Prop :=
  ∀ {L : Type} [BEq L] [Hashable L] [Inhabited L] {r : L} {t : FvdepCore.Scan.Trie L},
    TrieInv r t → ∀ (i j : Nat), i < t.par.size → j < t.par.size → path t i = path t j → i = j

/-- U12 F1 + F2 (`nextPath`): under the invariant, the child lookup by label `l` from node `i` finds
exactly the node whose path = `i`'s path ++ `[l]`. -/
def nextPath : Prop :=
  ∀ {L : Type} [BEq L] [Hashable L] [Inhabited L] {r : L} {t : FvdepCore.Scan.Trie L},
    TrieInv r t →
      ∀ {i : Nat},
        i < t.par.size →
          ∀ (l : L) (c : Nat),
            t.next[(i, l)]? = some c ↔ c < t.par.size ∧ path t c = path t i ++ [l]

end FvdepLedger.Rows.ScanTrieClaims

namespace FvdepLedger.Rows.ScanLayoutClaims

open FvdepAudit.Scan.Layout.Spec

/-- U12 A6 (`passExact`): `pass` accepts a table's members exactly when each holds its rule written
apart (`PassS`: a read member its form, else an ignored name), for shipped rules that decide the
spec's (`Corr`: the same read names in order, each check ok ⇔ its form, the same ignored names). -/
def passExact : Prop :=
  ∀ {V : Type} (r : FvdepCore.Scan.Layout.Rules V) (rs : RulesS V),
    Corr r rs →
      ∀ (kvs : List (String × V)), FvdepCore.Scan.Layout.pass r kvs = .ok () ↔ PassS rs kvs

/-- U12 C5 + U5 (`candsNone`): the candidate map `cands` over `keyed` holds no index under a key
exactly when no element carries that key. -/
def candsNone : Prop :=
  ∀ {α K : Type} [BEq K] [Hashable K] [LawfulBEq K] [LawfulHashable K] (key : α → Option K)
    (xs : List α) (k : K),
    (FvdepCore.Scan.Layout.cands (FvdepCore.Scan.Layout.keyed key 0 xs))[k]? = none ↔
      ∀ (j : Nat) (x : α), xs[j]? = some x → key x ≠ some k

/-- U12 C5 + U5 (`candsOne`): the map holds exactly index `j` under a key exactly when `j` is
the one element carrying that key (the contract's "exactly one" candidate). -/
def candsOne : Prop :=
  ∀ {α K : Type} [BEq K] [Hashable K] [LawfulBEq K] [LawfulHashable K] (key : α → Option K)
    (xs : List α) (k : K) (j : Nat),
    (FvdepCore.Scan.Layout.cands (FvdepCore.Scan.Layout.keyed key 0 xs))[k]? = some (.one j) ↔
      ∀ i, (∃ x, xs[i]? = some x ∧ key x = some k) ↔ i = j

/-- U12 C5 + U5 (`candsMany`): the map holds `many` under a key exactly when two distinct
elements carry that key. -/
def candsMany : Prop :=
  ∀ {α K : Type} [BEq K] [Hashable K] [LawfulBEq K] [LawfulHashable K] (key : α → Option K)
    (xs : List α) (k : K),
    (FvdepCore.Scan.Layout.cands (FvdepCore.Scan.Layout.keyed key 0 xs))[k]? = some .many ↔
      ∃ (i i' : Nat),
        i ≠ i' ∧ (∃ x, xs[i]? = some x ∧ key x = some k) ∧ ∃ x, xs[i']? = some x ∧ key x = some k

end FvdepLedger.Rows.ScanLayoutClaims

namespace FvdepLedger.Rows.ScanTextClaims

/-- U12 M1 + Y1 (`decodeExact`): `decode` returns the characters exactly when they encode to the
bytes (strict UTF-8: no overlong form, surrogate or code point past U+10FFFF). -/
def decodeExact : Prop :=
  ∀ (b : ByteArray) (cs : List Char), FvdepCore.Scan.decode b = some cs ↔ cs.utf8Encode = b

end FvdepLedger.Rows.ScanTextClaims

namespace FvdepLedger.Rows

open FvdepCore

def residue : List Residue :=
  [{  id := "interpreter"
      what := "the IO interpreter's effect → primitive mapping (`FvdepIO.Run`)"
      reason :=
        "an IO primitive has no Lean semantics to prove against; the U1 K2 smoke cases test the " ++
          "output mapping (full device, broken pipe)"
      ruling := "the IO interpreter's effect → primitive mapping (tested)"
      boundary := [] },
    { id := "profile-table"
      what :=
        "the implementation profile's table (`FvdepCore.Profile.Table`: K's kinds + their " ++
          "atom sets + slot rules, S, the generated declaration names, the deriving classes)"
      reason :=
        "data has no behaviour to prove; contract U6's layer 2: reviewed against " ++
          "researcher-16's lists + each kind's parser tokens (every leftover token classed), " ++
          "pinned by R's planted modules (`lake test` ProfileC; tester-8's suite from U6-C) + " ++
          "U6-D's freeze probe"
      ruling :=
        "the implementation profile's table = reviewed kernel data (residue `profile-table`)"
      boundary := [] },
    { id := "lean-parser"
      what :=
        "the profile's parse: `fvdep-parse` (`FvdepIO.Parse`: the request + sources read at " ++
          "`/fvdep/src`, the digests compared, Lean's `parseHeader` + `parseCommand` under each " ++
          "module's grammar — `importModules (loadExts := true)` over the toolchain's " ++
          "modules at `/fvdep/sysroot` alone, each clean header's toolchain imports first read " ++
          "present at Lean's module path there (I1) —, P5's failures read from the message " ++
          "log, the `Syntax` → tree conversion under P6's caps + C1's cap location, the " ++
          "record written) + the supervisor's in-process header reads of trusted library " ++
          "modules (`FvdepIO.Profile.headerImports`)"
      reason :=
        "Lean's parser + the `Syntax` projection have no fvdep-owned semantics to prove against " ++
          "(contract U6 N): that the checked tree = the tree the build elaborates is the " ++
          "residue; " ++
          "the walk + the batch's conclusion over the observed trees are claimed (rows " ++
          "`FvdepCore.Profile.*`); tested by tester-8's blind suite (stage `profile-suite`: R's " ++
          "planted modules, the caps at their limits + one over, the step faults, the " ++
          "records) + " ++
          "`lake test` ProfileC (a 20,000-term left-nested chain past `depth`, non-UTF-8 bytes, " ++
          "an import the toolchain lacks, each table form on Lean's own trees)"
      ruling := "the Lean parser + the `Syntax` projection (residue `lean-parser`)"
      boundary := [``FvdepIO.Parse.load] },
    { id := "runtime"
      what :=
        "Lean compiler + runtime (compiled code = the kernel definition; string + IO primitives)"
      reason := "the toolchain is trusted (Decisions `Self-verification scope`)"
      ruling := "Lean compiler + runtime"
      boundary := [] },
    { id := "os"
      what := "OS, filesystem + process semantics"
      reason := "outside Lean; fvdep's effects reach them through the interpreter"
      ruling := "OS, filesystem + process semantics"
      boundary := [] },
    { id := "sha"
      what :=
        "SHA-256 + SHA-512: HACL*'s C (verified upstream in F*/Low*: memory safety + " ++
          "functional correctness vs FIPS 180-4) + fvdep's FFI shims, chunk + streaming " ++
          "orchestration (`c/fvdep_sha256*.c`, `c/fvdep_sha512*.c`, `FvdepIO.Hash`)"
      reason :=
        "C has no Lean semantics: HACL*'s proof = upstream evidence (no collision-resistance " ++
          "claim); the shims + orchestration are small, reviewed + tested: `lake test` (FIPS " ++
          "180-4 examples incl. 10^6 × `a`, chunked `update` = one-shot, shared-state " ++
          "branching) + S5's blind suite (stage `codec-suite`, 1,212 cases: NIST CAVP short, " ++
          "long + Monte vectors, `sha256sum` differentials, update splits, chunk arithmetic + " ++
          "the total limit at lowered ceilings, `ofReader`, `sha256File`, concurrent Tasks; the " ++
          "C core under gcc ASan + UBSan, zero leaks); SHA-512: `lake test` (FIPS 180-4 " ++
          "examples incl. 10^6 × `a`, NIST CAVP short messages + Monte, padding edges + 1 MiB " ++
          "± 1 vs `sha512sum`, the borrowed input unchanged) + fuzz target `sha512` (the chunk " ++
          "path at lowered ceilings = HACL's one-shot, gcc ASan + UBSan)"
      ruling := "HACL* (verified upstream) + FFI wrapper (tested)"
      boundary :=
        [``FvdepIO.Hash.sha256, ``FvdepIO.Hash.Sha256.initState, ``FvdepIO.Hash.Sha256.absorb,
          ``FvdepIO.Hash.Sha256.squeeze, ``FvdepIO.Hash.sha512] },
    { id := "toml-parse"
      what :=
        "Lake's TOML parser + elaborator (`Lake.Toml.loadToml`): text → table, repeated + " ++
          "redefined keys refused, the first error's position + message"
      reason :=
        "toolchain code (Decisions: trusted); `ofLake` names any key of another shape; " ++
          "`fvdep.toml` ≤ 64 KiB bounds its recursion depth (T1); tested by `lake test` " ++
          "(a printed manifest reads back, syntax + repeated keys refuse with Lake's line, a " ++
          "BOM refuses first) + T6's blind suite (stage `manifest-suite`: 1,850 credited " ++
          "cases through Lake's parser, `ofLake` + `validate`; the 4 `T.worst.*` cap cases = " ++
          "uncredited evidence of the parser at the cap: no fvdep mutant reaches them + a " ++
          "driver stack down to 256 KiB leaves them green)"
      ruling := "Lake.Toml + Lake comparison code (toolchain)"
      boundary := [``Lake.Toml.loadToml] },
    { id := "sys-shim"
      what :=
        "the persistence syscall shim `c/fvdep_sys.c` (one libc call per export, errno at once: " ++
          "the open variants, read, write, fsync, close, rename, unlink, flock) + its native " ++
          "writer guard (closed flag, mutex, finalizer close-if-open) + `FvdepIO.Sys`'s " ++
          "instantiation of the proven policy (`syscalls`: each request → its export, run once " ++
          "in the policy's order with its answer returned; the read buffer; the guard's closed " ++
          "mark; `withWriterLock` re-raising the act's exception after the close)"
      reason :=
        "C + the OS have no Lean semantics: each export is one reviewed syscall; the policy " ++
          "over them is proven (rows `FvdepIO.Sys.Policy`); the mapping is tested by `lake " ++
          "test` (replace over absent, present, symlink + directory targets, missing directory, " ++
          "read back, absent + empty reads, the caller's read cap, writer lock contention + " ++
          "exception, Writer lifecycle) + F6's blind suite (stage `sys-suite`, 2,819 credited " ++
          "cases through the dev driver `fvdep-dev`: an LD_PRELOAD fault injector scripting " ++
          "each syscall (every op × errno, `EINTR` budgets, short + zero reads and writes), a " ++
          "crash cut at every syscall of a `replace`, lock contention between processes, ZFS " ++
          "+ the gate host's filesystem, the shim + guard under gcc ASan + UBSan) + fuzz " ++
          "target `sys-actions` (action sequences over the shim + guard; corpus replayed " ++
          "under gcc ASan + UBSan by stage `fuzz-replay`)"
      ruling := "the persistence syscall shim + writer guard (tested)"
      boundary :=
        [``FvdepIO.Sys.Native.openFile, ``FvdepIO.Sys.Native.openDir, ``FvdepIO.Sys.Native.openRead,
          ``FvdepIO.Sys.Native.openLock, ``FvdepIO.Sys.Native.write, ``FvdepIO.Sys.Native.read,
          ``FvdepIO.Sys.Native.sync, ``FvdepIO.Sys.Native.close, ``FvdepIO.Sys.Native.rename,
          ``FvdepIO.Sys.Native.unlink, ``FvdepIO.Sys.Native.lock, ``FvdepIO.Sys.Native.writerNew,
          ``FvdepIO.Sys.Native.writerAcquire, ``FvdepIO.Sys.Native.writerMarkClosed,
          ``FvdepIO.Sys.Native.writerRelease] },
    { id := "lean-env"
      what :=
        "`fvdep index`'s observation filler (`FvdepIO.Index`): the presence probe + " ++
          "`lean-toolchain`'s bytes; the snapshot (the three root modules + the `.lean` files " ++
          "of `Fvdep`, `FvdepPreview` + `FvdepProofs` copied into a per-process run directory " ++
          "`.lake/fvdep-index/<pid>.<ns>/`, removed at the end; a link followed for its content " ++
          "+ " ++
          "marked irregular, a special file never opened); the build (Lake from fvdep's " ++
          "toolchain in a clean environment: PATH, HOME, ELAN_HOME, Lake's artifact cache off) " ++
          "+ its first `error:` line, Lake's progress relayed through the line rule; the load " ++
          "(`importModules` over the built oleans) + the facts read from that environment " ++
          "(declarations, marks, module imports + files, entry files, ABI application types, " ++
          "spec-type comparisons), the axioms each `FvdepProofs` theorem rests on, the registry " ++
          "record fields, the kernel's verdict on each certificate literal (`Kernel.check` + " ++
          "`isDefEq`, synchronous); the kernel's replay of every loaded library declaration in " ++
          "the environment before it (`FvdepIO.Replay`, `Kernel.Environment.replay`): the " ++
          "accepted names or the first rejection; `index.json`'s + `lifecycle-v1.json`'s reads " ++
          "(`--check`) + replaces (`FvdepIO.Sys`; U11 A3)"
      reason :=
        "the toolchain's environment, its kernel + Lake as a process have no Lean semantics to " ++
          "prove against: the observations are the plan claims' premise " ++
          "(Decisions U4 C-rules: `Facts`); tested by tester-5's blind suite (stage " ++
          "`index-suite`, 701 cases through the built `fvdep`: each C9 refusal class with its " ++
          "message, the schema-1 bytes + the entry count, identity (digest inputs: comments, " ++
          "proofs + unrelated entries), purity (planted artifacts, environment + an absolute " ++
          "path leave the bytes unchanged; `--check` + drift leave `index.json` untouched), two " ++
          "concurrent runs, load + write faults injected by an `LD_PRELOAD` library, Lake's " ++
          "progress through the line rule) + `tests/cli/smoke.sh` (`index --help`, `help " ++
          "index`, usage)"
      ruling := "`fvdep index`'s observation filler (tested)"
      boundary := [] },
    { id := "literal"
      what :=
        "literal data: the version string `Fvdep.version` + `fvdep trust`'s reasons " ++
          "(`FvdepCore.Trust.residues`)"
      reason :=
        "a constant has no behaviour to prove; the gate's `meta` stage holds the version equal " ++
          "to both lakefiles, stage `coverage`'s `--trust` the reasons' ids equal to this " ++
          "registry's (in order), each one line of printable ASCII (contract U7 B·T T2)"
      ruling := "Literal data (the version string) is checked by the gate's `meta` stage"
      boundary := [] },
    { id := "bwrap"
      what :=
        "bubblewrap (≥ 0.8.0): how it reads the arguments fvdep emits (`bwrapRead`: each option " ++
          "by its name + arity, `--` ends the options) + what each operation does (namespaces, " ++
          "read-only binds, sized tmpfs, read-only remounts, the status lines on descriptor 3)"
      reason :=
        "an OS tool with no Lean semantics; the claims hold the arguments fvdep builds against " ++
          "a model of bwrap's reading, written from its manual (bubblewrap 0.11.1); the CI " ++
          "smoke + U5-B's isolation tests (G1) check the real tool on vflab + the CI runner"
      ruling := "bwrap"
      boundary := [] },
    { id := "lean-toolchain"
      what :=
        "`lean` + `leanexport` as processes: a compile's exit code (Lean refusing its input " ++
          "exits 1), its outputs + diagnostics, the export's bytes"
      reason :=
        "the toolchain is trusted (Decisions `Self-verification scope`: Lean parser, " ++
          "elaborator + exporter); P5's verdicts map its exit codes, tested by tester-6's blind " ++
          "suite through `fvdep-dev` (U5-D)"
      ruling := "Lean parser, elaborator + exporter"
      boundary := [] },
    { id := "cache-fs"
      what :=
        "the build cache's filesystem effects: publication (temp, fsync, rename, directory " ++
          "fsync), per-key locks + pins, the observed entry listings + use stamps eviction + " ++
          "validation decide over"
      reason :=
        "filesystem semantics have no Lean model here; the pure policies decide over observed " ++
          "state (K5, K6), the effects are tested by K7's work counts + tester-6's cache cases " ++
          "(U5-C)"
      ruling := "the build cache's filesystem effects"
      boundary := [``FvdepIO.Cache.link, ``FvdepIO.Cache.touch, ``FvdepIO.Cache.openFiles] },
    { id := "kernels"
      what :=
        "the three kernels as processes — leanchecker, con-leche `--verified`, NanoDa in " ++
          "strict axiom mode: each one's verdict on e2 + the bytes it prints"
      reason :=
        "external checkers fvdep runs, trusted by diversity (Decisions `Verification profile`: " ++
          "Lean's default kernel, con-leche's machine-checked consistency theorem for " ++
          "`--verified`, NanoDa an independent implementation); K2's table maps each exit code " ++
          "+ output (texts from the toolchain's sources, each class measured on the pinned " ++
          "binaries: C's raw controls, stage `verification-canaries`, + `R.forged`); " ++
          "C's " ++
          "canaries run each against known-good + known-false inputs"
      ruling := "kernels (diversity above)"
      boundary := [] },
    { id := "export-parse"
      what :=
        "each other kernel's own reading of the export file: con-leche's + NanoDa's parsers of " ++
          "e2 (fvdep's reader = Lean's `LeanExport.parseStream` on the accepted subset, X9)"
      reason :=
        "the other kernels' parsers are their own code, outside fvdep: X9 differential-tests " ++
          "fvdep's projection against Lean's reader alone (`lake test` over the `export-decode` " ++
          "corpus + the launch exports); C's canaries reach each kernel's parser on known-good " ++
          "+ known-false inputs"
      ruling := "the other kernels' parsers assumed (residue `export-parse`)"
      boundary := [] },
    { id := "toolchain-install"
      what :=
        "the toolchain install the kernel steps bind read-only: the files T1 fingerprinted stay " ++
          "the bytes of its last full hash (T1 reuses its cache record while the tree's stat " ++
          "stamp holds: the stamp detects a change, it is no content identity) + the three " ++
          "binaries K4 hashes in this command stay those bytes through each step's bind"
      reason :=
        "the user's own files + fvdep's own cache record (contract U7 K4: a modification of " ++
          "one's own toolchain or cache that keeps T1's stat stamp is outside the threat " ++
          "model); T1's stamp + K4's per-command rehash of the three binaries"
      ruling := "premise `toolchain-install`"
      boundary := [] },
    { id := "kernel-steps"
      what :=
        "`FvdepIO.Judge`'s IO: the three kernel binaries hashed, e2 + NanoDa's config + D3's " ++
          "stubs staged into a fresh directory (the copy re-hashed), each kernel step through " ++
          "`FvdepIO.Sandbox.run`"
      reason :=
        "filesystem + process effects without a Lean model; the pin decision (`pinCheck`) + " ++
          "the status table (`kernelStatus`) are pure + claimed; the IO is tested by `lake " ++
          "test`'s `judge D3` stub kernels through the real runner + `judge K4` on the " ++
          "installed toolchain (vflab + CI)"
      ruling := "the IO interpreter's effect → primitive mapping (tested)"
      boundary := [] },
    { id := "recheck-runner"
      what :=
        "the pinned package `fvaRecheck` (veriformatics/fva) around its classifier: the " ++
          "request's check, the pins' comparison, the export's staged copy + its digest check, " ++
          "NanoDa's config file, the launches' order, an invocation's identity"
      reason :=
        "IO + helper code a shared package owns (its own suite in fva; compiled here from its " ++
          "pinned commit, hashed by the profile's freeze); what a verdict reads of it is " ++
          "claimed: `requestExact`, `attemptExact`, `classifierExact`, `ruleExact`; the rest " ++
          "is tested by `lake test`'s `judge` cases through the package + the canaries"
      ruling := "residue `recheck-runner`"
      boundary := [] },
    { id := "sandbox-spawn"
      what :=
        "the sandbox runner's IO: `c/fvdep_spawn.c`'s supervisor exports (bwrap by " ++
          "`posix_spawn` with four pipes above descriptor 4, every descriptor ≥ 5 closed " ++
          "(`closefrom`, resolved at run time: absent → `ENOSYS`, never a spawn), an empty " ++
          "environment, every signal at its default + unmasked; poll, kill, waitpid) + " ++
          "`FvdepIO.Sandbox` (the pumps, the deadline's SIGKILL + a 5 s drain bound, the " ++
          "observation handed to the proven `classify` + `read`)"
      reason :=
        "C + the OS have no Lean semantics: each export is one reviewed call; the outcome + " ++
          "frame reading over the runner's observations are proven (rows `FvdepCore.Sandbox`, " ++
          "`FvdepCore.Step`); the IO is tested by tester-6's blind D2 cases (stage " ++
          "`sandbox-suite`) + the isolation cases (stage `isolation`, each killed by a mutant " ++
          "of `tests/isolation/mutants.py`)"
      ruling := "the sandbox spawn shim"
      boundary :=
        [``FvdepIO.Spawn.bwrap, ``FvdepIO.Spawn.poll, ``FvdepIO.Spawn.kill, ``FvdepIO.Spawn.wait] },
    { id := "step-helper"
      what :=
        "`fvdep-step`, PID 2 of every step: its arguments, non-dumpable, descriptor 4 taken " ++
          "only as an inherited pipe, `RLIMIT_CORE` = 1 + `RLIMIT_FSIZE`, the output " ++
          "directories, its child (`posix_spawnp`), the kill-all (refused in C unless PID 2), " ++
          "the `statvfs` samples, the regular files under `/fvdep/work/out` read without " ++
          "following a link, the frame written on descriptor 4"
      reason :=
        "C + the OS have no Lean semantics: the frame it writes reads back exactly (row " ++
          "`FvdepCore.Step`, `frameRead`); its IO is tested by the isolation cases (stage " ++
          "`isolation`: G1.helper, G1.grandchild, G1.core, G4.file-cap, R8.channel, " ++
          "G1.killall-guard, each killed by a mutant) + tester-6's D2 frame cases"
      ruling := "the step helper's IO"
      boundary :=
        [``FvdepIO.Spawn.nodump, ``FvdepIO.Spawn.channel, ``FvdepIO.Spawn.coreLimit,
          ``FvdepIO.Spawn.fileLimit, ``FvdepIO.Spawn.spawn, ``FvdepIO.Spawn.killAll,
          ``FvdepIO.Spawn.available, ``FvdepIO.Spawn.openRegular] },
    { id := "project-snapshot"
      what :=
        "the project snapshot's reads: `c/fvdep_snapshot.c`'s `openat` of one plain path " ++
          "component (`O_NOFOLLOW`, `O_NONBLOCK`, `O_NOCTTY`, `O_CLOEXEC`; any other name → " ++
          "`EINVAL`) + `fstat` on its descriptor, the project directory's open, the reads " ++
          "under their caps, every descriptor closed on every path (`FvdepIO.Snapshot.walk`); " ++
          "admission's capture (U7 B2): a directory's names by `fdopendir` of a `dup` + " ++
          "`readdir`, each name opened as above, `fstat`'s `st_nlink` (`capture`)"
      reason :=
        "C + the OS have no Lean semantics: the export is one reviewed `openat` + `fstat` " ++
          "pair; each step's decision is pure (`snapNames`, `snapDecide`, `snapRead`); the IO " ++
          "is tested by `lake test`'s snapshot cases (a link at the file or on the way, a FIFO " ++
          "without a writer, a socket, a directory as the file, a file on the way, missing " ++
          "paths, names outside T3's grammar, both caps at n and n + 1, the shim's name " ++
          "guard, descriptors on every path)"
      ruling := "the project snapshot's reads"
      boundary :=
        [``FvdepIO.Snapshot.openAt, ``FvdepIO.Snapshot.namesAt, ``FvdepIO.Snapshot.nlinkAt] },
    { id := "failure-bundle"
      what :=
        "B1's reason text (`FvdepCore.Bundle.reason`: a failed step's first error diagnostic — " ++
          "its project path + line when it has a position, its message alone when not —, else " ++
          "the tool's exit code); B2's bundles = the dev driver's " ++
          "(`FvdepDev.Bundle.write`: `fvdep-dev phase check` writes, `phase rerun` " ++
          "re-executes), never a shipped command's"
      reason :=
        "presentation: no verdict reads a reason's text (P5 classifies; a `failed` reason's " ++
          "text = B1's presentation, like U3's render ruling); tested by `lake test` (reason, " ++
          "picks) + tester-6's bundle cases through the dev driver (B.retention; B.complete + " ++
          "B.incomplete with D4)"
      ruling := "B1's failure reason text"
      boundary := [] },
    { id := "git"
      what :=
        "git as a process (U5b L3–L4): `c/fvdep_spawn.c`'s `fvdep_spawn_proc` " ++
          "(`posix_spawnp` through the caller's `PATH`, its own process group, an exact " ++
          "environment, stdin from a file or `/dev/null`, stdout + stderr pipes above " ++
          "descriptor 2, every descriptor ≥ 3 closed, the group recorded before it returns) " ++
          "+ `fvdep_spawn_killpg` (0, 1, a negative value + the caller's own group refused) " ++
          "+ `fvdep_spawn_git_wait` (`waitid` with `WNOWAIT`, the group forgotten while its " ++
          "leader is a zombie, then `waitpid`) + L3's interrupt forwarding (SIGHUP, SIGINT, " ++
          "SIGQUIT + SIGTERM at their default disposition: every recorded group killed, then " ++
          "the signal's default action) + `FvdepIO.Git.run` (the pumps, stdout's cap, " ++
          "stderr's head, the group killed at the deadline or past the cap while a stream is " ++
          "open, before the reap, " ++
          "a 5 s drain bound) + what git does with L3's configuration over a remote (fetch + " ++
          "fsck, `cat-file`, `rev-parse`, `ls-tree`) + `fvdep-grow`'s git runs over its local " ++
          "growth repository (`FvdepIO.Grow.git`, contract U13 G1–G2: `Base.env` = L3's list " ++
          "for a local repository + `GIT_NO_REPLACE_OBJECTS=1`, the plan's argv with G1's " ++
          "options first)"
      reason :=
        "an external program over a remote, with no Lean semantics: its two machine outputs " ++
          "are read by proved readers (`parseTree`, `parseBatch`) + the selection decided by " ++
          "the proved tables; tested by `lake test`'s library cases (real git over local " ++
          "fixture repositories: head, pin, warm pin, offline head, never fetched, received " ++
          "failures; " ++
          "the transport classifier over git 2.53.0's measured lines; a fake git: the exact " ++
          "environment + argv, the deadline's group kill, diagnostics scrubbed + escaped; the " ++
          "interrupt cases: each forwarded signal mid-fetch ends fvdep by that signal + leaves " ++
          "no process of git's group, an ignored SIGINT stays ignored, 20 runs in one process " ++
          "each start; their hand mutants all killed) + tester-7's L cases (U5b-O); growth's G2 " ++
          "reads (U13-P3): the plan decides over each run's observation (`Base`: data tier, " ++
          "`lake test` GrowNextT) + a fake git first on `PATH` pins the plan's argv + the " ++
          "interpreter's environment (through `fvdep-dev grow`) + git's stderr bound"
      ruling := "`git` (an external program over a remote)"
      boundary := [``FvdepIO.Git.spawn, ``FvdepIO.Git.killGroup, ``FvdepIO.Git.wait] },
    { id := "library-store"
      what :=
        "the library store's filesystem effects (U5b L2, L5) + P1–P2's reads: the lock " ++
          "(`flock` polled within `lockSeconds`), stale temps removed, staging (files written " ++
          "0644 + fsynced, directories fsynced, the `.complete` marker last), the rename + " ++
          "`trees/` fsync, `head.json`'s F2 replace + read, links never followed when removing; " ++
          "each `fvdep.toml` candidate by `lstat`, the chosen one read through U3's reader; " ++
          "U11 L1–L5: the v2 store, its lock as the effects `storeLock` + `storeUnlock` (a lock " ++
          "still held at the run's end released by the interpreter), `lifecycle.json`'s F2 replace"
      reason :=
        "filesystem semantics have no Lean model here; the selection + every refusal over the " ++
          "observed state are the proved tables (`start`, `afterPin`, `afterHead`) or tested " ++
          "texts; tested by `lake test`'s library cases (layout + modes, incomplete trees " ++
          "rebuilt, damaged records, the lock's timeout, a pin's warm serve) + tester-7's L + P " ++
          "cases (U5b-O) + tester-14's `fetch.` cases (U11-D1)"
      ruling := "`library-store` (filesystem effects)"
      boundary := [] },
    { id := "oracle-driver"
      what :=
        "the evaluation step's driver (U5b W5, V3; `fvdep oracle` + U8 C7's differential arm in " ++
          "`check`, `lock` + `upgrade`) + " ++
          "U10 C6's sample driver (`sampleText`: `Sample.emit` over the model, samples + " ++
          "witnesses, the `Args` instance its signature picks; `fvdep profile … --check`'s " ++
          "sample step): " ++
          "`Driver.lean`'s file IO (`requests.txt` " ++
          "read, `/fvdep/work/out/replies.txt` written), the one generated line naming `@S.fn`, " ++
          "type-class resolution choosing W's `Native`/`Answer`/`Serve` instances for the " ++
          "spec's argument + result types (the bodies of `answer` + those instances, the " ++
          "dictionaries supplied: `ServeClaims`), the toolchain elaborating + interpreting the " ++
          "text (`lean --run`) inside a U5 step over the snapshot's view"
      reason :=
        "the step runs the snapshot's code under the toolchain, + fvdep owns no proof of Lean's " ++
          "elaborator or interpreter; the conversions it runs are W's proved functions, shipped " ++
          "as their source (`include_str` + `lake test`'s Q4 byte check); tested by tester-7's " ++
          "W cases (one fixture entry per served representation, a 3-argument implicit-binder " ++
          "one, generated values vs independent references) + tester-1's `oracle.*` cases"
      ruling := "`oracle-driver` (the toolchain elaborating + interpreting the driver text)"
      boundary := [] },
    { id := "observe-driver"
      what :=
        "the observation step's driver (U7 Part B B4a): `Driver.lean`'s file IO (`request.json` " ++
          "read, the answers written to `/fvdep/work/out/observe.json`), the toolchain " ++
          "elaborating + interpreting the text (`lean --run`) inside a U5 step over the frozen " ++
          "view, `importModules` of `Fvdep` + `FvdepPreview` at run time + the environment's " ++
          "answers (`find?`, module indices, `isUnsafe`/`isPartial`, `implemented_by`, " ++
          "`extern`, noncomputable, `Kernel.check`, `Kernel.isDefEq`, structure fields)"
      reason :=
        "the answers are the toolchain's (fvdep owns no proof of Lean's elaborator, " ++
          "interpreter, importer or kernel API); the codecs + V5's criterion it runs are the " ++
          "proved functions, shipped as their source (`include_str` + `lake test`'s Q4 byte " ++
          "check); tested by `lake test`'s driver case (`lean --run` over the built library " ++
          "prints the bytes the same queries answer in process)"
      ruling := "residue `observe-driver`"
      boundary := [] },
    { id := "workflow-io"
      what :=
        "the project commands' workflow effects (`FvdepIO.Workflow`: `fvdep init`, `check`, " ++
          "`lock`, `status`, `upgrade`, `outdated`, `fetch`, `list`, `show`, `brief`, `diff`, " ++
          "`build-lib`, `build-wasm`, `profile --check` + `scan`): each " ++
          "effect → its IO — E1's place (U12: `realpath` — a failure's cause from the " ++
          "operand's own `stat` when that fails, else a generic fault —, `stat` of `<dir>/.` " ++
          "+ the cache root resolved, nothing " ++
          "created), the cache's destinations, S1's capture, T1's tools, the library's " ++
          "rows, K2's discovery, K3's fills + views, the export, parse, phase + kernel steps, " ++
          "the clock, the writer lock's guard, the replace in the guarded directory, a " ++
          "differential module's view, exports + the oracle's evaluation step (C7), " ++
          "`build-lib`'s + `build-wasm`'s output directory (U9 O, U21 O; their build steps = " ++
          "residues `c-build`, `wasm-build`), step T's run (U21 T), `profile " ++
          "--check`'s sample step (U10 C6) — under per-module run namespaces; the adapter step " ++
          "+ its frame = residue `adapter-step`; the library store's lock release (U11 L5: " ++
          "`storeUnlock` — the interpreter forgets the held handle before its `unlock`, so the " ++
          "handle drops + its descriptor's close releases the `flock` lock whatever `LOCK_UN` " ++
          "answers: inferred from flock(2) — a lock ends at `LOCK_UN` or when every descriptor " ++
          "of its open file closes; the handle opens close-on-exec, never duplicated —, " ++
          "unmeasured)"
      reason :=
        "an IO primitive has no Lean semantics to prove against; the plan's decisions over " ++
          "the answers are the claims (`checkOrder` … `checkResults`, `lockOrder` … " ++
          "`lockResults`); tested by the workflow suite (`fvdep check` + `fvdep lock` end to " ++
          "end: the launch project PROVEN, a barrier refusal with no later step, a commit + " ++
          "its bytes, the residue cases: the guard's node kinds, another writer, commit " ++
          "faults) + interpreter mutants; E1's place by the scan suite's `environment.` cases + " ++
          "tests/cli/smoke.sh"
      ruling := "residue `workflow-io`"
      boundary := [] },
    { id := "lock-receipts"
      what :=
        "`fvdep status`'s judgment over `fvdep.lock`'s receipts (+ `build-lib`'s, " ++
          "`build-wasm`'s): a " ++
          "receipt it reads — D4 validates its shape + its digests' form — was written by " ++
          "`fvdep lock` or `fvdep upgrade` (U11 U2) after a passing check"
      reason :=
        "a receipt's history is no property of its bytes: an edited lock can carry any " ++
          "well-formed receipt; when the files agree + a receipt names the current verification " ++
          "profile, `status` compares a proof module's current inputs with the receipt's, never " ++
          "re-judges its proof; `check` re-derives every verdict; tested by the " ++
          "workflow suite (`lock`, then `status` DELIVERED; a changed source = stale; an older " ++
          "verification profile)"
      ruling := "residue `lock-receipts`"
      boundary := [] },
    { id := "adapter-step"
      what :=
        "the adapter step (U8 C10; the differential modules of `check`, `lock` + `upgrade`): " ++
          "the named files' capture (each argv path walked component " ++
          "by component without following a link, S1's caps) + its re-read after the run, the " ++
          "request lines staged, one runner step (bwrap per `adapterArgs`: the project + the " ++
          "usable `PATH` directories read-only — `pathCandidate`'s rule —, tmpfs `/tmp` + " ++
          "`/fvdep/work`, no network; the helper's arguments — `helperArgs`: the `--stdin` + " ++
          "`--stdout-file` bindings, `RLIMIT_FSIZE` = 8 MiB + 1 — + the step's `limits`: the " ++
          "deadline + caps), the replies + the process's end read back from the helper's frame"
      reason :=
        "an IO primitive has no Lean semantics to prove against, + the frame attributes the " ++
          "named files' captured bytes, not what the adapter read (premise: the project stays " ++
          "unchanged during the check); the step's bwrap arguments are claimed (`adapterArgs`' " ++
          "rows) + the pairing of its replies too (`pairExact`, `compareVerdict`), each reply " ++
          "line read by the claimed `decodeReply`; tested by tester-11's `adapter.` group " ++
          "(containment, the frame's digest, named-file refusals, a change during the run, a " ++
          "nonzero exit, a signal, the deadline) + MAIN's `W.adapter.setup` (a refused start) " ++
          "+ tester-1's differential cases"
      ruling := "residue `adapter-step`"
      boundary := [] },
    { id := "c-shim"
      what :=
        "the C shim (U9 S): the shared helper `libfvdep_shim.so.1` + the per-module stub " ++
          "(sources `c/clib/`, embedded as `FvdepCore.CLib.Shim.sources`): one dispatcher " ++
          "thread per process running every initializer + call, the owner pid's " ++
          "compare-and-swap, the status order, the shim-id handshake, poisoning"
      reason :=
        "C a library's caller runs, outside any Lean semantics; tested: `lake test` (the " ++
          "embedded text = `c/clib/`), tester-12's blind `tests/clib/` suite (U9-D2), G4's " ++
          "sanitizer lane + fuzz `c-shim`, G3's differential (U9-E); stays out of every " ++
          "`check`, `lock` + `status` trusted base (contract U9 L)"
      ruling := "residue `c-shim`"
      boundary := [] },
    { id := "c-build"
      what :=
        "recipe `fvdep/c-build/1` (U9 C, P2): the toolchain's leanc, clang + ld.lld " ++
          "compiling + linking the closure's phase-1 C with the shim in one sandbox step over " ++
          "P2's closed view (`FvdepCore.CLib.Recipe`, `.Native`; `FvdepIO.CLib`: the " ++
          "pins observed afresh, the view staged as regular copies + validated at each use, " ++
          "the step + its verdict)"
      reason :=
        "the Lean compiler's assumption extended to its C toolchain: no proof covers compiled " ++
          "code; its files are pinned by SHA-256 (P2's manifest, qualified by tracing the step " ++
          "per process: `tools/clib-native.sh`); the dynamic loader's host directories stay " ++
          "visible (residue `os`); tested by `lake test` (the recipe, the verdict, the " ++
          "view's inventory) + C4's repeatability; stays out of every `check`, `lock` + " ++
          "`status` trusted base (contract U9 L)"
      ruling := "residue `c-build`"
      boundary := [] },
    { id := "bindings"
      what :=
        "the bindings (Decisions C-library delivery: the consumer's glue): code that loads a " ++
          "`build-lib` library into another language + converts its values to the C ABI's " ++
          "bytes + back — the example bindings `examples/bindings/{python,node,rust}` + a " ++
          "consumer's own"
      reason :=
        "code outside fvdep's Lean (Python, JavaScript, Rust or the consumer's language): no " ++
          "proof covers it; the examples are tested by stage `clib` (G3: each binding's " ++
          "boundary program vs `tests/library/reference.py`, its adapter's differential run " ++
          "vs the spec oracle, the swapped-library control) + their hand mutants (U9-E); stays " ++
          "out of every `check`, `lock`, `status`, `upgrade`, `build-lib` + `build-wasm` " ++
          "`Trusted base:` " ++
          "list (contract U9 L); `build-lib`'s `C-ABI delivery also trusts` line names it " ++
          "(\"your binding glue\")"
      ruling := "residue `bindings`"
      boundary := [] },
    { id := "growth-io"
      what :=
        "`fvdep-grow`'s growth effects (`FvdepIO.Grow`, contract U13): each effect → its IO — " ++
          "`FVDEP_GROWTH_STATE`, the state root's `lstat` + `mkdir` (mode 0750), the clock " ++
          "(the system's; the dev seam's listed times), the lock files (`lstat` first: a node " ++
          "that is no regular file = a fault; `open` with `O_CREAT | O_NOFOLLOW`, `flock` " ++
          "non-blocking, held until its `unlock` or the run's end), `state.json`'s replace " ++
          "(U3 F2, then mode 0644), `statvfs` (`FvdepIO.Grow.statvfs`: `f_bavail` + " ++
          "`f_frsize`), the staging directories (created dot-led, their `.owner` lock taken, " ++
          "then renamed into view, a creation meeting `stage/`'s removal tried again; removed " ++
          "never through a link, then `stage/` when that left it empty (F3, U13-P3); F3's " ++
          "sweep under each free `.owner`), a git run (`FvdepIO.Git.run` under `Base.env`: " ++
          "residue `git`), the monotonic clock, an immutable file's publish (absent = U3 F2's " ++
          "replace, then mode 0644; present = U5 S1's read), F3's listing (`FvdepIO.Grow.list`: " ++
          "the root opened, each component `openat` without following — an absent one = " ++
          "absent, a link or another non-directory = not a directory —, the names, each " ++
          "`fstatat` without following: `FvdepIO.Grow.lstatAt`), the attempt files (`remove`, " ++
          "`mkdirs`, `put`: each component on the way `lstat`ed, never through a link; a " ++
          "directory created with mode 0700 + its parent `fsync`ed; a file = U3 F2's replace, " ++
          "then mode 0600), an admission directory under `admit/` (created as a staging " ++
          "directory, its name led by the attempt's number), an attempt's leftover ones removed " ++
          "under each free `.owner`, the admission's cache root (`FvdepIO.Admit.State.cache`); " ++
          "an HTTP request = residue `http`; every non-growth effect = `FvdepIO.perform`'s " ++
          "(residue `interpreter`)"
      reason :=
        "an IO primitive has no Lean semantics to prove against; the plans' decisions over the " ++
          "answers are the claims (each command's rows); tested by tester-1's " ++
          "`growth.` cases, tester-16's blind growth suite (`tests/growth/`, development " ++
          "evidence until U13-X merges it) + `lake test`; stays out of every `check`, " ++
          "`lock`, `status`, `upgrade` + `build-lib` `Trusted base:` list (fvdep-grow's " ++
          "own effects)"
      ruling := "residue `growth-io`"
      boundary := [``FvdepIO.Grow.statvfs, ``FvdepIO.Grow.lstatAt] },
    { id := "http"
      what :=
        "`fvdep-grow`'s HTTP requests (`FvdepIO.Http`, contract U13 I7): one `curl` from " ++
          "`PATH` per request — argv without a shell, the environment `LANG=C` + `PATH` " ++
          "alone, its own process group (`FvdepIO.Git.spawn`: interrupts forwarded), stdin " ++
          "`/dev/null`, stdout = the written status, stderr's head, a backstop 10 s past " ++
          "`--max-time` while a stream is open (a program that closed both + stayed alive is " ++
          "waited for: `.agent/deferred.md`) — into a staging directory's `answer` file (an " ++
          "earlier one removed first)"
      reason :=
        "an external program over the network: no proof covers curl, TLS or the servers; the " ++
          "plan decides over the observation (the status, the accepted set, the answer's cap — " ++
          "`start`'s archives + `input`: `requestShape`; the registry: `fetchShape`; `rank`'s " ++
          "requests = data tier, their effects `fetchAllowed`'s); tested by tester-16's blind " ++
          "growth suite (a curl shim logging each argv + its environment, development evidence " ++
          "until U13-X merges it), `lake test` + a live run against npm + ecosyste.ms (U13-P2); " ++
          "stays out of every `check`, `lock`, `status`, `upgrade` + `build-lib` `Trusted " ++
          "base:` list (fvdep-grow's own effects)"
      ruling := "residue `http`"
      boundary := [] },
    { id := "verdict-store"
      what :=
        "`<cache>/verdict/v1`'s files (contract U7 K5b): that each was written by an fvdep of " ++
          "this user after the kernel accepted; their reads, temp files + renames"
      reason :=
        "the user's own cache directory: who can write there can replace fvdep itself, + no " ++
          "sandbox step reaches it; what a file can answer is claimed (`keptLocal`: one key; " ++
          "`keptAccepts`; `keptWritten`), the IO tested by `lake test`'s `judge K5b` case (a " ++
          "planted stale, cut or foreign file answers nothing) + `admit.control.kept-verdicts`; " ++
          "read by " ++
          "`fvdep admit` + `fvdep-grow admit` alone, which say so on stderr: consumer " ++
          "checks + the gate's admission (a fresh cache) run every kernel"
      ruling := "residue `verdict-store`"
      boundary := [] },
    { id := "wasm-build"
      what :=
        "recipe `fvdep/wasm-build/1` (U21 T, S3, C): step T's program (`FvdepIO.Wasm.Emit`: " ++
          "which " ++
          "modules of Init + Std the programs' code reaches, their C made anew by the " ++
          "toolchain's compiler), the premise that a set of C definitions closed under its " ++
          "references computes what it computes in the whole files (S3), the toolchain's clang " ++
          "+ " ++
          "wasm-ld over the one C text in one sandbox step over P2's closed view " ++
          "(`FvdepCore.Wasm.Build`)"
      reason :=
        "the Lean compiler's assumption extended to its C toolchain: no proof covers compiled " ++
          "code; the files of clang + wasm-ld are pinned by SHA-256 (P2's manifest), the " ++
          "compiled form of every module made anew = the installed one (T2); what the slice " ++
          "holds is proven (`sliceExact`), what the linked bytes may reach is read (M1: " ++
          "`moduleExact`); tested by `lake test`'s `wasm build:` cases, the built modules " ++
          "against the spec oracle in Node + browsers (stage `wasm-suite`) + C4's " ++
          "repeatability; stays out of every other command's trusted base (contract U21 A3); " ++
          "`build-wasm`'s `WebAssembly delivery also trusts` line names it"
      ruling := "residue `wasm-build`"
      boundary := [] },
    { id := "wasm-runtime"
      what :=
        "`fvdep/wasm-runtime/1` (U21 W): `c/wasm/`, fvdep's own C beside every program in the " ++
          "module — memory, reference counts, closures, strings, arrays, numbers, the entry — " ++
          "with `lean.h`'s inline functions in their 32-bit form"
      reason :=
        "C outside fvdep's Lean, but for `digits.c` = Lean's C of `FvdepCore.Wasm.Number`: " ++
          "proofs cover what that arithmetic on big numbers answers (U27), none the C around " ++
          "it, the rest of the runtime, its limits or the compiled file (possible with fva: " ++
          "`.agent/deferred.md`); tested by stage `wasm-runtime` (every function that a program " ++
          "may call against Lean's own runtime, sanitizers, the 32-bit form in Node, one-line " ++
          "faults each found) + a weekly fuzz campaign; a function that no lane runs is refused " ++
          "by name (S5: `sliceStops`)"
      ruling := "residue `wasm-runtime`"
      boundary := [] },
    { id := "wasm-loader"
      what :=
        "`<name>.mjs` (U21 L: `FvdepCore.Wasm.Loader`, `loader.mjs`): the JavaScript that turns " ++
          "strings + bytes into the module's memory + back, + the engine that runs both files " ++
          "(its WebAssembly, its JavaScript)"
      reason :=
        "code outside fvdep's Lean: no proof covers it; tested as written by stage `wasm-suite` " ++
          "(the built files in the oldest supported Node + the newest, Chrome + Firefox: each " ++
          "function against the spec oracle + an independent reference, L1 to L4's rules, a " ++
          "planted fault red)"
      ruling := "residue `wasm-loader`"
      boundary := [] }]

def cliRow : Row :=
  { component := `FvdepCore.Cli
    contract := "U1 K2; docs/interface.md §1–§2; U2 X5"
    claim :=
      "Outside the routed plans (`Cli.PlanArgs`: each line it routes runs as its own plan, " ++
        "each plan its own row), every invocation writes one stream alone: exit 0 with stderr " ++
        "empty, or exit 2 with its usage on stderr (`usageOf`: a command's own usage for a " ++
        "line of that command, `commandUsage`, else fvdep's) + stdout empty. The plan performs " ++
        "exactly the outcome's outputs (stdout, then stderr), an interrupted run a prefix of " ++
        "them; it never reads or replaces a file. The usage refusal the leading-refusal claims " ++
        "name = an empty stdout, fvdep's usage on stderr, exit 2 (`cliUsageErrorExact`). " ++
        "`--json` for `show`, `profile` + `admit` = the option written apart (`cliJson`: " ++
        "before a standalone `--`, never an option's value)."
    claims :=
      [(``cliStreams, ``Cli.run_streams), (``cliPlanComplete, ``Cli.plan_complete),
        (``cliPlanInterrupted, ``Cli.plan_interrupted), (``cliUsageErrorExact, ``Cli.usageError_eq),
        (``cliJson, ``FvdepAudit.Doc.Answer.Proof.takeJson_exact)]
    subject := ``Cli.plan
    path := [``main, ``Cli.plan]
    noCaller := ""
    residue := ["interpreter", "sha", "runtime"]
    unproven := [] }

/-- U7 Part B B·T: `fvdep trust`'s text (tested data). -/
def trustRow : Row :=
  { component := `FvdepCore.Trust
    contract := "U7 Part B B·T; docs/interface.md §3"
    claim :=
      "`fvdep trust` = T1's lines from the compiled-in `verification` (the profile id, " ++
        "the toolchain, " ++
        "each kernel's command + pinned SHA-256 + deadline + threads in U2's order, the axioms, " ++
        "the export format, the implementation profile + its freeze, the opaques, the canaries, " ++
        "W), then `Trusted residue:` + one `<id>: <reason>` line per residue in the ledger's " ++
        "order (`residues`: the ids = this registry's, stage `coverage`'s `--trust`)."
    claims := []
    subject := ``FvdepCore.Trust.text
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := ["literal"] }

/-- U7 Part B B·T: `fvdep trust --json`. -/
def trustJsonRow : Row :=
  { component := `FvdepCore.Trust
    contract := "U7 Part B B·T; docs/interface.md §6"
    claim :=
      "`fvdep trust --json` = one envelope (`trustJsonOrder`) holding the " ++
        "profile's persisted form " ++
        "+ each residue with its reason, or fvdep's `internal` fault when the document would " ++
        "leave schema 1 (`trustJsonResults`); the line is routed to this plan over " ++
        "`verification` (`cliTrust`). The reasons = tested data (the text row)."
    claims :=
      [(``JsonClaims.trustJsonOrder, ``FvdepAudit.Trust.Json.trust_exact),
        (``JsonClaims.trustJsonResults, ``FvdepAudit.Trust.Json.trust_results),
        (``cliTrust, ``Cli.plan_trust)]
    subject := ``FvdepCore.Trust.jsonPlan
    path := [``main, ``Cli.plan, ``FvdepCore.Trust.jsonPlan]
    noCaller := ""
    residue := ["interpreter", "sha", "runtime", "os"]
    unproven := ["literal"] }

/-- U8 J1: `--json`'s writes. -/
def jsonWritesRow : Row :=
  { component := `FvdepCore.Doc.Answer
    contract := "U8 J1, J2; docs/interface.md §1, §6"
    claim :=
      "`--json`'s writes = the stderr lines, then the envelope, the last write, + the " ++
        "envelope's exit (`documentExact`), `trust`'s among them (`trustJsonDocument`, " ++
        "`cliTrust`); the layout check behind every report's envelope, `fvdep-grow`'s " ++
        "included, = J2's (`sealedExact`)."
    claims :=
      [(``cliTrust, ``Cli.plan_trust),
        (``JsonClaims.trustJsonDocument, ``FvdepAudit.Trust.Json.trust_document),
        (``JsonClaims.documentExact, ``FvdepAudit.Doc.Answer.Proof.runs_document),
        (``JsonClaims.sealedExact, ``FvdepAudit.Doc.Answer.Proof.sealed_exact)]
    subject := ``FvdepCore.Doc.Answer.document
    path := [``main, ``Cli.plan, ``FvdepCore.Trust.jsonPlan, ``FvdepCore.Doc.Answer.document]
    noCaller := ""
    residue := ["interpreter", "sha", "runtime", "os"]
    unproven := [] }

def planRow : Row :=
  { component := `FvdepCore.Plan
    contract := "U2 X1"
    claim :=
      "The trace semantics of effect plans: a finished plan performs nothing; a step is " ++
        "interrupted or performs its effect with a fitting response; runs of `p >>= f` " ++
        "decompose into runs of `p` and of `f`."
    claims :=
      [(``planPure, ``Plan.runs_pure_iff), (``planStep, ``Plan.runs_step_iff),
        (``planBindSome, ``Plan.runs_bind_some), (``planBindNone, ``Plan.runs_bind_none)]
    subject := ``Plan.bind
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def interpreterRow : Row :=
  { component := `FvdepIO.Run
    contract := "U1 K2 (failed output write → exit 2); U2 X6; U8 K1, W1"
    claim :=
      "`main`'s interpreter performs each effect on the real streams; a failed output write " ++
        "exits 2, with `Could not write the output: <reason>.` on stderr unless the reader " ++
        "closed the pipe; a `guard` holds the project's writer lock (U3 F) over every " ++
        "effect of the plan's rest (its output writes included; the output-failure " ++
        "diagnostic follows the release); a `replace` of `fvdep.lock` or `fvdep.toml` is " ++
        "attempted in the guarded directory (U3 F2; none guarded = a refusal), `index.json`'s " ++
        "in the working directory (U4)."
    claims := []
    subject := ``FvdepIO.execute
    path := [``main, ``FvdepIO.execute]
    noCaller := ""
    residue := ["os", "runtime"]
    unproven := ["interpreter"] }

def versionRow : Row :=
  { component := `Fvdep.Version
    contract := "U1 K1–K2"
    claim := "The version string `fvdep --version` prints."
    claims := []
    subject := ``Fvdep.version
    path := []
    noCaller := "support"
    residue := []
    unproven := ["literal"] }

def idsRow : Row :=
  { component := `FvdepCore.Ids
    contract := "U2 I1–I6; docs/library.md Naming; docs/interface.md §3 + §7"
    claim :=
      "Module ids, entry versions, module references + commits parse only their canonical " ++
        "text and print back to it; versions are ordered numerically by field (total, " ++
        "antisymmetric, transitive, `compare` agreeing); distinct entries never share a Lean " ++
        "module; a reserved consumer module name is decided by its first component alone " ++
        "(string, numeric or none)."
    claims :=
      [(``IdsClaims.moduleIdRoundTrip, ``FvdepCore.Ids.ModuleId.parse_toString),
        (``IdsClaims.moduleIdCanonical, ``FvdepCore.Ids.ModuleId.toString_parse),
        (``IdsClaims.versionRoundTrip, ``FvdepCore.Ids.EntryVersion.parse_toString),
        (``IdsClaims.versionCanonical, ``FvdepCore.Ids.EntryVersion.toString_parse),
        (``IdsClaims.versionTotal, ``FvdepCore.Ids.EntryVersion.le_total),
        (``IdsClaims.versionAntisymm, ``FvdepCore.Ids.EntryVersion.le_antisymm),
        (``IdsClaims.versionTrans, ``FvdepCore.Ids.EntryVersion.le_trans),
        (``IdsClaims.versionCompare, ``FvdepCore.Ids.EntryVersion.cmp_spec),
        (``IdsClaims.leanModuleInjective, ``FvdepCore.Ids.leanModule_inj),
        (``IdsClaims.refRoundTrip, ``FvdepCore.Ids.ModuleRef.parse_toString),
        (``IdsClaims.refCanonical, ``FvdepCore.Ids.ModuleRef.toString_parse),
        (``IdsClaims.reservedRoot, ``FvdepCore.Ids.reserved_root),
        (``IdsClaims.reservedPrefix, ``FvdepCore.Ids.reserved_str),
        (``IdsClaims.reservedNum, ``FvdepCore.Ids.reserved_num),
        (``IdsClaims.reservedAnonymous, ``FvdepCore.Ids.reserved_anonymous),
        (``IdsClaims.reservedNumRoot, ``FvdepCore.Ids.reserved_num_root),
        (``IdsClaims.commitRoundTrip, ``FvdepCore.Ids.Commit.parse_toString),
        (``IdsClaims.commitCanonical, ``FvdepCore.Ids.Commit.toString_parse)]
    subject := ``FvdepCore.Ids.ModuleId.parse
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def evidenceRow : Row :=
  { component := `FvdepCore.Evidence
    contract :=
      "U2 E1–E7; Decisions Conformance method + Verification profile; docs/interface.md §4 + §6"
    claim :=
      "A result depends only on the attributed observations (the request's challenge key + " ++
        "export bindings; identical duplicates count once). PROVEN ⇔ a passing proof's " ++
        "observations (implementation profile, both builds, statement, graph, axioms inside " ++
        "the allowlist, all three kernels) with nothing contradicting them. Else the first " ++
        "attributed infrastructure observation (exit 2, negatives kept), else the phase rule: " ++
        "the first failed phase's reasons (NOT PROVEN), a missing phase or a protocol " ++
        "violation → `internal` (negatives kept); reasons appear exactly on NOT PROVEN + " ++
        "MISMATCH. Differential evidence is MATCHED or MISMATCH by its supported comparisons " ++
        "(none → `adapter`), never PROVEN, and proof requests ignore it."
    claims :=
      [(``EvidenceClaims.isolation, ``FvdepCore.Evidence.result_keyed),
        (``EvidenceClaims.attribution, ``FvdepCore.Evidence.result_attributed),
        (``EvidenceClaims.duplicates, ``FvdepCore.Evidence.result_dup),
        (``EvidenceClaims.provenIff, ``FvdepCore.Evidence.proven_iff),
        (``EvidenceClaims.phaseRule, ``FvdepCore.Evidence.result_spec),
        (``EvidenceClaims.reasonsShape, ``FvdepCore.Evidence.result_reasons),
        (``EvidenceClaims.infraWins, ``FvdepCore.Evidence.infra_result),
        (``EvidenceClaims.declineApart, ``FvdepCore.Evidence.kernelReason_code),
        (``EvidenceClaims.diffMatched, ``FvdepCore.Evidence.diff_matched),
        (``EvidenceClaims.diffMismatch, ``FvdepCore.Evidence.diff_mismatch),
        (``EvidenceClaims.diffNotProven, ``FvdepCore.Evidence.diff_not_proven),
        (``EvidenceClaims.diffInfra, ``FvdepCore.Evidence.diff_infra),
        (``EvidenceClaims.diffUnsupported, ``FvdepCore.Evidence.diff_unsupported),
        (``EvidenceClaims.proofIgnoresComparisons, ``FvdepCore.Evidence.proof_ignores_compare)]
    subject := ``FvdepCore.Evidence.result
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def statusRow : Row :=
  { component := `FvdepCore.Status
    contract :=
      "U2 P1–P9 + X2 + X4; Decisions Proof policy + Lifecycle + Data formats; " ++
        "docs/interface.md §2–§6"
    claim :=
      "Policy acceptance; exit codes per module + command (`check` from its fresh results " ++
        "alone); receipts only for well-shaped requests, the verdict = the evidence kind; " ++
        "staleness + lock changes = exactly the differing fields, in report order; the exact " ++
        "file disagreements; the first status reason with its payload (delivered ⇔ none); " ++
        "retraction = the first matching notice (monotone, never delivered); `status` exit " ++
        "per policy (the files agree first); the lock decision (a refusal exits as `check` " ++
        "does); the commit step's `commitFiles`: the replaces in order, stopping at the first " ++
        "failure + returning it (`lock` calls it after P9's decision, `init` after I1's " ++
        "checks: U8's plan claims)."
    claims :=
      [(``StatusClaims.meetsRequired, ``FvdepCore.Status.meets_required),
        (``StatusClaims.meetsDevelopment, ``FvdepCore.Status.meets_development),
        (``StatusClaims.exitOk, ``FvdepCore.Status.commandExit_ok),
        (``StatusClaims.exitFailure, ``FvdepCore.Status.commandExit_failure),
        (``StatusClaims.exitCodes, ``FvdepCore.Status.exit_codes),
        (``StatusClaims.moduleFailure, ``FvdepCore.Status.moduleExit_failure),
        (``StatusClaims.moduleOk, ``FvdepCore.Status.moduleExit_ok),
        (``StatusClaims.checkOk, ``FvdepCore.Status.checkExit_ok),
        (``StatusClaims.checkFailure, ``FvdepCore.Status.checkExit_failure),
        (``StatusClaims.proofReceipt, ``FvdepCore.Status.receiptOf_proof),
        (``StatusClaims.differentialReceipt, ``FvdepCore.Status.receiptOf_differential),
        (``StatusClaims.noChanges, ``FvdepCore.Status.changes_nil),
        (``StatusClaims.changesExact, ``FvdepCore.Status.changes_exact),
        (``StatusClaims.agreementExact, ``FvdepCore.Status.agreement_mem),
        (``StatusClaims.retractionFirst, ``FvdepCore.Status.retraction_some),
        (``StatusClaims.retractionNone, ``FvdepCore.Status.retraction_none),
        (``StatusClaims.retractionMonotone, ``FvdepCore.Status.retraction_append),
        (``StatusClaims.retractionListed, ``FvdepCore.Status.retraction_listed),
        (``StatusClaims.deliveredReason, ``FvdepCore.Status.statusReason_none),
        (``StatusClaims.statusReasonOrder, ``FvdepCore.Status.statusReason_some),
        (``StatusClaims.retractedUndelivered, ``FvdepCore.Status.retracted_not_delivered),
        (``StatusClaims.statusRequired, ``FvdepCore.Status.statusExit_required),
        (``StatusClaims.statusDevelopment, ``FvdepCore.Status.statusExit_development),
        (``StatusClaims.lockCommit, ``FvdepCore.Status.lockDecision_commit),
        (``StatusClaims.lockRefuse, ``FvdepCore.Status.lockDecision_refuse),
        (``StatusClaims.lockRefuseExact, ``FvdepCore.Status.lockDecision_refuse_iff),
        (``StatusClaims.lockCurrent, ``FvdepCore.Status.lockState_current),
        (``StatusClaims.lockOutOfDate, ``FvdepCore.Status.lockState_outOfDate),
        (``StatusClaims.lockChangesExact, ``FvdepCore.Status.lockChanges_exact),
        (``StatusClaims.commitAll, ``FvdepCore.Status.commitFiles_ok),
        (``StatusClaims.commitStops, ``FvdepCore.Status.commitFiles_failed),
        (``StatusClaims.commitOrder, ``FvdepCore.Status.commitFiles_prefix)]
    subject := ``FvdepCore.Status.lockDecision
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U3 J: the JSON profile codec (port of fvapi's; J3's duplicate-key site added). -/
def jsonValueRow : Row :=
  { component := `FvdepCore.Json.Value
    contract := "U3 J1 + J5; Decisions Data formats"
    claim :=
      "`Value.object` = the members stably sorted by key; `get?` = the first equal key's value " ++
        "(`none` when absent or not an object); each projection = exactly its constructor's " ++
        "payload."
    claims :=
      [(``JsonClaims.objectLaw, ``FvdepAudit.Json.Proof.object_law),
        (``JsonClaims.getLaw, ``FvdepAudit.Json.Proof.get_law),
        (``JsonClaims.asLaws, ``FvdepAudit.Json.Proof.as_laws)]
    subject := ``FvdepCore.Json.Value.get?
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def jsonDecodeRow : Row :=
  { component := `FvdepCore.Json.Decode
    contract := "U3 J1–J3 + J5–J6; Decisions Data formats"
    claim :=
      "`decode` returns exactly the outcome the reviewed byte grammar assigns (too deep, " ++
        "malformed, too large, the duplicate key's site, else the canonical value); every " ++
        "success is a valid value; a text denotes one value."
    claims :=
      [(``JsonClaims.decodeExact, ``FvdepAudit.Json.Proof.decode_exact),
        (``JsonClaims.decodeValid, ``FvdepAudit.Json.Proof.decode_valid),
        (``JsonClaims.textUnique, ``FvdepAudit.Json.Proof.text_unique)]
    subject := ``FvdepCore.Json.decode
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def jsonPrintRow : Row :=
  { component := `FvdepCore.Json.Print
    contract := "U3 J4 + J6; Decisions Data formats"
    claim :=
      "`print` emits exactly the reviewed canonical text; a valid value's text decodes back to " ++
        "it (by the grammar + through the shipped decoder); canonical text tells valid values " ++
        "apart."
    claims :=
      [(``JsonClaims.printExact, ``FvdepAudit.Json.Proof.print_exact),
        (``JsonClaims.roundTrip, ``FvdepAudit.Json.Proof.round_trip),
        (``JsonClaims.printDecode, ``FvdepAudit.Json.Proof.print_decode),
        (``JsonClaims.canonicalInjective, ``FvdepAudit.Json.Proof.canonical_injective)]
    subject := ``FvdepCore.Json.print
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U3 D: the documents fvdep reads + writes (receipts, `fvdep.lock`, the `--json` envelope) + the
text bound. -/
def docReceiptRow : Row :=
  { component := `FvdepCore.Doc
    contract := "U3 D2 + D3 + D5 + D7 + D8; Decisions Data formats"
    claim :=
      "`Receipt.toJson` emits exactly the D3 layout; a J1-valid value passes `receiptTy`'s walk " ++
        "exactly when it is a well-formed receipt's layout (`Lock.ofJson` reads each lock entry " ++
        "through it); a well-formed receipt encodes to a valid value; `Receipt.wellFormed` " ++
        "decides well-formedness; each field's general type in the schema data = interface §6's."
    claims :=
      [(``DocClaims.receiptEncodeExact, ``FvdepAudit.Doc.Proof.receipt_encode),
        (``DocClaims.receiptSchemaExact, ``FvdepAudit.Doc.Proof.receipt_schema_exact),
        (``DocClaims.receiptValid, ``FvdepAudit.Doc.Proof.receipt_valid),
        (``DocClaims.receiptCheck, ``FvdepAudit.Doc.Proof.receipt_check),
        (``DocClaims.receiptKindsExact, ``FvdepAudit.Doc.Proof.receipt_kinds)]
    subject := ``FvdepCore.Status.Receipt.toJson
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def docLockRow : Row :=
  { component := `FvdepCore.Doc
    contract := "U3 D2 + D4 + D5 + D7 + D8; Decisions Data formats"
    claim :=
      "`fvdep.lock`: a lock's JSON is exactly the D4 layout; on a J1-valid value `Lock.ofJson` " ++
        "accepts exactly the layouts of well-formed locks and refuses with the D5 walk's first " ++
        "violation; `decodeLock` returns a well-formed lock's canonical bytes back as that lock " ++
        "and refuses with J3's text error first, else the walk's first violation; " ++
        "`Lock.normalize` keeps the receipts + library, orders module ids (stable), and yields " ++
        "a well-formed lock from distinct well-formed receipts; `Lock.wellFormed` decides " ++
        "well-formedness; each field's general type in the schema data = interface §6's."
    claims :=
      [(``DocClaims.lockEncodeExact, ``FvdepAudit.Doc.Proof.lock_encode),
        (``DocClaims.lockSchemaExact, ``FvdepAudit.Doc.Proof.lock_schema_exact),
        (``DocClaims.lockDecodeOk, ``FvdepAudit.Doc.Proof.lock_ok),
        (``DocClaims.lockDecodeError, ``FvdepAudit.Doc.Proof.lock_error),
        (``DocClaims.lockValid, ``FvdepAudit.Doc.Proof.lock_valid),
        (``DocClaims.lockCheck, ``FvdepAudit.Doc.Proof.lock_check),
        (``DocClaims.lockKindsExact, ``FvdepAudit.Doc.Proof.lock_kinds),
        (``DocClaims.lockBytesEncode, ``FvdepAudit.Doc.Proof.lock_bytes_encode),
        (``DocClaims.lockBytesOk, ``FvdepAudit.Doc.Proof.lock_bytes_ok),
        (``DocClaims.lockBytesError, ``FvdepAudit.Doc.Proof.lock_bytes_error),
        (``DocClaims.normalizePreserves, ``FvdepAudit.Doc.Proof.normalize_preserves),
        (``DocClaims.normalizeSorted, ``FvdepAudit.Doc.Proof.normalize_sorted)]
    subject := ``FvdepCore.Doc.decodeLock
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def docEnvelopeRow : Row :=
  { component := `FvdepCore.Doc
    contract := "U3 D6 + D7 + D8; docs/interface.md §6"
    claim :=
      "The `--json` envelope's JSON is exactly the D6 layout (result members verbatim, " ++
        "diagnostics clipped); a well-formed envelope encodes to a valid value; " ++
        "`Envelope.wellFormed` decides well-formedness."
    claims :=
      [(``DocClaims.envelopeEncodeExact, ``FvdepAudit.Doc.Proof.envelope_encode),
        (``DocClaims.envelopeCheck, ``FvdepAudit.Doc.Proof.envelope_check),
        (``DocClaims.envelopeValid, ``FvdepAudit.Doc.Proof.envelope_valid)]
    subject := ``FvdepCore.Doc.Envelope.toJson
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def docClipRow : Row :=
  { component := `FvdepCore.Doc
    contract := "U3 D1 + D7"
    claim :=
      "`clip` keeps a text within 65,536 UTF-8 bytes, else its longest scalar-boundary prefix " ++
        "within 65,520 bytes + ` [truncated]`; every clipped text fits 65,536 bytes."
    claims :=
      [(``DocClaims.clipExact, ``FvdepAudit.Doc.Proof.clip_exact),
        (``DocClaims.clipBound, ``FvdepAudit.Doc.Proof.clip_bound)]
    subject := ``FvdepCore.Doc.clip
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U3 H: hex + framing (pure). -/
def hashFrameRow : Row :=
  { component := `FvdepCore.Hash.Frame
    contract := "U3 H1–H4"
    claim :=
      "`hex` writes each byte as two lowercase hex digits, high nibble first; `frame` emits " ++
        "exactly H2's layout (tag, count, then the files in path order; UTF-8 lengths as 8-byte " ++
        "big-endian numbers); inside H2's domain `unframe` returns the tag + the files in path " ++
        "order, so equal frames have equal tags + the same files; `unframe` accepts exactly " ++
        "frames (domain, strictly ascending paths, every byte consumed)."
    claims :=
      [(``HashClaims.hexExact, ``FvdepAudit.Hash.Proof.hex_exact),
        (``HashClaims.frameLayout, ``FvdepAudit.Hash.Proof.frame_layout),
        (``HashClaims.frameDecode, ``FvdepAudit.Hash.Proof.frame_decode),
        (``HashClaims.frameInjective, ``FvdepAudit.Hash.Proof.frame_injective),
        (``HashClaims.unframeExact, ``FvdepAudit.Hash.Proof.unframe_exact)]
    subject := ``FvdepCore.Hash.frame
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U3 S + H3: the digest producers call (tested residue `sha`). -/
def sha256DigestRow : Row :=
  { component := `FvdepIO.Sha256
    contract := "U3 S1–S4 + H3"
    claim :=
      "`digest t files` = lowercase hex of SHA-256 over `frame t.spelling files`; SHA-256 = " ++
        "HACL*'s verified C behind the FFI (tested residue `sha`; `digest` itself: S5's " ++
        "blind suite, stage `codec-suite`, against an independent frame encoder). Its hash step " ++
        "`sha256Hex` = `fvdep index`'s (`Cli.sha` over `entryFrame` = `digest .entry` of the " ++
        "closure files, by `rfl` in `tool/Tests/Assemble.lean`)."
    claims := []
    subject := ``FvdepIO.Hash.digest
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := ["sha"] }

/-- U3 S3: streaming SHA-256; the byte count saturates (never wraps) on its way to the C check. -/
def sha256StreamRow : Row :=
  { component := `FvdepIO.Sha256
    contract := "U3 S3"
    claim :=
      "`saturate`, the byte count `finish` passes to the C limit check (2^61 bytes; residue " ++
        "`sha`), = min n (2^64 − 1), never wrapped. `update`, `finish`, `ofReader` + " ++
        "`sha256File` join a row's subject closure when U8 wires them."
    claims := [(``HashClaims.saturateLaw, ``FvdepAudit.Hash.Proof.saturate_toNat)]
    subject := ``FvdepIO.Hash.Sha256.saturate
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := ["sha"] }

/-- U13 I3 + A5: SHA-512 for an npm archive's identity (tested residue `sha`). -/
def sha512Row : Row :=
  { component := `FvdepIO.Sha512
    contract := "U13 I3 + A5"
    claim :=
      "`sha512Hex b` = lowercase hex of SHA-512 over `b`; SHA-512 = HACL*'s verified C behind " ++
        "the FFI (tested residue `sha`). `start` + `admit` call it through `Cli.sha512`."
    claims := []
    subject := ``FvdepIO.Hash.sha512Hex
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := ["sha"] }

/-- U3 T1 + T5: the text stage before Lake's parser. -/
def manifestTextRow : Row :=
  { component := `FvdepCore.Manifest
    contract := "U3 T1 + T5"
    claim :=
      "`utf8ErrorOffset` is `none` exactly on valid UTF-8, else the length of the longest valid " ++
        "prefix; `textStage` refuses more than 65,536 bytes first, then a leading BOM, then the " ++
        "first invalid UTF-8 offset, else returns the text whose bytes are the input."
    claims :=
      [(``ManifestClaims.utf8Offset, ``FvdepAudit.Manifest.Proof.utf8Offset),
        (``ManifestClaims.textStageExact, ``FvdepAudit.Manifest.Proof.textStage_spec)]
    subject := ``FvdepCore.Manifest.textStage
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := [] }

/-- U3 T2–T3 + T5: validation + extraction of the typed manifest. -/
def manifestValidateRow : Row :=
  { component := `FvdepCore.Manifest
    contract := "U3 T2–T3 + T5"
    claim :=
      "`validate` accepts exactly the trees that spell a well-formed manifest (member order " ++
        "free) + returns that manifest, else refuses with the first of T3 + D5's ordered " ++
        "violations (repeated keys, discriminators, unknown, forbidden + missing keys, values " ++
        "in key byte order, list overlap, U11 T1's rule (g): a `proof_for` equal to its entry's " ++
        "`version`); the tree a well-formed manifest prints to validates " ++
        "back to it."
    claims :=
      [(``ManifestClaims.validateOk, ``FvdepAudit.Manifest.Proof.validate_ok),
        (``ManifestClaims.validateError, ``FvdepAudit.Manifest.Proof.validate_error),
        (``ManifestClaims.validateWellFormed, ``FvdepAudit.Manifest.Proof.validate_wellFormed),
        (``ManifestClaims.treeRoundTrip, ``FvdepAudit.Manifest.Proof.tree_roundtrip)]
    subject := ``FvdepCore.Manifest.validate
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := [] }

/-- U3 T4 + T5: the canonical printer `init` + `upgrade` write with. -/
def manifestPrintRow : Row :=
  { component := `FvdepCore.Manifest
    contract := "U3 T4 + T5"
    claim :=
      "`printManifest` emits exactly T4's canonical bytes for a well-formed manifest, a " ++
        "document of T4's TOML 1.0 subset (keyvals, one- + two-key headers, basic strings, " ++
        "decimal integers, inline string arrays) denoting `toTree m`; Lake's agreement with " ++
        "that subset = residue `toml-parse` (tested by `lake test`: a printed manifest reads " ++
        "back), never claimed."
    claims :=
      [(``ManifestClaims.printExact, ``FvdepAudit.Manifest.Proof.print_exact),
        (``ManifestClaims.printDenotes, ``FvdepAudit.Manifest.Proof.print_denotes)]
    subject := ``FvdepCore.Manifest.printManifest
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := [] }

/-- U3 T1 + T5: Lake's table → `Tree` (the read path's step after Lake's parser). -/
def tomlReadRow : Row :=
  { component := `FvdepIO.Toml
    contract := "U3 T1 + T5"
    claim :=
      "`ofLake` rebuilds Lake's table exactly (keys = their one string component, scalars, " ++
        "element + member order, float/date-time tags) or names a key of another shape. " ++
        "`parseTree` (Lake's parser, residue `toml-parse`), `readManifest` (text stage → " ++
        "`parseTree` → `validate`) + `ReadError.code` (`internal` for that key) join a row's " ++
        "subject closure when U8 wires the read path as a plan effect."
    claims := [(``ManifestClaims.ofLakeExact, ``FvdepAudit.Manifest.Proof.ofLake_exact)]
    subject := ``FvdepIO.Toml.ofLake
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := ["toml-parse"] }

/-- U3 F2: the names the protocol claims spell as text. -/
def sysNamesRow : Row :=
  { component := `FvdepIO.Sys.Types
    contract := "U3 F2 + F4"
    claim :=
      "`tempPath`, `Path.at` + `lockPath` spell F2's names: `<dir>/.<name>.tmp-<pid>-<n>`, " ++
        "`<dir>/<name>`, `<dir>/.fvdep-writer.lock` (the texts the protocol claims name)."
    claims :=
      [(``SysClaims.tempPathText, ``FvdepAudit.Sys.Proof.tempPath_text),
        (``SysClaims.atText, ``FvdepAudit.Sys.Proof.at_text),
        (``SysClaims.lockPathText, ``FvdepAudit.Sys.Proof.lockPath_text)]
    subject := ``FvdepIO.Sys.tempPath
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := [] }

/-- U3 F3 + F4 (fvapi's port): create-exclusive over every syscall script. -/
def sysCreateRow : Row :=
  { component := `FvdepIO.Sys.Policy
    contract := "U3 F3 + F4"
    claim :=
      "`create` (create-exclusive, one F3 step): its result is exactly the one `Create` assigns " ++
        "to its calls, ok + error alike; one F3 step is at most `budget + 1` calls of one " ++
        "request, the 65th EINTR ending it as `retryExhausted`."
    claims :=
      [(``SysClaims.createExact, ``FvdepAudit.Sys.Proof.create_exact),
        (``SysClaims.retryBounded, ``FvdepAudit.Sys.Proof.retry_bounded)]
    subject := ``FvdepIO.Sys.Policy.create
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := [] }

/-- U3 F3 + F4 (fvapi's port): a writer's calls. -/
def sysWriterRow : Row :=
  { component := `FvdepIO.Sys.Policy
    contract := "U3 F3 + F4"
    claim :=
      "`writer` (write all, fsync, one close, finalizer): its result is exactly the one " ++
        "`WriterOperation` assigns to its calls; a success acknowledged every byte; it uses " ++
        "only its descriptor, none once closed; a writer's calls (`actions`) attempt close at " ++
        "most once."
    claims :=
      [(``SysClaims.writerExact, ``FvdepAudit.Sys.Proof.writer_exact),
        (``SysClaims.writeAcknowledged, ``FvdepAudit.Sys.Proof.write_acknowledged),
        (``SysClaims.sameDescription, ``FvdepAudit.Sys.Proof.same_description),
        (``SysClaims.closeOnceActions, ``FvdepAudit.Sys.Proof.close_once_actions)]
    subject := ``FvdepIO.Sys.Policy.writer
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := [] }

/-- U3 F3 + F4 (fvapi's port): `syncDir`. -/
def sysDirectoryRow : Row :=
  { component := `FvdepIO.Sys.Policy
    contract := "U3 F3 + F4"
    claim :=
      "`directory` (`syncDir`: open, fsync, one close): its result is exactly the one " ++
        "`Directory` assigns to its calls; it closes the directory it opened exactly once."
    claims :=
      [(``SysClaims.directoryExact, ``FvdepAudit.Sys.Proof.directory_exact),
        (``SysClaims.closeOnceDirectory, ``FvdepAudit.Sys.Proof.close_once_directory)]
    subject := ``FvdepIO.Sys.Policy.directory
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := [] }

/-- U3 F2 + F4: the durable replace (every project write: `index.json`, U8 W1's `fvdep.lock`). -/
def sysReplaceRow : Row :=
  { component := `FvdepIO.Sys.Policy
    contract := "U3 F2 + F4"
    claim :=
      "`replace`'s calls + result follow F2's protocol written apart (temp walk, all bytes, " ++
        "fsync, one close, one rename step, `syncDir`; cleanup closes once, then unlinks only " ++
        "its own temp; causes in order; `durability`), which fixes the result; one rename step " ++
        "is the only call naming the target; over the directory model the target holds its " ++
        "old state or the new bytes after any run or interruption (new on success), which is " ++
        "U2 X4's `Holds` step for a present target; a run reads its answers in order (call k " ++
        "+ whether it is issued depend on answers 0…k−1 alone). Assumed (F4; residues `os` + " ++
        "`sys-shim`): a stable directory, cooperative writers (fvdep processes under the " ++
        "writer lock), an atomic rename, Linux `close` (the descriptor released on every " ++
        "return; POSIX.1-2024 lets `EINTR` keep it open), the native run issuing the policy's " ++
        "requests in order, each answered once (row `sysNative`); with these, a process " ++
        "stopped after k calls issued the first k calls of a complete run on the same answers " ++
        "(F4's model step)."
    claims :=
      [(``SysClaims.replaceExact, ``FvdepAudit.Sys.Proof.replace_exact),
        (``SysClaims.replaceSingleTouch, ``FvdepAudit.Sys.Proof.replace_single_touch),
        (``SysClaims.replaceOldOrNew, ``FvdepAudit.Sys.Proof.replace_old_or_new),
        (``SysClaims.replaceHolds, ``FvdepAudit.Sys.Proof.replace_holds),
        (``SysClaims.replaceCausal, ``FvdepAudit.Sys.Proof.replace_causal)]
    subject := ``FvdepIO.Sys.Policy.replace
    path := []
    noCaller := "support"
    residue := ["os", "runtime", "sys-shim"]
    unproven := [] }

/-- U3 F2: the project read (U8 wires it). -/
def sysReadRow : Row :=
  { component := `FvdepIO.Sys.Policy
    contract := "U3 F2"
    claim :=
      "`readFile`'s calls + result follow the protocol written apart (ENOENT = absent, reads " ++
        "of ≤ 2^20 bytes until 0, the caller's byte cap (`FvdepIO.Sys.readFile`'s default " ++
        "2^30), one close, the close's failure as primary or secondary cause), which fixes the " ++
        "result."
    claims := [(``SysClaims.readExact, ``FvdepAudit.Sys.Proof.read_exact)]
    subject := ``FvdepIO.Sys.Policy.readFile
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := [] }

/-- U3 F2 + F4: the writer lock (U8 K1: `fvdep lock` holds it through the interpreter's guard
scope). -/
def sysLockRow : Row :=
  { component := `FvdepIO.Sys.Policy
    contract := "U3 F2 + F4"
    claim :=
      "`withLock` runs `act` exactly when the lock file's open + `flock` succeed, once, and " ++
        "returns its result; the description is closed on every exit after its open; a refusal " ++
        "(EWOULDBLOCK = `busy`) or an open failure runs nothing."
    claims := [(``SysClaims.lockExact, ``FvdepAudit.Sys.Proof.lock_exact)]
    subject := ``FvdepIO.Sys.Policy.withLock
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := [] }

/-- U3 F1–F2: the policy in `IO` over the shim (tested residue `sys-shim`). -/
def sysNativeRow : Row :=
  { component := `FvdepIO.Sys
    contract := "U3 F1–F2"
    claim :=
      "`replace`, `readFile`, `withWriterLock`, `Writer` + `syncDir` run the proven policy over " ++
        "`syscalls` (each request → its one syscall export, run in the policy's order + " ++
        "answered once; the native writer guard: `Writer.create` registers the created " ++
        "descriptor (`writerNew`), each later `Writer` operation runs between `writerAcquire` " ++
        "+ `writerRelease`, a guarded close marks the guard closed (`writerMarkClosed`) before " ++
        "its one close, the guard's finalizer closes a descriptor still open; residue " ++
        "`sys-shim`)."
    claims := []
    subject := ``FvdepIO.Sys.replace
    path := []
    noCaller := "support"
    residue := ["os", "runtime"]
    unproven := ["sys-shim"] }

def protocolRow : Row :=
  { component := `FvdepCore.Protocol
    contract := "U4 B2–B4; docs/interface.md §8"
    claim :=
      "Each value encodes to its §8 layout; decoding at a type returns exactly the value whose " ++
        "layout it is, refusing every other value; a value whose strings fit encodes to a valid " ++
        "value; a request line decodes exactly when J decodes it to the target op's request " ++
        "object with typed arguments; a reply line = its reply object's canonical text + LF; " ++
        "the request lines = the LF-separated segments."
    claims :=
      [(``ProtocolClaims.valLayout, ``FvdepAudit.Protocol.Proof.val_layout),
        (``ProtocolClaims.valExact, ``FvdepAudit.Protocol.Proof.val_exact),
        (``ProtocolClaims.valValid, ``FvdepAudit.Protocol.Proof.val_valid),
        (``ProtocolClaims.requestExact, ``FvdepAudit.Protocol.Proof.request_exact),
        (``ProtocolClaims.replyExact, ``FvdepAudit.Protocol.Proof.reply_layout),
        (``ProtocolClaims.linesExact, ``FvdepAudit.Protocol.Proof.lines_exact)]
    subject := ``FvdepCore.Protocol.decodeRequest
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def protocolSigRow : Row :=
  { component := `FvdepCore.Protocol.Sig
    contract := "U4 B1 (C's encodability rule V3)"
    claim :=
      "`sigOf` returns a spec type's argument + result types exactly when the type is " ++
        "non-dependent arrows over §8's types (`Option X` result = `option`), read as `Expr` " ++
        "shapes without reduction, metadata transparent; else `none`."
    claims := [(``ProtocolClaims.sigExact, ``FvdepAudit.Protocol.Proof.sigOf_iff)]
    subject := ``FvdepCore.Protocol.sigOf
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def indexDecodeRow : Row :=
  { component := `FvdepCore.Index.Doc
    contract := "U4 C6 + C8; Decisions Data formats"
    claim :=
      "`index.json` schemas 1 + 2 (the `schema` member selects the schema data): on a value " ++
        "whose objects hold their keys in ascending order (J1's member order: every value J's " ++
        "decoder returns) the D5 walk accepts exactly the layouts of indexes whose nodes are " ++
        "well formed; `IndexFile.ofJson` accepts exactly the layouts of well-formed indexes " ++
        "(the relational clauses V8 + V9 + U10 I3's per profile row included; U11 B1: notices + " ++
        "removed records carry typed ids, schema 1 operation ids alone) and refuses with the " ++
        "walk's first violation, else the first relational one; on every value a walk violation " ++
        "= `IndexFile.ofJson`'s refusal (`indexDecodeWalk`); `decodeIndex` = J's decode of the " ++
        "bytes with one final LF removed, then `IndexFile.ofJson`: it accepts exactly the bytes " ++
        "J decodes to a well-formed index's layout, a text refusal is J's, a document refusal " ++
        "is that value's first violation; a well-formed index's canonical bytes decode back to " ++
        "it; the selector = `SchemaTwo` written apart (`indexSelectorExact`). Shared with the " ++
        "spec (data): U2 I4's reference printer (an operation row's `contract` text), " ++
        "`capitalized`, `vPart` + `join` (I3's module form), `kindOf` (U3 D8: a value's JSON " ++
        "kind, D5's shared data)."
    claims :=
      [(``IndexClaims.indexSchemaExact, ``FvdepAudit.Index.Proof.index_schema_exact),
        (``IndexClaims.indexSelectorExact, ``FvdepAudit.Index.Proof.indexTyOf_exact),
        (``IndexClaims.indexDecodeOk, ``FvdepAudit.Index.Proof.index_ok),
        (``IndexClaims.indexDecodeError, ``FvdepAudit.Index.Proof.index_error),
        (``IndexClaims.indexDecodeWalk, ``FvdepAudit.Index.Proof.index_walk),
        (``IndexClaims.indexBytesEncode, ``FvdepAudit.Index.Proof.index_bytes_encode),
        (``IndexClaims.indexBytesOk, ``FvdepAudit.Index.Proof.index_bytes_ok),
        (``IndexClaims.indexBytesDoc, ``FvdepAudit.Index.Proof.index_bytes_doc),
        (``IndexClaims.indexBytesText, ``FvdepAudit.Index.Proof.index_bytes_text)]
    subject := ``FvdepCore.Index.decodeIndex
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def indexEncodeRow : Row :=
  { component := `FvdepCore.Index.Doc
    contract := "U4 C6 + C8; Decisions Data formats"
    claim :=
      "`encodeIndex` refuses an index outside its schema (1 without profiles, 2 with) with the " ++
        "first violation of its layout (the walk's, else the first relational one), else " ++
        "returns its canonical text + LF; an index's JSON is exactly its C6 / I3 layout; a " ++
        "well-formed index's JSON is J1-valid; `IndexFile.wellFormed` decides " ++
        "`IndexWellFormed`; each field's general type in both schemas' data = C6's + I3's. " ++
        "Shared with the spec (data), as in the decode row: U2 I4's reference printer (an " ++
        "operation row's `contract` text), `capitalized`, `vPart` + `join` (I3's module form)."
    claims :=
      [(``IndexClaims.indexEncodeBytes, ``FvdepAudit.Index.Proof.encode_index_iff),
        (``IndexClaims.indexEncodeError, ``FvdepAudit.Index.Proof.encode_index_error),
        (``IndexClaims.indexEncodeExact, ``FvdepAudit.Index.Proof.index_encode),
        (``IndexClaims.indexValid, ``FvdepAudit.Index.Proof.index_valid),
        (``IndexClaims.indexCheck, ``FvdepAudit.Index.Proof.index_check),
        (``IndexClaims.indexKindsExact, ``FvdepAudit.Index.Proof.index_kinds)]
    subject := ``FvdepCore.Index.encodeIndex
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def lifecycleDecodeRow : Row :=
  { component := `FvdepCore.Lifecycle.Feed
    contract := "U11 A1 + A4 + A7; Decisions Lifecycle + profile evolution"
    claim :=
      "`lifecycle-v1.json` schema 1: on a J1-valid value the D5 walk accepts exactly the " ++
        "layouts of feeds whose nodes are well formed (B1: a removed record's `kind` selects " ++
        "its id's grammar; a notice's id = an operation id or a profile id); `Feed.ofJson` " ++
        "accepts exactly the layouts of well-formed feeds (B2's notices, A1's compat edges, " ++
        "B3's removed records) and refuses with the walk's first violation, else the first " ++
        "relational one in member order; `decodeLifecycle` = J's decode of the bytes with one " ++
        "final LF removed, then `Feed.ofJson`: it accepts exactly the bytes J decodes to a " ++
        "well-formed feed's layout, a text refusal is J's, a document refusal is that value's " ++
        "first violation; a well-formed feed's canonical bytes decode back to it."
    claims :=
      [(``LifecycleClaims.lifecycleSchemaExact,
          ``FvdepAudit.Lifecycle.Proof.lifecycle_schema_exact),
        (``LifecycleClaims.lifecycleDecodeOk, ``FvdepAudit.Lifecycle.Proof.lifecycle_ok),
        (``LifecycleClaims.lifecycleDecodeError, ``FvdepAudit.Lifecycle.Proof.lifecycle_error),
        (``LifecycleClaims.lifecycleBytesEncode,
          ``FvdepAudit.Lifecycle.Proof.lifecycle_bytes_encode),
        (``LifecycleClaims.lifecycleBytesOk, ``FvdepAudit.Lifecycle.Proof.lifecycle_bytes_ok),
        (``LifecycleClaims.lifecycleBytesDoc, ``FvdepAudit.Lifecycle.Proof.lifecycle_bytes_doc),
        (``LifecycleClaims.lifecycleBytesText, ``FvdepAudit.Lifecycle.Proof.lifecycle_bytes_text)]
    subject := ``FvdepCore.Lifecycle.decodeLifecycle
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def lifecycleEncodeRow : Row :=
  { component := `FvdepCore.Lifecycle.Feed
    contract := "U11 A1 + A3 + A7"
    claim :=
      "`encodeLifecycle` refuses a feed outside schema 1 with the first violation of its " ++
        "layout (the walk's, else the first relational one), else returns its canonical text + " ++
        "LF; a feed's JSON is exactly its A1 layout; a well-formed feed's JSON is J1-valid; " ++
        "`Feed.wellFormed` decides `LifecycleWellFormed`; each field's general type in the " ++
        "schema data = A1's."
    claims :=
      [(``LifecycleClaims.lifecycleEncodeBytes, ``FvdepAudit.Lifecycle.Proof.encode_lifecycle_iff),
        (``LifecycleClaims.lifecycleEncodeError,
          ``FvdepAudit.Lifecycle.Proof.encode_lifecycle_error),
        (``LifecycleClaims.lifecycleEncodeExact, ``FvdepAudit.Lifecycle.Proof.feed_encode),
        (``LifecycleClaims.lifecycleValid, ``FvdepAudit.Lifecycle.Proof.lifecycle_valid),
        (``LifecycleClaims.lifecycleCheck, ``FvdepAudit.Lifecycle.Proof.lifecycle_check),
        (``LifecycleClaims.lifecycleKindsExact, ``FvdepAudit.Lifecycle.Proof.lifecycle_kinds)]
    subject := ``FvdepCore.Lifecycle.encodeLifecycle
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def lifecycleProjectionRow : Row :=
  { component := `FvdepCore.Lifecycle.Feed
    contract := "U11 A2 + A7"
    claim :=
      "`lifecycleOf` = A2's projection written apart: the index's toolchain; its notices " ++
        "(typed ids) with version, reason + replacement; each operation's (id, version) " ++
        "+ compat edge's version + status + the locator's text for that row; each profile " ++
        "row's (area, id, version); each removed record without its digest — every list in " ++
        "the index's order."
    claims := [(``LifecycleClaims.lifecycleExact, ``FvdepAudit.Lifecycle.Proof.lifecycle_exact)]
    subject := ``FvdepCore.Lifecycle.lifecycleOf
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def lifecycleLocatorRow : Row :=
  { component := `FvdepCore.Index.Statuses
    contract := "U11 A1 + A2 + A7"
    claim :=
      "The transport locator of (id, version) = the first status row of that (id, version): " ++
        "the compat theorem C5 counts there (`statuses`' `counted`: the decision that sets the " ++
        "edge's status), when it is a plain name (U10 P6), spelled by its string components " ++
        "joined by `.`; none otherwise."
    claims := [(``LifecycleClaims.lifecycleLocator, ``FvdepAudit.Lifecycle.Proof.locator_iff)]
    subject := ``FvdepCore.Index.Statuses.locator
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U11 L2 + L3 + L7: the lifecycle record's decoding. -/
def recordDecodeRow : Row :=
  { component := `FvdepCore.Lifecycle.Record
    contract := "U11 L2 + L3 + L7"
    claim :=
      "`lifecycle.json` schema 1: on a J1-valid value the D5 walk accepts exactly the layouts " ++
        "of records whose nodes are well formed (the document = A1's feed); `Record.ofJson key` " ++
        "accepts exactly the layouts of records well formed for the store `key` (L2's " ++
        "`RecordWellFormed`: the document well formed, every observed notice well formed alone " ++
        "+ once, the document's notices observed, the source = the key) + refuses with the " ++
        "walk's first violation, else the first relational one in member order; " ++
        "`decodeRecord key` = J's decode of the bytes with one final LF removed, then " ++
        "`Record.ofJson key`: it accepts exactly the bytes J decodes to a well-formed record's " ++
        "layout, a text refusal is J's, a document refusal is that value's first violation; a " ++
        "well-formed record's canonical bytes decode back to it. Shared with the spec (data): " ++
        "U11 B1's `entryIdOf` (a notice's id read by its grammar: `ModuleId.parse` ⇒ an " ++
        "operation id, else a profile id)."
    claims :=
      [(``RecordClaims.recordSchemaExact, ``FvdepAudit.Lifecycle.Record.Proof.record_schema_exact),
        (``RecordClaims.recordDecodeOk, ``FvdepAudit.Lifecycle.Record.Proof.record_ok),
        (``RecordClaims.recordDecodeError, ``FvdepAudit.Lifecycle.Record.Proof.record_error),
        (``RecordClaims.recordBytesEncode, ``FvdepAudit.Lifecycle.Record.Proof.record_bytes_encode),
        (``RecordClaims.recordBytesOk, ``FvdepAudit.Lifecycle.Record.Proof.record_bytes_ok),
        (``RecordClaims.recordBytesDoc, ``FvdepAudit.Lifecycle.Record.Proof.record_bytes_doc),
        (``RecordClaims.recordBytesText, ``FvdepAudit.Lifecycle.Record.Proof.record_bytes_text)]
    subject := ``FvdepCore.Lifecycle.decodeRecord
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U11 L2 + L4: the lifecycle record's encoding. -/
def recordEncodeRow : Row :=
  { component := `FvdepCore.Lifecycle.Record
    contract := "U11 L2 + L4 + L7"
    claim :=
      "`encodeRecord` refuses a record outside `RecordWellFormed` for its own source with the " ++
        "first violation of its layout (the walk's, else the first relational one), else " ++
        "returns its canonical text + LF; a record's JSON is exactly its L2 layout; a " ++
        "well-formed record's JSON is J1-valid; each field's general type in the schema data = " ++
        "L2's. Shared with the spec (data), as in the decode row: U11 B1's `entryIdOf`."
    claims :=
      [(``RecordClaims.recordEncodeBytes, ``FvdepAudit.Lifecycle.Record.Proof.encode_record_iff),
        (``RecordClaims.recordEncodeError, ``FvdepAudit.Lifecycle.Record.Proof.encode_record_error),
        (``RecordClaims.recordEncodeExact, ``FvdepAudit.Lifecycle.Record.Proof.record_encode),
        (``RecordClaims.recordValid, ``FvdepAudit.Lifecycle.Record.Proof.record_valid),
        (``RecordClaims.recordKindsExact, ``FvdepAudit.Lifecycle.Record.Proof.record_kinds)]
    subject := ``FvdepCore.Lifecycle.encodeRecord
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U11 L3: the record's typed read. -/
def recordReadRow : Row :=
  { component := `FvdepCore.Lifecycle.Record
    contract := "U11 L3 + L7"
    claim :=
      "L3's typed read of `lifecycle.json`: absent (never fetched) for ENOENT alone; valid " ++
        "exactly for the canonical bytes of a record well formed for the store, returning that " ++
        "record; every other observation (a link, a special file, over the read's cap, a " ++
        "fault, bytes J refuses, a document outside schema 1, a record of another store, " ++
        "non-canonical bytes) = damaged. The damaged reason texts = tested presentation."
    claims :=
      [(``RecordClaims.recordReadExact, ``FvdepAudit.Lifecycle.Record.Proof.read_valid_iff),
        (``RecordClaims.recordReadAbsent, ``FvdepAudit.Lifecycle.Record.Proof.read_absent_iff)]
    subject := ``FvdepCore.Lifecycle.readRecord
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U11 L4: the record's transition after a fetch. -/
def recordTransitionRow : Row :=
  { component := `FvdepCore.Lifecycle.Record
    contract := "U11 L4 + L7"
    claim :=
      "L4's transition: the new observed list = the prior one (none: empty), then each notice " ++
        "of the fetched document not yet in it, in order — the prior list a prefix of the new " ++
        "one, every document notice observed; over a prior record well formed for the store, " ++
        "a well-formed document, a digest key + a UTC time, the outcome = the record written " ++
        "apart with its canonical bytes, or the cap's refusal when they pass 4 MiB (a notice " ++
        "is never dropped)."
    claims :=
      [(``RecordClaims.observedMonotone, ``FvdepAudit.Lifecycle.Record.Proof.observed_monotone),
        (``RecordClaims.observedCovers, ``FvdepAudit.Lifecycle.Record.Proof.observed_covers),
        (``RecordClaims.transitionExact, ``FvdepAudit.Lifecycle.Record.Proof.transition_exact)]
    subject := ``FvdepCore.Lifecycle.transition
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U10 P2 + P5 + P6 + P10 + R3: the package-profile text grammars (the schema-2 index document's
rules). -/
def packageGrammarRow : Row :=
  { component := `FvdepCore.Package.Grammar
    contract := "U10 P2 + P5 + P6 + P10 + R3 + I3"
    claim :=
      "Each package-profile text check decides its grammar written apart: `isPackageId` = P2's " ++
        "id, `isOpName` + `isDevName` = P5's names, `isPlainText` = P6's plain name, " ++
        "`isRuntime` + `isArtifact` = P10's identity texts, `isOption` = an option text's " ++
        "syntax + sizes (P10's `Cc` refusal = its callers': the P10 rule + I3's row check; " ++
        "`keyOf` = an option's key), `isProfileModule` = R3's entry-module form alone (P1's " ++
        "ecosystem + version components = the rule's); `isComp` = T3's component check; " ++
        "`nameText` on a name of string components = them joined by `.` (I3's spelling). " ++
        "Shared with the spec (data): `join` (separator-joined parts) + `vPart` (an entry " ++
        "version's `V<x>_<y>_<z>`)."
    claims :=
      [(``PackageGrammarClaims.packageIdExact, ``FvdepAudit.Package.Grammar.Proof.isPackageId_iff),
        (``PackageGrammarClaims.opNameExact, ``FvdepAudit.Package.Grammar.Proof.isOpName_iff),
        (``PackageGrammarClaims.devNameExact, ``FvdepAudit.Package.Grammar.Proof.isDevName_iff),
        (``PackageGrammarClaims.plainNameExact, ``FvdepAudit.Package.Grammar.Proof.isPlainText_iff),
        (``PackageGrammarClaims.runtimeExact, ``FvdepAudit.Package.Grammar.Proof.isRuntime_iff),
        (``PackageGrammarClaims.optionExact, ``FvdepAudit.Package.Grammar.Proof.isOption_iff),
        (``PackageGrammarClaims.optionKeyExact, ``FvdepAudit.Package.Grammar.Proof.keyOf_eq),
        (``PackageGrammarClaims.artifactExact, ``FvdepAudit.Package.Grammar.Proof.isArtifact_iff),
        (``PackageGrammarClaims.profileModuleExact,
          ``FvdepAudit.Package.Grammar.Proof.isProfileModule_iff),
        (``PackageGrammarClaims.componentSame, ``FvdepAudit.Package.Grammar.Proof.isComp_eq),
        (``PackageGrammarClaims.nameTextPlain,
          ``FvdepAudit.Package.Grammar.Spelling.nameText_plain)]
    subject := ``FvdepCore.Package.Grammar.isPackageId
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U10 C1: a profile target's grammar (shared by `show`, `oracle` + `profile --check`). -/
def profileTargetRow : Row :=
  { component := `FvdepCore.Package.Target
    contract := "U10 C1"
    claim :=
      "`ProfileRef.parse` accepts exactly a P2 profile id, alone or followed by `@` + a " ++
        "canonical entry version, each text back to its reference (`targetExact`: print after " ++
        "parse = the text, parse after print = the reference; the parse is unique)."
    claims := [(``ProfileTargetClaims.targetExact, ``FvdepAudit.Package.Target.Proof.target_exact)]
    subject := ``FvdepCore.Package.ProfileRef.parse
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def registryReadRow : Row :=
  { component := `FvdepCore.Index.Registry
    contract := "U4 C2 + C8"
    claim :=
      "Registry reading: the walk (`decode` + its list loop `spine`) reads an `Expr` exactly as " ++
        "the accepted-forms relation, written apart, relates it (metadata, `let`/`have`, root " ++
        "registry module constants, `<M>.entry` references, `List.nil`/`List.cons`/the standard " ++
        "`++`, constructor applications over string + name literals, `Option`, enumerations); " ++
        "`readRaw` then `Lists.ofRaw` (as `fvdep index`'s `judge` calls them) return exactly " ++
        "the records the four required list constants denote + the preview list's when its " ++
        "module is observed (U10 R4: five constants then); the shipped record forms = the " ++
        "registry types' field order."
    claims :=
      [(``RegistryClaims.registryDecodeExact, ``FvdepAudit.Registry.Proof.registry_decode),
        (``RegistryClaims.registryReadExact, ``FvdepAudit.Registry.Proof.registry_read),
        (``RegistryClaims.registryFormsExact, ``FvdepAudit.Registry.Proof.registry_forms)]
    subject := ``FvdepCore.Index.Registry.readRaw
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def registryProofsRow : Row :=
  { component := `FvdepCore.Index.Registry
    contract := "U4 C2 + C5"
    claim :=
      "`readProofs` returns exactly the obligation → theorem map (+ compat theorem) the proof " ++
        "registry constant denotes."
    claims := [(``RegistryClaims.registryProofsExact, ``FvdepAudit.Registry.Proof.registry_proofs)]
    subject := ``FvdepCore.Index.Registry.readProofs
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def registryLiteralRow : Row :=
  { component := `FvdepCore.Index.Registry
    contract := "U4 C2 + C8"
    claim :=
      "`listLiteral` (a registry list's literal: constructor applications in field order) " ++
        "decodes back to exactly the values written, for plain forms (no `entry` or `any` " ++
        "position) + values of their shape — the certificate's lists among them."
    claims :=
      [(``RegistryClaims.registryReencodeExact, ``FvdepAudit.Registry.Proof.registry_reencode),
        (``RegistryClaims.registryCertificateExact,
          ``FvdepAudit.Registry.Proof.registry_certificate)]
    subject := ``FvdepCore.Index.Registry.listLiteral
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def registryCertificateRow : Row :=
  { component := `FvdepCore.Index.Registry
    contract := "U4 C2 + C8"
    claim :=
      "`certificate` (the lists C-command's kernel check compares with the registry constants) " ++
        "= `modules`' + the root `profiles`' records with their entry annotations dropped, the " ++
        "preview `profiles`' exactly when its module is observed, `notices`, `removed` " ++
        "(`registryCertificateSelect`, written apart), each written as values whose literals " ++
        "decode back to exactly those values (`registryCertificateExact`)."
    claims :=
      [(``RegistryClaims.registryCertificateExact,
          ``FvdepAudit.Registry.Proof.registry_certificate),
        (``RegistryClaims.registryCertificateSelect,
          ``FvdepAudit.Registry.Proof.registry_certificate_select)]
    subject := ``FvdepCore.Index.Registry.certificate
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def validateRow : Row :=
  { component := `FvdepCore.Index.Rules
    contract := "U4 C3 + C4 + C9 + C8 + U10 P0–P10 + P·R"
    claim :=
      "Entry rules: `validate` accepts exactly the registries for which every row of C9's " ++
        "order holds — each listed entry's own file observed; per entry (in `modules` order) " ++
        "V1–V7 + C4's file check, V3's flags over `reach`'s checked constants; the unlisted " ++
        "entry files; V8 notices + V9 removed records, each by its id's class (U11 B2 + B3); " ++
        "U10's P0 (a profile listed), each " ++
        "published profile's P1–P10, then each preview's (each rule's clauses in order, " ++
        "offenders in record order), the unlisted profile entry files (U4's V10 retired at " ++
        "U10-C3) — the rows written apart (shared with the code: the lookups, the naming " ++
        "data — `strComps`, `pOf`, " ++
        "`capitalized` + `ecoOf`, `profilePath`, `contractOf?`, `opConsts`, `textFields` — " ++
        "the algebra pin + S, pinned by their own rows); a refusal is what the first failing " ++
        "row may report; `reach` (`reachIn`) " ++
        "holds exactly the library constants (of the libraries walked) reached from the roots " ++
        "through definition values."
    claims :=
      [(``RulesClaims.validateAccepts, ``FvdepAudit.Index.Rules.Proof.validate_accepts),
        (``RulesClaims.validateFirst, ``FvdepAudit.Index.Rules.Proof.validate_first),
        (``RulesClaims.reachExact, ``FvdepAudit.Index.Rules.Proof.reach_exact),
        (``RulesClaims.reachInExact, ``FvdepAudit.Index.Rules.Proof.reachIn_exact)]
    subject := ``FvdepCore.Index.Rules.validate
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def closureRow : Row :=
  { component := `FvdepCore.Index.Rules
    contract := "U4 C4 + C8"
    claim :=
      "`closure F M` holds exactly the modules reachable from `M` through the import edges of " ++
        "`M` + the `Fvdep` modules it reaches, each once; `closureIn F libs M` likewise over " ++
        "the modules of `libs` (U10 P6 + P9: `Fvdep` + `FvdepPreview`)."
    claims :=
      [(``RulesClaims.closureExact, ``FvdepAudit.Index.Rules.Proof.closure_exact),
        (``RulesClaims.closureInExact, ``FvdepAudit.Index.Rules.Proof.closureIn_exact)]
    subject := ``FvdepCore.Index.Rules.closure
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U10 A + P0: the profile algebra fvdep supports (pinned data). -/
def algebraRow : Row :=
  { component := `FvdepCore.Package.Algebra
    contract := "U10 A1 + A2 + P0"
    claim :=
      "The profile algebra's pin: `algebraText` = `Fvdep/Profile/V1_0_0.lean`'s bytes " ++
        "(embedded; `lake test` compares them with the file), `algebraConsts` = the " ++
        "constants P0 requires in `algebraModule`, + the A2 constant names S applies " ++
        "(double-backtick names the build resolves in the algebra module)."
    claims := []
    subject := ``FvdepCore.Package.Algebra.algebraText
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := ["literal"] }

/-- U10 S: the statements fvdep builds for a profile operation. -/
def packageStatementRow : Row :=
  { component := `FvdepCore.Package.Statement
    contract := "U10 A2 + P7 + S1"
    claim :=
      "Statement builder: `build` makes an operation's exact claim + each deviation's " ++
        "witness claim exactly when P7's arity clauses hold over the observed types " ++
        "(`buildTotal`), each as A2's form written apart — the algebra's constants applied to " ++
        "X, Y, A, B, the adapters, the model + the contract (`@uncurry2` for two arguments), " ++
        "the deviations as a list literal in record order, a witness's earlier deviations as " ++
        "its `before` (`exactBuild`, `witnessBuild`); P7's role types = `rolesS` written apart " ++
        "(`rolesExact`); P8 compares each claim with `build` over the observed spec + model " ++
        "types through `built?` (shared code: the two types' lookup, then `build`; after P6 + " ++
        "P7 both are observed + of arity 1 or 2, so `build`'s statements exist: `buildTotal`)."
    claims :=
      [(``PackageStatementClaims.exactBuild, ``FvdepAudit.Package.Statement.Proof.exactBuild),
        (``PackageStatementClaims.witnessBuild, ``FvdepAudit.Package.Statement.Proof.witnessBuild),
        (``PackageStatementClaims.buildTotal, ``FvdepAudit.Package.Statement.Proof.buildTotal),
        (``PackageStatementClaims.rolesExact, ``FvdepAudit.Index.Rules.Proof.roles_eq)]
    subject := ``FvdepCore.Package.Statement.build
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def statusesRow : Row :=
  { component := `FvdepCore.Index.Statuses
    contract := "U4 C5 + C9 + C8"
    claim :=
      "Statuses: after `validate` accepted the lists, `statuses` returns exactly each entry's " ++
        "obligation statuses + axioms (C5's first failing condition → open with no axioms + its " ++
        "warning; else proven, trusts or open from the observed axioms outside the standard " ++
        "three, strictly ascending), its compat edge, and C9's warnings in order, written " ++
        "apart; each entry's counted compat theorem (U11 A2: a mapped theorem whose " ++
        "outcome names no cause, the transport locator's source); " ++
        "with no such statuses (a counted theorem without an observed axiom list) it refuses."
    claims := [(``StatusesClaims.statusesExact, ``FvdepAudit.Index.Statuses.Proof.statuses_exact)]
    subject := ``FvdepCore.Index.Statuses.statuses
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U10 I2: a profile entry's claim statuses. -/
def profileStatusesRow : Row :=
  { component := `FvdepCore.Index.Statuses
    contract := "U10 I2 + R2 + R3; U4 C5 + C9"
    claim :=
      "Profile statuses: `profileStatuses` returns exactly each profile entry's claim " ++
        "statuses (the published list, then the previews; per operation its exact claim, then " ++
        "its deviations' witness claims, each by C5's obligation rule under the area's proof " ++
        "registry) + C9's warnings in that order, written apart; with no such statuses (a " ++
        "claim's theorem without an observed axiom list) it refuses (the theorem + profile it " ++
        "names = a tested diagnostic: Decisions U4 C-registry's C9 ruling); the area's registry " ++
        "name = the module's components, the first replaced by `FvdepProofs` (a preview's: " ++
        "`FvdepProofs.Preview`), then `proofs` (`profileProofsNameExact`)."
    claims :=
      [(``StatusesClaims.profileStatusesExact,
          ``FvdepAudit.Index.Statuses.Proof.profileStatuses_exact),
        (``StatusesClaims.profileProofsNameExact,
          ``FvdepAudit.Package.Grammar.Spelling.profileProofsName_comps)]
    subject := ``FvdepCore.Index.Statuses.profileStatuses
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def closureFilesRow : Row :=
  { component := `FvdepCore.Index.Statuses
    contract := "U4 C4 + U10 I1"
    claim :=
      "Digest input: `closureFilesIn` (the files an entry's digest frames: an operation " ++
        "entry's over `Fvdep` = `closureFiles`, a profile entry's over `Fvdep` + " ++
        "`FvdepPreview`) " ++
        "holds exactly the closure modules' (canonical path, observed bytes); its paths are " ++
        "distinct when every closure module is plain (string components without `/`), the " ++
        "frame's path premise; a canonical path = the module's string components joined by " ++
        "`/` + `.lean` (`modulePathPlain`)."
    claims :=
      [(``StatusesClaims.closureFilesExact, ``FvdepAudit.Index.Statuses.Proof.closureFiles_exact),
        (``StatusesClaims.closureFilesDistinct,
          ``FvdepAudit.Index.Statuses.Proof.closureFiles_distinct),
        (``StatusesClaims.closureFilesInExact,
          ``FvdepAudit.Index.Statuses.Proof.closureFilesIn_exact),
        (``StatusesClaims.closureFilesInDistinct,
          ``FvdepAudit.Index.Statuses.Proof.closureFilesIn_distinct),
        (``StatusesClaims.modulePathPlain, ``FvdepAudit.Package.Grammar.Spelling.modulePath_plain)]
    subject := ``FvdepCore.Index.Statuses.closureFilesIn
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def assembleRow : Row :=
  { component := `FvdepCore.Index.Assemble
    contract := "U4 C4 + C6 + C9 + C8"
    claim :=
      "Index value (schema 2): after `validate` accepted the lists, `assemble` returns " ++
        "exactly the index value written apart — the entries' statuses, the operations = those " ++
        "entries strictly ascending in C6's (id, version) order, each with its digest `h` of " ++
        "the H3 `fvdep/entry/1` frame of its closure files; the profile entries' statuses, the " ++
        "profile rows (both areas) strictly ascending in the same order, each from its registry " ++
        "strings, area, claim statuses + digest (its closure over `Fvdep` + `FvdepPreview`); " ++
        "notices + removed records in registry order, the `lean-toolchain` text without " ++
        "surrounding whitespace — + C9's warnings (operations in `modules` order, then the " ++
        "profiles); with no such statuses it refuses; the value it returns holds every " ++
        "object's keys in ascending order (J1's member order: the index decode claims' " ++
        "premise, `assembleKeysAscend`)."
    claims :=
      [(``AssembleClaims.assembleExact, ``FvdepAudit.Index.Assemble.Proof.assemble_exact),
        (``AssembleClaims.assembleKeysAscend, ``FvdepAudit.Index.Assemble.Proof.assemble_keys)]
    subject := ``FvdepCore.Index.Assemble.assemble
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def historyRow : Row :=
  { component := `FvdepCore.Index.History
    contract := "U4 C7 + C9 + C8"
    claim :=
      "History: `history` returns exactly the violations written apart, in C9's order — the " ++
        "parents' divergence, then HEAD's lines, then each parent's: per baseline its " ++
        "operations in index order (≤ 1 line each: changed digest, vanished, removed without a " ++
        "toolchain change, the first removal's witness — lastCommit + toolchain), its profile " ++
        "rows in index order (U10 I5 + U11 B5, keyed by (area, id, version): changed digest, " ++
        "vanished, removed without a toolchain change, the first removal's witness), then its " ++
        "removed records' + notices' extension; then each working-tree removed record no " ++
        "decoded baseline lists or holds, when some baseline decodes (U11 B5: no witness); an " ++
        "undecodable index = its one " ++
        "line."
    claims := [(``HistoryClaims.historyExact, ``FvdepAudit.Index.History.Proof.history_exact)]
    subject := ``FvdepCore.Index.History.history
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def indexCommandRow : Row :=
  { component := `FvdepCore.Index.Command
    contract := "U4 C1 + C9 + C8; U11 A3; docs/interface.md §1"
    claim :=
      "`fvdep index [--check]`: a completed run of the plan = exactly a run written apart — " ++
        "C9's stages in order (library presence, toolchain, build, load, registry form, " ++
        "certificate, entry rules, replay, statuses + warnings, schema 2, U10 I4's 1 MiB " ++
        "cap), then U11 A3's lifecycle feed (A2's projection, its locators from the same " ++
        "statuses, schema 1, its 1 MiB cap), each refusal its messages on stderr + exit 2, " ++
        "then `--check`'s reads + comparisons (`index.json` first, `lifecycle-v1.json` only " ++
        "when it is equal; `index.json is current` 0, each `differs` line 1) or the " ++
        "replaces of `index.json`, then `lifecycle-v1.json`, by the decided bytes; an " ++
        "interrupted run = a prefix of a completed one; every run reads these two files alone " ++
        "+ only with `--check`, replaces them alone + only without; every output write = " ++
        "whole lines, no Unicode `Cc` character inside a line; `fvdep index [--check]` runs " ++
        "this plan with SHA-256 hex digests."
    claims :=
      [(``CommandClaims.indexExact, ``FvdepAudit.Index.Command.Proof.index_exact),
        (``CommandClaims.indexPrefix, ``FvdepAudit.Index.Command.Proof.index_prefix),
        (``CommandClaims.indexFiles, ``FvdepAudit.Index.Command.Proof.index_files),
        (``CommandClaims.indexLines, ``FvdepAudit.Index.Command.Proof.index_lines),
        (``CommandClaims.indexCli, ``Cli.plan_index)]
    subject := ``FvdepCore.Index.Command.plan
    path := [``main, ``Cli.plan, ``FvdepCore.Index.Command.plan]
    noCaller := ""
    residue := ["interpreter", "lean-env", "sha", "runtime"]
    unproven := [] }

def indexFillerRow : Row :=
  { component := `FvdepIO.Index
    contract := "U4 C1 + C2 + C8 + C9"
    claim :=
      "`fvdep index`'s observations: the presence probe; a fresh build of the working copy's " ++
        "snapshot, its load + the facts, axiom lists, record fields + the kernel's verdict on " ++
        "each certificate literal; the kernel's replay of every loaded declaration; " ++
        "`index.json`'s + `lifecycle-v1.json`'s reads + replaces (U11 A3)."
    claims := []
    subject := ``FvdepIO.Index.libraryFacts
    path := []
    noCaller := "support"
    residue := ["os", "runtime"]
    unproven := ["lean-env"] }

/-- U4 C1 (5): the kernel's replay of the loaded library (tested residue: probe `index-replay`,
index-suite `C3.replay.forged`, `C3.replay.repeated`). -/
def indexReplayRow : Row :=
  { component := `FvdepIO.Replay
    contract := "U4 C1 (5)"
    claim :=
      "Each declaration of the loaded library checked by the toolchain's kernel in an " ++
        "environment " ++
        "of the declarations added before it alone, each body of a theorem that two modules " ++
        "prove included; the accepted names, or the first rejection."
    claims := []
    subject := ``FvdepIO.Replay.run
    path := []
    noCaller := "support"
    residue := ["os", "runtime"]
    unproven := ["lean-env"] }

/-- U5 R1: the bwrap arguments of a sandbox step (no caller before U8's `check`). -/
def sandboxArgsRow : Row :=
  { component := `FvdepCore.Sandbox
    contract := "U5 R1"
    claim :=
      "`bwrapArgs s`: bwrap reads exactly `ops s`, then the helper + the step's argv verbatim; " ++
        "the operations open with the isolation (every namespace unshared: no network); " ++
        "the writable storage = two sized tmpfs (`/fvdep/work`, `/tmp`); the environment = " ++
        "cleared + exactly the spec's variables; `/` + `/dev` remounted read-only after every " ++
        "mount; every destination in the layout. Every host path is bound read-only: `Op` has " ++
        "no writable bind, network or namespace-sharing constructor."
    claims :=
      [(``SandboxClaims.argsRead, ``FvdepAudit.Sandbox.Proof.bwrapArgs_read),
        (``SandboxClaims.isolationFirst, ``FvdepAudit.Sandbox.Proof.ops_isolation),
        (``SandboxClaims.writableExact, ``FvdepAudit.Sandbox.Proof.ops_writable),
        (``SandboxClaims.envExact, ``FvdepAudit.Sandbox.Proof.ops_env),
        (``SandboxClaims.remountLast, ``FvdepAudit.Sandbox.Proof.ops_finish),
        (``SandboxClaims.destInLayout, ``FvdepAudit.Sandbox.Proof.ops_dest)]
    subject := ``FvdepCore.Sandbox.bwrapArgs
    path := []
    noCaller := "support"
    residue := ["bwrap"]
    unproven := [] }

/-- U8 C10: the bwrap arguments of the adapter step. -/
def adapterArgsRow : Row :=
  { component := `FvdepCore.Sandbox
    contract := "U8 C10"
    claim :=
      "`adapterArgs s`: bwrap reads exactly `adapterOps s`, then the helper + its arguments " ++
        "verbatim; the operations open with R1's isolation (every namespace unshared: no " ++
        "network); the host binds in order, all read-only (`/usr`, each `PATH` directory + the " ++
        "project at their own paths, the requests at `/fvdep/in/requests`, the helper's " ++
        "directory at `/fvdep/step`); the writable storage = two sized tmpfs (`/fvdep/work`, " ++
        "`/tmp`), both before " ++
        "every host-path bind but `/usr`'s; the environment = cleared + `PATH` (the bound " ++
        "directories) + `HOME` = `/tmp`; `/` + `/dev` remounted read-only after every mount, " ++
        "the cwd = the project. Every host path is bound read-only: `Op` has no writable bind, " ++
        "network or namespace-sharing constructor."
    claims :=
      [(``SandboxClaims.adapterArgsRead, ``FvdepAudit.Sandbox.Proof.adapterArgs_read),
        (``SandboxClaims.adapterIsolation, ``FvdepAudit.Sandbox.Proof.adapterOps_isolation),
        (``SandboxClaims.adapterBinds, ``FvdepAudit.Sandbox.Proof.adapterOps_binds),
        (``SandboxClaims.adapterWritable, ``FvdepAudit.Sandbox.Proof.adapterOps_writable),
        (``SandboxClaims.adapterEnvExact, ``FvdepAudit.Sandbox.Proof.adapterOps_env),
        (``SandboxClaims.adapterFinish, ``FvdepAudit.Sandbox.Proof.adapterOps_finish),
        (``SandboxClaims.adapterTmpfsFirst, ``FvdepAudit.Sandbox.Proof.adapterOps_tmpfs_first)]
    subject := ``FvdepCore.Sandbox.adapterArgs
    path := []
    noCaller := "support"
    residue := ["bwrap"]
    unproven := [] }

/-- U5 R6: a step's outcome from bwrap's status lines. -/
def sandboxOutcomeRow : Row :=
  { component := `FvdepCore.Sandbox
    contract := "U5 R5 + R6"
    claim :=
      "`classify`: one exit-code line → `exited` (a later deadline kill changes nothing); two " ++
        "or more → `protocol`; none → `timedOut` when the supervisor killed the step, else " ++
        "`setupFailed` with bwrap's first stderr line."
    claims := [(``SandboxClaims.outcomeExact, ``FvdepAudit.Sandbox.Proof.classify_exact)]
    subject := ``FvdepCore.Sandbox.classify
    path := []
    noCaller := "support"
    residue := ["bwrap"]
    unproven := [] }

/-- U5 K2: the build plan over a module graph. -/
def buildPlanRow : Row :=
  { component := `FvdepCore.Build
    contract := "U5 K2"
    claim :=
      "`plan nodes roots`: an order = a valid build order of the closure (each reached module " ++
        "once, a node, after all its imports); a refusal names a duplicate, a reached module " ++
        "no node provides (+ who imports it) or a nonempty set of reached modules each " ++
        "importing another of them; a missing or stuck refusal ⇒ no valid order exists."
    claims :=
      [(``BuildClaims.planValid, ``FvdepAudit.Build.Proof.plan_ok),
        (``BuildClaims.planDuplicate, ``FvdepAudit.Build.Proof.plan_duplicate),
        (``BuildClaims.planMissing, ``FvdepAudit.Build.Proof.plan_missing),
        (``BuildClaims.planStuck, ``FvdepAudit.Build.Proof.plan_stuck),
        (``BuildClaims.planRefuses, ``FvdepAudit.Build.Proof.plan_refuses)]
    subject := ``FvdepCore.Build.plan
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5 K1: a cached module's key preimage. -/
def buildKeyRow : Row :=
  { component := `FvdepCore.Build
    contract := "U5 K1 + T2"
    claim :=
      "`preimage k` = the canonical JSON of `keyValue k` (recipe incl. the toolchain " ++
        "fingerprint, module, path, the source's SHA-256, the ordered imports with their " ++
        "keys): within the JSON profile's bounds distinct inputs have distinct preimages, so " ++
        "two inputs share a key (`keyOf h` = SHA-256 of the preimage) only through a SHA-256 " ++
        "collision (a stated premise, never a theorem)."
    claims := [(``BuildClaims.preimageInjective, ``FvdepAudit.Build.Proof.preimage_injective)]
    subject := ``FvdepCore.Build.preimage
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5 K5: the eviction policy over the observed entries. -/
def buildEvictRow : Row :=
  { component := `FvdepCore.Build
    contract := "U5 K5"
    claim :=
      "`evictPlan entries target`: from the unpinned entries in (used, key) order, the " ++
        "shortest prefix bringing the charged total to the target or under it — all of them " ++
        "when none does; a pinned entry is never named."
    claims := [(``BuildClaims.evictExact, ``FvdepAudit.Build.Proof.evict_exact)]
    subject := ``FvdepCore.Build.evictPlan
    path := []
    noCaller := "support"
    residue := ["cache-fs"]
    unproven := [] }

/-- U5 K6: a cache entry's validation over its observed files. -/
def buildValidateRow : Row :=
  { component := `FvdepCore.Build
    contract := "U5 K6"
    claim :=
      "`validate h dir m files` ⇔ the manifest is schema 1, its key inputs hash to the " ++
        "directory's name, no artifact takes a metadata file's name, both metadata files are " ++
        "present, every listed artifact is present with its size + digest, every file present " ++
        "is an artifact or one of the two metadata files."
    claims := [(``BuildClaims.validateExact, ``FvdepAudit.Build.Proof.validate_exact)]
    subject := ``FvdepCore.Build.validate
    path := []
    noCaller := "support"
    residue := ["cache-fs"]
    unproven := [] }

/-- U5 R8 + P5: a step's observation (data shapes; the helper's exit code for its child). -/
def phaseResultRow : Row :=
  { component := `FvdepCore.Phase.Result
    contract := "U5 R8, P5"
    claim :=
      "A step's observation as data: the child's end as the frame records it (`Child`), what " ++
        "descriptor 4 delivered (`Frame`), P5's view of one step (`StepResult`), derived " ++
        "instances (the toolchain's deriving handlers); the helper's exit code for its child " ++
        "(`Child.helperExit`: the child's code, 128 + the signal, 127 when not started: " ++
        "`helperExitExact`)."
    claims := [(``PhaseResultClaims.helperExitExact, ``FvdepAudit.Phase.Proof.helperExit_exact)]
    subject := ``FvdepCore.Phase.Child.helperExit
    path := []
    noCaller := "support"
    residue := []
    unproven := ["runtime"] }

/-- U5 P5: a step's verdict. -/
def phaseVerdictRow : Row :=
  { component := `FvdepCore.Phase
    contract := "U5 P5"
    claim :=
      "`stepVerdict`: a step passes exactly on bwrap exit 0 + a complete frame recording the " ++
        "child's exit 0 + no size cap hit; it fails on its input exactly when bwrap + the " ++
        "frame agree on the child's exit code, no size cap was hit, + that code is nonzero " ++
        "(Lean refusing it; never a library root) or 0 with an incomplete artifact family; " ++
        "every other step gets `infra` (`Verdict`'s third case)."
    claims :=
      [(``PhaseClaims.verdictPass, ``FvdepAudit.Phase.Proof.verdict_pass),
        (``PhaseClaims.verdictFailed, ``FvdepAudit.Phase.Proof.verdict_failed)]
    subject := ``FvdepCore.Phase.stepVerdict
    path := []
    noCaller := "support"
    residue := ["lean-toolchain"]
    unproven := [] }

/-- U5 P8: the phase driver. -/
def phaseDriveRow : Row :=
  { component := `FvdepCore.Phase
    contract := "U5 P8"
    claim :=
      "`drive exec steps` runs exactly the steps up to + including the first that does not " ++
        "pass, in order, + returns it with its verdict; every step passing ⇒ all run + `none`."
    claims := [(``PhaseClaims.driveTrace, ``FvdepAudit.Phase.Proof.drive_trace)]
    subject := ``FvdepCore.Phase.drive
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5 S1: the snapshot's decision per name + path component. -/
def phaseSnapRow : Row :=
  { component := `FvdepCore.Phase
    contract := "U5 S1"
    claim :=
      "`snapNames`, `snapDecide`, `snapRead`: names pass exactly when plain + unrepeated; a " ++
        "component is descended into exactly when a directory on the way, read exactly when " ++
        "the module's regular file within both caps (under the smaller); a read is accepted " ++
        "exactly when within its cap."
    claims :=
      [(``PhaseClaims.snapReads, ``FvdepAudit.Phase.Proof.snap_reads),
        (``PhaseClaims.snapDescends, ``FvdepAudit.Phase.Proof.snap_descends),
        (``PhaseClaims.snapReadAccepts, ``FvdepAudit.Phase.Proof.snap_read_accepts),
        (``PhaseClaims.snapNamesNone, ``FvdepAudit.Phase.Proof.snap_names_none),
        (``PhaseClaims.snapReadRefuses, ``FvdepAudit.Phase.Proof.snap_read_refuses),
        (``PhaseClaims.snapNamesSome, ``FvdepAudit.Phase.Proof.snap_names_some)]
    subject := ``FvdepCore.Phase.snapDecide
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5 K2 + P5: an import's class in a phase. -/
def phaseImportRow : Row :=
  { component := `FvdepCore.Phase
    contract := "U5 K2, P5"
    claim :=
      "`importClass`: an import is the consumer's own refusal exactly when no listed, phase-1, " ++
        "toolchain or library-held module bears its name; it reads the library exactly when the " ++
        "library holds it + nothing earlier matches."
    claims :=
      [(``PhaseClaims.importAbsent, ``FvdepAudit.Phase.Proof.import_absent),
        (``PhaseClaims.importLibrary, ``FvdepAudit.Phase.Proof.import_library),
        (``PhaseClaims.importListed, ``FvdepAudit.Phase.Proof.import_listed),
        (``PhaseClaims.importBuilt, ``FvdepAudit.Phase.Proof.import_built),
        (``PhaseClaims.importToolchain, ``FvdepAudit.Phase.Proof.import_toolchain)]
    subject := ``FvdepCore.Phase.importClass
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5 P5 + P8: a phase's observation from its driver's outcome. -/
def phaseObserveRow : Row :=
  { component := `FvdepCore.Phase
    contract := "U5 P5, P6, P8"
    claim :=
      "`observe1`/`observe2`: `ok` exactly when every step passed, `failed r` exactly when the " ++
        "stopping step failed with `r` (phase 2 bound to its e1), its infrastructure otherwise; " ++
        "`handoff`: phase 2 runs on `e1` exactly when phase 1 observed `ok e1`; the driver " ++
        "never stops on a passing step."
    claims :=
      [(``PhaseClaims.observe1Exact, ``FvdepAudit.Phase.Proof.observe1_exact),
        (``PhaseClaims.observe2Exact, ``FvdepAudit.Phase.Proof.observe2_exact),
        (``PhaseClaims.handoffExact, ``FvdepAudit.Phase.Proof.handoff_exact),
        (``PhaseClaims.driveStopsNotPass, ``FvdepAudit.Phase.Proof.drive_stops_not_pass)]
    subject := ``FvdepCore.Phase.observe1
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5 P1 + P2: the deadline window's plan + a module's artifact family. -/
def phaseStepsRow : Row :=
  { component := `FvdepCore.Phase
    contract := "U5 P1, P2"
    claim :=
      "`steps`: each compile in K2's order, then the roots check, then the export; `family`: " ++
        "`.olean`, `.ilean`, `.c` + under a `module` header `.olean.server`, " ++
        "`.olean.private`, `.ir`, `.ir.sig`."
    claims :=
      [(``PhaseClaims.stepsPlan, ``FvdepAudit.Phase.Proof.steps_plan),
        (``PhaseClaims.familyExact, ``FvdepAudit.Phase.Proof.family_exact),
        (``PhaseClaims.familyNodup, ``FvdepAudit.Phase.Proof.family_nodup),
        (``PhaseClaims.phasePlanFirst, ``FvdepAudit.Phase.Proof.phase_plan_first)]
    subject := ``FvdepCore.Phase.steps
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5 S2: a module's source path. -/
def phaseStemRow : Row :=
  { component := `FvdepCore.Phase
    contract := "U5 S2, T2"
    claim :=
      "`stem` (`A.B` → `A/B`): a module's dot-separated components joined by `/` (the paths " ++
        "`compileArgv`, `family` + `sourceFiles` build); distinct module names without `/` " ++
        "(U3 T3's) have distinct stems, so the frames of `implSources` + `proofSources` name " ++
        "distinct files."
    claims :=
      [(``PhaseClaims.stemComponents, ``FvdepAudit.Phase.Proof.stem_components),
        (``PhaseClaims.stemInjective, ``FvdepAudit.Phase.Proof.stem_injective),
        (``PhaseClaims.sourceFilesDistinct, ``FvdepAudit.Phase.Proof.source_files_distinct),
        (``PhaseClaims.sourceFilesExact, ``FvdepAudit.Phase.Proof.source_files_exact)]
    subject := ``FvdepCore.Phase.stem
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5 T2 + P1: the two recipes + a module's compile argv. -/
def phaseArgvRow : Row :=
  { component := `FvdepCore.Phase
    contract := "U5 T2, P1"
    claim :=
      "`compileArgv`: under `consumer/1` = `lean --json -j 4 -R /fvdep/src`, the three " ++
        "outputs under `/fvdep/work/out`, the source as `./A/B.lean` last; under `library/1` " ++
        "the same with `-D <name>=<value>` per `libraryOptions` entry before the outputs; both " ++
        "recipes search `/fvdep/lib` then `/fvdep/prior` (`stepEnv`: the compile environment + " ++
        "that `LEAN_PATH`), keep their release + fingerprint + differ in id + options alone."
    claims :=
      [(``PhaseClaims.compileArgvExact, ``FvdepAudit.Phase.Proof.compile_argv_exact),
        (``PhaseClaims.recipesExact, ``FvdepAudit.Phase.Proof.recipes_exact)]
    subject := ``FvdepCore.Phase.compileArgv
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5b X: the export reader (lean4export 3.1.0 as the pinned toolchain bundles it). -/
def exportReadRow : Row :=
  { component := `FvdepCore.Export
    contract := "U5b X1–X6"
    claim :=
      "`read`: one `leanexport` output → each declaration's name, kind, level params, type + " ++
        "value, every record validated in full under the pinned profile (dense indices, no " ++
        "`mdata`, J's bounds), or the first violating line + its class (`readAccepts`, " ++
        "`readFirst`)."
    claims :=
      [(``ExportClaims.readAccepts, ``FvdepAudit.Export.Proof.read_accepts),
        (``ExportClaims.readFirst, ``FvdepAudit.Export.Proof.read_first)]
    subject := ``FvdepCore.Export.read
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 X6: the judge's reading of an export: the final tables, raw records kept. -/
def exportTablesRow : Row :=
  { component := `FvdepCore.Export
    contract := "U7 X6, X8"
    claim :=
      "`readTables`: one `leanexport` output → the final tables of the run (U5b's projection + " ++
        "the expression + declaration records as read, in line order: `rawExprs`, " ++
        "`rawDecls`), every record validated in full, or the first violating line " ++
        "(`readTablesAccepts`; the refusal side = `readFirst` through `read`)."
    claims := [(``ExportClaims.readTablesAccepts, ``FvdepAudit.Export.Proof.read_tables)]
    subject := ``FvdepCore.Export.readTables
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 X7: an expression of one export vs an expression of another. -/
def judgeExprRow : Row :=
  { component := `FvdepCore.Judge.Compare
    contract := "U7 X7"
    claim :=
      "`eqExpr`: two exports' expressions compared by index pairs over their raw records " ++
        "(names, levels + expressions; binder names, binder info + `nondep` never compared), " ++
        "each pair once per judge run (a memo the run's comparisons share), one unit of the " ++
        "work budget per pair taken: within the budget `.equal` ⇒ U4's alpha-equivalence of " ++
        "the denoted expressions, `.differ` ⇒ not, the memo stays sound (`eqExprExact`); " ++
        "`.exhausted` = no verdict (S + G count it a failure)."
    claims := [(``JudgeClaims.eqExprExact, ``FvdepAudit.Judge.Proof.eqExpr_exact)]
    subject := ``FvdepCore.Judge.eqExpr
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 X7: a constant of one export vs a constant of another. -/
def judgeDeclRow : Row :=
  { component := `FvdepCore.Judge.Compare
    contract := "U7 X6, X7"
    claim :=
      "`declEq`: two constants (X6's per-constant records, every field) compared — the kind, " ++
        "flags, numbers, hints, safety, quotient kind, list lengths + rule `nfields` exactly, " ++
        "names + expressions through `eqExpr`'s walk: within the budget `.equal` ⇒ `EntryEq` " ++
        "(field by field), `.differ` ⇒ not, the memo stays sound (`declEqExact`)."
    claims := [(``JudgeClaims.declEqExact, ``FvdepAudit.Judge.Proof.declEq_exact)]
    subject := ``FvdepCore.Judge.declEq
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 X6 + X8: one export's constants by name. -/
def judgeViewRow : Row :=
  { component := `FvdepCore.Judge.View
    contract := "U7 X6, X8"
    claim :=
      "`viewOf`: the reader's tables + an index of their constants (X6's per-constant records) " ++
        "by denoted name: on an export the reader accepts, a name finds exactly its constant " ++
        "(`viewLookup`; X8: one declaration per name)."
    claims := [(``StatementClaims.viewLookup, ``FvdepAudit.Judge.Proof.view_lookup)]
    subject := ``FvdepCore.Judge.viewOf
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 S: the statement step. -/
def judgeStatementRow : Row :=
  { component := `FvdepCore.Judge.Statement
    contract := "U7 S1–S4 + Part B B7"
    claim :=
      "`statement`: e2's proof constant vs the template over e1's trusted constants — fn " ++
        "`@Eq.{u} T impl spec` (T = the spec's type), abi `@Eq.{u} T impl (shape spec)` " ++
        "(T = the codomain of the shape's closed nondependent arrow type), Part B's `prop` = " ++
        "the obligation constant itself (a safe definition of type `Prop` without level " ++
        "parameters), `compat` = `@Eq.{u} T new old` (T = the new spec's type), u = the proof's " ++
        "own `Eq` level, T compared by `eqExpr`: infrastructure exactly without the trusted " ++
        "data (part A: T; part B: an absent root — a present root of another form = the " ++
        "mismatch), " ++
        "`.matched` ⇒ `Holds` (the memo kept sound), `Holds` ⇒ matched or `exhausted` " ++
        "(`statementExact`); `exhausted` only with no work unit left (`statementStop`), never " ++
        "under a bound over the two exports' tables (`statementSufficient`); the causes' texts " ++
        "= J4's tested detail lines."
    claims :=
      [(``StatementClaims.statementExact, ``FvdepAudit.Judge.Proof.statement_exact),
        (``StatementClaims.statementStop, ``FvdepAudit.Judge.Proof.statement_stop),
        (``StatementClaims.statementSufficient, ``FvdepAudit.Judge.Proof.statement_enough)]
    subject := ``FvdepCore.Judge.statement
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 S0: the challenge key's statement digest. -/
def judgeTemplateRow : Row :=
  { component := `FvdepCore.Judge.Template
    contract := "U7 S0"
    claim :=
      "`statementDigest h x` = `h (templateBytes x)`: the template's canonical J text over the " ++
        "request's names as written — its six members (the form tagging the kind: `eq`, `prop`, " ++
        "`compat`) + a compat's `target` spelled in `templateLayout` — " ++
        "(`statementDigestExact`); on names within J's string bound the bytes determine the " ++
        "request (`templateInjective`); the digest's separation = SHA-256's collision " ++
        "resistance over those bytes (never premised)."
    claims :=
      [(``StatementClaims.templateLayout, ``FvdepAudit.Judge.Proof.template_layout),
        (``StatementClaims.statementDigestExact, ``FvdepAudit.Judge.Proof.statementDigest_exact),
        (``StatementClaims.templateInjective, ``FvdepAudit.Judge.Proof.template_injective)]
    subject := ``FvdepCore.Judge.statementDigest
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 G: the constant graph. -/
def judgeGraphRow : Row :=
  { component := `FvdepCore.Judge.Graph
    contract := "U7 G1–G6"
    claim :=
      "`graph`: G3 walks e1 from G1's roots (the template's constants + the mandatory " ++
        "inventory) through each constant's uses (G2: Lean's `runForUsedConsts` over the raw " ++
        "records, each expression scanned once per export), every reached name declared in e2 " ++
        "field for field (`declEq`, S's memo + budget); then G5 (no reached `opaque` outside " ++
        "the reviewed list); then G6 (the proof's closure in e2 declared, its axioms recorded): " ++
        "`.matched` ⇒ `GraphHolds` ∧ `OpaqueHolds` ∧ `ProofHolds` + the axioms returned = " ++
        "exactly the reached ones, once each; infrastructure ⇒ e1 lacks a reached name; all " ++
        "three ⇒ matched or `exhausted` (`graphExact`); every reached constant e1 declares " ++
        "agreeing with e2 + a reached name e1 lacks ⇒ infrastructure or `exhausted` " ++
        "(`graphInfra`); `exhausted` only with no work unit left (`graphStop`), never under a " ++
        "bound over the two exports' tables (`graphSufficient`; S then G on one budget: " ++
        "`runSufficient`); the walk order + the causes' texts = J4's tested detail lines."
    claims :=
      [(``GraphClaims.graphExact, ``FvdepAudit.Judge.Proof.graph_exact),
        (``GraphClaims.graphInfra, ``FvdepAudit.Judge.Proof.graph_infra),
        (``GraphClaims.graphStop, ``FvdepAudit.Judge.Proof.graph_stop),
        (``GraphClaims.graphSufficient, ``FvdepAudit.Judge.Proof.graph_enough),
        (``GraphClaims.runSufficient, ``FvdepAudit.Judge.Proof.run_enough)]
    subject := ``FvdepCore.Judge.graph
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 A2: the axioms' texts. -/
def judgeAxiomsRow : Row :=
  { component := `FvdepCore.Judge.Axioms
    contract := "U7 A1–A2"
    claim :=
      "`axiomText`: an allowlisted axiom (U4's `std`) → its plain name, any other → `«…»` " ++
        "over its components, `\\`, `«`, `»` + `.` escaped (at most 255 characters inside): " ++
        "an axiom's text is an allowlisted string exactly when its structured name is " ++
        "allowlisted (`axiomTextExact`); the quoted form = tested presentation."
    claims := [(``GraphClaims.axiomTextExact, ``FvdepAudit.Judge.Proof.axiomText_exact)]
    subject := ``FvdepCore.Judge.axiomText
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 K1–K3: one kernel step's layout, status + NanoDa's config. -/
def judgeKernelRow : Row :=
  { component := `FvdepCore.Judge.Kernel
    contract := "U7 K1–K3"
    claim :=
      "`kernelStatus`: U5's step observation first (setup + protocol failures, an unreadable or " ++
        "over-cap frame, a status the helper contradicts, a data file, a full tmpfs, a child " ++
        "that never started → infrastructure; the deadline → `timeout`), then each kernel's " ++
        "table over the child's exit code + the bytes it printed: accept exactly on the " ++
        "kernel's accept line(s) with both streams whole + stderr empty (con-leche's: past its " ++
        "leading notes, whole lines of its receipt or its statistics), reject + decline on " ++
        "their prefixes (con-leche's: past the same notes), every other outcome a crash " ++
        "(`kernelStatusExact`); the kernels' texts = the named constants (reviewed against " ++
        "K2's measurements); K1's step layout + argv + " ++
        "K3's config bytes = tested data; each kernel's own verdict = residue `kernels` (U7-D2)."
    claims := [(``KernelClaims.kernelStatusExact, ``FvdepAudit.Judge.Proof.kernelStatus_exact)]
    subject := ``FvdepCore.Judge.kernelStatus
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 K1 + K3 through the package: one kernel phase as its request. -/
def judgeRecheckRow : Row :=
  { component := `FvdepCore.Judge.Recheck
    contract := "U7 K1, K3, K4"
    claim :=
      "`request`: the frozen export at its digest, U2's three kernels in U2's order, each one " ++
        "described with K2's rules (`rulesOf`), K4's pin (D3's stub: its own digest), arguments " ++
        "+ a config that render, over the package's guest paths, to K1's command + K3's bytes " ++
        "(`requestExact`); every kernel must accept, no canary cache, one kernel at a time; its " ++
        "limits + canary job count = tested data " ++
        "(the package refuses an invalid request)."
    claims := [(``KernelClaims.requestExact, ``FvdepAudit.Judge.Proof.request_exact)]
    subject := ``FvdepCore.Judge.request
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- fvaRecheck: one re-check + its attempts. -/
def recheckRunRow : Row :=
  { component := `FvaRecheck.Run
    contract := "U7 K1–K4"
    claim :=
      "`toAttempt`: an attempt's status over a step's observation = K2's `kernelStatus`, over " ++
        "an " ++
        "observation K5's memo hands back = its judgement again (`attemptExact`); `recheck`'s " ++
        "order (request, pins, staging, each kernel alone) = residue `recheck-runner`."
    claims := [(``KernelClaims.attemptExact, ``FvdepAudit.Judge.Proof.attempt_exact)]
    subject := ``FvaRecheck.toAttempt
    path := []
    noCaller := "support"
    residue := []
    unproven := ["recheck-runner"] }

/-- fvaRecheck: the classifier. -/
def recheckRecordsRow : Row :=
  { component := `FvaRecheck.Records
    contract := "U7 K2"
    claim :=
      "`classifyWhy` gives an observation the status the package's own specification gives it: " ++
        "no " ++
        "status for a setup or protocol end, a timeout, a crash past exit code 128, else the " ++
        "first matching rule's (`classifierExact`)."
    claims := [(``KernelClaims.classifierExact, ``FvdepAudit.Judge.Proof.classifier_exact)]
    subject := ``FvaRecheck.classifyWhy
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- fvaRecheck: a rule. -/
def recheckRulesRow : Row :=
  { component := `FvaRecheck.Rules
    contract := "U7 K2"
    claim :=
      "`Rule.matches`: a rule matches exactly when it lists the exit code (or lists none) + " ++
        "each of " ++
        "its tests holds of the kept streams (`ruleExact`)."
    claims := [(``KernelClaims.ruleExact, ``FvaRecheck.Rule.matches_iff)]
    subject := ``FvaRecheck.Rule.matches
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- fvaRecheck: the names a launch uses. -/
def recheckLaunchRow : Row :=
  { component := `FvaRecheck.Launch
    contract := "U7 K1"
    claim :=
      "`paths` + `render`: the guest paths a kernel's arguments + config name (rendered = " ++
        "K1's: `requestExact`); its own launcher is never called (fvdep's `Phase.launch` " ++
        "stands in)."
    claims := []
    subject := ``FvaRecheck.paths
    path := []
    noCaller := "support"
    residue := []
    unproven := ["recheck-runner"] }

/-- fvaRecheck: an invocation's identity. -/
def recheckIdentityRow : Row :=
  { component := `FvaRecheck.Identity
    contract := "U7 K5"
    claim :=
      "`Prepared.identity`: the SHA-256 of an invocation's canonical encoding, one part of " ++
        "K5's key beside fvdep's own fields."
    claims := []
    subject := ``FvaRecheck.Prepared.identity
    path := []
    noCaller := "support"
    residue := []
    unproven := ["recheck-runner"] }

/-- fvaRecheck: a request's check. -/
def recheckProfileRow : Row :=
  { component := `FvaRecheck.Profile
    contract := "U7 K1"
    claim :=
      "`validate`: the problems of a request (ids, pins, limits, rules); any problem = " ++
        "infrastructure before a step."
    claims := []
    subject := ``FvaRecheck.validate
    path := []
    noCaller := "support"
    residue := []
    unproven := ["recheck-runner"] }

/-- fvaRecheck: its regular expressions. -/
def recheckRegexRow : Row :=
  { component := `FvaRecheck.Regex
    contract := "U7 K2"
    claim :=
      "`searchBytes`: the matcher the classifier takes; K2's rules hold no regular " ++
        "expression."
    claims := []
    subject := ``FvaRecheck.Regex.searchBytes
    path := []
    noCaller := "support"
    residue := []
    unproven := ["recheck-runner"] }

/-- fvaRecheck: its SHA-256. -/
def recheckShaRow : Row :=
  { component := `FvaRecheck.Sha256
    contract := "U7 K5"
    claim :=
      "`hexDigest`: the digest inside an identity + a config's record; no verdict reads it " ++
        "alone."
    claims := []
    subject := ``FvaRecheck.Sha256.hexDigest
    path := []
    noCaller := "support"
    residue := []
    unproven := ["recheck-runner"] }

/-- fvaRecheck: its sources' key. -/
def recheckSourceKeyRow : Row :=
  { component := `FvaRecheck.SourceKey
    contract := "U7 K5, V3"
    claim := "`sourceKey`: the package's digest of its sources, in every identity."
    claims := []
    subject := ``FvaRecheck.sourceKey
    path := []
    noCaller := "support"
    residue := []
    unproven := ["recheck-runner"] }

/-- fvaRecheck: its policy. -/
def recheckPolicyRow : Row :=
  { component := `FvaRecheck.Policy
    contract := "U7 K1"
    claim :=
      "`Policy.eval`: the package's own pass; fvdep never reads it (U2 judges the three " ++
        "statuses)."
    claims := []
    subject := ``FvaRecheck.Policy.eval
    path := []
    noCaller := "support"
    residue := []
    unproven := ["recheck-runner"] }

/-- fvaRecheck: its policies. -/
def recheckSpecRow : Row :=
  { component := `FvaRecheck.Spec
    contract := "U7 K1"
    claim := "`Policy.fvdep`: the three kernels required, no decline."
    claims := []
    subject := ``FvaRecheck.Policy.fvdep
    path := []
    noCaller := "support"
    residue := []
    unproven := ["recheck-runner"] }

/-- fvaRecheck: its canary cache. -/
def recheckCacheRow : Row :=
  { component := `FvaRecheck.Cache
    contract := "U7 K1"
    claim :=
      "The canary cache's codec: fvdep's requests hold no canary set, so no entry is read " ++
        "or written."
    claims := []
    subject := ``FvaRecheck.Cache.decode
    path := []
    noCaller := "support"
    residue := []
    unproven := ["recheck-runner"] }

/-- fvaRecheck: what a rule reads. -/
def recheckSpecRulesRow : Row :=
  { component := `FvaRecheck.Spec.Rules
    contract := "U7 K2"
    claim :=
      "The classifier's data (an end, two kept streams, rules, tests) + its own specification " ++
        "`Classify`, which `classifierExact` + `ruleExact` are stated by; `Obs.stream`: the " ++
        "stream a test names."
    claims := []
    subject := ``FvaRecheck.Obs.stream
    path := []
    noCaller := "support"
    residue := []
    unproven := ["recheck-runner"] }

/-- fvaRecheck: an attempt's record. -/
def recheckOutcomeRow : Row :=
  { component := `FvaRecheck.Outcome
    contract := "U7 K6"
    claim :=
      "What a re-check returns: its attempts (kernel, end, streams, status, identity, digests), " ++
        "its causes; fvdep reads an attempt through `attemptResult` (`attemptExact`)."
    claims := []
    subject := ``FvaRecheck.Attempt.status
    path := []
    noCaller := "support"
    residue := []
    unproven := ["recheck-runner"] }

/-- U7 B4a: the observation step's program (its text). -/
def observeDriverRow : Row :=
  { component := `FvdepIO.Admit.Driver
    contract := "U7 Part B B4a"
    claim :=
      "The program = `import Lean` alone, then J's codec, `FvdepCore.Index.Alpha`, " ++
        "`FvdepCore.Admit.Wire`, `FvdepIO.CompiledCode` + `FvdepIO.Observe` after their " ++
        "import lines as fvdep was built (embedded; `lake test` checks the bytes), then a " ++
        "`main` = `FvdepIO.Observe.run` under the request's digest."
    claims := []
    subject := ``FvdepIO.Admit.Driver.driverText
    path := []
    noCaller := "support"
    residue := []
    unproven := ["observe-driver"] }

/-- U7 B4a: the observation step's run (inside the step). -/
def observeRunRow : Row :=
  { component := `FvdepIO.Observe
    contract := "U7 Part B B4a"
    claim :=
      "`run`: `request.json` read back exactly (`readQuestions`), the library imported at run " ++
        "time, each question answered by the environment (the queries `fvdep index`'s filler " ++
        "runs in process), the answers printed as canonical J (`Answers.toJson`); the step = " ++
        "`Ledger.steps`' observation entry (driver `driverText`, written by admission's " ++
        "`observe` effect)."
    claims := []
    subject := ``FvdepIO.Observe.run
    path := []
    noCaller := "step"
    residue := []
    unproven := ["observe-driver"] }

/-- U4 C2 + U7 B4a: the mark `implementedBy` (tested: `lake test`'s `observe:` cases, the ledger's
`ConstructorIndex*`, `Init*` + `Csimp*` fixtures, the index suite's flag cases). -/
def compiledCodeRow : Row :=
  { component := `FvdepIO.CompiledCode
    contract := "U4 C2 + C3 V3, U7 Part B B4a, U2 L5"
    claim :=
      "`swaps`: why a constant's compiled code can be other than its term's — another " ++
        "constant's " ++
        "(`@[implemented_by]`; Lean's own constructor index — `T.ctorIdx` by `T.ctorIdx._impl`, " ++
        "exactly the terms its generator builds under the generator's own conditions — apart), " ++
        "an " ++
        "initializer's (`@[init]`), or its module declares or imports a `@[csimp]` theorem from " ++
        "outside the toolchain, `scoped` ones included (a `local` one leaves no entry: the " ++
        "gate's " ++
        "source rule)."
    claims := []
    subject := ``FvdepIO.CompiledCode.swaps
    path := []
    noCaller := "support"
    residue := []
    unproven := ["lean-env", "observe-driver"] }

/-- U7 B4a: V5's class of an ABI application type. -/
def abiClassRow : Row :=
  { component := `FvdepCore.Index.Alpha
    contract := "U7 Part B B4a"
    claim :=
      "`AbiType.toFacts` stores the class the observation driver computes (`AbiType.classOf`) " ++
        "in V5's slot: V5's verdict over the class = V5's verdict over the type it stands for " ++
        "(`abiAdapter`: the verdict, not the four-way class — which class `classOf` names = " ++
        "tested, `lake test` `observe:` + reviewer-26 J7)."
    claims := [(``ObserveClaims.abiAdapter, ``FvdepAudit.Index.Alpha.Proof.abi_adapter)]
    subject := ``FvdepCore.Index.Rules.AbiType.toFacts
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 B4a: the questions document. -/
def observeQuestionsRow : Row :=
  { component := `FvdepCore.Admit.Wire
    contract := "U7 Part B B4a"
    claim :=
      "`Questions.toJson`: the request as canonical J (`fvdep/observe-request/1`; names as " ++
        "component arrays): a well-formed request's text reads back exactly + the reader " ++
        "accepts nothing else (`questionsRead`, `questionsExact`)."
    claims :=
      [(``ObserveClaims.questionsRead, ``FvdepAudit.Admit.Wire.Proof.questions_read),
        (``ObserveClaims.questionsExact, ``FvdepAudit.Admit.Wire.Proof.questions_exact)]
    subject := ``FvdepCore.Admit.Questions.toJson
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 B4a: a certificate literal's node table. -/
def observeLiteralRow : Row :=
  { component := `FvdepCore.Admit.Wire
    contract := "U7 Part B B4a"
    claim :=
      "`table`: C2's literal subset (applications, constants at zero levels, string literals) " ++
        "as a flat node table, each child an earlier node: the table denotes that very literal " ++
        "(`literalTable`)."
    claims := [(``ObserveClaims.literalTable, ``FvdepAudit.Admit.Wire.Proof.literal_table)]
    subject := ``FvdepCore.Admit.table
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 B4a: the answers document. -/
def observeAnswersRow : Row :=
  { component := `FvdepCore.Admit.Wire
    contract := "U7 Part B B4a"
    claim :=
      "`readAnswers`: the driver's answers as canonical J (`fvdep/observe/1`): well-formed " ++
        "answers' text reads back exactly + another spelling, member or value is refused " ++
        "(`answersRead`, `answersExact`)."
    claims :=
      [(``ObserveClaims.answersRead, ``FvdepAudit.Admit.Wire.Proof.answers_read),
        (``ObserveClaims.answersExact, ``FvdepAudit.Admit.Wire.Proof.answers_exact)]
    subject := ``FvdepCore.Admit.readAnswers
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 B4a: the answers' intake. -/
def observeIntakeRow : Row :=
  { component := `FvdepCore.Admit.Observe
    contract := "U7 Part B B4a"
    claim :=
      "`observeRead`: exactly the answers to this very request pass — canonical + " ++
        "well-formed, its digest echoed, one answer per question of each kind " ++
        "(`observeIntake`); which check a refusal names = tested (`lake test` `observe:`)."
    claims := [(``ObserveClaims.observeIntake, ``FvdepAudit.Admit.Observe.Proof.observe_intake)]
    subject := ``FvdepCore.Admit.observeRead
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 Part B B4a: the questions fvdep asks the observation step. -/
def observeAskRow : Row :=
  { component := `FvdepCore.Admit.Observe
    contract := "U7 Part B B4a"
    claim :=
      "`questionsOf` over e1's names: a request always exists — each constant of e1 (none " ++
        "else), each entry's (ABI shape, spec), each compat entry's (spec, the first listed " ++
        "target's spec), each certificate literal as a table denoting it + the six record " ++
        "types (U10 R4; `questionsAsked`)."
    claims := [(``ObserveClaims.questionsAsked, ``FvdepAudit.Admit.Observe.Join.questions_asked)]
    subject := ``FvdepCore.Admit.questionsOf
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 Part B B5: the join of e1 + the answers into Facts₁. -/
def observeJoinRow : Row :=
  { component := `FvdepCore.Admit.Observe
    contract := "U7 Part B B5"
    claim :=
      "`observed`: each e1 constant's declaration from its own positional answer (origin, " ++
        "kind, safety, marks) + e1's type, value + universe parameters, then the companions " ++
        "answers name that no e1 row declares (real rows first: " ++
        "a first-name lookup meets them), " ++
        "the modules + entry files as given, each ABI, compat, record + certificate answer with " ++
        "its own question (`joinExact`); the wire's kind + safety tables = the facts' " ++
        "(`kindTable`, `safetyTable`)."
    claims :=
      [(``ObserveClaims.joinExact, ``FvdepAudit.Admit.Observe.Join.observed_exact),
        (``ObserveClaims.kindTable, ``FvdepAudit.Admit.Observe.Join.kind_table),
        (``ObserveClaims.safetyTable, ``FvdepAudit.Admit.Observe.Join.safety_table)]
    subject := ``FvdepCore.Admit.observed
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 Part B B1–B10: `fvdep admit` as a plan. -/
def admitPlanRow : Row :=
  { component := `FvdepCore.Admit.Plan
    contract := "U7 Part B B1–B10"
    claim :=
      "A completed run of `fvdep admit` = exactly the run written apart (`AdmitRun`): the " ++
        "destinations, the base, T1 + K4, the capture + its toolchain, the barrier over Σ's " ++
        "phase-1 projection, the fills + view, the registry constants' roots, e1a + the " ++
        "provisional read (B4's module guess: a user-named private name → its encoded module, " ++
        "`<M>.entry` → `M` for a module `M` of the closure, else the first component's " ++
        "registry module), the candidate roots + their " ++
        "grammar + roots, e1, the observation, " ++
        "B5 (the join + Σ's algebra + profile files, the countdowns, the certificate, C3 + U10 " ++
        "P, C4 + C6, U10 I4's cap, C7 against the base), one proof build, each target in order " ++
        "— the operation entries, the published profiles (U7's path over the carrier), the " ++
        "previews (U10 B2: an emptied one's line; else, after a successful map + export, every " ++
        "mapped claim's S → G → A, K once iff at least one claim is mapped and every mapped " ++
        "claim passed: a claim proven ⇔ mapped ∧ S/G/A passed ∧ every mapped claim passed ∧ the " ++
        "kernels accepted) — until an infrastructure outcome, the results; each stop = its " ++
        "lines + exit (`admitOrder`); an " ++
        "interrupted run = a prefix of one (`admitPrefix`); B8's rendering = B8 written apart " ++
        "(`admitResults`); the `admit` grammar exact (`cliAdmitArgs`) + routed (`cliAdmit`) " ++
        "to this plan with SHA-256, T's default limits + `verification`, or to `--json`'s " ++
        "(`cliAdmitPlan`); " ++
        "a line outside it, `admit " ++
        "--help` aside = exit 2 + `admit`'s usage alone (`cliAdmitUsage`); every run's " ++
        "effects = admission effects + output writes, no project file (`admitNoWrite`), each " ++
        "write whole lines (`admitLines`), the barrier, the fills + the proof build each " ++
        "reading its projection of Σ (`frozenShared`; the profile files, the algebra bytes + " ++
        "the digests: `admitOrder`). K5's memo lives in the interpreter (a hit starts no process)."
    claims :=
      [(``AdmitClaims.admitOrder, ``FvdepAudit.Admit.Run.Proof.admit_exact),
        (``AdmitClaims.admitPrefix, ``FvdepAudit.Admit.Run.Proof.admit_prefix),
        (``AdmitClaims.admitResults, ``FvdepAudit.Admit.Run.Proof.admit_results),
        (``AdmitClaims.admitNoWrite, ``FvdepAudit.Admit.Run.Proof.admit_no_write),
        (``AdmitClaims.admitLines, ``FvdepAudit.Admit.Run.Proof.admit_lines),
        (``AdmitClaims.frozenShared, ``FvdepAudit.Admit.Run.Proof.admit_frozen_shared),
        (``cliAdmit, ``Cli.plan_admit), (``cliAdmitPlan, ``Cli.admitPlan_eq),
        (``cliAdmitArgs, ``FvdepAudit.Admit.Json.Proof.admit_args_eq),
        (``cliAdmitUsage, ``Cli.run_admit_malformed)]
    subject := ``FvdepCore.Admit.Plan.plan
    path := [``main, ``Cli.plan, ``Cli.admitPlan, ``FvdepCore.Admit.Plan.plan]
    noCaller := ""
    residue :=
      ["interpreter", "git", "cache-fs", "sandbox-spawn", "step-helper", "bwrap", "lean-toolchain",
        "lean-parser", "observe-driver", "kernels", "export-parse", "toolchain-install",
        "project-snapshot", "sha", "toml-parse", "runtime", "os"]
    unproven := [] }

/-- U7 Part B B8: `fvdep admit … --json`. -/
def admitJsonRow : Row :=
  { component := `FvdepCore.Admit.Bridge
    contract := "U7 Part B B1, B8; docs/interface.md §6"
    claim :=
      "`fvdep admit … --json` as a pure effect plan = the text's judging, then the " ++
        "text's stderr " ++
        "lines + one envelope (`admitJsonOrder`), an interrupted run a prefix of one " ++
        "(`admitJsonPrefix`); every run's effects = a run of the text plan's + output writes " ++
        "(`admitJsonShared`); the envelope = interface §6's layout, or fvdep's `internal` fault " ++
        "when the document would leave schema 1 (`admitJsonResults`), its exit the text's, or 2 " ++
        "with that fault (`admitJsonExit`); a line with `--json` is routed to it (`cliAdmit`, " ++
        "`cliAdmitPlan`)."
    claims :=
      [(``JsonClaims.admitJsonOrder, ``FvdepAudit.Admit.Json.Proof.json_exact),
        (``JsonClaims.admitJsonPrefix, ``FvdepAudit.Admit.Json.Proof.json_prefix),
        (``JsonClaims.admitJsonShared, ``FvdepAudit.Admit.Json.Proof.json_shared),
        (``JsonClaims.admitJsonResults, ``FvdepAudit.Admit.Json.Proof.json_results),
        (``JsonClaims.admitJsonExit, ``FvdepAudit.Admit.Json.Proof.json_exit),
        (``cliAdmit, ``Cli.plan_admit), (``cliAdmitPlan, ``Cli.admitPlan_eq)]
    subject := ``FvdepCore.Admit.Bridge.jsonPlan
    path := [``main, ``Cli.plan, ``Cli.admitPlan, ``FvdepCore.Admit.Bridge.jsonPlan]
    noCaller := ""
    residue :=
      ["interpreter", "git", "cache-fs", "sandbox-spawn", "step-helper", "bwrap", "lean-toolchain",
        "lean-parser", "observe-driver", "kernels", "export-parse", "toolchain-install",
        "project-snapshot", "sha", "toml-parse", "runtime", "os"]
    unproven := [] }

/-- U7 Part B: admission's effects (tested residues). -/
def admitEffectsRow : Row :=
  { component := `FvdepIO.Admit
    contract := "U7 Part B B1–B10"
    claim :=
      "Each admission effect → its raw observation: B10's destinations (the directory + the " ++
        "cache's subtrees resolved), B9's git reads (own process group, a deadline, U5b L3's " ++
        "environment, `parseTree` + `parseBatch`), T1's tools + K4's pins, S1's capture of Σ, " ++
        "the barrier's parse step, K3's fills + the view (a candidate's compile failure kept " ++
        "as the candidate's), the roots + export steps, the observation step (the driver's " ++
        "program over the view, its framed answers), the proof build (K2's order, one phase " ++
        "deadline; a module fails alone — its header, a proof import Σ lacks, an import " ++
        "cycle, its compile — + each module importing it is skipped with that failure), the " ++
        "kernel phase over each staged e2; the run directory + the cache's pins released at " ++
        "the end."
    claims := []
    subject := ``FvdepIO.Admit.perform
    path := []
    noCaller := "support"
    residue := ["sha", "sys-shim", "os", "runtime"]
    unproven :=
      ["git", "cache-fs", "sandbox-spawn", "step-helper", "bwrap", "lean-toolchain", "lean-parser",
        "observe-driver", "kernels", "toolchain-install", "project-snapshot"] }

/-- U8 C2–C6 + K1 + S2 + I1 + W1 + U12 E1: the workflow effects of fvdep's commands, `scan`'s place
included (tested residue `workflow-io`). -/
def workflowEffectsRow : Row :=
  { component := `FvdepIO.Workflow
    contract := "U8 C2–C7, C10, K1, S2, I1, W1, O2; U12 E1"
    claim :=
      "Each workflow effect → its raw observation: U12 E1's place (`realpath` — a failure's " ++
        "cause from the operand's own `stat` when that fails, else a generic fault —, `stat` " ++
        "of `<dir>/.`, the cache root " ++
        "resolved; nothing created), W1's destinations, S1's one capture, T1's " ++
        "tools (+ K4's pins), the library's rows, K2's discovery (kept per module for its " ++
        "view), K3's fills + the view, the registry export, the barrier's parse step, U5's " ++
        "phases + the frozen exports' bytes, the kernel phase over the staged e2, a " ++
        "differential module's view + exports + the oracle's evaluation step (C7), the adapter " ++
        "step + its frame (C10: residue `adapter-step`), the UTC " ++
        "clock (its failure = an empty answer, which the plans refuse: O2), K1's guard (`lstat` " ++
        "of `.fvdep-writer.lock`: a node that is no regular file refused before any open, a " ++
        "fault other than its absence = the guard's fault; else U3 F's writer lock, held by the " ++
        "interpreter over every effect of the plan's rest), the `replace` of `fvdep.lock` (W1) " ++
        "or `fvdep.toml` (I1) (U3 F2 in the guarded directory; none guarded = a failure); " ++
        "each module's effects under its own run namespace; an exception inside an effect = " ++
        "that effect's own failure (never an output failure; the clock's = its empty answer)."
    claims := []
    subject := ``FvdepIO.Workflow.perform
    path := []
    noCaller := "support"
    residue := ["sha", "sys-shim", "os", "runtime"]
    unproven :=
      ["workflow-io", "cache-fs", "sandbox-spawn", "step-helper", "bwrap", "lean-toolchain",
        "lean-parser", "kernels", "toolchain-install", "project-snapshot", "oracle-driver",
        "adapter-step"] }

/-- U7 Part B B2 + B4 + B5: admission's phase-1 decisions. -/
def admitDiscoverRow : Row :=
  { component := `FvdepCore.Admit.Discover
    contract := "U7 Part B B2, B4, B5"
    claim :=
      "The candidate index = the declarations' countdown (`withinTree`: the tree size), then " ++
        "B5's pipeline (`candidateIndexExact`); the registry read = each list's countdown, then " ++
        "C2's read (`budgetedRawExact`); the candidate roots = each entry's names, first " ++
        "occurrences with their entry (`candidateRootsExact`), the profiles' after them " ++
        "(`profileRootsExact`: per listed profile each operation's record constants + its " ++
        "contract's spec, then P0's constants); the name bound = P4/T3's grammar (U10 P6's " ++
        "`isPlainName`) + 1 MiB of argv (`firstBadNameExact`), that grammar written apart " ++
        "(`plainNameExact`); Σ's modules keep every captured (path, bytes) (`sigmaPreserves`)."
    claims :=
      [(``AdmitStageClaims.candidateIndexExact, ``FvdepAudit.Admit.Run.Proof.candidateIndex_eq),
        (``AdmitStageClaims.withinTreeExact, ``FvdepAudit.Admit.Run.Proof.withinTree_eq),
        (``AdmitStageClaims.budgetedRawExact, ``FvdepAudit.Admit.Run.Proof.budgetedRaw_eq),
        (``AdmitStageClaims.candidateRootsExact, ``FvdepAudit.Admit.Run.Proof.candidateRoots_eq),
        (``AdmitStageClaims.firstBadNameExact, ``FvdepAudit.Admit.Run.Proof.firstBadName_eq),
        (``AdmitStageClaims.sigmaPreserves, ``FvdepAudit.Admit.Run.Proof.sigma_preserves),
        (``AdmitStageClaims.plainNameExact, ``FvdepAudit.Admit.Run.Proof.plainName_iff),
        (``AdmitStageClaims.profileRootsExact, ``FvdepAudit.Admit.Run.Proof.profileRoots_eq)]
    subject := ``FvdepCore.Admit.candidateIndex
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 Part B B6 + B7: each entry's pure decisions. -/
def admitEntryRow : Row :=
  { component := `FvdepCore.Admit.Entry
    contract := "U7 Part B B6, B7; U10 B1, B2"
    claim :=
      "P_E's map under the countdown, then each statement's theorem in order (`mappingExact`); " ++
        "a preview's map, an unmapped claim allowed (`previewMappingExact`); every " ++
        "statement's S → G → A first, the first stop ending an operation or published entry " ++
        "(`preAllExact`; a preview's mapped claims each pass through S → G → A, none ending it: " ++
        "`admitOrder`); a statement's outcome = U2 E5 under its key over E6's observations " ++
        "(`verdictExact`); after K, for an operation or published entry, the first statement " ++
        "not PROVEN decides (`judgedExact`); a " ++
        "published profile's carrier (`carrierExact`) + a profile claim's key = the carrier's " ++
        "with the entry's own C4 digest (`profileKeyExact`)."
    claims :=
      [(``AdmitStageClaims.mappingExact, ``FvdepAudit.Admit.Run.Proof.mapping_eq),
        (``AdmitStageClaims.previewMappingExact, ``FvdepAudit.Admit.Run.Proof.previewMapping_eq),
        (``AdmitStageClaims.carrierExact, ``FvdepAudit.Admit.Run.Proof.carrier_eq),
        (``AdmitStageClaims.profileKeyExact, ``FvdepAudit.Admit.Run.Proof.profileKey_eq),
        (``AdmitStageClaims.preAllExact, ``FvdepAudit.Admit.Run.Proof.preAll_eq),
        (``AdmitStageClaims.verdictExact, ``FvdepAudit.Admit.Run.Proof.verdict_eq),
        (``AdmitStageClaims.judgedExact, ``FvdepAudit.Admit.Run.Proof.judged_eq)]
    subject := ``FvdepCore.Admit.judged
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U4 C8: the facts' lists, looked up by name. -/
def indexByNameRow : Row :=
  { component := `FvdepCore.Index.ByName
    contract := "U4 C8"
    claim :=
      "`ByName`: a list beside its map by name; a lookup by name (`byNameFirst`), under a " ++
        "condition as well (`byNameFind`), = the list's first match, so C2's facts read by name " ++
        "answer as the lists the claims state; the cost, unclaimed = one hash lookup + a scan " ++
        "of " ++
        "the entries under that name."
    claims :=
      [(``ByNameClaims.byNameFind, ``FvdepAudit.Index.ByName.Proof.find_first),
        (``ByNameClaims.byNameFirst, ``FvdepAudit.Index.ByName.Proof.first_first)]
    subject := ``FvdepCore.Index.ByName.find?
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 B5: the per-walk decode budget. -/
def decodeBudgetRow : Row :=
  { component := `FvdepCore.Index.Budget
    contract := "U7 Part B B5"
    claim :=
      "`withinF F reg k e env p`: a walk's countdown over C2's read-through facts = `k` minus " ++
        "its expanded size (every node at every use: a `let` value at each variable, an " ++
        "`<M>.entry` value or a registry-module definition at each reference, once per path), " ++
        "`none` past `k` (`decodeBudget`); the admission plan runs C2's uncharged decode only " ++
        "after it accepts (U7-B-P)."
    claims := [(``BudgetClaims.decodeBudget, ``FvdepAudit.Index.Budget.Proof.withinF_eq)]
    subject := ``FvdepCore.Index.Registry.withinF
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 part B K5: one command's memo of kernel answers. -/
def judgeReuseRow : Row :=
  { component := `FvdepCore.Judge.Reuse
    contract := "U7 Part B K5, K5b"
    claim :=
      "`Memo`: a lookup answers exactly with the first recordable answer (a completed status: " ++
        "accept, reject, crash, decline — never infrastructure or a timeout) the command's run " ++
        "events gave under that very key (the full invocation context, the kernel, the staged " ++
        "e2's digest) — sound (an earlier event of this key) + local (never another key's) " ++
        "(`reuseExact`); the live memo admission's kernel phase keeps (one `record` per miss) = " ++
        "`Memo.ofEvents` of its answers so far, each a run's or the accept K5b's store kept for " ++
        "the key (`recordStep`)."
    claims :=
      [(``JudgeReuseClaims.reuseExact, ``FvdepAudit.Judge.Proof.reuse_exact),
        (``JudgeReuseClaims.recordStep, ``FvdepAudit.Judge.Proof.record_step)]
    subject := ``FvdepCore.Judge.Memo.record
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 part B K5b: a kept file read. -/
def judgeKeptReadRow : Row :=
  { component := `FvdepCore.Judge.Reuse
    contract := "U7 Part B K5b"
    claim :=
      "`keptRead`: one file answers at most one key, so a stale one (another profile, e2, pin, " ++
        "limit, argument, package identity or toolchain) answers nothing (`keptLocal`); an " ++
        "answer = an accept by K2's table (`keptAccepts`). Who writes the directory = residue " ++
        "`verdict-store`."
    claims :=
      [(``JudgeReuseClaims.keptLocal, ``FvdepAudit.Judge.Proof.kept_local),
        (``JudgeReuseClaims.keptAccepts, ``FvdepAudit.Judge.Proof.kept_accepts)]
    subject := ``FvdepCore.Judge.keptRead
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 part B K5b: a kept file written. -/
def judgeKeptWriteRow : Row :=
  { component := `FvdepCore.Judge.Reuse
    contract := "U7 Part B K5b"
    claim := "`keptWrite`: a file is written for an accept alone + answers its key (`keptWritten`)."
    claims := [(``JudgeReuseClaims.keptWritten, ``FvdepAudit.Judge.Proof.kept_written)]
    subject := ``FvdepCore.Judge.keptWrite
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 J1 + J3: the judge's stages over one request. -/
def judgePlanRow : Row :=
  { component := `FvdepCore.Judge.Plan
    contract := "U7 J1–J3, X8"
    claim :=
      "`stages`: e1 + e2 read once each (a trusted-side read or parse fault = infrastructure, " ++
        "the solution's unreadable export = a statement mismatch), then S → G → A, the first " ++
        "failure or infrastructure stopping every later stage: the kernel phase is reached " ++
        "only on two parsed exports whose statement, graph + proof closure hold, every reached " ++
        "axiom allowlisted, the stages then observing exactly statement + graph + axioms, " ++
        "the axiom names = the reached axioms' texts (`stagesSound`); on such exports it is " ++
        "reached unless S ran out of W or S matched + G ran out (`stagesComplete`); J3's " ++
        "export roots (`exportRoots1`, `exportRoots2`, `trustedRoots`) " ++
        "+ `judgeObs`'s kernel observations = tested data (`tests/judge`: the launch cases)."
    claims :=
      [(``JudgePlanClaims.stagesSound, ``FvdepAudit.Judge.Proof.stages_sound),
        (``JudgePlanClaims.stagesComplete, ``FvdepAudit.Judge.Proof.stages_complete)]
    subject := ``FvdepCore.Judge.stages
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U7 K1 + K4 + K5: the kernel phase's IO (admission's + `check`'s: `FvdepIO.Admit.kernelsAt`). -/
def judgeKernelStepRow : Row :=
  { component := `FvdepIO.Judge
    contract := "U7 J1, K1, K4, K5"
    claim :=
      "`runMemo` (`fvdep admit`'s + `fvdep check`'s kernel phase, through " ++
        "`FvdepIO.Admit.kernelsAt`): K4's pins before any step, in K4's order while acquired " ++
        "(T1's fingerprint, then each kernel binary hashed + compared in turn: `pinCheck`, the " ++
        "profile row's `pinCheckExact`); then `FvaRecheck.recheck` over `request`: it compares " ++
        "the pins again, stages e2 + NanoDa's config in a fresh directory on every call (a " ++
        "second read of e2: the copy's SHA-256 = the frozen export's, X8; a memo hit skips " ++
        "neither) + launches each kernel alone in U2's order; its launch (`Phase.launch`): an " ++
        "answer the command's memo holds for its K5 key (`Phase.reuseKey`), or admission's " ++
        "store " ++
        "keeps for it (K5b), hands back its observation with no process, a miss runs K1's step " ++
        "through U5's runner (an exception " ++
        "= that kernel's infrastructure) + is recorded (`Memo.record`: a completed status " ++
        "alone); each attempt judged by K2's `kernelStatus` (`attemptExact`; `kframeOf` + " ++
        "`kernelRunOf`: tested) + its own line kept for J4. `judge` (the frozen exports read + " ++
        "J's `stages`, then `run`) = the dev seam's " ++
        "(`fvdep-dev judge`, `phase check --judge`)."
    claims := []
    subject := ``FvdepIO.Judge.runMemo
    path := []
    noCaller := "support"
    residue :=
      ["kernels", "export-parse", "toolchain-install", "sandbox-spawn", "step-helper", "sha",
        "bwrap", "os", "runtime"]
    unproven := ["kernel-steps", "recheck-runner", "verdict-store"] }

/-- U7 V1–V2: the verification profile `verification`. -/
def judgeProfileRow : Row :=
  { component := `FvdepCore.Judge.Profile
    contract := "U7 V1–V2, K4"
    claim :=
      "`verification`: the compiled-in profile (pins, deadlines, threads, the step limits, the " ++
        "allowlist, G5's opaque names, W, the implementation profile's freeze) — U2's " ++
        "challenge profile from it = its id + exactly the standard three axioms " ++
        "(`profileBridge`); its kernels = U2's `kernels`, one entry each by construction; the " ++
        "persisted form `docs/verification-profile.json` = `toJson`'s canonical text (tested " ++
        "data: `lake test` compares the bytes + the freeze record's digest); K4's `pinCheck`: " ++
        "the pins hold exactly when T1's fingerprint + every hashed kernel binary equal their " ++
        "pins, a digest given as `none` skipped (`pinCheckExact`: the pass iff; the first " ++
        "mismatch named + K4's order = tested, `judge K4` + `judge D3`: `pins` passes one " ++
        "binary's digest per call, `none` for the rest + D3's stubs)."
    claims :=
      [(``KernelClaims.profileBridge, ``FvdepAudit.Judge.Proof.profile_bridge),
        (``KernelClaims.pinCheckExact, ``FvdepAudit.Judge.Proof.pinCheck_exact)]
    subject := ``FvdepCore.Judge.verification
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5b P3: project selection (U8 reuses it). -/
def projectSelectRow : Row :=
  { component := `FvdepCore.Project
    contract := "U5b P1–P3"
    claim :=
      "`selectProject`: `--project` decides alone, else the nearest candidate holding a " ++
        "manifest (its refusal typed: not found, a link or special file, an `lstat` fault)."
    claims := [(``LibraryClaims.selectProjectExact, ``FvdepAudit.Library.Proof.selectProject_exact)]
    subject := ``FvdepCore.Project.selectProject
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5b L1: a library source's key. -/
def librarySourceRow : Row :=
  { component := `FvdepCore.Library
    contract := "U5b L1"
    claim := "`sourceKey`: `h` over exactly the anchored spelling's bytes; unequal ones differ."
    claims := [(``LibraryClaims.sourceKeyExact, ``FvdepAudit.Library.Proof.sourceKey_exact)]
    subject := ``FvdepCore.Library.sourceKey
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U11 F1: the feed's entry in the head's listing. -/
def feedEntryRow : Row :=
  { component := `FvdepCore.Library
    contract := "U11 F1"
    claim :=
      "`feedEntry`: exactly the one regular blob record at `lifecycle-v1.json` within the cap."
    claims := [(``LibraryClaims.feedEntryExact, ``FvdepAudit.Library.Proof.feedEntry_exact)]
    subject := ``FvdepCore.Library.feedEntry
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5b L4: git's `ls-tree -z -l` records. -/
def libraryTreeRow : Row :=
  { component := `FvdepCore.Library
    contract := "U5b L4"
    claim := "`parseTree`: exactly the NUL-terminated record layouts of well-formed entries."
    claims := [(``LibraryClaims.treeExact, ``FvdepAudit.Library.Proof.parseTree_exact)]
    subject := ``FvdepCore.Library.parseTree
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5b L4: the tree policy. -/
def libraryPlanRow : Row :=
  { component := `FvdepCore.Library
    contract := "U5b L4"
    claim := "`planTree`: the policy's listings alone; the plan = their blobs in listing order."
    claims := [(``LibraryClaims.planTreeExact, ``FvdepAudit.Library.Proof.planTree_exact)]
    subject := ``FvdepCore.Library.planTree
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5b L4: git's `cat-file --batch -Z` replies. -/
def libraryBatchRow : Row :=
  { component := `FvdepCore.Library
    contract := "U5b L4"
    claim := "`parseBatch`: exactly the replies to the planned blobs, contents in plan order."
    claims := [(``LibraryClaims.batchExact, ``FvdepAudit.Library.Proof.parseBatch_exact)]
    subject := ``FvdepCore.Library.parseBatch
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5b L5: the head record. -/
def libraryHeadRow : Row :=
  { component := `FvdepCore.Library
    contract := "U5b L5"
    claim := "`headOf`: exactly the well-formed records' `head.json` bytes (`headText`)."
    claims := [(``LibraryClaims.headExact, ``FvdepAudit.Library.Proof.head_exact)]
    subject := ``FvdepCore.Library.headOf
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5b L6: the selection before + after a fetch. -/
def libraryStartRow : Row :=
  { component := `FvdepCore.Library
    contract := "U5b L6"
    claim := "`start`: a published pin served, else the pin's or the head's fetch."
    claims := [(``LibraryClaims.startExact, ``FvdepAudit.Library.Proof.start_exact)]
    subject := ``FvdepCore.Library.start
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def libraryPinRow : Row :=
  { component := `FvdepCore.Library
    contract := "U5b L6"
    claim :=
      "`afterPin`: the pin's tree, or `Fetch failed` with the failure's reason (no fallback; " ++
        "U8 Q5's typed refusal)."
    claims :=
      [(``LibraryClaims.pinExact, ``FvdepAudit.Library.Proof.afterPin_exact),
        (``LibraryClaims.pinRefusalExact, ``FvdepAudit.Library.Proof.afterPin_refusal)]
    subject := ``FvdepCore.Library.afterPin
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

def libraryHeadSelectRow : Row :=
  { component := `FvdepCore.Library
    contract := "U5b L6"
    claim :=
      "`afterHead`: the head's tree; a transport failure → the last head + a notice; else " ++
        "refused, typed (U8 Q5): no head record = `never`, a damaged record = its store fault, " ++
        "any other failure = `Fetch failed` with its reason."
    claims :=
      [(``LibraryClaims.headSelectExact, ``FvdepAudit.Library.Proof.afterHead_exact),
        (``LibraryClaims.headRefusalExact, ``FvdepAudit.Library.Proof.afterHead_refusal)]
    subject := ``FvdepCore.Library.afterHead
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5b L7: the served tree's toolchain. -/
def libraryToolchainRow : Row :=
  { component := `FvdepCore.Library
    contract := "U5b L7"
    claim := "`toolchainRefusal`: none exactly when the trimmed `lean-toolchain` equals fvdep's."
    claims := [(``LibraryClaims.toolchainExact, ``FvdepAudit.Library.Proof.toolchain_exact)]
    subject := ``FvdepCore.Library.toolchainRefusal
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5b W0 + W4: the protocol's value types (shared with the evaluation step) + `Val.ty`. -/
def protocolTypesRow : Row :=
  { component := `FvdepCore.Protocol.Types
    contract := "U5b W0, W4"
    claim := "Each served representation's values carry its protocol type (`Val.ty`)."
    claims := [(``WireClaims.nativeTys, ``FvdepAudit.Oracle.Wire.Proof.native_tys)]
    subject := ``FvdepCore.Protocol.Val.ty
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5b W1 + W3: request lines. -/
def wireArgsRow : Row :=
  { component := `FvdepCore.Oracle.Wire
    contract := "U5b W1, W3, W4"
    claim :=
      "A request line reads as typed values exactly when it is their W1 layout (tokens in " ++
        "argument order, space-separated); `encodeArgs` writes that layout."
    claims :=
      [(``WireClaims.argsExact, ``FvdepAudit.Oracle.Wire.Proof.decodeArgs_exact),
        (``WireClaims.encodeArgsLayout, ``FvdepAudit.Oracle.Wire.Proof.encodeArgs_eq)]
    subject := ``FvdepCore.Oracle.Wire.decodeArgs
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := [] }

/-- U5b W2 + W3: result lines. -/
def wireResultRow : Row :=
  { component := `FvdepCore.Oracle.Wire
    contract := "U5b W2, W3, W4"
    claim :=
      "A result line reads as a reply exactly when the result type admits it + the line is its " ++
        "W2 layout (`ok <token>`, `err` for an optional none); the printers write that layout."
    claims :=
      [(``WireClaims.resultExact, ``FvdepAudit.Oracle.Wire.Proof.parseResult_exact),
        (``WireClaims.printResultLayout, ``FvdepAudit.Oracle.Wire.Proof.printResult_eq),
        (``WireClaims.printNoneLayout, ``FvdepAudit.Oracle.Wire.Proof.printNone_eq)]
    subject := ``FvdepCore.Oracle.Wire.parseResult
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := [] }

/-- U5b W3: the native bridge for `List UInt8` + every representation's protocol value (the step's
conversions). -/
def wireNativeRow : Row :=
  { component := `FvdepCore.Oracle.Wire
    contract := "U5b W3, W4"
    claim :=
      "`ofVal v` is `x : List UInt8` exactly when `v` is `toVal x`; per served representation " ++
        "`toVal x` is its protocol value (bytes, characters + code units in order, the number " ++
        "itself, the ordering, the version)."
    claims :=
      [(``WireClaims.nativeBytes, ``FvdepAudit.Oracle.Wire.Proof.native_bytes),
        (``WireClaims.nativeValues, ``FvdepAudit.Oracle.Wire.Proof.native_values)]
    subject := ``FvdepCore.Oracle.Wire.bytesNative
    path := []
    noCaller := "step"
    residue := []
    unproven := [] }

/-- U5b W3 + W4: the ByteArray conversions (a step-side instance). -/
def wireNativeByteArrayRow : Row :=
  { component := `FvdepCore.Oracle.Wire
    contract := "U5b W3, W4"
    claim := "`ofVal v` is `x : ByteArray` exactly when `v` is `toVal x`."
    claims := [(``WireClaims.nativeByteArray, ``FvdepAudit.Oracle.Wire.Proof.native_byteArray)]
    subject := ``FvdepCore.Oracle.Wire.byteArrayNative
    path := []
    noCaller := "step"
    residue := []
    unproven := [] }

/-- U5b W3 + W4: the List Char conversions (a step-side instance). -/
def wireNativeTextRow : Row :=
  { component := `FvdepCore.Oracle.Wire
    contract := "U5b W3, W4"
    claim := "`ofVal v` is `x : List Char` exactly when `v` is `toVal x`."
    claims := [(``WireClaims.nativeText, ``FvdepAudit.Oracle.Wire.Proof.native_text)]
    subject := ``FvdepCore.Oracle.Wire.textNative
    path := []
    noCaller := "step"
    residue := []
    unproven := [] }

/-- U5b W3 + W4: the List UInt16 conversions (a step-side instance). -/
def wireNativeUtf16Row : Row :=
  { component := `FvdepCore.Oracle.Wire
    contract := "U5b W3, W4"
    claim := "`ofVal v` is `x : List UInt16` exactly when `v` is `toVal x`."
    claims := [(``WireClaims.nativeUtf16, ``FvdepAudit.Oracle.Wire.Proof.native_utf16)]
    subject := ``FvdepCore.Oracle.Wire.utf16Native
    path := []
    noCaller := "step"
    residue := []
    unproven := [] }

/-- U5b W3 + W4: the Nat conversions (a step-side instance). -/
def wireNativeNatRow : Row :=
  { component := `FvdepCore.Oracle.Wire
    contract := "U5b W3, W4"
    claim := "`ofVal v` is `x : Nat` exactly when `v` is `toVal x`."
    claims := [(``WireClaims.nativeNat, ``FvdepAudit.Oracle.Wire.Proof.native_nat)]
    subject := ``FvdepCore.Oracle.Wire.natNative
    path := []
    noCaller := "step"
    residue := []
    unproven := [] }

/-- U5b W3 + W4: the Int conversions (a step-side instance). -/
def wireNativeIntRow : Row :=
  { component := `FvdepCore.Oracle.Wire
    contract := "U5b W3, W4"
    claim := "`ofVal v` is `x : Int` exactly when `v` is `toVal x`."
    claims := [(``WireClaims.nativeInt, ``FvdepAudit.Oracle.Wire.Proof.native_int)]
    subject := ``FvdepCore.Oracle.Wire.intNative
    path := []
    noCaller := "step"
    residue := []
    unproven := [] }

/-- U5b W3 + W4: the Ordering conversions (a step-side instance). -/
def wireNativeOrderingRow : Row :=
  { component := `FvdepCore.Oracle.Wire
    contract := "U5b W3, W4"
    claim := "`ofVal v` is `x : Ordering` exactly when `v` is `toVal x`."
    claims := [(``WireClaims.nativeOrdering, ``FvdepAudit.Oracle.Wire.Proof.native_ordering)]
    subject := ``FvdepCore.Oracle.Wire.orderingNative
    path := []
    noCaller := "step"
    residue := []
    unproven := [] }

/-- U5b W3 + W4: the Version conversions (a step-side instance). -/
def wireNativeVersionRow : Row :=
  { component := `FvdepCore.Oracle.Wire
    contract := "U5b W3, W4"
    claim := "`ofVal v` is `x : Version` exactly when `v` is `toVal x`."
    claims := [(``WireClaims.nativeVersion, ``FvdepAudit.Oracle.Wire.Proof.native_version)]
    subject := ``FvdepCore.Oracle.Wire.versionNative
    path := []
    noCaller := "step"
    residue := []
    unproven := [] }

/-- U5b W5: one request line answered by the spec function (the step's generated call). -/
def wireAnswerRow : Row :=
  { component := `FvdepCore.Oracle.Wire
    contract := "U5b W5, V3"
    claim :=
      "A request line answered by `f` (its dictionaries supplied): a line that is the W1 " ++
        "layout of values of `f`'s argument types (`Serve.args`) → `f`'s served call on " ++
        "them, `malformed` where it gives none; any other line → `malformed`."
    claims := [(``ServeClaims.answerExact, ``FvdepAudit.Oracle.Wire.Proof.answer_exact)]
    subject := ``FvdepCore.Oracle.Wire.answer
    path := []
    noCaller := "step"
    residue := ["oracle-driver"]
    unproven := [] }

/-- U5b W5: a plain served result (a step-side instance). -/
def wirePlainAnswerRow : Row :=
  { component := `FvdepCore.Oracle.Wire
    contract := "U5b W2, W5"
    claim :=
      "A plain result: its type = `.plain` of its representation's; its line = W2's layout " ++
        "of `ok` its value."
    claims := [(``ServeClaims.answerPlain, ``FvdepAudit.Oracle.Wire.Proof.answer_plain)]
    subject := ``FvdepCore.Oracle.Wire.plainAnswer
    path := []
    noCaller := "step"
    residue := ["oracle-driver"]
    unproven := [] }

/-- U5b W5: an optional served result (a step-side instance). -/
def wireOptionAnswerRow : Row :=
  { component := `FvdepCore.Oracle.Wire
    contract := "U5b W2, W5"
    claim :=
      "An optional result: its type = `.option` of its representation's; `some b`'s line " ++
        "= W2's layout of `ok` its value, `none`'s = W2's `err`."
    claims := [(``ServeClaims.answerOption, ``FvdepAudit.Oracle.Wire.Proof.answer_option)]
    subject := ``FvdepCore.Oracle.Wire.optionAnswer
    path := []
    noCaller := "step"
    residue := ["oracle-driver"]
    unproven := [] }

/-- U5b W5: a served function's result (a step-side instance). -/
def wireResultServeRow : Row :=
  { component := `FvdepCore.Oracle.Wire
    contract := "U5b W5"
    claim :=
      "A result served: no argument types, its answer's result type; applied to no value " ++
        "= its line, to any value = none."
    claims := [(``ServeClaims.serveResult, ``FvdepAudit.Oracle.Wire.Proof.serve_result)]
    subject := ``FvdepCore.Oracle.Wire.resultServe
    path := []
    noCaller := "step"
    residue := ["oracle-driver"]
    unproven := [] }

/-- U5b W5: a served function's next argument (a step-side instance). -/
def wireArgServeRow : Row :=
  { component := `FvdepCore.Oracle.Wire
    contract := "U5b W5"
    claim :=
      "A function served (its argument's conversions exact, as `nativeExact` proves for " ++
        "W's): its argument's type before the rest's; applied to `v :: vs` = `f x` applied " ++
        "to `vs` exactly when `v` is `x`'s value; to no value = none."
    claims := [(``ServeClaims.serveArg, ``FvdepAudit.Oracle.Wire.Proof.serve_arg)]
    subject := ``FvdepCore.Oracle.Wire.argServe
    path := []
    noCaller := "step"
    residue := ["oracle-driver"]
    unproven := [] }

/-- U5b V4 + V5: the merge of refusals + the step's reply lines. -/
def oracleMergeRow : Row :=
  { component := `FvdepCore.Oracle
    contract := "U5b V4, V5"
    claim :=
      "The replies in request order: a refused request's `invalid` reply where it stands, a " ++
        "valid one's admitted reply whose W2 line is the step's next LF-terminated line, one " ++
        "line per valid request, else refused; W's encoder + decoder link up."
    claims :=
      [(``OracleClaims.trace, ``FvdepAudit.Oracle.Proof.merge_exact),
        (``OracleClaims.wireLink, ``FvdepAudit.Oracle.Proof.wire_link)]
    subject := ``FvdepCore.Oracle.merge
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := [] }

/-- U5b L3–L4: git as a process (tested residue `git`). -/
def gitRunRow : Row :=
  { component := `FvdepIO.Git
    contract := "U5b L3–L4"
    claim :=
      "One git run: spawned through `PATH` in its own process group with exactly the given " ++
        "environment + stdin file, its group recorded until the reap (L3's interrupt " ++
        "forwarding kills it), stdout kept to its cap, stderr's head kept, the group killed " ++
        "at the deadline or past the cap while a stream is open, then reaped (the reap has no " ++
        "bound of its own: a program that closed both streams + stayed alive is waited for)."
    claims := []
    subject := ``FvdepIO.Git.run
    path := []
    noCaller := "support"
    residue := ["sandbox-spawn", "sys-shim", "os", "runtime"]
    unproven := ["git"] }

/-- U5b L2–L6: the library store + its one fetch (tested residues `library-store`, `git`). -/
def librarySnapshotRow : Row :=
  { component := `FvdepIO.Library
    contract := "U5b L2–L6"
    claim :=
      "The snapshot for a pin or the head: a published pin served without the lock; else the " ++
        "store locked within `lockSeconds`, stale temps removed, `start` → at most one fetch " ++
        "into a fresh private bare repository (L3's argv + environment) → the reads through " ++
        "`parseTree` + `planTree` + `parseBatch` → durable publication (`.complete` last) + " ++
        "`head.json` → `afterPin` | `afterHead` (the head record read only after a transport " ++
        "failure); the repository + staging removed after every attempt."
    claims := []
    subject := ``FvdepIO.Library.snapshot
    path := []
    noCaller := "support"
    residue := ["sandbox-spawn", "sys-shim", "sha", "os", "runtime"]
    unproven := ["library-store", "git"] }

/-- U5b P1–P2: each candidate's manifest observed + the chosen one read (tested residue
`library-store`). -/
def projectReadRow : Row :=
  { component := `FvdepIO.Project
    contract := "U5b P1–P2, U8 Q1–Q2"
    claim :=
      "`fvdep.toml` candidates observed by `lstat` (never followed, never opened; a failure " ++
        "other than no such file kept as a fault); `file` = Q2's reader (`openat` with " ++
        "`O_NOFOLLOW` + `O_NONBLOCK`, `fstat`: absent, the bytes within the cap, a link or " ++
        "another kind never read, over the cap, a fault); `pin` = the chosen manifest through " ++
        "U3's reader (the dev seam + `lake test`; `fvdep oracle` runs the same stages as plan " ++
        "effects: `file`, `parse`)."
    claims := []
    subject := ``FvdepIO.Project.observe
    path := []
    noCaller := "support"
    residue := ["sys-shim", "toml-parse", "os", "runtime"]
    unproven := ["library-store"] }

/-- U5 R8: the supervisor's reading of the step helper's frame (the encoder: `stepFrameOfRow`). -/
def stepFrameRow : Row :=
  { component := `FvdepCore.Step
    contract := "U5 R8"
    claim :=
      "The supervisor reads back exactly what the step helper framed: the status record + the " ++
        "files in path order, when the status fits J's profile, the frame lies in H2's domain " ++
        "+ every file path is safe (nonempty, `/`-separated components, each nonempty, never " ++
        "`.` or `..`, no NUL); whatever it accepts lies in that domain + is the helper's " ++
        "frame of the status + files it returns (the status entry = that status's canonical " ++
        "JSON: another spelling of the same value is refused), so it accepts exactly the " ++
        "helper's frames."
    claims :=
      [(``StepClaims.frameRead, ``FvdepAudit.Step.Proof.frame_read),
        (``StepClaims.frameExact, ``FvdepAudit.Step.Proof.frame_exact)]
    subject := ``FvdepCore.Step.read
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5 R8: the frame the step helper writes (`fvdep-step`'s root reaches it through its IO). -/
def stepFrameOfRow : Row :=
  { component := `FvdepCore.Step
    contract := "U5 R8"
    claim :=
      "The step helper's frame of its status + files reads back exactly (`read` returns that " ++
        "status + the files in path order) whenever the status fits J's profile, the frame " ++
        "lies in H2's domain + every file path is safe."
    claims := [(``StepClaims.frameRead, ``FvdepAudit.Step.Proof.frame_read)]
    subject := ``FvdepCore.Step.frameOf
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5 R8 + P4: the words of an export request past `argvRoots`, staged for the helper. -/
def stepArgsRow : Row :=
  { component := `FvdepCore.Step
    contract := "U5 R8, P4"
    claim :=
      "The step helper reads back exactly the words the supervisor staged for `--args`, in " ++
        "order, when each is at most 64 KiB long (P4: an export's roots are plain names)."
    claims := [(``StepClaims.argsRead, ``FvdepAudit.Step.Proof.args_read)]
    subject := ``FvdepCore.Step.readArgs
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5 R8: `fvdep-step`'s IO (the helper's root = `FvdepIO.Step.main`). -/
def stepExecuteRow : Row :=
  { component := `FvdepIO.Step
    contract := "U5 R8"
    claim :=
      "The step helper performs R8 on the real step: non-dumpable, descriptor 4 = the inherited " ++
        "pipe alone, `RLIMIT_CORE` = 1 + `RLIMIT_FSIZE` = the per-file cap, its child, every " ++
        "other process of the step killed (refused unless it is PID 2), the frame of its " ++
        "child's status + the regular files under `/fvdep/work/out`, its child's code."
    claims := []
    subject := ``FvdepIO.Step.execute
    path := [``FvdepIO.Step.main, ``FvdepIO.Step.execute]
    noCaller := ""
    residue := ["os", "runtime"]
    unproven := ["step-helper"] }

/-- U5 R8: `fvdep-step`'s arguments. -/
def stepPlanRow : Row :=
  { component := `FvdepIO.Step
    contract := "U5 R8"
    claim :=
      "`fvdep-step` reads `[--mkdir <dir>]… [--stdout <path> | --stdout-file <path>] " ++
        "[--stdin /fvdep/in/requests] [--args /fvdep/src/args.json] [--file-bytes <n>] -- " ++
        "<argv>` " ++
        "(U8 C10: the adapter's stdin = the staged request file alone; P4: `--args` = the " ++
        "staged words, appended to the argv), " ++
        "every path safe, `n` ≥ 1; anything else = a usage error (exit 125)."
    claims := []
    subject := ``FvdepIO.Step.plan
    path := [``FvdepIO.Step.main, ``FvdepIO.Step.plan]
    noCaller := ""
    residue := []
    unproven := ["step-helper"] }

/-- U5 R2 + R8: the spawn shim's Lean side (its externs = the `sandbox-spawn` + `step-helper`
boundaries). -/
def spawnRow : Row :=
  { component := `FvdepIO.Spawn
    contract := "U5 R2 + R8"
    claim := "The shim's errno numbers read as their names in fvdep's messages."
    claims := []
    subject := ``FvdepIO.Spawn.errnoText
    path := []
    noCaller := "support"
    residue := []
    unproven := ["sandbox-spawn"] }

/-- U5 T3 + U7 part B L1: a step's limits checked before its spawn. -/
def limitsRow : Row :=
  { component := `FvdepCore.Sandbox
    contract := "U5 T3, U7 part B L1"
    claim :=
      "`Limits.check`: none exactly when every effective bound is usable — the deadline, the " ++
        "/tmp tmpfs, the diagnostic + frame caps each ≥ 1, each tmpfs size within bwrap's cap, " ++
        "the per-file cap ≥ 1 with eight such files inside the work tmpfs, the export cap ≥ 1 " ++
        "+ within the per-file cap; the first failing bound's text = tested presentation."
    claims := [(``SandboxClaims.limitsCheck, ``FvdepAudit.Sandbox.Proof.limits_check)]
    subject := ``FvdepCore.Sandbox.Limits.check
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5 R2–R7: the sandbox runner (`check` calls it from U8; today the dev driver's D2). -/
def runnerRow : Row :=
  { component := `FvdepIO.Sandbox
    contract := "U5 R2–R7"
    claim :=
      "One step = T3's `Limits.check` over the step's limits first (a refusal = an error " ++
        "before any spawn), then bwrap with `bwrapArgs`, stdout + stderr + the status " ++
        "descriptor + descriptor 4 pumped together (first + last `diagnosticBytes / 2` kept, " ++
        "the frame up to `frameBytes`), the deadline's SIGKILL + a bounded drain, then " ++
        "`classify` + `read` over what arrived."
    claims := []
    subject := ``FvdepIO.Sandbox.run
    path := []
    noCaller := "support"
    residue := ["bwrap", "os", "runtime"]
    unproven := ["sandbox-spawn"] }

/-- U5 K2–K5 + K7: the build cache's effects (D3's `fvdep-dev cache` today; U5b's oracle = K's first
shipped caller). -/
def cacheRow : Row :=
  { component := `FvdepIO.Cache
    contract := "U5 K2–K5, K7"
    claim :=
      "A closure's entries resolved in `plan` order: valid (`validate` over the observed files, " ++
        "the manifest taken in canonical form alone) + pinned under `LOCK_SH`, else filled " ++
        "under `LOCK_EX` (within `lockWait`; a waiter takes the entry once another command's " ++
        "fill made it valid) by one step against a view of hard links + " ++
        "published durably (temp, fsync, rename, directory fsync); eviction = `evictPlan` over " ++
        "the observed entries under `evict.lock`, each removal under its key's lock."
    claims := []
    subject := ``FvdepIO.Cache.build
    path := []
    noCaller := "support"
    residue := ["bwrap", "lean-toolchain", "sha", "sys-shim", "os", "runtime"]
    unproven := ["cache-fs", "sandbox-spawn"] }

/-- U5 K2: a module's header observation (Lean's own header parser). -/
def headerRow : Row :=
  { component := `FvdepIO.Header
    contract := "U5 K2"
    claim :=
      "A module's `module` keyword + its imports in header order with their flags (a " ++
        "non-`prelude` header's implicit `Init` + `meta Init` included), over the bytes read " ++
        "once; a header with a parse error or an import without a plain module name is refused."
    claims := []
    subject := ``FvdepIO.Header.observe
    path := []
    noCaller := "support"
    residue := ["os", "runtime"]
    unproven := ["lean-toolchain"] }

/-- U5 T1: the toolchain fingerprint. -/
def toolchainRow : Row :=
  { component := `FvdepIO.Toolchain
    contract := "U5 T1"
    claim :=
      "SHA-256 of `fingerprintText` over `bin/lean`, `bin/leanexport` + every file under " ++
        "`lib/lean` (a link or special file refused), kept in " ++
        "`FVDEP_CACHE/toolchains/v1/<release>.json` while the tree's stat stamp holds."
    claims := []
    subject := ``FvdepIO.Toolchain.fingerprint
    path := []
    noCaller := "support"
    residue := ["sha", "sys-shim", "os", "runtime"]
    unproven := ["cache-fs"] }

/-- U5 S1: the project snapshot. -/
def snapshotRow : Row :=
  { component := `FvdepIO.Snapshot
    contract := "U5 S1, T3"
    claim :=
      "Each listed module's `A/B.lean` under the project directory, read once: every path " ++
        "component opened without following a link + `fstat`ed on its descriptor; a link, a " ++
        "missing name, a FIFO, socket or device, a directory as the file, a file on the way, a " ++
        "name outside T3's grammar or listed twice, a file over 1 MiB or a snapshot over 16 MiB " ++
        "→ refused, naming the file, the component + the cause, before any compile."
    claims := []
    subject := ``FvdepIO.Snapshot.read
    path := []
    noCaller := "support"
    residue := ["sys-shim", "os", "runtime"]
    unproven := ["project-snapshot"] }

/-- U5 B1 + B2's pure parts (tested presentation, outside the claims). -/
def bundleCoreRow : Row :=
  { component := `FvdepCore.Bundle
    contract := "U5 B1, B2"
    claim :=
      "B1: a failing step's reason = its first error diagnostic (the project path + line, the " ++
        "message's first line, the line rule last), else the tool's exit code; B2's picks for " ++
        "the dev driver's bundles (`FvdepDev.Bundle.write`): inputs omitted largest first " ++
        "until the bound holds, the newest 16 bundles kept."
    claims := []
    subject := ``FvdepCore.Bundle.reason
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := ["failure-bundle"] }

/-- U5 P1–P8: a check's two phases (runner residue). -/
def phaseRunRow : Row :=
  { component := `FvdepIO.Phase
    contract := "U5 P1–P8, K2, B1"
    claim :=
      "Each phase's sources graphed (headers, `importClass`, `plan`: a refusal = the phase's " ++
        "`failed`), the library closure filled + viewed (a failure = infrastructure), then " ++
        "`drive` over phase 1's library roots check + `steps` (each compile in K2's order, the " ++
        "roots check, the export) within the phase deadline, each step judged by `stepVerdict`, " ++
        "each phase observed by `observe1`/`observe2`; phase 2 only after `phase1 (ok e1)`, " ++
        "bound " ++
        "to that e1; built files read as bytes alone."
    claims := []
    subject := ``FvdepIO.Phase.check
    path := []
    noCaller := "support"
    residue := ["bwrap", "lean-toolchain", "sha", "sys-shim", "os", "runtime"]
    unproven := ["sandbox-spawn", "step-helper", "cache-fs"] }

/-- U5b E1 + U10 C1/C4: the target grammar. -/
def oracleTargetRow : Row :=
  { component := `FvdepCore.Oracle.Resolve
    contract := "U5b E1, U10 C1, C4"
    claim :=
      "An operation target reads exactly when the text is the printed `<id>@<x.y.z>` (U2 " ++
        "I4); a profile target exactly when no operation reference reads the text + it is a P2 " ++
        "id + `@` + a canonical entry version (C1's `ProfileRef` with its version required)."
    claims :=
      [(``ResolveClaims.targetOp, ``FvdepAudit.Oracle.Resolve.Proof.target_op),
        (``ResolveClaims.targetProfile, ``FvdepAudit.Oracle.Resolve.Proof.target_profile)]
    subject := ``FvdepCore.Oracle.Target.parse
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5b E1: the target's `index.json` row. -/
def oracleIndexRow : Row :=
  { component := `FvdepCore.Oracle.Resolve
    contract := "U5b E1"
    claim :=
      "The target's row = an operation of `index.json` with its id + version; none exactly " ++
        "when the index lists none (a removed record + a notice never make or erase a row)."
    claims :=
      [(``ResolveClaims.rowListed, ``FvdepAudit.Oracle.Resolve.Proof.rowOf_listed),
        (``ResolveClaims.rowAbsent, ``FvdepAudit.Oracle.Resolve.Proof.rowOf_none)]
    subject := ``FvdepCore.Oracle.rowOf
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5b E2: the snapshot's coherence over K's discovery. -/
def oracleCoherenceRow : Row :=
  { component := `FvdepCore.Oracle.Resolve
    contract := "U5b E2"
    claim :=
      "Coherent exactly when every module of the entry module's C4 closure (the entry module " ++
        "+ the modules its header graph reaches) was discovered with its source, " ++
        "`index.json`'s toolchain = the tree's `lean-toolchain` trimmed + the row's digest = " ++
        "`h` of C4's entry frame over that closure (no other root enters it)."
    claims := [(``ResolveClaims.coherenceExact, ``FvdepAudit.Oracle.Resolve.Proof.coherence_none)]
    subject := ``FvdepCore.Oracle.coherence
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5b E3 + E5: the entry stage + its work bound. -/
def oracleEntryRow : Row :=
  { component := `FvdepCore.Oracle.Resolve
    contract := "U5b E3, E5"
    claim :=
      "The countdown = the expanded size C2's decoder may visit against the budget; the entry " ++
        "stage yields `S.<fn>` exactly when `<M>.entry` is a definition with a value within the " ++
        "budget that C2 reads (no read-through facts) as a record naming the target's id + " ++
        "version + `S.<fn>`, `S` in `M`'s closure; its budget refusal exactly past the budget."
    claims :=
      [(``ResolveClaims.withinExact, ``FvdepAudit.Oracle.Resolve.Proof.within_eq),
        (``ResolveClaims.entryExact, ``FvdepAudit.Oracle.Resolve.Proof.entry_exact),
        (``ResolveClaims.entryBudget, ``FvdepAudit.Oracle.Resolve.Proof.entry_budget)]
    subject := ``FvdepCore.Oracle.entrySpec
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5b E4: the signature stage. -/
def oracleSigRow : Row :=
  { component := `FvdepCore.Oracle.Resolve
    contract := "U5b E4"
    claim :=
      "The signature = the spec definition's type read by `sigOf`, `op` = the spec's last " ++
        "component; the type refusal exactly when `sigOf` refuses a definition's type."
    claims :=
      [(``ResolveClaims.sigExact, ``FvdepAudit.Oracle.Resolve.Proof.sig_exact),
        (``ResolveClaims.sigRefused, ``FvdepAudit.Oracle.Resolve.Proof.sig_refused)]
    subject := ``FvdepCore.Oracle.specSig
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U10 C4: a profile target's `index.json` row. -/
def oracleProfileRowRow : Row :=
  { component := `FvdepCore.Oracle.Resolve
    contract := "U10 C4"
    claim :=
      "The target's profile row = a profile entry of `index.json` (either area) with its id + " ++
        "entry version; none exactly when the index lists none (schema 1 lists no profile)."
    claims :=
      [(``ResolveClaims.profileRowListed, ``FvdepAudit.Oracle.Resolve.Proof.profileRowOf_listed),
        (``ResolveClaims.profileRowAbsent, ``FvdepAudit.Oracle.Resolve.Proof.profileRowOf_none)]
    subject := ``FvdepCore.Oracle.profileRowOf
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U10 C4's E2: a profile entry's coherence over K's discovery. -/
def oracleProfileCoherenceRow : Row :=
  { component := `FvdepCore.Oracle.Resolve
    contract := "U10 C4, I1"
    claim :=
      "Coherent exactly when every module of the profile entry module's I1 closure (the entry " ++
        "module + the `Fvdep` + `FvdepPreview` modules its header graph reaches) was " ++
        "discovered with its source, `index.json`'s toolchain = the tree's `lean-toolchain` " ++
        "trimmed + the row's digest = `h` of I1's frame over that closure."
    claims :=
      [(``ResolveClaims.profileCoherenceExact,
          ``FvdepAudit.Oracle.Resolve.Proof.profileCoherence_none)]
    subject := ``FvdepCore.Oracle.profileCoherence
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U10 C4's E3 + E5: a profile entry + its projection onto the row. -/
def oracleProfileEntryRow : Row :=
  { component := `FvdepCore.Oracle.Resolve
    contract := "U10 C4, I3"
    claim :=
      "The entry stage yields the record exactly when `<M>.entry` is a definition with a " ++
        "value within the budget that C2 reads (`profileForm`, no read-through facts) as a " ++
        "record whose projection = the row: the entry " ++
        "module's spelling (the module itself = the row's locator, never decoded from the " ++
        "payload), the identity texts, every operation's fields + deviations in order, " ++
        "`uncovered`, each represented payload name plain + spelled as the row's (statuses + " ++
        "axioms aside); the incoherence refusal exactly when the projection differs; the budget " ++
        "refusal exactly when the entry value's expanded size passes the budget."
    claims :=
      [(``ResolveClaims.sameEntryExact, ``FvdepAudit.Oracle.Resolve.Proof.sameEntry_iff),
        (``ResolveClaims.profileEntryExact, ``FvdepAudit.Oracle.Resolve.Proof.profileEntry_exact),
        (``ResolveClaims.profileEntryIncoherent,
          ``FvdepAudit.Oracle.Resolve.Proof.profileEntry_incoherent),
        (``ResolveClaims.profileEntryBudget, ``FvdepAudit.Oracle.Resolve.Proof.profileEntry_budget)]
    subject := ``FvdepCore.Oracle.profileEntry
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U10 C4: the partitions from the models' export. -/
def oracleModelsRow : Row :=
  { component := `FvdepCore.Oracle.Resolve
    contract := "U10 C4, P7"
    claim :=
      "Each operation's partition (record order) = its model, a definition of the models' " ++
        "export whose type `sigOf` reads (`op` = the operation's name), applied by the step; " ++
        "the first failing operation refuses, naming its model + its class (absent, no " ++
        "definition, a type `sigOf` cannot read)."
    claims :=
      [(``ResolveClaims.modelPartsExact, ``FvdepAudit.Oracle.Resolve.Proof.modelParts_ok),
        (``ResolveClaims.modelPartsRefused, ``FvdepAudit.Oracle.Resolve.Proof.modelParts_error)]
    subject := ``FvdepCore.Oracle.modelParts
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U10 C4: the models export's roots. -/
def oracleModelRootsRow : Row :=
  { component := `FvdepCore.Oracle.Resolve
    contract := "U10 C4"
    claim :=
      "The models export's roots = every operation's model at its first occurrence, in record " ++
        "order."
    claims :=
      [(``ResolveClaims.modelRootsExact, ``FvdepAudit.Oracle.Resolve.Proof.modelRoots_exact)]
    subject := ``FvdepCore.Oracle.modelRoots
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U10 C4: a request line among a profile entry's signatures. -/
def oracleDispatchRow : Row :=
  { component := `FvdepCore.Protocol
    contract := "U10 C4, U4 B3"
    claim :=
      "A line naming the first listed signature of its name is decided as `decodeRequest` " ++
        "decides it at that signature's index; a line naming none is refused as " ++
        "`decodeRequest` refuses it under a signature of another name; over one signature = " ++
        "`decodeRequest` (its reasons included)."
    claims :=
      [(``PartsClaims.dispatchExact, ``FvdepAudit.Oracle.Parts.Proof.dispatch_exact),
        (``PartsClaims.dispatchSingle, ``FvdepAudit.Oracle.Parts.Proof.dispatch_single)]
    subject := ``FvdepCore.Protocol.decodeAmong
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U10 C4: the replies merged back by position. -/
def oracleInterleaveRow : Row :=
  { component := `FvdepCore.Oracle
    contract := "U10 C4"
    claim :=
      "Once each partition holds one reply per request of it, the merged replies = one per " ++
        "request, a refused request's `invalid` reply where it stands, each partition's " ++
        "replies at its requests' positions in order."
    claims := [(``PartsClaims.interleaveExact, ``FvdepAudit.Oracle.Parts.Proof.interleave_exact)]
    subject := ``FvdepCore.Oracle.interleave
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5b O1–O3: `fvdep oracle` as a plan. -/
def oracleCommandRow : Row :=
  { component := `FvdepCore.Oracle.Command
    contract := "U5b E1–E5, V1–V5, O1–O3; U10 C4"
    claim :=
      "A completed run of `fvdep oracle` = exactly the run written apart (`OracleRun`): the " ++
        "project, its manifest's pin or the head, the snapshot (its notice), the toolchain, " ++
        "`index.json`, the target's row, K's discovery + E2, the view, export 1 + the entry, " ++
        "export 2 + the signature, stdin, V2's staging + budgets over `Protocol.lines`, the one " ++
        "evaluation (none for no valid request), the merge, the batch budget, then the replies " ++
        "in one stdout write; a profile target (U10 C4): its row (an emptied entry refused " ++
        "before the discovery), K's discovery + I1's coherence, the view, export 1 + the entry " ++
        "coherent with its row, one export of the models + each operation's partition, stdin, " ++
        "V2's staging over every partition's signature (both budgets global, the first line " ++
        "passing one names it), one evaluation per partition with a valid request (record " ++
        "order), each partition's replies read + charged before the next step, the replies " ++
        "merged by position, then one stdout write; each refusal = its line on stderr + exit 2, " ++
        "no effect after it; every module + root parameter of a name of string components = " ++
        "them joined by `.` (`dottedPlain`); " ++
        "an interrupted run = a prefix of one; no project file written, none read through the " ++
        "generic project-file effects (the selected `fvdep.toml` = U8 Q2's `file` effect); " ++
        "every text write = LF-ended lines with no `Cc` inside (§1's line rule, structurally); " ++
        "the `oracle` grammar exact (`cliOracleArgs`) + routed to this plan with SHA-256 + T's " ++
        "default limits (`cliOracle`); a line outside it, `oracle --help` aside = exit 2 + " ++
        "`oracle`'s usage alone (`cliOracleUsage`; a leading `--project` likewise, " ++
        "`cliOracleUsageLeading`)."
    claims :=
      [(``OracleRunClaims.oracleExact, ``FvdepAudit.Oracle.Command.Proof.oracle_exact),
        (``OracleRunClaims.oraclePrefix, ``FvdepAudit.Oracle.Command.Proof.oracle_prefix),
        (``OracleRunClaims.oracleFiles, ``FvdepAudit.Oracle.Command.Proof.oracle_files),
        (``OracleRunClaims.oracleLines, ``FvdepAudit.Oracle.Command.Proof.oracle_lines),
        (``cliOracle, ``Cli.plan_oracle), (``cliOracleArgs, ``Cli.oracleArgs_eq),
        (``cliOracleUsage, ``Cli.run_oracle_malformed),
        (``cliOracleUsageLeading, ``Cli.run_oracle_malformed_leading),
        (``OracleRunClaims.dottedPlain, ``FvdepAudit.Package.Grammar.Spelling.dotted_plain)]
    subject := ``FvdepCore.Oracle.Command.plan
    path := [``main, ``Cli.plan, ``FvdepCore.Oracle.Command.plan]
    noCaller := ""
    residue :=
      ["interpreter", "library-store", "git", "cache-fs", "sandbox-spawn", "step-helper", "bwrap",
        "lean-toolchain", "oracle-driver", "sha", "toml-parse", "runtime", "os"]
    unproven := [] }

/-- U5b W0 + W5 + V3: the evaluation step's source (residue `oracle-driver`). -/
def oracleDriverRow : Row :=
  { component := `FvdepCore.Oracle.Driver
    contract := "U5b W0, W5, V3, Q4; U10 C4"
    claim :=
      "The evaluation driver = the entry module + version imports, `Protocol/Types.lean` + " ++
        "`Oracle/Wire.lean` after their import lines as fvdep was built (embedded; `lake " ++
        "test` checks the bytes), then a `main` answering each `requests.txt` line by " ++
        "`answer (@f)` into `/fvdep/work/out/replies.txt` (`f` = an operation's spec `S.fn`; " ++
        "U10 C4: a profile operation's model), run by `fvdep oracle` + U8 C7's differential " ++
        "arm; the program + the toolchain's evaluation = residue `oracle-driver` (U10 C6's " ++
        "sample driver: its own row)."
    claims := []
    subject := ``FvdepCore.Oracle.Driver.driverText
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := ["oracle-driver"] }

/-- U10 C6: the sample step's source (residue `oracle-driver`). -/
def sampleDriverRow : Row :=
  { component := `FvdepCore.Oracle.Driver
    contract := "U10 C6"
    claim :=
      "The sample driver (run by `fvdep profile … --check`'s sample step) = the entry module " ++
        "+ version imports, `Protocol/Types.lean`, `Oracle/Wire.lean` + `Oracle/Sample.lean` " ++
        "after their import lines as fvdep was built (embedded; `lake test` checks the bytes), " ++
        "then a `main` that reads no request: it writes `Sample.emit (@model) (@samples) " ++
        "[(@w…)]` (the witnesses in record order, through the `Args` instance the model's " ++
        "signature picks) whole to `/fvdep/work/out/replies.txt`; the program + the " ++
        "toolchain's evaluation = residue `oracle-driver`."
    claims := []
    subject := ``FvdepCore.Oracle.Driver.sampleText
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := ["oracle-driver"] }

/-- U10 C5 + C6: `fvdep profile … --check` as a pure effect plan. -/
def profileCheckPlanRow : Row :=
  { component := `FvdepCore.Workflow.ProfileCheck
    contract := "U10 C1, C5, C6; U8 C9, C10, E7"
    claim :=
      "`fvdep profile … --check` as a pure effect plan: R1's snapshot, then C5 exact " ++
        "(`profileOrder`: C1's single entry — unknown, an emptied entry + no adapter = usage " ++
        "stops before any discovery —, K2's discovery + E2's coherence, T1 without kernel pins, " ++
        "the view, E3's export + entry, the plain references, the models' export, per " ++
        "operation C6's sample step + its reader, the requests, the adapter step + `pair` " ++
        "folded, the final writes, each effect with its parameters), an interrupted run a " ++
        "prefix of one (`profilePrefix`); C1's single entry = C1 written apart " ++
        "(`checkTargetExact`); one operation's fold = C5 written apart (`profileVerdict`: " ++
        "positions counted, the first mismatch, the first infrastructure observation); " ++
        "the plain-name guard (`plainRefsExact`) + the request check (`requestsBound`: the " ++
        "stream = each record's §8 object as J's canonical text + LF, written apart) exact; " ++
        "every effect = R1's, T1 without pins, the discovery, the view, an export, a sample " ++
        "step, an adapter step or an output write (`profileAllowed`); `--json`'s envelopes = " ++
        "their layouts (`profileResults`); every text write = whole " ++
        "LF-ended lines with no raw Cc (`profileLines`); the `profile` grammar exact " ++
        "(`cliProfileArgs`) + routed (`cliProfile`); `profile`'s help = exit 0 + its usage on " ++
        "stdout (`cliProfileHelp`); a line outside the grammar = exit 2 + its usage alone " ++
        "(`cliProfileUsage`, `cliProfileUsageLeading`). The lines' texts + the usage text = " ++
        "tested presentation."
    claims :=
      [(``ProfileCheckClaims.profileOrder, ``FvdepAudit.Workflow.ProfileCheck.Proof.profile_exact),
        (``ProfileCheckClaims.profilePrefix,
          ``FvdepAudit.Workflow.ProfileCheck.Proof.profile_prefix),
        (``ProfileCheckClaims.profileAllowed,
          ``FvdepAudit.Workflow.ProfileCheck.Proof.profile_allowed),
        (``ProfileCheckClaims.profileLines, ``FvdepAudit.Workflow.ProfileCheck.Proof.profile_lines),
        (``ProfileCheckClaims.checkTargetExact,
          ``FvdepAudit.Workflow.ProfileCheck.Proof.checkTarget_exact),
        (``ProfileCheckClaims.profileVerdict, ``FvdepAudit.Workflow.ProfileCheck.Proof.opOut_exact),
        (``ProfileCheckClaims.profileResults,
          ``FvdepAudit.Workflow.ProfileCheck.Proof.check_results),
        (``ProfileCheckClaims.plainRefsExact,
          ``FvdepAudit.Workflow.ProfileCheck.Proof.plainRefs_exact),
        (``ProfileCheckClaims.requestsBound,
          ``FvdepAudit.Workflow.ProfileCheck.Proof.requests_exact),
        (``cliProfile, ``Cli.plan_profile),
        (``cliProfileArgs, ``FvdepAudit.Workflow.ProfileCheck.Proof.profile_args_eq),
        (``cliProfileUsage, ``Cli.run_profile_malformed),
        (``cliProfileUsageLeading, ``Cli.run_profile_malformed_leading),
        (``cliProfileHelp, ``Cli.run_profile_help)]
    subject := ``FvdepCore.Workflow.ProfileCheck.plan
    path := [``main, ``Cli.plan, ``FvdepCore.Workflow.ProfileCheck.plan]
    noCaller := ""
    residue :=
      ["interpreter", "workflow-io", "sys-shim", "library-store", "git", "project-snapshot",
        "cache-fs", "sandbox-spawn", "step-helper", "bwrap", "lean-toolchain", "toolchain-install",
        "adapter-step", "sha", "toml-parse", "runtime", "os"]
    unproven := ["oracle-driver"] }

/-- U10 C6: the sample step's output reader. -/
def sampleReadRow : Row :=
  { component := `FvdepCore.Oracle.SampleRead
    contract := "U10 C6"
    claim :=
      "The sample step's output reads as records exactly when it is the count line of some s " ++
        "from 1 to 4096 + s + w records, each W1's arguments line of values of the signature's " ++
        "types + W2's result line of a reply the result type admits, every line LF-terminated, " ++
        "nothing after the last record (`sampleReadExact`). The emission of a model serving 1 " ++
        "to " ++
        "4096 samples + the witnesses with admitted replies reads back as exactly those inputs' " ++
        "values + replies in order (`emissionRead`); each served shape over the served " ++
        "representations serves every input with its own value's reply (`modelServed`, " ++
        "`servedLawful`). The refusal texts = tested presentation."
    claims :=
      [(``SampleReadClaims.sampleReadExact, ``FvdepAudit.Oracle.SampleRead.Proof.read_exact),
        (``SampleReadClaims.emissionRead, ``FvdepAudit.Oracle.SampleRead.Link.emission_read),
        (``SampleReadClaims.modelServed, ``FvdepAudit.Oracle.SampleRead.Link.model_served),
        (``SampleReadClaims.servedLawful, ``FvdepAudit.Oracle.SampleRead.Link.served_lawful)]
    subject := ``FvdepCore.Oracle.SampleRead.read
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := [] }

/-- U10 C6: the sample step's emission (run inside the step: `StepSource`). -/
def sampleEmitRow : Row :=
  { component := `FvdepCore.Oracle.Sample
    contract := "U10 C6"
    claim :=
      "The sample step's text = the canonical decimal of the sample count + LF, then per " ++
        "input of the samples ++ the witnesses in order its W1 arguments line + LF + the " ++
        "model's served line (`malformed` where none) + LF (`emitExact`)."
    claims := [(``SampleClaims.emitExact, ``FvdepAudit.Oracle.Sample.Proof.emit_exact)]
    subject := ``FvdepCore.Oracle.Sample.emit
    path := []
    noCaller := "step"
    residue := ["runtime"]
    unproven := [] }

/-- U10 C6: a unary model's input (`Args` instance `oneArg`). -/
def sampleOneArgRow : Row :=
  { component := `FvdepCore.Oracle.Sample
    contract := "U10 C6"
    claim := "A unary model's input = its one value (`argsOne`)."
    claims := [(``SampleClaims.argsOne, ``FvdepAudit.Oracle.Sample.Proof.args_one)]
    subject := ``FvdepCore.Oracle.Sample.oneArg
    path := []
    noCaller := "step"
    residue := ["runtime"]
    unproven := [] }

/-- U10 C6: a binary model's input (`Args` instance `pairArgs`). -/
def samplePairArgsRow : Row :=
  { component := `FvdepCore.Oracle.Sample
    contract := "U10 C6"
    claim := "A binary model's input = its pair's two components, in order (`argsPair`)."
    claims := [(``SampleClaims.argsPair, ``FvdepAudit.Oracle.Sample.Proof.args_pair)]
    subject := ``FvdepCore.Oracle.Sample.pairArgs
    path := []
    noCaller := "step"
    residue := ["runtime"]
    unproven := [] }

/-- U5b O2: the oracle's observation effects (tested residues). -/
def oracleEffectsRow : Row :=
  { component := `FvdepIO.Oracle
    contract := "U5b O2"
    claim :=
      "Each oracle effect → its raw observation: the project candidates by `lstat`, the " ++
        "manifest's bytes, Lake's parse, the snapshot + its two files, K's discovery (kept for " ++
        "the build), T1's tools + the fills from that discovery + one view, the export + " ++
        "evaluation steps over that view (P5's verdict, typed causes; each evaluation's sources " ++
        "in a directory of their own: U10 C4 runs one per operation), stdin to its cap; the " ++
        "run directory + the cache's pins released at the end."
    claims := []
    subject := ``FvdepIO.Oracle.view
    path := []
    noCaller := "support"
    residue := ["sha", "toml-parse", "sys-shim", "os", "runtime"]
    unproven :=
      ["library-store", "git", "cache-fs", "sandbox-spawn", "step-helper", "bwrap",
        "lean-toolchain", "oracle-driver"] }

/-- U5 R7: a command's run directory + its lock (tested residue; case `R7.interrupted`). -/
def runDirRow : Row :=
  { component := `FvdepIO.RunDir
    contract := "U5 R7, P0"
    claim :=
      "A command's run directory lies beside a lock file the command holds until both are gone; " ++
        "the next command removes the directories whose lock is free."
    claims := []
    subject := ``FvdepIO.RunDir.claim
    path := []
    noCaller := "support"
    residue := ["os", "runtime"]
    unproven := ["cache-fs"] }

/-- U5 T1: a command's sandbox tools (tested residues). -/
def toolsRow : Row :=
  { component := `FvdepIO.Tools
    contract := "U5 T1"
    claim :=
      "The cache root (`FVDEP_CACHE`, else XDG, else `~/.cache`), the first `bwrap` on `PATH` " ++
        "at least 0.8.0, fvdep's own toolchain (elan's `lean --print-prefix`, `lean` + " ++
        "`leanexport` present), the step helper (one copy per cache, linked into the run), T1's " ++
        "fingerprint."
    claims := []
    subject := ``FvdepIO.Tools.tools
    path := []
    noCaller := "support"
    residue := ["os", "runtime"]
    unproven := ["bwrap", "lean-toolchain", "step-helper"] }

/-- U3 T1: the TOML tree + Lake's parse failure (data shapes; the `parse` effect's answer). -/
def manifestTreeRow : Row :=
  { component := `FvdepCore.Manifest.Tree
    contract := "U3 T1"
    claim :=
      "`Tree` (Lake's table, keys as strings) + `ParseError` (Lake's first error or `ofLake`'s " ++
        "key): data shapes + their derived instances, the toolchain's deriving handlers' output " ++
        "(unproved: on the nested `Tree` the `BEq` + `Repr` helpers are `partial`: opaque " ++
        "constants whose compiled recursion the kernel cannot unfold, the `runtime` residue; " ++
        "`lake test` + the manifest suite exercise the data shapes; the shipped manifest " ++
        "reader + U8's `parse` effect carry `Tree`)."
    claims := []
    subject := ``FvdepCore.Manifest.Tree
    path := []
    noCaller := "support"
    residue := []
    unproven := ["runtime"] }

/-- U5b L2–L4: the library snapshots' limits (data shapes; the `snapshot` effect's parameter). -/
def libraryLimitsRow : Row :=
  { component := `FvdepCore.Library.Limits
    contract := "U5b L2–L4, T"
    claim :=
      "`Caps` + `Limits`: L4's tree caps + the fetch, lock + diagnostic limits with T's " ++
        "defaults; derived instances (the toolchain's deriving handlers)."
    claims := []
    subject := ``FvdepCore.Library.Limits.fetchSeconds
    path := []
    noCaller := "support"
    residue := []
    unproven := ["runtime"] }

/-- U4 A: the shared SemVer version type the protocol codec + W carry (library code). -/
def versionTypeRow : Row :=
  { component := `Fvdep.Semver.Version.V1_0_0
    contract := "U4 A; U5b W1"
    claim :=
      "`Version` + `Ident` (the library's shared type, admitted with the semver entries) + " ++
        "their derived instances (the toolchain's deriving handlers)."
    claims := []
    subject := ``Fvdep.Semver.Version.V1_0_0.Version.major
    path := []
    noCaller := "support"
    residue := []
    unproven := ["runtime"] }

/-- U6 P5b: the supervisor's reading + binding of the parse child's result record. -/
def profileRecordRow : Row :=
  { component := `FvdepCore.Profile.Record
    contract := "U6 P5b"
    claim :=
      "`intake`: the parse child's result record read back exactly (canonical J text of a " ++
        "well-formed record alone: T's rules + arities, J's bounds, plain module names, " ++
        "lowercase SHA-256 digests) + bound to the supervisor's request in P5b's order — " ++
        "profile, request digest, recipe, module count, each name, each digest, a refusal's " ++
        "module inside the batch; the first failure named (`recordRead`, `recordExact`, " ++
        "`intakeExact`)."
    claims :=
      [(``ProfileClaims.recordRead, ``FvdepAudit.Profile.Proof.record_read),
        (``ProfileClaims.recordExact, ``FvdepAudit.Profile.Proof.record_exact),
        (``ProfileClaims.intakeExact, ``FvdepAudit.Profile.Proof.intake_exact)]
    subject := ``FvdepCore.Profile.intake
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U6 P5a: the request the supervisor writes + the parse child reads. -/
def profileRequestRow : Row :=
  { component := `FvdepCore.Profile.Record
    contract := "U6 P5a"
    claim :=
      "`readRequest`: the request read back exactly (canonical J text of a well-formed request " ++
        "alone: both module lists strictly ascending, each path = its module's file, the role's " ++
        "recipe, P6's limits ≥ 1, J's bounds) (`requestRead`, `requestExact`)."
    claims :=
      [(``ProfileClaims.requestRead, ``FvdepAudit.Profile.Proof.request_read),
        (``ProfileClaims.requestExact, ``FvdepAudit.Profile.Proof.request_exact)]
    subject := ``FvdepCore.Profile.readRequest
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U8 C1–C11 + Q + W1: `fvdep check`'s plan + its command line. -/
def checkPlanRow : Row :=
  { component := `FvdepCore.Workflow.Check
    contract := "U8 C1–C11, J1, J2, O2, Q1–Q6, W1"
    claim :=
      "`fvdep check` as a pure effect plan: C2's order exact (`checkOrder`; each proof entry's " ++
        "stage = `ProofRun`, its outcome — a stop, a barrier refusal (unkeyed) or a judged " ++
        "result under its challenge key: `entryProofExact`), an " ++
        "interrupted run " ++
        "a prefix of one (`checkPrefix`), no project write (`checkNoWrite`), every text write " ++
        "(`out`/`err`) = whole LF-ended lines with no raw Cc inside (`checkLines`: structural; " ++
        "each message's spelling = `escapeExact`; the " ++
        "envelope's bytes = the canonical J text of its D6 layout + LF: `jsonLineExact`), each " ++
        "proof entry's later effects after its barrier accepted (`checkBarrierFirst`; a " ++
        "differential entry's view + exports = effects of their own kind, C7), at most one " ++
        "capture; each barrier or phases request that occurs uses its proof entry's projection, " ++
        "the barrier under the request printed from it (`captureLineage`; the request's fields: " ++
        "`requestLayout`), the reason code of a refusal (`refusalCode`), a clock answer outside " ++
        "D2's UTC = the clock's stop (O2: `checkOrder`'s `Finished`), the typed report " ++
        "(`checkResults`: each block's + module object's selection, the exit-2 causes, P5's " ++
        "disagreement, the exit; R8; the selections it shares with U2 pinned: " ++
        "`selectionsExact`) + its `--json` envelope (`jsonResults`: always well-formed, J2's " ++
        "layout whenever that layout is + every receipt is within D2 + D3, else `internal` with " ++
        "the status head kept: `fallbackS`), the one status snapshot (`snapshotExact`: the " ++
        "record's observed notices, then the pin's; its head; U11 S1 + S2); the `check` grammar " ++
        "exact (`cliCheckArgs`) + a " ++
        "well-formed line (`--json` included) routed to this plan with SHA-256 + T's default " ++
        "limits (`cliCheck`); `check`'s help = exit 0 + its usage on stdout (`cliCheckHelp`); a " ++
        "line outside the grammar, `check --help` aside = exit 2 + `check`'s usage alone " ++
        "(`cliCheckUsage`; a leading `--project` likewise, `cliCheckUsageLeading`). Shared " ++
        "adapters (U7: tested data): `judgeObs` + `FvdepCore.Admit.kresults` (the kernels' " ++
        "observations)."
    claims :=
      [(``CheckClaims.checkOrder, ``FvdepAudit.Workflow.Check.Proof.check_exact),
        (``CheckClaims.checkPrefix, ``FvdepAudit.Workflow.Check.Proof.check_prefix),
        (``CheckClaims.entryProofExact, ``FvdepAudit.Workflow.Check.Proof.runs_entryProof),
        (``CheckClaims.checkNoWrite, ``FvdepAudit.Workflow.Check.Proof.check_no_write),
        (``CheckClaims.checkLines, ``FvdepAudit.Workflow.Check.Proof.check_lines),
        (``CheckClaims.checkBarrierFirst, ``FvdepAudit.Workflow.Check.Proof.check_barrier_first),
        (``CheckClaims.captureLineage, ``FvdepAudit.Workflow.Check.Proof.capture_lineage),
        (``CheckClaims.requestLayout, ``FvdepAudit.Workflow.Check.Proof.request_layout),
        (``CheckClaims.refusalCode, ``FvdepAudit.Workflow.Check.Proof.refusal_code),
        (``CheckClaims.checkResults, ``FvdepAudit.Workflow.Check.Proof.check_results),
        (``CheckClaims.jsonResults, ``FvdepAudit.Workflow.Check.Proof.json_results),
        (``CheckClaims.snapshotExact, ``FvdepAudit.Workflow.Check.Proof.snapshot_exact),
        (``cliCheck, ``Cli.plan_check),
        (``cliCheckArgs, ``FvdepAudit.Workflow.Check.Proof.check_args_eq),
        (``cliCheckUsage, ``Cli.run_check_malformed),
        (``cliCheckUsageLeading, ``Cli.run_check_malformed_leading),
        (``cliCheckHelp, ``Cli.run_check_help),
        (``CheckClaims.jsonLineExact, ``FvdepAudit.Workflow.Check.Proof.jsonLine_exact),
        (``CheckClaims.selectionsExact, ``FvdepAudit.Workflow.Check.Proof.selections_exact)]
    subject := ``FvdepCore.Workflow.Check.plan
    path := [``main, ``Cli.plan, ``FvdepCore.Workflow.Check.plan]
    noCaller := ""
    residue :=
      ["interpreter", "workflow-io", "library-store", "git", "cache-fs", "sandbox-spawn",
        "step-helper", "bwrap", "lean-toolchain", "lean-parser", "kernels", "toolchain-install",
        "project-snapshot", "sha", "toml-parse", "runtime", "os"]
    unproven := [] }

/-- U8 K1 + K2: `fvdep lock` as a pure effect plan. -/
def lockPlanRow : Row :=
  { component := `FvdepCore.Workflow.Lock
    contract := "U8 K1, K2, J1, J2, O2, W1"
    claim :=
      "`fvdep lock` as a pure effect plan: K1's order exact (`lockOrder`: Q1's project, the " ++
        "writer lock's guard — its refusal a stop before any project file is read —, `check`'s " ++
        "chain over every manifest module (no id requested), the clock once (an answer outside " ++
        "D2's UTC = the clock's stop), P9's decision, the commit step, then the writes), an " ++
        "interrupted run a prefix of one (`lockPrefix`); every effect = one `check` may issue, " ++
        "the guard or a `replace` of `fvdep.lock`, at most one per run (`lockWriteSet`); a " ++
        "`replace` comes after the guard held, the whole chain, a UTC clock answer + every " ++
        "fresh result meeting the saved policy, with the canonical bytes of the lock made of " ++
        "the pin + each fresh receipt (`lockNoWriteBeforeDecision`: a refusal or a stop before " ++
        "the replace writes nothing; the bytes = the canonical J text of the lock's D4 layout, " ++
        "the cap = 1 MiB: `encodeLockExact`); every text write (`out`/`err`) = whole LF-ended " ++
        "lines with no raw Cc inside (`lockLines`); the text after the commit step, the " ++
        "`--json` envelope (always well-formed, J2's layout under `lock` whenever that layout " ++
        "is + every receipt is within D2 + D3), a stop's envelope + the guard's stop = their " ++
        "layouts written apart (`lockResults`); the `lock` grammar exact (`cliLockArgs`) + a " ++
        "well-formed line (`--json` included) routed to this plan with SHA-256 + T's default " ++
        "limits (`cliLock`); `lock`'s help = exit 0 + its usage on stdout (`cliLockHelp`); a " ++
        "line outside the grammar, `lock --help` aside = exit 2 + `lock`'s usage alone " ++
        "(`cliLockUsage`; a leading `--project` likewise, `cliLockUsageLeading`). The guard's " ++
        "scope (every effect of the plan's rest; the output-failure diagnostic follows the " ++
        "release) + the replaced bytes on disk (U3 F2: a failed replace leaves the old or the " ++
        "new bytes) = the interpreter's (tested)."
    claims :=
      [(``LockClaims.lockOrder, ``FvdepAudit.Workflow.Lock.Proof.lock_exact),
        (``LockClaims.lockPrefix, ``FvdepAudit.Workflow.Lock.Proof.lock_prefix),
        (``LockClaims.lockWriteSet, ``FvdepAudit.Workflow.Lock.Proof.lock_write_set),
        (``LockClaims.lockNoWriteBeforeDecision,
          ``FvdepAudit.Workflow.Lock.Proof.lock_no_write_before_decision),
        (``LockClaims.lockLines, ``FvdepAudit.Workflow.Lock.Proof.lock_lines),
        (``LockClaims.lockResults, ``FvdepAudit.Workflow.Lock.Proof.lock_results),
        (``cliLock, ``Cli.plan_lock),
        (``cliLockArgs, ``FvdepAudit.Workflow.Lock.Proof.lock_args_eq),
        (``cliLockUsage, ``Cli.run_lock_malformed),
        (``cliLockUsageLeading, ``Cli.run_lock_malformed_leading),
        (``cliLockHelp, ``Cli.run_lock_help),
        (``CheckClaims.encodeLockExact, ``FvdepAudit.Workflow.Lock.Proof.encodeLock_exact)]
    subject := ``FvdepCore.Workflow.Lock.plan
    path := [``main, ``Cli.plan, ``FvdepCore.Workflow.Lock.plan]
    noCaller := ""
    residue :=
      ["interpreter", "workflow-io", "sys-shim", "library-store", "git", "cache-fs",
        "sandbox-spawn", "step-helper", "bwrap", "lean-toolchain", "lean-parser", "kernels",
        "toolchain-install", "project-snapshot", "sha", "toml-parse", "runtime", "os"]
    unproven := [] }

/-- U8 S1–S3: `fvdep status` as a pure effect plan. -/
def statusPlanRow : Row :=
  { component := `FvdepCore.Workflow.Status
    contract := "U8 S1–S3, J1, J2, O1"
    claim :=
      "`fvdep status` as a pure effect plan: S1's order exact (`statusOrder`: Q1 through Q6 — " ++
        "`check`'s chain, no capture stage —, then an absent lock = every manifest module " ++
        "`no lock entry`, exit 1 (an empty manifest: 0), U2 P5's disagreement = every module " ++
        "not delivered with it, exit 1, nothing else read, or the one capture of the modules " ++
        "whose receipt names the current verification profile, each such proof module's inputs " ++
        "without a build (`inputsExact`: the index row, K2's discovery + E2's coherence, the " ++
        "H3 digests spelled apart; `factsOfExact`: the discovery read as facts; no source read " ++
        "on an older receipt's behalf), the report = U2 P6's reason + P7's " ++
        "exit over those inputs, then the writes), an interrupted run a prefix of one " ++
        "(`statusPrefix`); every effect = the project, a file read (a project file, the " ++
        "library store's `lifecycle.json`: U11 S1, or the pinned tree's `lifecycle-v1.json`: " ++
        "U11 T3), Lake's parse, the snapshot, W1's destinations, U11 S1's store query, the " ++
        "capture, K2's discovery (+ a `proof_for` entry's transport discovery) or an output " ++
        "(`statusNoBuild`: a differential module's adapter frame = a read of its named " ++
        "files; no " ++
        "step, view, fill, compile, kernel, adapter run, replace, writer " ++
        "lock or clock); every text write = whole LF-ended lines with no raw Cc " ++
        "(`statusLines`); the `--json` envelope (always well-formed, J2's status layout " ++
        "whenever that layout is) + a stop's envelope = their layouts written apart " ++
        "(`statusResults`); the `status` grammar exact (`cliStatusArgs`) + a well-formed line " ++
        "routed to this plan with SHA-256 + T's default limits (`cliStatus`); `status`'s help " ++
        "= exit 0 + its usage on stdout (`cliStatusHelp`); a line outside the grammar, " ++
        "`status --help` aside = exit 2 + `status`'s usage alone (`cliStatusUsage`; a leading " ++
        "`--project` likewise, `cliStatusUsageLeading`). A delivery claim rests on the lock's " ++
        "receipts (residue `lock-receipts`: S3)."
    claims :=
      [(``StatusPlanClaims.statusOrder, ``FvdepAudit.Workflow.Status.Proof.status_exact),
        (``StatusPlanClaims.statusPrefix, ``FvdepAudit.Workflow.Status.Proof.status_prefix),
        (``StatusPlanClaims.statusNoBuild, ``FvdepAudit.Workflow.Status.Proof.status_no_build),
        (``StatusPlanClaims.statusLines, ``FvdepAudit.Workflow.Status.Proof.status_lines),
        (``StatusPlanClaims.statusResults, ``FvdepAudit.Workflow.Status.Proof.status_results),
        (``StatusPlanClaims.inputsExact, ``FvdepAudit.Workflow.Status.Proof.runs_entryInputs),
        (``StatusPlanClaims.factsOfExact, ``FvdepAudit.Oracle.Resolve.Proof.factsOf_exact),
        (``cliStatus, ``Cli.plan_status),
        (``cliStatusArgs, ``FvdepAudit.Workflow.Status.Proof.status_args_eq),
        (``cliStatusUsage, ``Cli.run_status_malformed),
        (``cliStatusUsageLeading, ``Cli.run_status_malformed_leading),
        (``cliStatusHelp, ``Cli.run_status_help)]
    subject := ``FvdepCore.Workflow.Status.plan
    path := [``main, ``Cli.plan, ``FvdepCore.Workflow.Status.plan]
    noCaller := ""
    residue :=
      ["interpreter", "workflow-io", "lock-receipts", "sys-shim", "library-store", "git",
        "project-snapshot", "lean-parser", "sha", "toml-parse", "runtime", "os"]
    unproven := [] }

/-- U8 I1 + I2: `fvdep init` as a pure effect plan. -/
def initPlanRow : Row :=
  { component := `FvdepCore.Workflow.Init
    contract := "U8 I1, I2, O1"
    claim :=
      "`fvdep init` as a pure effect plan: I1's order exact (`initOrder`: the directory, " ++
        "K1's guard, Q2's absence check under it, the cache's place (a cache directory at or " ++
        "below fvdep.toml's or fvdep.lock's path = io), the head fetched now (a served " ++
        "fallback = its Fetch failed line), the toolchain check, one replace of fvdep.toml with " ++
        "the canonical bytes of the head + the policy + no module, then the created line), an " ++
        "interrupted run a prefix of one (`initPrefix`); every effect = one `InitAllowed` names " ++
        "(`initAllowed`); every text write = whole LF-ended lines with no raw Cc (`initLines`); " ++
        "the `init` grammar exact (`cliInitArgs`) + a well-formed line routed to this plan " ++
        "(`cliInit`); `init`'s help = exit 0 + its usage on stdout (`cliInitHelp`); a line " ++
        "outside the grammar = exit 2 + `init`'s usage alone (`cliInitUsage`, " ++
        "`cliInitUsageLeading`). The absence check + the rename run under the writer lock: a " ++
        "process outside fvdep creating fvdep.toml between them is outside the model (I2)."
    claims :=
      [(``InitPlanClaims.initOrder, ``FvdepAudit.Workflow.Init.Proof.init_exact),
        (``InitPlanClaims.initPrefix, ``FvdepAudit.Workflow.Init.Proof.init_prefix),
        (``InitPlanClaims.initAllowed, ``FvdepAudit.Workflow.Init.Proof.init_allowed),
        (``InitPlanClaims.initLines, ``FvdepAudit.Workflow.Init.Proof.init_lines),
        (``cliInit, ``Cli.plan_init),
        (``cliInitArgs, ``FvdepAudit.Workflow.Init.Proof.init_args_eq),
        (``cliInitUsage, ``Cli.run_init_malformed),
        (``cliInitUsageLeading, ``Cli.run_init_malformed_leading),
        (``cliInitHelp, ``Cli.run_init_help)]
    subject := ``FvdepCore.Workflow.Init.plan
    path := [``main, ``Cli.plan, ``FvdepCore.Workflow.Init.plan]
    noCaller := ""
    residue :=
      ["interpreter", "workflow-io", "sys-shim", "library-store", "git", "project-snapshot", "sha",
        "toml-parse", "runtime", "os"]
    unproven := [] }

/-- U11 F: `fvdep fetch` as a pure effect plan. -/
def fetchPlanRow : Row :=
  { component := `FvdepCore.Workflow.Fetch
    contract := "U11 F, L1–L7"
    claim :=
      "`fvdep fetch` as a pure effect plan: a completed run = `FetchRun` exactly (`fetchOrder`: " ++
        "`refresh` — the source's store, its lock, L3's prior record under the lock (damaged = " ++
        "`io`, before any network), F1's feed (a failure or a document outside schema 1 = " ++
        "`Fetch failed: …` naming the record's last successful fetch, `fetch_failed`), the " ++
        "clock (not D2's UTC = `io`, nothing written), L4's transition + cap, the replace, the " ++
        "unlock after every outcome once the lock is held (`refreshExact`) — then the " ++
        "`Fetched library status at …` line after the acknowledged replace alone, or the " ++
        "stop's line), an interrupted run a prefix of one (`fetchPrefix`); every effect = the " ++
        "store, its lock + release, the feed, the record's read + replace, the clock or an " ++
        "output (`fetchAllowed`: no project read, writer lock, snapshot, capture or build); " ++
        "every text write = whole LF-ended lines with no raw Cc (`fetchLines`); the line " ++
        "`fetch` alone runs it, its usage + help (`cliFetch`, `cliFetchUsage`, " ++
        "`cliFetchLeading`, `cliFetchHelp`); the failure + success lines written apart " ++
        "(`fetchTextsExact`). The unlock = an effect the plan issues after every outcome once " ++
        "the lock is held, whatever it answers; the lock's physical release (the interpreter " ++
        "drops its handle before `unlock`, so the descriptor's close releases the `flock` " ++
        "lock) = residue `workflow-io`. Tested presentation, shared with the spec (data): " ++
        "`outsideText`, `overCapText`, `writeText`, `encodeText`, `noCommitText`, " ++
        "`lockText`, the store's `damaged` + `stayedLocked` texts (each line's spelling = " ++
        "`escapeExact`). The store's other writers are fvdep processes under the same lock " ++
        "(L5): a process outside fvdep writing the store is outside the model."
    claims :=
      [(``FetchPlanClaims.refreshExact, ``FvdepAudit.Workflow.Fetch.Proof.refresh_exact),
        (``FetchPlanClaims.fetchOrder, ``FvdepAudit.Workflow.Fetch.Proof.fetch_exact),
        (``FetchPlanClaims.fetchPrefix, ``FvdepAudit.Workflow.Fetch.Proof.fetch_prefix),
        (``FetchPlanClaims.fetchAllowed, ``FvdepAudit.Workflow.Fetch.Proof.fetch_allowed),
        (``FetchPlanClaims.fetchLines, ``FvdepAudit.Workflow.Fetch.Proof.fetch_lines),
        (``FetchPlanClaims.fetchTextsExact, ``FvdepAudit.Workflow.Fetch.Proof.fetch_texts),
        (``cliFetch, ``Cli.plan_fetch), (``cliFetchUsage, ``Cli.run_fetch_malformed),
        (``cliFetchLeading, ``Cli.run_fetch_leading), (``cliFetchHelp, ``Cli.run_fetch_help)]
    subject := ``FvdepCore.Workflow.Fetch.plan
    path := [``main, ``Cli.plan, ``FvdepCore.Workflow.Fetch.plan]
    noCaller := ""
    residue :=
      ["interpreter", "workflow-io", "sys-shim", "library-store", "git", "sha", "runtime", "os"]
    unproven := [] }

/-- U11 O1–O6: `fvdep outdated` as a pure effect plan. -/
def outdatedPlanRow : Row :=
  { component := `FvdepCore.Workflow.Outdated
    contract := "U11 O1–O6, J1, J2"
    claim :=
      "`fvdep outdated` as a pure effect plan: O1's order exact (`outdatedOrder`: Q1's " ++
        "project, Q3's manifest (no lock, no Lake pin), U8 I1's narrowed W1 before the fetch, " ++
        "F2's `refresh` (`refreshExact`: its unlock issued after every outcome once the lock " ++
        "is held), the pin's tree + its `lifecycle-v1.json` (absent = " ++
        "its `index.json`'s projection; outside its schema or over 1 MiB = `schema`), the view " ++
        "(the record after the refresh, else the pin's metadata), S1's snapshot (the record's " ++
        "observed notices, the pin's, the view's), one row per manifest module " ++
        "(`outdatedRows`), the lines or the envelope; F3's failure = its line on stderr first, " ++
        "then the pin's read: the rows over the prior record's document, else over the pin's " ++
        "metadata (its feed, else its `index.json`'s projection), exit 2 (a pin stop = no " ++
        "rows); a stop after the refresh keeps the record's head + F3's reason: O5), an " ++
        "interrupted run a prefix of one " ++
        "(`outdatedPrefix`); every effect = `fetch`'s, the project, `fvdep.toml`'s read + " ++
        "Lake's parse, W1's destinations, the pin's snapshot + its `lifecycle-v1.json` or an " ++
        "output (`outdatedAllowed`: no writer lock, project write, capture, step or build); " ++
        "every text write = whole LF-ended lines with no raw Cc (`outdatedLines`); the " ++
        "`--json` envelope + a stop's = J2's layouts written apart whenever well-formed, else " ++
        "`internal` (`outdatedResults`); the `outdated` grammar exact (`cliOutdatedArgs`) + a " ++
        "well-formed line routed to this plan with T's default limits (`cliOutdated`); its " ++
        "help (`cliOutdatedHelp`); a line outside the grammar, `outdated --help` aside = exit 2 " ++
        "+ its usage alone (`cliOutdatedUsage`, `cliOutdatedUsageLeading`). A row's lines " ++
        "(`Row.lines`) = tested presentation."
    claims :=
      [(``OutdatedPlanClaims.outdatedOrder, ``FvdepAudit.Workflow.Outdated.Proof.outdated_exact),
        (``OutdatedPlanClaims.outdatedPrefix, ``FvdepAudit.Workflow.Outdated.Proof.outdated_prefix),
        (``OutdatedPlanClaims.outdatedAllowed,
          ``FvdepAudit.Workflow.Outdated.Proof.outdated_allowed),
        (``OutdatedPlanClaims.outdatedLines, ``FvdepAudit.Workflow.Outdated.Proof.outdated_lines),
        (``OutdatedPlanClaims.outdatedResults,
          ``FvdepAudit.Workflow.Outdated.Proof.outdated_results),
        (``cliOutdated, ``Cli.plan_outdated),
        (``cliOutdatedArgs, ``FvdepAudit.Workflow.Outdated.Proof.outdated_args_eq),
        (``cliOutdatedUsage, ``Cli.run_outdated_malformed),
        (``cliOutdatedUsageLeading, ``Cli.run_outdated_malformed_leading),
        (``cliOutdatedHelp, ``Cli.run_outdated_help)]
    subject := ``FvdepCore.Workflow.Outdated.plan
    path := [``main, ``Cli.plan, ``FvdepCore.Workflow.Outdated.plan]
    noCaller := ""
    residue :=
      ["interpreter", "workflow-io", "sys-shim", "library-store", "git", "project-snapshot", "sha",
        "toml-parse", "runtime", "os"]
    unproven := [] }

/-- U11 U1–U4 + T9: `fvdep upgrade` as a pure effect plan. -/
def upgradePlanRow : Row :=
  { component := `FvdepCore.Workflow.Upgrade
    contract := "U11 U1–U4, T9, S1, P1, J1, J2"
    claim :=
      "`fvdep upgrade` as a pure effect plan: U1's order exact (`upgradeOrder`: Q1's project, " ++
        "the writer lock's guard, Q3 (every id a manifest module), Q4, W1, Q5's pinned " ++
        "snapshot, " ++
        "the targets — a `--to` version that a pinned snapshot of this toolchain lists reads no " ++
        "head, else F2's `refresh` + each target over its record, the pin moved to exactly the " ++
        "record's commit when the pinned snapshot is on another toolchain or lacks one —, T9's " ++
        "`proof_for` per target over the final tree's feed, M′, " ++
        "`check`'s chain over M′, the clock once, P9's decision, the decided bytes, the " ++
        "replaces (the lock, then the manifest when it changed), the writes), an interrupted " ++
        "run a prefix of one (`upgradePrefix`); every effect = `check`'s, F2's, the guard or a " ++
        "replace of `fvdep.lock` or `fvdep.toml`, the replaced files a prefix of the lock, then " ++
        "the manifest (`upgradeWriteSet`); each replace after the whole decision with its " ++
        "file's decided bytes (`upgradeNoWriteBeforeDecision`); every text write = whole " ++
        "LF-ended lines with no raw Cc (`upgradeLines`); the texts, the envelope + a stop's = " ++
        "their layouts written apart, J2's check before the first replace = every reachable " ++
        "outcome's layout (`upgradeResults`); the targets, M′ + S1's original-pin notices " ++
        "(`upgradeTarget`) + T9's `proof_for` (`transportChoiceExact`) = their specs written " ++
        "apart; the target's + the last lines' texts written apart (`upgradeTextsExact`; " ++
        "`commitLine` + `present` = tested presentation, shared with `lock` + `check`); F2's " ++
        "refresh = `fetch`'s (its unlock issued after every outcome once the lock is held, " ++
        "whatever it answers: `refreshExact`); the `upgrade` grammar exact (`cliUpgradeArgs`) + " ++
        "a well-formed line routed to this plan with SHA-256 + T's default limits " ++
        "(`cliUpgrade`); its help (`cliUpgradeHelp`); a line outside the grammar, `upgrade " ++
        "--help` aside = exit 2 + its usage alone (`cliUpgradeUsage`, " ++
        "`cliUpgradeUsageLeading`)."
    claims :=
      [(``UpgradePlanClaims.upgradeOrder, ``FvdepAudit.Workflow.Upgrade.Proof.upgrade_exact),
        (``UpgradePlanClaims.upgradePrefix, ``FvdepAudit.Workflow.Upgrade.Proof.upgrade_prefix),
        (``UpgradePlanClaims.upgradeWriteSet,
          ``FvdepAudit.Workflow.Upgrade.Proof.upgrade_write_set),
        (``UpgradePlanClaims.upgradeNoWriteBeforeDecision,
          ``FvdepAudit.Workflow.Upgrade.Proof.upgrade_no_write_before_decision),
        (``UpgradePlanClaims.upgradeLines, ``FvdepAudit.Workflow.Upgrade.Proof.upgrade_lines),
        (``UpgradePlanClaims.upgradeResults, ``FvdepAudit.Workflow.Upgrade.Proof.upgrade_results),
        (``UpgradePlanClaims.upgradeTarget, ``FvdepAudit.Workflow.Upgrade.Proof.upgrade_target),
        (``UpgradePlanClaims.transportChoiceExact,
          ``FvdepAudit.Workflow.Upgrade.Proof.transport_choice),
        (``UpgradePlanClaims.upgradeTextsExact, ``FvdepAudit.Workflow.Upgrade.Proof.upgrade_texts),
        (``cliUpgrade, ``Cli.plan_upgrade),
        (``cliUpgradeArgs, ``FvdepAudit.Workflow.Upgrade.Proof.upgrade_args_eq),
        (``cliUpgradeUsage, ``Cli.run_upgrade_malformed),
        (``cliUpgradeUsageLeading, ``Cli.run_upgrade_malformed_leading),
        (``cliUpgradeHelp, ``Cli.run_upgrade_help)]
    subject := ``FvdepCore.Workflow.Upgrade.plan
    path := [``main, ``Cli.plan, ``FvdepCore.Workflow.Upgrade.plan]
    noCaller := ""
    residue :=
      ["interpreter", "workflow-io", "sys-shim", "library-store", "git", "cache-fs",
        "sandbox-spawn", "step-helper", "bwrap", "lean-toolchain", "lean-parser", "kernels",
        "toolchain-install", "project-snapshot", "sha", "toml-parse", "runtime", "os"]
    unproven := [] }

/-- U11 O2: one manifest module's `outdated` row. -/
def outdatedRowRow : Row :=
  { component := `FvdepCore.Workflow.Outdated
    contract := "U11 O2 + T2"
    claim :=
      "A manifest module's `outdated` row = O2's row written apart (`RowS`): the latest " ++
        "candidate in U2's order (a version the view lists for the id that P8 over S1's " ++
        "snapshot leaves unretracted; none = no unretracted version), its classification " ++
        "against the pinned version (equal = `up_to_date` after a successful refresh, " ++
        "`cached_equal` after a failed one; else T2's relation over the view's compat edges " ++
        "of the id: `classifyExact`), P8's retraction of the pinned version."
    claims :=
      [(``OutdatedPlanClaims.outdatedRows, ``FvdepAudit.Workflow.Outdated.Proof.outdated_rows)]
    subject := ``FvdepCore.Workflow.Outdated.outdatedRow
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U11 T2: the relation between two versions of one operation id. -/
def classifyRow : Row :=
  { component := `FvdepCore.Lifecycle.Classify
    contract := "U11 T2 + O2 + D2"
    claim :=
      "Two versions of one operation id: `same` exactly when a path of proven steps joins " ++
        "them (a step = a version's first row naming a listed older version through a " ++
        "`proven` compat edge, taken in either direction), else `notStated` for one major " ++
        "version, else `major` (`classifyExact`; `root`'s climb ends: each step lowers the " ++
        "count of listed versions below)."
    claims :=
      [(``ClassifyClaims.classifyExact, ``FvdepAudit.Lifecycle.Classify.Proof.classify_exact)]
    subject := ``FvdepCore.Lifecycle.classify
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U11 T2: the compat forest's path between two versions. -/
def transportPathRow : Row :=
  { component := `FvdepCore.Lifecycle.Transport
    contract := "U11 T2"
    claim :=
      "The path between two versions of an operation id = the unique simple path of its " ++
        "compat forest (a version's first row naming a listed older version, any status): " ++
        "ups from the start to the lowest common ancestor, then downs to the end; none when " ++
        "either is unlisted or the trees differ (`pathExact`)."
    claims := [(``TransportClaims.pathExact, ``FvdepAudit.Lifecycle.Transport.Proof.path_exact)]
    subject := ``FvdepCore.Lifecycle.transportPath
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U11 T3: the descriptor's first stop (the origin version listed). -/
def transportOriginRow : Row :=
  { component := `FvdepCore.Lifecycle.Transport
    contract := "U11 T3"
    claim :=
      "`proof_for`'s version passes T3's first check exactly when the pinned " ++
        "snapshot's `index.json` lists it as an operation of the id (`originExact`); its stop " ++
        "is a `schema` stop (`originCode`)."
    claims :=
      [(``TransportClaims.originExact, ``FvdepAudit.Lifecycle.Transport.Proof.origin_none),
        (``TransportClaims.originCode, ``FvdepAudit.Lifecycle.Transport.Proof.origin_code)]
    subject := ``FvdepCore.Lifecycle.originStop
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U11 T3: the transport descriptor over the pinned feed. -/
def transportDescriptorRow : Row :=
  { component := `FvdepCore.Lifecycle.Transport
    contract := "U11 T3"
    claim :=
      "T3 accepts a descriptor exactly when the pinned feed, decoded, supports one: " ++
        "coherent with `index.json`, the simple path, each step's locator, plain names, the " ++
        "sorted proof modules (`descriptorSound`, `descriptorComplete`); its bytes = U3 J4's " ++
        "text of its layout + LF (`descriptorBytes`); a refusal = an `io` stop for an " ++
        "unreadable feed (a link or special file, a read fault), else a `schema` stop " ++
        "(`descriptorCode`). The stops' texts: tested."
    claims :=
      [(``TransportClaims.descriptorSound, ``FvdepAudit.Lifecycle.Transport.Proof.descriptor_sound),
        (``TransportClaims.descriptorCode, ``FvdepAudit.Lifecycle.Transport.Proof.descriptor_code),
        (``TransportClaims.descriptorComplete,
          ``FvdepAudit.Lifecycle.Transport.Proof.descriptor_complete),
        (``TransportClaims.descriptorBytes,
          ``FvdepAudit.Lifecycle.Transport.Proof.descriptor_bytes)]
    subject := ``FvdepCore.Lifecycle.descriptorOf
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U11 T4: the selected library proof sources. -/
def transportSelectionRow : Row :=
  { component := `FvdepCore.Lifecycle.Transport
    contract := "U11 T4"
    claim :=
      "The library proof sources a transport binds = the `FvdepProofs` modules K2's " ++
        "discovery read over the steps' registry modules, complete + within S1's caps, in " ++
        "discovery order (`selectionExact`); a refusal = a `schema` stop exactly when the " ++
        "discovery is incomplete, else an `io` stop (`selectionCode`). The stops' texts: tested."
    claims :=
      [(``TransportClaims.selectionExact, ``FvdepAudit.Lifecycle.Transport.Proof.selection_ok),
        (``TransportClaims.selectionCode, ``FvdepAudit.Lifecycle.Transport.Proof.selection_code)]
    subject := ``FvdepCore.Lifecycle.selection
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U11 T4: the files `proof_sources` frames. -/
def transportFilesRow : Row :=
  { component := `FvdepCore.Lifecycle.Transport
    contract := "U11 T4; U3 D3"
    claim :=
      "`proof_sources`' frame = the proof files alone without a transport (earlier " ++
        "receipts unchanged), + the selected library proof sources + the descriptor at " ++
        "`.fvdep/transport` with one (`proofFilesExact`)."
    claims :=
      [(``TransportClaims.proofFilesExact, ``FvdepAudit.Lifecycle.Transport.Proof.proof_files)]
    subject := ``FvdepCore.Lifecycle.proofFiles
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U11 T5: the generated transport module. -/
def transportSourceRow : Row :=
  { component := `FvdepCore.Lifecycle.Transport
    contract := "U11 T5"
    claim :=
      "`FvdepTransport.lean` = T5's text: the imports, then `FvdepTransport.proof` " ++
        "stating the target statement over root-qualified names, proved by `Eq.trans` of the " ++
        "manifest's proof + the steps' compat theorems (`transportSourceExact`). Shared with " ++
        "the spec: U2 I3's module-form helpers `Seg.camel`, `camelAll`, `vPart` (the steps' " ++
        "registry modules, `regNameS`: also `ProofRun`'s roots)."
    claims :=
      [(``TransportClaims.transportSourceExact,
          ``FvdepAudit.Lifecycle.Transport.Proof.transport_source)]
    subject := ``FvdepCore.Lifecycle.transportSource
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U11 T5 + T6: the theorem phase 2's judge checks + its extra sources. -/
def transportedRow : Row :=
  { component := `FvdepCore.Workflow.Check
    contract := "U11 T5, T6, T8"
    claim :=
      "With a transport, phase 2 judges `FvdepTransport.proof` over the manifest's proof " ++
        "modules + the selected library proof sources + `FvdepTransport` (T5's text over the " ++
        "descriptor + the manifest's + E3's names; a spec or ABI shape name that is no plain " ++
        "name = `schema`); without one, the manifest's proof + no extra source " ++
        "(`transportLineage`; the request, template + key around it: `checkOrder`; the key " ++
        "the stage returns: `entryProofExact`)."
    claims := [(``CheckClaims.transportLineage, ``FvdepAudit.Workflow.Check.Proof.transported_eq)]
    subject := ``FvdepCore.Workflow.Check.transported
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U11 D: `fvdep diff` as a pure effect plan. -/
def diffPlanRow : Row :=
  { component := `FvdepCore.Workflow.Report
    contract := "U11 D1–D3; U8 R1, R3"
    claim :=
      "`fvdep diff` as a pure effect plan: D1's order exact (`diffOrder`: a malformed id or " ++
        "version, or two equal versions = usage before any read; R1's snapshot (no project " ++
        "option: the nearest project's pin, else the head); both versions' membership (a " ++
        "listed operation or a removed record of the id; an unknown version = R3's unknown " ++
        "line, exit 2) before any resolution; each listed version through R3's resolution in " ++
        "its own run namespace (module index 0, then 1); then D2's lines: the relation's line " ++
        "= T2 over the snapshot's index written apart (`ClassS` over the id's rows: " ++
        "`classifyExact`), each version's lines, each version's notices), an interrupted run " ++
        "a prefix of one (`diffPrefix`); every effect = show's at module index 0 or 1 " ++
        "(`diffAllowed`: no writer lock, capture, barrier, phase, kernel, clock or replace); " ++
        "every text write = whole LF-ended lines with no raw Cc (`diffLines`); the `diff` " ++
        "grammar exact (`cliDiffArgs`) + a line of it routed to this plan (`cliDiff`); its " ++
        "help (`cliDiffHelp`); a line outside the grammar = exit 2 + `diff`'s usage alone " ++
        "(`cliDiffUsage`), a leading `--project` = fvdep's usage (`cliDiffLeading`). The " ++
        "lookup (`find`, `member`) + the lines (the type printer, each version's lines, the " ++
        "notices) = tested presentation."
    claims :=
      [(``DiffPlanClaims.diffOrder, ``FvdepAudit.Workflow.Report.Proof.diff_exact),
        (``DiffPlanClaims.diffPrefix, ``FvdepAudit.Workflow.Report.Proof.diff_prefix),
        (``DiffPlanClaims.diffAllowed, ``FvdepAudit.Workflow.Report.Proof.diff_allowed),
        (``DiffPlanClaims.diffLines, ``FvdepAudit.Workflow.Report.Proof.diff_lines),
        (``cliDiff, ``Cli.plan_diff),
        (``cliDiffArgs, ``FvdepAudit.Workflow.Report.Proof.diff_args_eq),
        (``cliDiffUsage, ``Cli.run_diff_malformed), (``cliDiffLeading, ``Cli.run_diff_leading),
        (``cliDiffHelp, ``Cli.run_diff_help)]
    subject := ``FvdepCore.Workflow.Report.diffPlan
    path := [``main, ``Cli.plan, ``FvdepCore.Workflow.Report.diffPlan]
    noCaller := ""
    residue :=
      ["interpreter", "workflow-io", "sys-shim", "library-store", "git", "project-snapshot",
        "cache-fs", "sandbox-spawn", "step-helper", "bwrap", "lean-toolchain", "toolchain-install",
        "sha", "toml-parse", "runtime", "os"]
    unproven := [] }

/-- U8 R1 + R2: `fvdep list` as a pure effect plan. -/
def listPlanRow : Row :=
  { component := `FvdepCore.Workflow.Report
    contract := "U8 R1, R2, J1, J2, O1; U10 C2"
    claim :=
      "`fvdep list` as a pure effect plan: R1's snapshot then R2's writes exact (`listOrder`: " ++
        "no project = the library source's head, a project = its pin after Q3's manifest read, " ++
        "a refusal = Q1's stop; L's notice first; Q5's toolchain + index.json; the rows' lines " ++
        "(a profile row's = `profileLine`: shared, tested presentation) | the envelope), an " ++
        "interrupted run a prefix of one (`listPrefix`); every effect = the " ++
        "project, the read of fvdep.toml, Lake's parse, the snapshot or an output " ++
        "(`listAllowed`: no writer lock, capture, build or replace); every text write = whole " ++
        "LF-ended lines with no raw Cc (`listLines`); the rows over the decoded index = per id " ++
        "its latest version + its obligation counts, ids ascending (`listRows`); the --json " ++
        "envelope (always well-formed, J2's list layout whenever that layout is) + a stop's = " ++
        "their layouts written apart (`listResults`); the `list` grammar " ++
        "exact (`cliListArgs`) + a well-formed line routed to this plan (`cliList`); `list`'s " ++
        "help = exit 0 + its usage on stdout (`cliListHelp`); a line outside the grammar = exit " ++
        "2 + `list`'s usage alone (`cliListUsage`, `cliListUsageLeading`); U10 C2's current " ++
        "profile entries over the decoded index = P4 + C2 written apart (`listProfiles`: per id " ++
        "its latest published entry, with --previews its latest preview, each shown only when " ++
        "it lists an operation (never an earlier one), ids ascending; a schema-1 index lists " ++
        "none)."
    claims :=
      [(``ListPlanClaims.listOrder, ``FvdepAudit.Workflow.Report.Proof.list_exact),
        (``ListPlanClaims.listPrefix, ``FvdepAudit.Workflow.Report.Proof.list_prefix),
        (``ListPlanClaims.listAllowed, ``FvdepAudit.Workflow.Report.Proof.list_allowed),
        (``ListPlanClaims.listLines, ``FvdepAudit.Workflow.Report.Proof.list_lines),
        (``ListPlanClaims.listRows, ``FvdepAudit.Workflow.Report.Proof.rows_exact),
        (``ListPlanClaims.listProfiles, ``FvdepAudit.Workflow.Report.Proof.current_rows_exact),
        (``ListPlanClaims.listResults, ``FvdepAudit.Workflow.Report.Proof.list_results),
        (``cliList, ``Cli.plan_list),
        (``cliListArgs, ``FvdepAudit.Workflow.Report.Proof.list_args_eq),
        (``cliListUsage, ``Cli.run_list_malformed),
        (``cliListUsageLeading, ``Cli.run_list_malformed_leading),
        (``cliListHelp, ``Cli.run_list_help)]
    subject := ``FvdepCore.Workflow.Report.listPlan
    path := [``main, ``Cli.plan, ``FvdepCore.Workflow.Report.listPlan]
    noCaller := ""
    residue :=
      ["interpreter", "workflow-io", "sys-shim", "library-store", "git", "project-snapshot", "sha",
        "toml-parse", "runtime", "os"]
    unproven := [] }

/-- U8 R1 + R3: `fvdep show` as a pure effect plan. -/
def showPlanRow : Row :=
  { component := `FvdepCore.Workflow.Report
    contract := "U8 R1, R3, O1; U10 C1, C3"
    claim :=
      "`fvdep show` as a pure effect plan: R1's snapshot then R3 exact (`showOrder`: a " ++
        "malformed target = usage before any read; the lookup — an active operation = T1, K2's " ++
        "discovery + E2's coherence, the view, E3's export of the registry entry, the spec " ++
        "export, its lines; a removed record = its lines; an unknown target = its usage stop; " ++
        "a profile target = U10 C3's entries from index.json alone, then their lines (each " ++
        "with its notices: U11 B7), else its removed record + notices (B7), none = the " ++
        "unknown-target stop), U10 C3's entries = C3 written apart (`showProfiles`: a " ++
        "version = that entry, none = the current published entry, then the current preview), " ++
        "B7's lookup over rows + removed records + each entry's notices written apart " ++
        "(`showProfilesRemoved`), " ++
        "an interrupted run a prefix of one (`showPrefix`); every effect = R1's, " ++
        "T1 without kernel pins, the discovery, the view, an export or an output " ++
        "(`showAllowed`: no writer lock, capture, barrier, phase, kernel, clock or replace); " ++
        "every text write = whole LF-ended lines with no raw Cc (`showLines`); " ++
        "`--json`'s envelope " ++
        "= interface §6's layout over `index.json`'s objects (`showResults`); the `show` " ++
        "option/operand grammar exact (`cliShowArgs`) + a line of it routed to this plan " ++
        "(`cliShow`); " ++
        "`show`'s help = exit 0 + its usage on stdout (`cliShowHelp`); a line outside the " ++
        "grammar = exit 2 + `show`'s usage alone (`cliShowUsage`, `cliShowUsageLeading`). The " ++
        "target's grammar (`Target.parse`: U2's ModuleRef, else U10 C1's profile target, claim " ++
        "`targetExact`), the lookup (`find`: the latest, a removed record, an unknown version) " ++
        "+ the lines (the type printer + the profile lines included) = tested presentation."
    claims :=
      [(``ShowPlanClaims.showOrder, ``FvdepAudit.Workflow.Report.Proof.show_exact),
        (``ShowPlanClaims.showPrefix, ``FvdepAudit.Workflow.Report.Proof.show_prefix),
        (``ShowPlanClaims.showAllowed, ``FvdepAudit.Workflow.Report.Proof.show_allowed),
        (``ShowPlanClaims.showLines, ``FvdepAudit.Workflow.Report.Proof.show_lines),
        (``ShowPlanClaims.showResults, ``FvdepAudit.Workflow.Report.Proof.show_results),
        (``ShowPlanClaims.showProfiles, ``FvdepAudit.Workflow.Report.Proof.shown_exact),
        (``ShowPlanClaims.showProfilesRemoved, ``FvdepAudit.Workflow.Report.Proof.found_exact),
        (``cliShow, ``Cli.plan_show),
        (``cliShowArgs, ``FvdepAudit.Workflow.Report.Proof.show_args_eq),
        (``cliShowUsage, ``Cli.run_show_malformed),
        (``cliShowUsageLeading, ``Cli.run_show_malformed_leading),
        (``cliShowHelp, ``Cli.run_show_help)]
    subject := ``FvdepCore.Workflow.Report.showPlan
    path := [``main, ``Cli.plan, ``FvdepCore.Workflow.Report.showPlan]
    noCaller := ""
    residue :=
      ["interpreter", "workflow-io", "sys-shim", "library-store", "git", "project-snapshot",
        "cache-fs", "sandbox-spawn", "step-helper", "bwrap", "lean-toolchain", "toolchain-install",
        "sha", "toml-parse", "runtime", "os"]
    unproven := [] }

/-- U8 R1 + R4: `fvdep brief` as a pure effect plan. -/
def briefPlanRow : Row :=
  { component := `FvdepCore.Workflow.Report
    contract := "U8 R1, R4, O1"
    claim :=
      "`fvdep brief` as a pure effect plan: R1's snapshot then R4 exact (`briefOrder`: a target " ++
        "outside U2's ModuleRef = usage before any read; the lookup — an active operation = " ++
        "R3's resolution (T1, K2's discovery + E2's coherence, the view, E3's export of the " ++
        "registry entry, the spec export), then its lines; a removed record or an unknown " ++
        "target = its usage stop), an interrupted run a prefix of one (`briefPrefix`); every " ++
        "effect = show's (`briefAllowed`: no writer lock, capture, barrier, phase, kernel, " ++
        "clock or replace); every text write = whole LF-ended lines with no raw Cc " ++
        "(`briefLines`); the `brief` option/operand grammar exact (`cliBriefArgs`) + a line of " ++
        "it routed to this plan (`cliBrief`); `brief`'s help = exit 0 + its usage on stdout " ++
        "(`cliBriefHelp`); a line outside the grammar = exit 2 + `brief`'s usage alone " ++
        "(`cliBriefUsage`, `cliBriefUsageLeading`). The lookup (`find`) + the lines (the steps, " ++
        "the profile's rules, the `type_of%` templates, the fvdep.toml entries) = tested " ++
        "presentation (the templates: W.brief's round trip through fvdep check)."
    claims :=
      [(``BriefPlanClaims.briefOrder, ``FvdepAudit.Workflow.Report.Proof.brief_exact),
        (``BriefPlanClaims.briefPrefix, ``FvdepAudit.Workflow.Report.Proof.brief_prefix),
        (``BriefPlanClaims.briefAllowed, ``FvdepAudit.Workflow.Report.Proof.brief_allowed),
        (``BriefPlanClaims.briefLines, ``FvdepAudit.Workflow.Report.Proof.brief_lines),
        (``cliBrief, ``Cli.plan_brief),
        (``cliBriefArgs, ``FvdepAudit.Workflow.Report.Proof.brief_args_eq),
        (``cliBriefUsage, ``Cli.run_brief_malformed),
        (``cliBriefUsageLeading, ``Cli.run_brief_malformed_leading),
        (``cliBriefHelp, ``Cli.run_brief_help)]
    subject := ``FvdepCore.Workflow.Report.briefPlan
    path := [``main, ``Cli.plan, ``FvdepCore.Workflow.Report.briefPlan]
    noCaller := ""
    residue :=
      ["interpreter", "workflow-io", "sys-shim", "library-store", "git", "project-snapshot",
        "cache-fs", "sandbox-spawn", "step-helper", "bwrap", "lean-toolchain", "toolchain-install",
        "sha", "toml-parse", "runtime", "os"]
    unproven := [] }

/-- U8 C10: an adapter's reply lines read. -/
def adapterReplyRow : Row :=
  { component := `FvdepCore.Workflow.Adapter
    contract := "U8 C10"
    claim :=
      "A reply line read exactly (`decodeReplyExact`): over 1 MiB = overCap; outside C10's " ++
        "reply profile (J's grammar, depth + repeated keys, no string cap: `decodeLoose`) = " ++
        "notJson; a value in none of §8's four forms = notReply; else its form, an `ok` value " ++
        "read at the result type (an optional result's `some` value; a value outside that " ++
        "type's encoding = `foreign`, compared as a mismatch)."
    claims :=
      [(``AdapterClaims.decodeReplyExact, ``FvdepAudit.Workflow.Adapter.Proof.decodeReply_exact)]
    subject := ``FvdepCore.Workflow.Adapter.decodeReply
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U8 C9: a differential check's requests. -/
def adapterInputsRow : Row :=
  { component := `FvdepCore.Workflow.Adapter
    contract := "U8 C9"
    claim :=
      "The requests of a differential check (`requestsExact`): each line decodes back to its " ++
        "tuple under the signature, the requests distinct (per argument type C9's edge set + 64 " ++
        "seeded tuples, kept when they decode back, the first of each). The edge sets + the " ++
        "seeded values = tested data."
    claims := [(``AdapterClaims.requestsExact, ``FvdepAudit.Workflow.Adapter.Proof.requests_exact)]
    subject := ``FvdepCore.Workflow.Adapter.of
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U8 C10 + E7: the adapter's run read as E7's observations (`paired` + `compareOne`'s verdict
claimed, an input's display text included; the fault + mismatch texts = tested presentation). -/
def differentialRow : Row :=
  { component := `FvdepCore.Workflow.Differential
    contract := "U8 C7, C10"
    claim :=
      "`pair` = `paired`'s observations, each as `render` prints it (`pairRendered`); " ++
        "`paired`: the adapter's run as typed observations = exactly `PairRun`, written apart " ++
        "(`pairExact`) — changed named files, else replies past 8 MiB, each the one fault; " ++
        "else the reply lines (each LF-ended one + a clean run's final fragment) paired by " ++
        "position with the requests + the oracle's answers (`Pairs`: a comparison per line read " ++
        "as a reply other than `invalid`; the first line breaking the protocol or an " ++
        "`invalid` reply = the fault naming its input, nothing later; lines past the requests, " ++
        "a request without a line or a failed process = the run's end fault; a line + request " ++
        "the oracle left unanswered = fvdep's own fault), then, when every observation is an " ++
        "unsupported comparison (none included) with no fault before, the no-supported-reply " ++
        "fault; `compareOne`'s verdict (`compareVerdict`); `render`'s typed choices " ++
        "(`renderKind`: a comparison under the frame's digest + the op, its input's display " ++
        "text = `inputTextS` (E7's key: two requests share one only when these texts agree; " ++
        "its escape + cut spelled apart: `escapeExact`, `cutExact`), its " ++
        "verdict = `compareOne`'s; an adapter fault = infra `adapter`, the " ++
        "oracle's shortfall = infra `io`). Tested: the step's execution controls " ++
        "(`helperArgs`, `limits`, `pathCandidate`) under residue `adapter-step`; the fault " ++
        "texts (`faultText`, `render`'s fault strings: argv[0], a failed run's stderr line) = " ++
        "tested presentation; the mismatches' J texts = tested key payload (E7 merges equal " ++
        "keys: their spelling can change the count of reasons, never a verdict) (tester-11's " ++
        "`adapter.` group, `lake test` DiffT)."
    claims :=
      [(``AdapterClaims.pairRendered, ``FvdepAudit.Workflow.Differential.Proof.pair_rendered),
        (``AdapterClaims.pairExact, ``FvdepAudit.Workflow.Differential.Proof.paired_exact),
        (``AdapterClaims.compareVerdict, ``FvdepAudit.Workflow.Differential.Proof.compare_verdict),
        (``AdapterClaims.renderKind, ``FvdepAudit.Workflow.Differential.Proof.render_kind)]
    subject := ``FvdepCore.Workflow.Differential.pair
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := ["adapter-step"] }

/-- U8 Q1–Q6: the project + its files as typed stops. -/
def workflowFilesRow : Row :=
  { component := `FvdepCore.Workflow.Files
    contract := "U8 Q1–Q6"
    claim :=
      "Q's maps: the project's selection, the manifest's text + validation, the lock's read + " ++
        "D4's decode, L's typed refusal (`Fetch failed` = `fetch_failed`, a store fault = " ++
        "`io`), the snapshot's toolchain + `index.json` — each a typed stop (interface " ++
        "§6's code + the stderr line) or its value = its table written apart; the consumer's " ++
        "Lake pin: a stderr warning line or none, never an exit change, given the observed " ++
        "revision (`lakeRev`'s extraction = tested presentation); the stop texts (U3 T's " ++
        "details, D4's render, the toolchain message) = shared tested presentation."
    claims :=
      [(``CheckClaims.filesProject, ``FvdepAudit.Workflow.Check.Proof.projectDir_eq),
        (``CheckClaims.filesManifestText, ``FvdepAudit.Workflow.Check.Proof.manifestText_eq),
        (``CheckClaims.filesManifestOf, ``FvdepAudit.Workflow.Check.Proof.manifestOf_eq),
        (``CheckClaims.filesLock, ``FvdepAudit.Workflow.Check.Proof.lockOf_eq),
        (``CheckClaims.filesLibrary, ``FvdepAudit.Workflow.Check.Proof.libraryOf_eq),
        (``CheckClaims.filesSnapshot, ``FvdepAudit.Workflow.Check.Proof.snapStop_eq),
        (``CheckClaims.filesLake, ``FvdepAudit.Workflow.Check.Proof.lakeLine_eq)]
    subject := ``FvdepCore.Workflow.lakeLine
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U8 C5 (U4 V5a): the entry record's ABI field exactly (its namespace prefix = the import, inside
the entry closure). -/
def entryAbiRow : Row :=
  { component := `FvdepCore.Oracle.Resolve
    contract := "U8 C5, U4 V5a"
    claim :=
      "`entryAbi`: E3's read of `M.entry` (as `entrySpec`'s) → the record's ABI field exactly: " ++
        "absent = none, `P.<shape>` with its namespace prefix `P` in the entry's closure = " ++
        "(`P`, the shape) (`entryAbiExact`); the budget refusal exactly past the budget " ++
        "(`entryAbiBudget`); every other refusal = `inconsistent` (`entryAbiRefuses`)."
    claims :=
      [(``CheckClaims.entryAbiExact, ``FvdepAudit.Oracle.Resolve.Proof.entry_abi_exact),
        (``CheckClaims.entryAbiBudget, ``FvdepAudit.Oracle.Resolve.Proof.entry_abi_budget),
        (``CheckClaims.entryAbiRefuses, ``FvdepAudit.Oracle.Resolve.Proof.entry_abi_refuses)]
    subject := ``FvdepCore.Oracle.entryAbi
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U5 S1 + U8 Q2: a file's type as `fstat` reports it + `openat`'s answer (data shapes; the mode's
reading). -/
def fileKindRow : Row :=
  { component := `FvdepCore.FileKind
    contract := "U5 S1, U8 Q2"
    claim :=
      "`Kind` (`st_mode & S_IFMT`'s file types, `Kind.ofMode` = Linux's `<sys/stat.h>` values) " ++
        "+ `Opened` (`openat`'s errno, or the kind + size): data shapes + their derived " ++
        "instances, read by S1's snapshot + Q2's project-file reader."
    claims := []
    subject := ``FvdepCore.Phase.Kind.ofMode
    path := []
    noCaller := "support"
    residue := []
    unproven := ["runtime"] }

/-- U6 P5a, P5b, P6, T, C1: the profile's data (data shapes; the role's spelling). -/
def profileTypesRow : Row :=
  { component := `FvdepCore.Profile.Types
    contract := "U6 P5a, P5b, P6, T, C1"
    claim :=
      "The profile's data: C1's tree of occurrences, P6's limits + their defaults, the roles " ++
        "+ their spelling (`Role.text`), the request + record shapes; derived instances (the " ++
        "toolchain's deriving handlers)."
    claims := []
    subject := ``FvdepCore.Profile.Role.text
    path := []
    noCaller := "support"
    residue := []
    unproven := ["runtime"] }

/-- U6 K + P4 + I3 + K4: the profile's table (reviewed data). -/
def profileTableRow : Row :=
  { component := `FvdepCore.Profile.Table
    contract := "U6 K, P4, I3, K4"
    claim :=
      "The profile's table: K's admitted kinds + the atoms each may own + its slot rule, S, " ++
        "Lean's " ++
        "generated declaration names, the admitted deriving classes (reviewed data: contract " ++
        "U6's layer 2)."
    claims := []
    subject := ``FvdepCore.Profile.table
    path := []
    noCaller := "support"
    residue := []
    unproven := ["profile-table"] }

/-- U6 P3: a module's grammar list. -/
def profileGrammarRow : Row :=
  { component := `FvdepCore.Profile.Check
    contract := "U6 P3"
    claim :=
      "`grammar`: a module's grammar list opens with `Init` (`grammarInit`: the proved part); " ++
        "its tail — the closure's toolchain modules, depth-first first-meeting order, one " ++
        "listing each — is tested, not proved (ruling, U6-D: `lake test` ProfileC + P4's " ++
        "differential, whose loaded order = the frontend's `allImportedModuleNames`)."
    claims := [(``ProfileClaims.grammarInit, ``FvdepAudit.Profile.Proof.grammar_init)]
    subject := ``FvdepCore.Profile.grammar
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- Interface §1: the line rule. -/
def lineRuleRow : Row :=
  { component := `FvdepCore.Doc
    contract := "interface §1"
    claim :=
      "`escapeControls`: a message's text = its characters' spellings in order: TAB, LF + CR as " ++
        "`\\t`, `\\n` + `\\r`, each other Unicode `Cc` character as `\\u00` + its two " ++
        "uppercase hexadecimal digits, every other character as is (`escapeExact`)."
    claims := [(``LineClaims.escapeExact, ``FvdepAudit.Line.Proof.escape_exact)]
    subject := ``FvdepCore.Doc.escapeControls
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U6 T: a finding's detail cap. -/
def profileDetailRow : Row :=
  { component := `FvdepCore.Profile.Check
    contract := "U6 T"
    claim :=
      "`cutDetail`: a text within 1,024 UTF-8 bytes whole, else its longest prefix within " ++
        "1,021 bytes + `...` (`cutExact`; its bound `detailBytes`); every recorded " ++
        "refusal's detail stays within the cap (`outcomeDetails`; `outcomeOf` cuts each, a " ++
        "parse or cap event's text included)."
    claims :=
      [(``ProfileClaims.cutExact, ``FvdepAudit.Line.Proof.cut_exact),
        (``ProfileClaims.detailBytes, ``FvdepAudit.Profile.Proof.detail_bytes),
        (``ProfileClaims.outcomeDetails, ``FvdepAudit.Profile.Proof.outcome_details)]
    subject := ``FvdepCore.Profile.cutDetail
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U6 C1, C2, K0, K0', P4, I2, I3, K4: the walk over one command's tree. -/
def profileWalkRow : Row :=
  { component := `FvdepCore.Profile.Check
    contract := "U6 C1, C2, K0, K0', P4, I2, I3, K4"
    claim :=
      "`walk`: a command's first finding = the head of the spec's findings in C1's total order, " ++
        "every rule restated over the occurrence's ancestor chain (`walkFirst`; a declaring " ++
        "slot's path holds no anchor kind); a clean " ++
        "command = no rule fires at any occurrence (`walkAccepts`); the layouts (`shapeOk`) = " ++
        "spec text shared with the implementation, their match to Lean's parser = residue."
    claims :=
      [(``ProfileClaims.walkFirst, ``FvdepAudit.Profile.Walk.Proof.walk_first),
        (``ProfileClaims.walkAccepts, ``FvdepAudit.Profile.Walk.Proof.walk_accepts)]
    subject := ``FvdepCore.Profile.walk
    path := []
    noCaller := "support"
    residue := []
    unproven := ["lean-parser"] }

/-- U6 C1: the body stage's step, folded over a module's items (`fvdep-parse` folds it command by
command). -/
def profileBodyRow : Row :=
  { component := `FvdepCore.Profile.Check
    contract := "U6 C1, C2"
    claim :=
      "`step` folded over a module's items: the body stage's event = the spec's — each " ++
        "command's first finding under the namespace of the scope stack the earlier clean " ++
        "commands built, else a parse or cap stop at its item (`bodyFirst`); the transitions " ++
        "(`nextScopes`) restate `next` verbatim: their link to K0''s layouts rests on the " ++
        "table's `.namespaceCmd`, `.sectionCmd` + `.endCmd` rows + the fail-closed `lake test` " ++
        "cases."
    claims := [(``ProfileClaims.bodyFirst, ``FvdepAudit.Profile.Stage.Proof.body_first)]
    subject := ``FvdepCore.Profile.step
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U6 C1, I1, I2, I3 (a), K0': the header stage. -/
def profileHeaderRow : Row :=
  { component := `FvdepCore.Profile.Check
    contract := "U6 C1, C2, I1, I2, I3, K0'"
    claim :=
      "`header`: a module's header finding = the head of the spec's header findings in C1's " ++
        "order — its own name (I2), the header's layout, `module`, `prelude`, each import's " ++
        "layout, modifier, name (I1's pure rules: by parsed components, another batch module " ++
        "alone; I1's presence read = residue `lean-parser`, after them) + I3 (a) on the name, " ++
        "each at C1's location (`headerFirst`); the layout readers " ++
        "(`headerParts`, `keywordSlot`, `importParts`) = spec text shared with the " ++
        "implementation, their match to Lean's parser = residue; `importAdmitted` restates " ++
        "`importOk` verbatim (I1's sets, read against the contract)."
    claims := [(``ProfileClaims.headerFirst, ``FvdepAudit.Profile.Stage.Proof.header_first)]
    subject := ``FvdepCore.Profile.header
    path := []
    noCaller := "support"
    residue := []
    unproven := ["lean-parser"] }

/-- U6 C1, P3, P5, P5b: the child's batch (`fvdep-parse` reaches it through `execute`). -/
def profileConcludeRow : Row :=
  { component := `FvdepCore.Profile.Batch
    contract := "U6 C1, P3, P5, P5b"
    claim :=
      "`conclude`: the batch's outcome + each module's grammar from the child's observations in " ++
        "C1's order (the header stage over every module, then the body stage); `accepted` only " ++
        "when the observations name the request's modules in order, every header was observed " ++
        "with no event + every body met its input's end with no event (`concludeAccepts`); the " ++
        "outcome = the spec's over the header stage's findings + the observed body events " ++
        "(`concludeFirst`)."
    claims :=
      [(``ProfileClaims.concludeAccepts, ``FvdepAudit.Profile.Batch.conclude_accepts),
        (``ProfileClaims.concludeFirst, ``FvdepAudit.Profile.Barrier.Proof.conclude_first)]
    subject := ``FvdepCore.Profile.conclude
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U6 P5a, P5c, P5b, B3: the supervisor's verdict on the parse step (U7's admission + U8's `check`
reach it before any compile, fill or view): the IO's `disposition`, then the plans' `verdictOf`. -/
def profileJudgeRow : Row :=
  { component := `FvdepCore.Profile.Barrier
    contract := "U6 P5a, P5c, P5b, B3"
    claim :=
      "`disposition` (the barrier step's answer, `FvdepIO.Admit.barrierIn`) = P5c's first " ++
        "failure of the parse step's run in P5c's order, else the record's bytes " ++
        "(`dispositionExact`; no failure ⇒ the run carries the record: `judgeRecord`); " ++
        "`verdictOf` (`check`'s + `admit`'s plans, over those bytes) = P5b's intake + B3's " ++
        "outcome mapping (`verdictOfExact`). `judge` = their composition, the dev seam's " ++
        "(`fvdep-dev profile check`): `accepted r` exactly when the disposition yields the " ++
        "record's bytes + the intake binds them to the request as `r` + `r` is accepted " ++
        "(`judgeAccepts`), every verdict = the spec's (`judgeExact`). All frozen " ++
        "(U6 Q2)."
    claims :=
      [(``ProfileClaims.dispositionExact, ``FvdepAudit.Profile.Barrier.Proof.disposition_exact),
        (``ProfileClaims.verdictOfExact, ``FvdepAudit.Profile.Barrier.Proof.verdictOf_exact),
        (``ProfileClaims.judgeRecord, ``FvdepAudit.Profile.Barrier.Proof.judge_record),
        (``ProfileClaims.judgeAccepts, ``FvdepAudit.Profile.Batch.judge_accepts),
        (``ProfileClaims.judgeExact, ``FvdepAudit.Profile.Barrier.Proof.judge_exact)]
    subject := ``FvdepCore.Profile.verdictOf
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U6 P1–P6: `fvdep-parse`'s IO (its root = `FvdepIO.Parse.main`). -/
def parseExecuteRow : Row :=
  { component := `FvdepIO.Parse
    contract := "U6 P1–P6"
    claim :=
      "The parse child performs P5a → P5b on the step's layout: the request read canonical-only " ++
        "(`readRequest`), each source's digest = the request's, each module's header + commands " ++
        "parsed by Lean's parser (a clean header's toolchain imports read present first: I1) " ++
        "under its grammar (P3: the toolchain's modules at " ++
        "`/fvdep/sysroot` alone), each command converted under P6's caps + folded into the walk " ++
        "(`step`), stopping at the batch's first event, the batch concluded (`conclude`) + its " ++
        "record written (`assemble`)."
    claims := []
    subject := ``FvdepIO.Parse.execute
    path := [``FvdepIO.Parse.main, ``FvdepIO.Parse.execute]
    noCaller := ""
    residue := ["os", "runtime"]
    unproven := ["lean-parser"] }

/-- U6 P1: `fvdep-parse`'s arguments. -/
def parsePlanRow : Row :=
  { component := `FvdepIO.Parse
    contract := "U6 P1"
    claim :=
      "`fvdep-parse` takes no argument (its inputs + output are the step's layout); any " ++
        "argument = a usage error (exit 2)."
    claims := []
    subject := ``FvdepIO.Parse.plan
    path := [``FvdepIO.Parse.main, ``FvdepIO.Parse.plan]
    noCaller := ""
    residue := []
    unproven := ["lean-parser"] }

/-- U6 P1 + P5a: the profile step's supervisor IO (U7's admission + U8's `check` call it). -/
def profileStepRow : Row :=
  { component := `FvdepIO.Profile
    contract := "U6 P1, P5a"
    claim :=
      "The supervisor stages the request + the frozen batch + the parse child beside the step " ++
        "helper and runs the parse step through U5's runner (its deadline = P6's `seconds`); " ++
        "its observation goes to P5c's `Run` (U6's `judge`; admission reads it through " ++
        "`disposition` + `verdictOf`, U6 B3's same steps); a library's rows = each trusted " ++
        "header's explicit imports in source order."
    claims := []
    subject := ``FvdepIO.Profile.runStep
    path := []
    noCaller := "support"
    residue := ["os", "runtime"]
    unproven := ["sandbox-spawn", "lean-parser"] }

/-- U9 S7: the names a module's C library takes. -/
def clibNamesRow : Row :=
  { component := `FvdepCore.CLib
    contract := "U9 S7"
    claim :=
      "`stem`: a module's C name stem = its id with `.` → `_`, injective over module ids (no " ++
        "segment holds `_`) (`stemExact`)."
    claims := [(``CLibClaims.stemExact, ``FvdepAudit.CLib.Proof.stem_claim)]
    subject := ``FvdepCore.CLib.stem
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U9 Q: the phase-1 C's binding. -/
def qualifyRow : Row :=
  { component := `FvdepCore.CLib
    contract := "U9 Q1–Q5"
    claim :=
      "`qualify`: over the implementation modules' phase-1 C, which form is bound = the " ++
        "spec's (Q2's byte convention for the pinned emitter's lines: a line starting " ++
        "`LEAN_EXPORT `, ending `{`, holding ` <name>(`) — the one file defining the direct " ++
        "name (the toolchain's `l_` mangling) " ++
        "exactly once, its initializer (the toolchain's name) exactly once in the initializer " ++
        "form, then the boxed " ++
        "wrapper (the toolchain's name) when defined (exactly once, the object form), else the " ++
        "direct function (the object form); every other input refused (Q5); Q4's result class = " ++
        "the table (`qualifyExact`)."
    claims := [(``CLibClaims.qualifyExact, ``FvdepAudit.CLib.Proof.qualify_claim)]
    subject := ``FvdepCore.CLib.qualify
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U9 H2: the build record's bytes. -/
def buildRecordRow : Row :=
  { component := `FvdepCore.CLib
    contract := "U9 H2"
    claim :=
      "`encodeRecord`: `fvdep-build.json` = the canonical J text of interface §6's object + LF; " ++
        "with every field within J's string cap, those bytes decode back to the object " ++
        "(`buildRecordExact`)."
    claims := [(``CLibClaims.buildRecordExact, ``FvdepAudit.CLib.Proof.record_claim)]
    subject := ``FvdepCore.CLib.encodeRecord
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U21 B1, B2, Q2: the names of a WebAssembly build. -/
def wasmNamesRow : Row :=
  { component := `FvdepCore.Wasm
    contract := "U21 B1, Q2"
    claim :=
      "`buildName`: a build's name = `--name`'s where it follows the rule " ++
        "(`[a-z][a-z0-9_-]*`, at most 64 characters), for one id without it `fvdep_` + the " ++
        "id with `_` for each `.` under the same rule, else none; `shapeOf`: the three ABI " ++
        "constants that have a WebAssembly form (`wasmNamesExact`)."
    claims := [(``WasmClaims.wasmNamesExact, ``FvdepAudit.Wasm.Proof.names_claim)]
    subject := ``FvdepCore.Wasm.buildName
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U21 H1: the build record's bytes. -/
def wasmRecordRow : Row :=
  { component := `FvdepCore.Wasm
    contract := "U21 H1"
    claim :=
      "`encodeRecord`: `<name>.wasm.json` = the canonical J text of interface §6's object + " ++
        "LF; with every field within J's string cap, those bytes decode back to the object " ++
        "(`wasmRecordExact`)."
    claims := [(``WasmClaims.wasmRecordExact, ``FvdepAudit.Wasm.Proof.record_claim)]
    subject := ``FvdepCore.Wasm.encodeRecord
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U21 S1, S2 c + e: the reader of the emitted C. -/
def wasmTextRow : Row :=
  { component := `FvdepCore.Wasm.CText
    contract := "U21 S1, S2 c, e"
    claim :=
      "`read`: an accepted file = the emitter's fixed lines around its items, one after the " ++
        "other to the last byte, each in one of the emitter's forms: a whole function, " ++
        "declaration, constant, variable or declared variable of a listed type, one name each, " ++
        "whose blocks + string literals close, over the emitter's alphabet alone; `runs` = " ++
        "exactly the words that stand in a text, those inside string literals included; an " ++
        "initializer that `readInit` accepts holds the listed lines + nothing else " ++
        "(`itemsExact`). A refusal makes no claim."
    claims := [(``WasmTextClaims.itemsExact, ``FvdepAudit.Wasm.CText.Proof.text_claim)]
    subject := ``FvdepCore.Wasm.CText.read
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U21 R5, S, T3: the slicer. -/
def sliceRow : Row :=
  { component := `FvdepCore.Wasm.Slice
    contract := "U21 R5, S1, S2, S5, T3, W"
    claim :=
      "`cut`: an accepted slice holds, for each program, every definition that it reaches from " ++
        "its symbol in its own files + nothing else, each name with one definition, its bytes " ++
        "unchanged; every kept constant has its value: from the start, which sets exactly the " ++
        "initializers' constants, each once, or on first use with its cell + its maker; every " ++
        "function that a file declares, the program uses + the slice does not hold is one that " ++
        "fvdep's runtime has (`sliceExact`); in the start each constant stands after those of " ++
        "the start that its maker's code reaches (`sliceOrder`); a refusal for a name with two " ++
        "definitions, a function that the runtime lacks or a name that no file defines is " ++
        "right, comes after what the contract puts before it + is the first of its kind " ++
        "(`sliceStops`); the C text + the entry's lines = the contract's layout (`sliceText`). " ++
        "That such a slice computes what the whole files compute = the premise S3."
    claims :=
      [(``SliceClaims.sliceExact, ``FvdepAudit.Wasm.Slice.Proof.slice_exact),
        (``SliceClaims.sliceOrder, ``FvdepAudit.Wasm.Slice.Proof.slice_order),
        (``SliceClaims.sliceStops, ``FvdepAudit.Wasm.Slice.Proof.slice_stops),
        (``SliceClaims.sliceText, ``FvdepAudit.Wasm.Slice.Proof.slice_text)]
    subject := ``FvdepCore.Wasm.Slice.cut
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U21 T1: the names asked of the toolchain. -/
def sliceRequestRow : Row :=
  { component := `FvdepCore.Wasm.Slice
    contract := "U21 T1"
    claim :=
      "`request`: the names that a program uses, its files declare + none of them defines, " ++
        "each once, over the reading of the files that the slice is cut from; its one stop = " ++
        "a file's form (`requestExact`)."
    claims := [(``SliceClaims.requestExact, ``FvdepAudit.Wasm.Slice.Proof.request_exact)]
    subject := ``FvdepCore.Wasm.Slice.request
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U21 M1: the module reader. -/
def wasmModuleRow : Row :=
  { component := `FvdepCore.Wasm.Module
    contract := "U21 M1"
    claim :=
      "`stop`: accepted bytes start as a WebAssembly module of version 1; whole sections follow " ++
        "to the last byte, in the format's order, each at most once, none of them an import, a " ++
        "start, a custom, a tag or an unknown one; one 32-bit memory that is not shared, with a " ++
        "maximum of at most 32,768 pages; the exports = the memory, `fvdep_alloc` + the " ++
        "programs' calls, each once, of the contract's kinds + types (`moduleExact`). Read " ++
        "whole = types, functions, memory, exports; what the other sections hold (tables, " ++
        "globals, data, code) = the engine's to read + validate; a refusal makes no claim."
    claims := [(``WasmModuleClaims.moduleExact, ``FvdepAudit.Wasm.Module.Proof.module_exact)]
    subject := ``FvdepCore.Wasm.Module.stop
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U9 P1 + P2: the toolchain pins of the C build. -/
def clibPinRow : Row :=
  { component := `FvdepCore.CLib
    contract := "U9 P1, P2"
    claim :=
      "`fingerprintStop` refuses exactly a fingerprint other than the verification profile's; " ++
        "`nativeStop` passes exactly when the observations are as many as the pinned toolchain " ++
        "files + each = its pin's SHA-256; with no more observations than pins, a refusal " ++
        "names the first differing pin (`clibPinExact`)."
    claims := [(``CLibClaims.clibPinExact, ``FvdepAudit.CLib.Proof.pin_claim)]
    subject := ``FvdepCore.CLib.nativeStop
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U9 C1–C3: recipe `fvdep/c-build/1`. -/
def clibRecipeRow : Row :=
  { component := `FvdepCore.CLib.Recipe
    contract := "U9 C1–C3"
    claim :=
      "`commands`, `helperArgs` + `verdict`: the C step's commands (the closure by module " ++
        "name, the stub, the helper, the two links), the step helper's `--run` sequence + " ++
        "the step's verdict (tested: `lake test`'s `clib: C2` + `clib: C3` cases)."
    claims := []
    subject := ``FvdepCore.CLib.Recipe.commands
    path := []
    noCaller := "support"
    residue := []
    unproven := ["c-build"] }

/-- U9 P2: the native manifest. -/
def clibNativeRow : Row :=
  { component := `FvdepCore.CLib.Native
    contract := "U9 P2"
    claim :=
      "`manifest`: the toolchain files the C step may use, each with its SHA-256 + the staged " ++
        "copy's permission bits (qualified by `tools/clib-native.sh`'s per-process trace)."
    claims := []
    subject := ``FvdepCore.CLib.Native.manifest
    path := []
    noCaller := "support"
    residue := []
    unproven := ["c-build"] }

/-- U9 S: the shim's embedded sources. -/
def clibShimRow : Row :=
  { component := `FvdepCore.CLib.Shim
    contract := "U9 S"
    claim :=
      "`sources`: the shim's C sources, embedded byte for byte (`lake test`: each text = " ++
        "its `c/clib/` file)."
    claims := []
    subject := ``FvdepCore.CLib.Shim.sources
    path := []
    noCaller := "support"
    residue := []
    unproven := ["c-shim"] }

/-- U9 P2 + C: the C build's IO. -/
def clibBuildRow : Row :=
  { component := `FvdepIO.CLib
    contract := "U9 P2, C1–C4"
    claim :=
      "`observe`, `resolve` + `step`: the pins observed afresh, the closed view staged + " ++
        "validated (exactly the pins, regular files), the C step run over it (tested: " ++
        "`lake test`'s `clib: P2 the closed view` case + C4's repeatability)."
    claims := []
    subject := ``FvdepIO.CLib.step
    path := []
    noCaller := "support"
    residue := ["os", "runtime"]
    unproven := ["c-build"] }

/-- U9 B, D, P, R, Q, O + U21 B, D, R, Q, O: the stages that `build-lib` + `build-wasm` share. -/
def deliverRow : Row :=
  { component := `FvdepCore.Workflow.Deliver
    contract := "U9 B2, D1, D2, P1, P2, R1–R3, Q, O1, O2; U21 B2, B3, D, R, Q, O"
    claim :=
      "The stages from the project to a module's binding + O2's writes, each a function of what " ++
        "follows it: `front`, `delivery`, `pins`, `barrier` (→ C5, phase 1, R3, Q), `clocked`, " ++
        "`publish`. Their claims = the two plans' (`buildLibOrder`, `buildWasmOrder` + the " ++
        "trace " ++
        "claims beside them); `byId`: the entries that every stage after the membership walks = " ++
        "the requested ones by their ids' texts; which ones are requested depends on the ids " ++
        "alone, never on their order in the line (`byIdExact`)."
    claims := [(``BuildWasmPlanClaims.byIdExact, ``FvdepAudit.Workflow.Deliver.Proof.byId_claim)]
    subject := ``FvdepCore.Workflow.Deliver.byId
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U9 B, D, R, Q4, C3, O, H2, E: `fvdep build-lib` as a pure effect plan. -/
def buildLibPlanRow : Row :=
  { component := `FvdepCore.Workflow.BuildLib
    contract := "U9 B1, B2, D1, D2, R1–R3, Q4, C3, O1, O2, O5, H2, E"
    claim :=
      "`fvdep build-lib` as a pure effect plan: B2's order exact (`buildLibOrder`: Q1, Q3 + the " ++
        "id's membership, D1, Q4's lock, W1, O1's `--out`, Q5 + Q6, D2 = `status`'s judgment of " ++
        "the module alone over one capture + one entry discovery (with `proof_for`, the pinned " ++
        "feed's read + the transport discovery before it: U11 T3 + T4), P1, P2, U6's barrier " ++
        "over the " ++
        "captured implementation files, C5, phase 1 alone + its export against the receipt, " ++
        "Q4's result class, R3's lineage over the implementation's + the view's `.c`, Q's " ++
        "binding, C's step + C3's verdict, the clock, the header + the record from their " ++
        "sources, O2's directory, lock, removal + four replaces in `--out` as requested (else " ++
        "`<project>/fvdep-build`) under A2's literal names, the record last, O5's lines incl. " ++
        "S1's host line), an interrupted run a prefix of one (`buildLibPrefix`); every effect's " ++
        "kind = one B2 allows — `status`'s reads (U11 S1's store query + record read " ++
        "included), R's build effects, P2's closed view, the " ++
        "clock, O2's effects, an output (`buildLibAllowed`: a constructor whitelist; the " ++
        "destinations + arguments = `buildLibOrder`'s); every O2 effect after the C step " ++
        "answered built + the clock in UTC (`buildLibNoWriteBeforeBuilt`: a refusal or stop " ++
        "before them issues no O2 effect — an existing `--out` keeps its files where O1's paths " ++
        "stay stable + the cache's writes stay inside its resolved root); every text write = " ++
        "whole LF-ended lines with no raw Cc (`buildLibLines`); exit 0 = the record's replace " ++
        "answered + a nonempty stdout write last (its lines = O5's: `buildLibOrder`), 1 = the " ++
        "`NOT BUILT` line last + no O2 effect, 2 = a nonempty stderr write last " ++
        "(`buildLibExit`); the " ++
        "`build-lib` grammar exact (`cliBuildLibArgs`) + a well-formed line routed to this plan " ++
        "with SHA-256 + T's default limits (`cliBuildLib`); its help = exit 0 + its usage on " ++
        "stdout (`cliBuildLibHelp`); a line outside the grammar, `build-lib --help` aside = " ++
        "exit 2 + its usage alone (`cliBuildLibUsage`), a leading-`--project` line outside it " ++
        "likewise (`cliBuildLibUsageLeading`). D2's delivery rests on the lock's receipts " ++
        "(residue `lock-receipts`); the C library rests on the shim + the C build (residues " ++
        "`c-shim`, `c-build`)."
    claims :=
      [(``BuildLibPlanClaims.buildLibOrder, ``FvdepAudit.Workflow.BuildLib.Proof.buildLib_exact),
        (``BuildLibPlanClaims.buildLibPrefix, ``FvdepAudit.Workflow.BuildLib.Proof.buildLib_prefix),
        (``BuildLibPlanClaims.buildLibAllowed,
          ``FvdepAudit.Workflow.BuildLib.Proof.buildLib_allowed),
        (``BuildLibPlanClaims.buildLibNoWriteBeforeBuilt,
          ``FvdepAudit.Workflow.BuildLib.Proof.buildLib_noWriteBeforeBuilt),
        (``BuildLibPlanClaims.buildLibLines, ``FvdepAudit.Workflow.BuildLib.Proof.buildLib_lines),
        (``BuildLibPlanClaims.buildLibExit, ``FvdepAudit.Workflow.BuildLib.Proof.buildLib_exit),
        (``cliBuildLib, ``Cli.plan_buildLib),
        (``cliBuildLibArgs, ``FvdepAudit.Workflow.BuildLib.Proof.buildLib_args_eq),
        (``cliBuildLibUsage, ``Cli.run_buildLib_malformed),
        (``cliBuildLibUsageLeading, ``Cli.run_buildLib_malformed_leading),
        (``cliBuildLibHelp, ``Cli.run_buildLib_help)]
    subject := ``FvdepCore.Workflow.BuildLib.plan
    path := [``main, ``Cli.plan, ``FvdepCore.Workflow.BuildLib.plan]
    noCaller := ""
    residue :=
      ["interpreter", "workflow-io", "sys-shim", "lock-receipts", "library-store", "git",
        "cache-fs", "sandbox-spawn", "step-helper", "bwrap", "lean-toolchain", "lean-parser",
        "toolchain-install", "project-snapshot", "sha", "toml-parse", "c-shim", "c-build",
        "runtime", "os"]
    unproven := [] }

/-- U21 B, D, R, Q, T, C, M, H, O, E: `fvdep build-wasm` as a pure effect plan. -/
def buildWasmPlanRow : Row :=
  { component := `FvdepCore.Workflow.BuildWasm
    contract := "U21 B1–B4, D1, D2, R1–R5, Q1, Q2, T1–T3, S6, C1, C3, M1, H1, O1, O2, O5, E"
    claim :=
      "`fvdep build-wasm` as a pure effect plan: B3's order exact (`buildWasmOrder`: the stages " ++
        "shared with `build-lib` — Q1, Q3 + the ids' membership, D1 of each entry, Q4's lock, " ++
        "W1, O1's `--out`, Q5 + Q6, D2 of each module by its id's text, P1 + P2 once, then of " ++
        "each module U6's barrier, C5, phase 1 alone + its export against the receipt, Q2, R3, " ++
        "Q1 —, then over one part per module (the slice, the exports that M reads for, the " ++
        "loader + the record take their data from it alone) R4, the names of `requestExact` " ++
        "(a file of another form ends the run here), step T asked for them, S6's one decision " ++
        "over every C file, the C step + C3's verdict, M1 " ++
        "over the module's bytes, the clock, the record's fields from their sources with the " ++
        "digests of the bytes written, O2 in `--out` as requested, the record last, O5's " ++
        "lines), an interrupted run a prefix of one (`buildWasmPrefix`); the modules by their " ++
        "ids' texts (`byIdExact`: `Deliver`); one content of a path, else " ++
        "the first path with two, its first holder + the first later one with other bytes " ++
        "(`unionExact`); every effect's kind = " ++
        "one B3 allows (`buildWasmAllowed`: a constructor whitelist; the destinations + " ++
        "arguments = `buildWasmOrder`'s); every O2 effect after the C step answered built, its " ++
        "module read for the calls of the line's ids alone, + the clock in UTC " ++
        "(`buildWasmNoWriteBeforeBuilt`); every text write = whole LF-ended lines with no raw " ++
        "Cc (`buildWasmLines`); exit 0 = the record's replace answered + a nonempty stdout " ++
        "write last, 1 = the `NOT BUILT` line last + no O2 effect, 2 = a nonempty stderr write " ++
        "last (`buildWasmExit`); the `build-wasm` grammar exact (`cliBuildWasmArgs`) + a " ++
        "well-formed line routed to this plan with SHA-256 + T's default limits " ++
        "(`cliBuildWasm`); its help = exit 0 + its usage on stdout (`cliBuildWasmHelp`); a line " ++
        "outside the grammar = exit 2 + its usage alone (`cliBuildWasmUsage`, " ++
        "`cliBuildWasmUsageLeading`). D2's delivery rests on the lock's receipts (residue " ++
        "`lock-receipts`); the module rests on its build + its runtime, its JavaScript form on " ++
        "the loader + the engine (residues `wasm-build`, `wasm-runtime`, `wasm-loader`)."
    claims :=
      [(``BuildWasmPlanClaims.buildWasmOrder,
          ``FvdepAudit.Workflow.BuildWasm.Proof.buildWasm_exact),
        (``BuildWasmPlanClaims.buildWasmPrefix,
          ``FvdepAudit.Workflow.BuildWasm.Proof.buildWasm_prefix),
        (``BuildWasmPlanClaims.buildWasmAllowed,
          ``FvdepAudit.Workflow.BuildWasm.Proof.buildWasm_allowed),
        (``BuildWasmPlanClaims.buildWasmNoWriteBeforeBuilt,
          ``FvdepAudit.Workflow.BuildWasm.Proof.buildWasm_noWriteBeforeBuilt),
        (``BuildWasmPlanClaims.buildWasmLines,
          ``FvdepAudit.Workflow.BuildWasm.Proof.buildWasm_lines),
        (``BuildWasmPlanClaims.buildWasmExit, ``FvdepAudit.Workflow.BuildWasm.Proof.buildWasm_exit),
        (``BuildWasmPlanClaims.unionExact, ``FvdepAudit.Workflow.BuildWasm.Proof.union_exact),
        (``cliBuildWasm, ``Cli.plan_buildWasm),
        (``cliBuildWasmArgs, ``FvdepAudit.Workflow.BuildWasm.Proof.buildWasm_args_eq),
        (``cliBuildWasmUsage, ``Cli.run_buildWasm_malformed),
        (``cliBuildWasmUsageLeading, ``Cli.run_buildWasm_malformed_leading),
        (``cliBuildWasmHelp, ``Cli.run_buildWasm_help)]
    subject := ``FvdepCore.Workflow.BuildWasm.plan
    path := [``main, ``Cli.plan, ``FvdepCore.Workflow.BuildWasm.plan]
    noCaller := ""
    residue :=
      ["interpreter", "workflow-io", "sys-shim", "lock-receipts", "library-store", "git",
        "cache-fs", "sandbox-spawn", "step-helper", "bwrap", "lean-toolchain", "lean-parser",
        "toolchain-install", "project-snapshot", "sha", "toml-parse", "c-build", "wasm-build",
        "wasm-runtime", "wasm-loader", "runtime", "os"]
    unproven := [] }

/-- U21 T, S5, C: what step T is asked + answers, the runtime's table, the one C text, the recipe.
-/
def wasmRecipeRow : Row :=
  { component := `FvdepCore.Wasm.Build
    contract := "U21 T1–T3, S5, C1–C3"
    claim :=
      "`requestText` + `readAnswer`: step T's request + its frame; `table`: `functions.tsv`; " ++
        "`text`: the one C text (the runtime, the slice under its own warnings, the entry, a " ++
        "line per program); `commands` + `verdict`: the recipe's two commands + the step's " ++
        "verdict (tested: `lake test`'s `wasm build:` cases; the runtime's lanes read the same " ++
        "flags)."
    claims := []
    subject := ``FvdepCore.Wasm.Build.commands
    path := []
    noCaller := "support"
    residue := []
    unproven := ["wasm-build"] }

/-- U21 T1: the program of step T. -/
def wasmDriverRow : Row :=
  { component := `FvdepCore.Wasm.Driver
    contract := "U21 T1"
    claim :=
      "The program = `import Lean` alone, then `FvdepCore.Hash.Frame` + `FvdepIO.Wasm.Emit` " ++
        "after their import lines as fvdep was built (embedded; `lake test` checks the bytes), " ++
        "then a `main` = `FvdepIO.Wasm.Emit.run`."
    claims := []
    subject := ``FvdepCore.Wasm.Driver.driverText
    path := []
    noCaller := "support"
    residue := []
    unproven := ["wasm-build"] }

/-- U21 T1 to T3: step T's run (inside the step). -/
def wasmEmitRow : Row :=
  { component := `FvdepIO.Wasm.Emit
    contract := "U21 T1–T3"
    claim :=
      "`run`: the declarations of Init + Std behind the asked C names, every one that their " ++
        "compiled code reaches (an `@[extern]` name followed to its `@[export]`), the C of each " ++
        "module that holds one, made anew from the toolchain's source, its compiled form equal " ++
        "to the installed one (tested: `lake test`'s `wasm build: T` cases + the runs of the " ++
        "built modules); the step = `Ledger.steps`' entry of the driver `driverText`."
    claims := []
    subject := ``FvdepIO.Wasm.Emit.run
    path := []
    noCaller := "step"
    residue := []
    unproven := ["wasm-build"] }

/-- U21 W: the runtime's embedded sources. -/
def wasmRuntimeRow : Row :=
  { component := `FvdepCore.Wasm.Runtime
    contract := "U21 W1–W7, S5"
    claim :=
      "`before`, `entry`, `functions`: the runtime's C sources + its table, embedded byte for " ++
        "byte (`lake test`: each text = its `c/wasm/` file, none left out); `digits` = Lean's C " ++
        "of `FvdepCore.Wasm.Number`, whose rows hold the claims about it."
    claims := []
    subject := ``FvdepCore.Wasm.Runtime.before
    path := []
    noCaller := "support"
    residue := []
    unproven := ["wasm-runtime"] }

/-- U27 F2: the measure of the long division. -/
def wasmValueRow : Row :=
  { component := `FvdepCore.Wasm.Number.Value
    contract := "U27 F2"
    claim :=
      "`number` = the number that the bytes spell in base 256, the lowest first " ++
        "(`numberExact`): what the long division counts down by + what its invariant speaks " ++
        "of; no part of the C."
    claims := [(``WasmNumberClaims.numberExact, ``FvdepAudit.Wasm.Number.Proof.number_spells)]
    subject := ``FvdepCore.Wasm.Number.number
    path := []
    noCaller := "compiled"
    residue := []
    unproven := [] }

/-- U27 F4, N: the runtime's arithmetic on the bytes of a big number. -/
def wasmDigitsRow : Row :=
  { component := `FvdepCore.Wasm.Number
    contract := "U27 F4, N"
    claim :=
      "The runtime's arithmetic on big numbers, for all of them that a memory of 2^31 bytes " ++
        "holds (`bigExact`), whether a machine word has 32 or 64 bits: the bytes of a word " ++
        "(`ofExact`), a number modulo 2^64 (`lowExact`), order, sum, difference (0 where the " ++
        "second is larger), product, quotient + rest (`compareExact`, `addExact`, `subExact`, " ++
        "`mulExact`, `divideExact`), a shift up by less than 2^34 + down by any number " ++
        "(`upExact`, `downExact`), the three operations on bits (`landExact`, `lorExact`, " ++
        "`xorExact`), the places of the highest + the lowest one bit (`log2Exact`, " ++
        "`trailingExact`) = `Nat`'s; a result of bytes is empty or its highest byte is not 0. " ++
        "That fvdep ships Lean's C of these functions = `lake test`'s `wasm build:` cases; " ++
        "time, memory + the C around them = residue."
    claims :=
      [(``WasmNumberClaims.bigExact, ``FvdepAudit.Wasm.Number.Proof.big_exact),
        (``WasmNumberClaims.ofExact, ``FvdepAudit.Wasm.Number.Proof.of_exact),
        (``WasmNumberClaims.lowExact, ``FvdepAudit.Wasm.Number.Proof.low_exact),
        (``WasmNumberClaims.compareExact, ``FvdepAudit.Wasm.Number.Proof.compare_exact),
        (``WasmNumberClaims.addExact, ``FvdepAudit.Wasm.Number.Proof.add_exact),
        (``WasmNumberClaims.subExact, ``FvdepAudit.Wasm.Number.Proof.sub_exact),
        (``WasmNumberClaims.mulExact, ``FvdepAudit.Wasm.Number.Proof.mul_exact),
        (``WasmNumberClaims.divideExact, ``FvdepAudit.Wasm.Number.Proof.divide_exact),
        (``WasmNumberClaims.upExact, ``FvdepAudit.Wasm.Number.Proof.up_exact),
        (``WasmNumberClaims.downExact, ``FvdepAudit.Wasm.Number.Proof.down_exact),
        (``WasmNumberClaims.landExact, ``FvdepAudit.Wasm.Number.Proof.land_exact),
        (``WasmNumberClaims.lorExact, ``FvdepAudit.Wasm.Number.Proof.lor_exact),
        (``WasmNumberClaims.xorExact, ``FvdepAudit.Wasm.Number.Proof.xor_exact),
        (``WasmNumberClaims.log2Exact, ``FvdepAudit.Wasm.Number.Proof.log2_exact),
        (``WasmNumberClaims.trailingExact, ``FvdepAudit.Wasm.Number.Proof.trailing_exact)]
    subject := ``FvdepCore.Wasm.Number.divide
    path := []
    noCaller := "compiled"
    residue := ["wasm-build", "wasm-runtime"]
    unproven := [] }

/-- U27 Z1: powers, divisors, decimal digits. -/
def wasmPowersRow : Row :=
  { component := `FvdepCore.Wasm.Number
    contract := "U27 Z1"
    claim :=
      "`power`: a power modulo m, the power itself where m = 0, for every exponent that a " ++
        "memory of 2^31 bytes holds (`powerExact`); `gcd` = `Nat.gcd` (`gcdExact`); `decimal`: " ++
        "the number that at most 2^31 - 16 decimal digits spell (`decimalExact`)."
    claims :=
      [(``WasmNumberClaims.powerExact, ``FvdepAudit.Wasm.Number.Proof.power_exact),
        (``WasmNumberClaims.gcdExact, ``FvdepAudit.Wasm.Number.Proof.gcd_exact),
        (``WasmNumberClaims.decimalExact, ``FvdepAudit.Wasm.Number.Proof.decimal_exact)]
    subject := ``FvdepCore.Wasm.Number.power
    path := []
    noCaller := "compiled"
    residue := ["wasm-build", "wasm-runtime"]
    unproven := [] }

/-- U27 Z2: integers = a sign + an amount. -/
def wasmSignsRow : Row :=
  { component := `FvdepCore.Wasm.Number
    contract := "U27 Z2"
    claim :=
      "On integers, each a sign + an amount, 0 with either sign: sum, difference, negation, " ++
        "product, the quotient that rounds towards 0 + the one whose rest is not negative, each " ++
        "with its rest (by 0: 0 + the dividend), order, the value modulo 2^64 = `Int`'s " ++
        "(`iaddExact`, `isubExact`, `inegExact`, `imulExact`, `itdivExact`, `itmodExact`, " ++
        "`iedivExact`, `iemodExact`, `icompareExact`, `ilowExact`)."
    claims :=
      [(``WasmNumberClaims.iaddExact, ``FvdepAudit.Wasm.Number.Proof.iadd_exact),
        (``WasmNumberClaims.isubExact, ``FvdepAudit.Wasm.Number.Proof.isub_exact),
        (``WasmNumberClaims.inegExact, ``FvdepAudit.Wasm.Number.Proof.ineg_exact),
        (``WasmNumberClaims.imulExact, ``FvdepAudit.Wasm.Number.Proof.imul_exact),
        (``WasmNumberClaims.itdivExact, ``FvdepAudit.Wasm.Number.Proof.itdiv_exact),
        (``WasmNumberClaims.itmodExact, ``FvdepAudit.Wasm.Number.Proof.itmod_exact),
        (``WasmNumberClaims.iedivExact, ``FvdepAudit.Wasm.Number.Proof.iediv_exact),
        (``WasmNumberClaims.iemodExact, ``FvdepAudit.Wasm.Number.Proof.iemod_exact),
        (``WasmNumberClaims.icompareExact, ``FvdepAudit.Wasm.Number.Proof.icompare_exact),
        (``WasmNumberClaims.ilowExact, ``FvdepAudit.Wasm.Number.Proof.ilow_exact)]
    subject := ``FvdepCore.Wasm.Number.iediv
    path := []
    noCaller := "compiled"
    residue := ["wasm-build", "wasm-runtime"]
    unproven := [] }

/-- U21 L: the loader + its types. -/
def wasmLoaderRow : Row :=
  { component := `FvdepCore.Wasm.Loader
    contract := "U21 L1–L5"
    claim :=
      "`loaderText` + `typesText`: the JavaScript module over the embedded `loader.mjs` with " ++
        "one " ++
        "line per program + its types (tested: `lake test`'s `wasm loader:` cases, the built " ++
        "files in Node + browsers against the spec oracle)."
    claims := []
    subject := ``FvdepCore.Wasm.Loader.loaderText
    path := []
    noCaller := "support"
    residue := []
    unproven := ["wasm-loader"] }

/-- U9 O2 + U21 O2: the lock on any lock file (`build-lib`'s `.fvdep-build.lock`, `build-wasm`'s
`.fvdep-wasm.lock`). -/
def sysLockAtRow : Row :=
  { component := `FvdepIO.Sys.Policy
    contract := "U9 O2; U3 F2 + F4"
    claim :=
      "`withLockAt` runs `act` exactly when the lock file's open + `flock` succeed, once, and " ++
        "returns its result; the description is closed on every exit after its open; a refusal " ++
        "(EWOULDBLOCK = `busy`) or an open failure runs nothing (`lockAtExact`)."
    claims := [(``SysClaims.lockAtExact, ``FvdepAudit.Sys.Proof.lockAt_exact_script)]
    subject := ``FvdepIO.Sys.Policy.withLockAt
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := [] }

/-- U9 O2 (1): the old build record's removal. -/
def sysRemoveRow : Row :=
  { component := `FvdepIO.Sys.Policy
    contract := "U9 O2 (1); U3 F3"
    claim :=
      "`remove` = one unlink step (ENOENT = nothing removed, no sync; another failure = that " ++
        "error), then the directory's sync (its failure = the error with `durability`) " ++
        "(`removeExact`)."
    claims := [(``SysClaims.removeExact, ``FvdepAudit.Sys.Proof.remove_exact_script)]
    subject := ``FvdepIO.Sys.Policy.remove
    path := []
    noCaller := "support"
    residue := ["runtime"]
    unproven := [] }

/-- U12 M1 + Y1, M6 + Y6: lock-file text shared by M + Y. -/
def scanTextRow : Row :=
  { component := `FvdepCore.Scan.Text
    contract := "U12 M1 + Y1, M6 + Y6"
    claim :=
      "`decode` returns a file's characters exactly when they encode to its bytes: strict " ++
        "UTF-8 (`decodeExact`). A refusal's line + column (`locate`, `refusal`: Unicode " ++
        "scalar values, a tab 1, CR LF one line end) = tested presentation."
    claims := [(``ScanTextClaims.decodeExact, ``FvdepAudit.Scan.Toml.Proof.decodeExact)]
    subject := ``FvdepCore.Scan.decode
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U12 M + B2: the TOML subset reader (Cargo's + uv's lock files). -/
def scanTomlRow : Row :=
  { component := `FvdepCore.Scan.Toml
    contract := "U12 M1–M6 + B2"
    claim :=
      "`read` returns a tree exactly when M's relation written apart derives it from the " ++
        "bytes: strict UTF-8, no byte order mark, TOML 1.0's grammar restricted as M1–M3 " ++
        "state, B2's depth, M4's table rules, M5's tree (`tomlExact`); that tree holds at " ++
        "most one node per input byte + 1 + at most 127 nested collections (`tomlBound`). A " ++
        "refusal's line, column + cause = tested presentation."
    claims :=
      [(``ScanTomlClaims.tomlExact, ``FvdepAudit.Scan.Toml.Proof.tomlExact),
        (``ScanTomlClaims.tomlBound, ``FvdepAudit.Scan.Toml.Proof.tomlBound)]
    subject := ``FvdepCore.Scan.Toml.read
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U12 Y5: the regular-expression matcher behind Y5's token tables. -/
def scanRegexRow : Row :=
  { component := `FvdepCore.Scan.Regex
    contract := "U12 Y5"
    claim :=
      "`fullMatch` accepts a text exactly when the spec's matching relation written apart " ++
        "(`Matches`: the empty text, one character of a class, a run of a class, sequence, " ++
        "choice) derives it from the expression, carried over constructor for constructor " ++
        "(`fullMatchExact`)."
    claims := [(``ScanRegexClaims.fullMatchExact, ``FvdepAudit.Scan.Yaml.Proof.fullMatch_iff)]
    subject := ``FvdepCore.Scan.Regex.fullMatch
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U12 Y + B2: the YAML subset reader (pnpm's lock files). -/
def scanYamlRow : Row :=
  { component := `FvdepCore.Scan.Yaml
    contract := "U12 Y1–Y6 + B2"
    claim :=
      "`read` returns the documents exactly when Y's relation written apart derives them " ++
        "from the bytes: strict UTF-8, no byte order mark, Y1's lines, Y2's stream, Y3's block " ++
        "structure, Y4's values + keys, Y5's typed + unique keys, B2's depth + scalar size " ++
        "(`yamlExact`); those documents hold at most one node per input byte + 1 in all + " ++
        "each at most 64 nested collections (`yamlBound`). A refusal's line, column + cause = " ++
        "tested presentation."
    claims :=
      [(``ScanYamlClaims.yamlExact, ``FvdepAudit.Scan.Yaml.Proof.yamlExact),
        (``ScanYamlClaims.yamlBound, ``FvdepAudit.Scan.Yaml.Proof.yamlBound)]
    subject := ``FvdepCore.Scan.Yaml.read
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U12 L1 + L2: the lock model's types + names. -/
def scanModelRow : Row :=
  { component := `FvdepCore.Scan.Model
    contract := "U12 L1, L2, L7, K3 + K4"
    claim :=
      "The lock model as data: ecosystems, classes, artifact facts, observations, occurrences, " ++
        "identities + graphs, derived instances (the toolchain's deriving handlers); each " ++
        "ecosystem + class has its own text, the contract's words (L1's four, L2's eight: " ++
        "`textsExact`); the types + their defaults are shared with the specs as data, every " ++
        "spec spelling each field it sets."
    claims := [(``ScanModelClaims.textsExact, ``FvdepAudit.Scan.Model.Proof.texts_exact)]
    subject := ``FvdepCore.Scan.Eco.text
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U12 L3–L5 + L7: a recorded graph's occurrences. -/
def scanGraphRow : Row :=
  { component := `FvdepCore.Scan.Graph
    contract := "U12 L3–L5, L7"
    claim :=
      "`occurrences` lists exactly the identities L5's relation written apart derives: reached " ++
        "from a root (an identity of class `local`) by edges, of a class other than `local`, " ++
        "direct iff a non-root target of a root's edge (`scopeExact`)."
    claims := [(``ScanModelClaims.scopeExact, ``FvdepAudit.Scan.Model.Proof.occurrences_iff)]
    subject := ``FvdepCore.Scan.Lock.occurrences
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U12 K4: SRI syntax. -/
def scanSriRow : Row :=
  { component := `FvdepCore.Scan.Sri
    contract := "U12 K4"
    claim :=
      "`parse` returns an SRI text's (algorithm, lowercase hex digest) pairs exactly when K4's " ++
        "syntax written apart derives them: tokens split on spaces, each `<alg>-<base64>`, the " ++
        "canonical padded RFC 4648 §4 encoding of a digest of the algorithm's size (`sriExact`)."
    claims := [(``ScanModelClaims.sriExact, ``FvdepAudit.Scan.Model.Proof.parse_iff)]
    subject := ``FvdepCore.Scan.Sri.parse
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U12 K1–K7: an occurrence's verdict. -/
def scanClassifyRow : Row :=
  { component := `FvdepCore.Scan.Classify
    contract := "U12 K1–K7"
    claim :=
      "Over a decoded index's current profile rows + the status snapshot's notices, `classify` " ++
        "returns exactly K's verdict written apart: K1's candidates (not retracted, no " ++
        "published row with an unproven claim), K2's applicability, K3's facts (K4's artifact " ++
        "fact: " ++
        "`artifactExact`), K5's best class + least id, K6's suggestions, K7 (`classifyExact`)."
    claims :=
      [(``ScanModelClaims.classifyExact, ``FvdepAudit.Scan.Model.Proof.classify_exact),
        (``ScanModelClaims.artifactExact, ``FvdepAudit.Scan.Model.Proof.artifact_exact)]
    subject := ``FvdepCore.Scan.classify
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U12 K1: the candidates. -/
def scanCandsRow : Row :=
  { component := `FvdepCore.Scan.Classify
    contract := "U12 K1"
    claim :=
      "Classification over `cands` of the current rows returns the verdict K1–K7 specify " ++
        "(`classifyExact`); the candidate list itself is not claimed."
    claims := [(``ScanModelClaims.classifyExact, ``FvdepAudit.Scan.Model.Proof.classify_exact)]
    subject := ``FvdepCore.Scan.cands
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U12 L8 + O2: one lock file's rows. -/
def scanRowsRow : Row :=
  { component := `FvdepCore.Scan.Rows
    contract := "U12 L8, O2"
    claim :=
      "On occurrences whose rows' objects are J-valid, `rows` returns exactly one lock file's " ++
        "merged rows (classes + interface §6 objects equal but for `scope`: one row, direct iff " ++
        "one is), each once, strictly in L8's order: scope, package, kind, version or range, " ++
        "class name, then the canonical J bytes (`rowsExact`); on every input its rows = the " ++
        "merged rows as a set (`rowsMember`: B4 sees every occurrence's strings)."
    claims :=
      [(``ScanModelClaims.rowsExact, ``FvdepAudit.Scan.Model.Proof.rows_exact),
        (``ScanModelClaims.rowsMember, ``FvdepAudit.Scan.Model.Proof.mem_rows)]
    subject := ``FvdepCore.Scan.rows
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U12 B4: the report's budget. -/
def scanBudgetRow : Row :=
  { component := `FvdepCore.Scan.Rows
    contract := "U12 B4"
    claim :=
      "`budget` = B4 over the `scan` result: a string over J's 65,536 bytes, else an integer " ++
        "outside J, else its canonical bytes past 64 MiB, else none (`budgetExact`)."
    claims := [(``ScanModelClaims.budgetExact, ``FvdepAudit.Scan.Model.Proof.budget_exact)]
    subject := ``FvdepCore.Scan.budget
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U12 A6, C5 + U5: the layout + candidate helpers F3's + F4's readers share. -/
def scanLayoutRow : Row :=
  { component := `FvdepCore.Scan.Layout
    contract := "U12 A6, C5 + U5 (the readers' shared layout + candidates)"
    claim :=
      "`pass` accepts a table exactly when each member holds its rule written apart (a read " ++
        "member its form, else an ignored name) under shipped rules that decide the spec's " ++
        "(`passExact`); `cands` over `keyed` holds no index, exactly one index or `many` " ++
        "under a key exactly when no element, exactly that element or two distinct elements " ++
        "carry it (`candsNone`, `candsOne`, `candsMany`). The readers' claims (`cargoExact`, " ++
        "`uvExact`, `lakeExact`, `npmExact`, `pnpmExact`) cover the rest, the TOML, Y + J " ++
        "getters included; a refusal's text = tested presentation."
    claims :=
      [(``ScanLayoutClaims.passExact, ``FvdepAudit.Scan.Layout.Proof.pass_exact),
        (``ScanLayoutClaims.candsNone, ``FvdepAudit.Scan.Layout.Proof.cands_none),
        (``ScanLayoutClaims.candsOne, ``FvdepAudit.Scan.Layout.Proof.cands_one),
        (``ScanLayoutClaims.candsMany, ``FvdepAudit.Scan.Layout.Proof.cands_many)]
    subject := ``FvdepCore.Scan.Layout.pass
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U12 F3 + B3: the `Cargo.lock` reader. -/
def scanCargoRow : Row :=
  { component := `FvdepCore.Scan.Cargo
    contract := "U12 F3 (C1–C7), L3–L5, L7 + B3"
    claim :=
      "`read` returns occurrences exactly when F3's relation written apart relates the bytes " ++
        "to them: M's tree, C1–C7's layout (the version first), B3's identity + edge bounds, " ++
        "C4's repeated identities, C5's edge resolution, then L3–L5 + L7's occurrences over " ++
        "C6's roots (`cargoExact`). A refusal's cause + A6's order = tested presentation."
    claims := [(``ScanCargoClaims.cargoExact, ``FvdepAudit.Scan.Cargo.Proof.cargoExact)]
    subject := ``FvdepCore.Scan.Cargo.read
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U12 F4 + B3: the `uv.lock` reader. -/
def scanUvRow : Row :=
  { component := `FvdepCore.Scan.Uv
    contract := "U12 F4 (U1–U8), L3–L5, L7 + B3"
    claim :=
      "`read` returns occurrences exactly when F4's relation written apart relates the bytes " ++
        "to them: M's tree, U1–U5's layout (`version`, then `revision`), B3's identity, edge + " ++
        "walk-state bounds, U5's identities + edge resolution, U6's project record, U7's walk " ++
        "over (identity, extra) states, then L5 + L7's occurrences with U8's alternatives " ++
        "(`uvExact`). A refusal's cause + A6's order = tested presentation."
    claims := [(``ScanUvClaims.uvExact, ``FvdepAudit.Scan.Uv.Proof.uvExact)]
    subject := ``FvdepCore.Scan.Uv.read
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U12 F5 + B3: the `lake-manifest.json` reader. -/
def scanLakeRow : Row :=
  { component := `FvdepCore.Scan.Lake
    contract := "U12 F5 (V1–V4), J1, L1, L7 + B3"
    claim :=
      "`read` returns occurrences exactly when F5's relation written apart relates the bytes " ++
        "to them: J's value, V1–V2's layout (the version first), V3's names, B3's identity " ++
        "bound + V3's unique names, then V4's occurrences (`lakeExact`); an occurrence = a git " ++
        "entry's, direct exactly when its `inherited` is false (`lakeScopeExact`). A refusal's " ++
        "cause + A6's order = tested presentation."
    claims :=
      [(``ScanLakeClaims.lakeExact, ``FvdepAudit.Scan.Lake.Proof.lakeExact),
        (``ScanLakeClaims.lakeScopeExact, ``FvdepAudit.Scan.Lake.Proof.lakeScopeExact)]
    subject := ``FvdepCore.Scan.Lake.read
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U12 F2 + B3 + L6: the `package-lock.json` reader. -/
def scanNpmRow : Row :=
  { component := `FvdepCore.Scan.Npm
    contract := "U12 F2 (P1–P6), J1, L1–L7 + B3"
    claim :=
      "`read` returns occurrences exactly when F2's relation written apart relates the bytes " ++
        "to them: J's value, P1–P4's layout (`lockfileVersion` first, the keys' forms, each " ++
        "entry's members + class), B3's counts, P5's resolve walk (Arborist's, through links) " ++
        "+ L6's unresolved root declarations, then L3–L7's occurrences (`npmExact`). A " ++
        "refusal's cause + A6's order = tested presentation."
    claims := [(``ScanNpmClaims.npmExact, ``FvdepAudit.Scan.Npm.Proof.npmExact)]
    subject := ``FvdepCore.Scan.Npm.read
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U12 F1 + B3: the `pnpm-lock.yaml` reader. -/
def scanPnpmRow : Row :=
  { component := `FvdepCore.Scan.Pnpm
    contract := "U12 F1 (N1–N7), Y5, L1–L7 + B3"
    claim :=
      "`read` returns occurrences exactly when F1's relation written apart relates the bytes " ++
        "to them: Y's documents (the project document, or a boot document + it), N1–N5's " ++
        "layout over Y5's slots (`lockfileVersion` first, each section's members + records), " ++
        "N4's keys + exact SemVer, N5's groups + bases, N6's references (a snapshot key, or a " ++
        "`link:` path normalized from its importer: `LinkToS`, read against N6 — no output " ++
        "reads a link edge, a link's target being a root), B3's counts " ++
        "over both documents, then L3–L7's occurrences (`pnpmExact`). A refusal's cause + " ++
        "A6's order = tested presentation."
    claims := [(``ScanPnpmClaims.pnpmExact, ``FvdepAudit.Scan.Pnpm.Proof.pnpmExact)]
    subject := ``FvdepCore.Scan.Pnpm.read
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U12 F1 + F2: the label trie the lock readers' walks share (pnpm's importer paths, npm's
locations). -/
def scanTrieRow : Row :=
  { component := `FvdepCore.Scan.Trie
    contract := "U12 F1 (N6) + F2 (P5) (the readers' shared label trie)"
    claim :=
      "The trie of the root alone holds the trie's invariant (`emptyInv`); `insertFrom` keeps " ++
        "it + returns the node whose path = the start's ++ the labels, every older node keeping " ++
        "its path, every new node's path = the start's ++ a prefix of the labels " ++
        "(`insertFromSpec`); under the invariant one path names one node (`pathInj`) + a child " ++
        "lookup by label finds exactly the node one label below (`nextPath`). The readers use " ++
        "it; their claims (`npmExact`, `pnpmExact`) cover acceptance + the occurrences, not " ++
        "the walks."
    claims :=
      [(``ScanTrieClaims.emptyInv, ``FvdepAudit.Scan.Trie.Proof.empty_inv),
        (``ScanTrieClaims.insertFromSpec, ``FvdepAudit.Scan.Trie.Proof.insertFrom_spec),
        (``ScanTrieClaims.pathInj, ``FvdepAudit.Scan.Trie.Proof.path_inj),
        (``ScanTrieClaims.nextPath, ``FvdepAudit.Scan.Trie.Proof.next_path)]
    subject := ``FvdepCore.Scan.Trie.insertFrom
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U13 I1, Q1, S4 + S6 texts: the growth text checks (reached through D5's rules). -/
def growTextRow : Row :=
  { component := `FvdepCore.Grow.Text
    contract := "U13 I1, Q1, S4 (<name>, <url>, <target>, <pid>), S6 (<date>, the window)"
    claim :=
      "Each growth text check decides its spec written apart: npm transport names, each " ++
        "ecosystem's package names + versions (I1), Q1's targets (a parse = well-formed parts " ++
        "spelled back) + profile ids, S4's file names + URLs, S6's Gregorian dates + the " ++
        "six-day window."
    claims :=
      [(``GrowTextClaims.transportNameExact, ``FvdepAudit.Grow.Text.Proof.isTransportName_iff),
        (``GrowTextClaims.pkgExact, ``FvdepAudit.Grow.Text.Proof.isPkg_iff),
        (``GrowTextClaims.versionExact, ``FvdepAudit.Grow.Text.Proof.isVersion_iff),
        (``GrowTextClaims.targetParseExact, ``FvdepAudit.Grow.Text.Proof.parse_iff),
        (``GrowTextClaims.targetExact, ``FvdepAudit.Grow.Text.Proof.isTarget_iff),
        (``GrowTextClaims.pidExact, ``FvdepAudit.Grow.Text.Proof.isPid_iff),
        (``GrowTextClaims.nameExact, ``FvdepAudit.Grow.Text.Proof.isName_iff),
        (``GrowTextClaims.urlExact, ``FvdepAudit.Grow.Text.Proof.isUrl_iff),
        (``GrowTextClaims.dateExact, ``FvdepAudit.Grow.Text.Proof.isDate_iff),
        (``GrowTextClaims.sixDaysExact, ``FvdepAudit.Grow.Text.Proof.sixDays_iff)]
    subject := ``FvdepCore.Grow.Text.isTarget
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U13 S4: the growth state codec. -/
def growStateRow : Row :=
  { component := `FvdepCore.Grow.State
    contract := "U13 S4"
    claim :=
      "`state.json`: the JSON = the layout; the walk accepts exactly the layouts of well-formed " ++
        "node trees; the decode accepts exactly the well-formed states (S4's relations), " ++
        "else the " ++
        "first violation (the walk's, then the relations' in S4's order); the encode = the " ++
        "canonical text + LF of a well-formed state, decoded back; the typed read."
    claims :=
      [(``GrowCodecClaims.stateEncodeExact, ``FvdepAudit.Grow.State.Proof.state_encode),
        (``GrowCodecClaims.stateSchemaExact, ``FvdepAudit.Grow.State.Proof.state_schema_exact),
        (``GrowCodecClaims.stateDecodeOk, ``FvdepAudit.Grow.State.Proof.state_ok),
        (``GrowCodecClaims.stateDecodeError, ``FvdepAudit.Grow.State.Proof.state_error),
        (``GrowCodecClaims.stateValid, ``FvdepAudit.Grow.State.Proof.state_valid),
        (``GrowCodecClaims.stateKindsExact, ``FvdepAudit.Grow.State.Proof.state_kinds),
        (``GrowCodecClaims.stateEncodeBytes, ``FvdepAudit.Grow.State.Proof.encode_state_iff),
        (``GrowCodecClaims.stateEncodeError, ``FvdepAudit.Grow.State.Proof.encode_state_error),
        (``GrowCodecClaims.stateBytesEncode, ``FvdepAudit.Grow.State.Proof.state_bytes_encode),
        (``GrowCodecClaims.stateBytesOk, ``FvdepAudit.Grow.State.Proof.state_bytes_ok),
        (``GrowCodecClaims.stateBytesDoc, ``FvdepAudit.Grow.State.Proof.state_bytes_doc),
        (``GrowCodecClaims.stateBytesText, ``FvdepAudit.Grow.State.Proof.state_bytes_text),
        (``GrowCodecClaims.stateReadExact, ``FvdepAudit.Grow.State.Proof.read_state_valid),
        (``GrowCodecClaims.stateReadAbsent, ``FvdepAudit.Grow.State.Proof.read_state_absent)]
    subject := ``FvdepCore.Grow.readState
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U13 S6: the ranking snapshot codec. -/
def growRankingRow : Row :=
  { component := `FvdepCore.Grow.Ranking
    contract := "U13 S6"
    claim :=
      "`rankings/<sha256>.json`: the JSON = the layout; the decode accepts exactly the " ++
        "well-formed snapshots (1–10,000 entries, downloads descending then pkg ascending, pkg " ++
        "unique, a six-day window), else the first violation; the encode decodes back; " ++
        "the typed " ++
        "read checks the name = the bytes' SHA-256."
    claims :=
      [(``GrowCodecClaims.snapshotEncodeExact, ``FvdepAudit.Grow.Ranking.Proof.snapshot_encode),
        (``GrowCodecClaims.snapshotSchemaExact,
          ``FvdepAudit.Grow.Ranking.Proof.snapshot_schema_exact),
        (``GrowCodecClaims.snapshotDecodeOk, ``FvdepAudit.Grow.Ranking.Proof.snapshot_ok),
        (``GrowCodecClaims.snapshotDecodeError, ``FvdepAudit.Grow.Ranking.Proof.snapshot_error),
        (``GrowCodecClaims.snapshotValid, ``FvdepAudit.Grow.Ranking.Proof.snapshot_valid),
        (``GrowCodecClaims.snapshotKindsExact, ``FvdepAudit.Grow.Ranking.Proof.snapshot_kinds),
        (``GrowCodecClaims.snapshotEncodeBytes,
          ``FvdepAudit.Grow.Ranking.Proof.encode_snapshot_iff),
        (``GrowCodecClaims.snapshotEncodeError,
          ``FvdepAudit.Grow.Ranking.Proof.encode_snapshot_error),
        (``GrowCodecClaims.snapshotBytesEncode,
          ``FvdepAudit.Grow.Ranking.Proof.snapshot_bytes_encode),
        (``GrowCodecClaims.snapshotBytesOk, ``FvdepAudit.Grow.Ranking.Proof.snapshot_bytes_ok),
        (``GrowCodecClaims.snapshotBytesDoc, ``FvdepAudit.Grow.Ranking.Proof.snapshot_bytes_doc),
        (``GrowCodecClaims.snapshotBytesText, ``FvdepAudit.Grow.Ranking.Proof.snapshot_bytes_text),
        (``GrowCodecClaims.snapshotReadExact, ``FvdepAudit.Grow.Ranking.Proof.read_snapshot_valid),
        (``GrowCodecClaims.snapshotReadAbsent,
          ``FvdepAudit.Grow.Ranking.Proof.read_snapshot_absent)]
    subject := ``FvdepCore.Grow.readSnapshot
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U13 S5: the operator's settings. -/
def growConfigRow : Row :=
  { component := `FvdepCore.Grow.Config
    contract := "U13 S5"
    claim :=
      "`config.toml`: M's tree → the settings exactly when `schema = 1`, every key known + an " ++
        "integer inside its bounds (S5's table: `configKeys`) + the two cross-key bounds hold " ++
        "(`configExact`); the read: " ++
        "an absent file = every default, else M's tree (`configReadExact`); an `io` fault = a " ++
        "link, a special file, a file past the cap or a fault alone (`configReadIo`)."
    claims :=
      [(``GrowConfigClaims.configExact, ``FvdepAudit.Grow.Config.Proof.config_ok),
        (``GrowConfigClaims.configKeys, ``FvdepAudit.Grow.Config.Proof.key_rules),
        (``GrowConfigClaims.configReadExact, ``FvdepAudit.Grow.Config.Proof.read_config_ok),
        (``GrowConfigClaims.configReadIo, ``FvdepAudit.Grow.Config.Proof.read_config_io)]
    subject := ``FvdepCore.Grow.readConfig
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U13 B1–B4: the budget + the managed cutoff. -/
def growBudgetRow : Row :=
  { component := `FvdepCore.Grow.Budget
    contract := "U13 B1–B4"
    claim :=
      "The budget check at a clock reading = `budgetS` written apart: a day's used minutes from " ++
        "the attempts alone (an end's charge, else the reservation), the reservation cut at the " ++
        "UTC day's end, B2's two stops (`budgetDerived`)."
    claims := [(``BudgetClaims.budgetDerived, ``FvdepAudit.Grow.Budget.Proof.budget_eq)]
    subject := ``FvdepCore.Grow.budgetCheck
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U13 A1–A9 + B3–B5: the attempts' transitions + the fence. -/
def growMoveRow : Row :=
  { component := `FvdepCore.Grow.Move
    contract := "U13 A1–A9, B3–B5"
    claim :=
      "The commit step = `stepS` written apart: each committing command's checks in the " ++
        "contract's order, then the state change (`stepExact`); A9's invariants over every " ++
        "committed step: at most one open attempt, numbers ascending below `next`, an ended " ++
        "entry kept but for the files `attach` adds to it unless it is `superseded`, an " ++
        "S4-valid result (`oneOpen`, `idsAscend`, `endedKept`, `staysValid`); B5: a start " ++
        "within `daily_minutes` (`startCap`), no other step adding to a day's used minutes in " ++
        "all (`settleNonincrease`; one end's charge within its reservation = S4's rule: " ++
        "`stepExact`, `staysValid`); the fence's decision (`fenceDecision`)."
    claims :=
      [(``AttemptClaims.stepExact, ``FvdepAudit.Grow.Move.Proof.step_eq),
        (``AttemptClaims.oneOpen, ``FvdepAudit.Grow.Move.Proof.one_open),
        (``AttemptClaims.idsAscend, ``FvdepAudit.Grow.Move.Proof.ids_ascend),
        (``AttemptClaims.endedKept, ``FvdepAudit.Grow.Move.Proof.ended_kept),
        (``AttemptClaims.staysValid, ``FvdepAudit.Grow.Move.Proof.stays_valid),
        (``BudgetClaims.startCap, ``FvdepAudit.Grow.Move.Proof.start_cap),
        (``BudgetClaims.settleNonincrease, ``FvdepAudit.Grow.Move.Proof.settle_nonincrease),
        (``FenceClaims.fenceDecision, ``FvdepAudit.Grow.Move.Proof.fence_iff)]
    subject := ``FvdepCore.Grow.step
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U13 E1–E5 + A3: eligibility + selection. -/
def growSelectRow : Row :=
  { component := `FvdepCore.Grow.Select
    contract := "U13 E1–E6, A3"
    claim :=
      "The selection over the settled state from the command's earlier answers = `SelectS` " ++
        "written apart: a live attempt, B2's " ++
        "stop + the empty check before the base read, then the walk over the candidates' typed " ++
        "answers with E4's skips in order (`selectExact`); the base is read only past the " ++
        "local checks: no live attempt, a reservation B2 grants, a queue or a snapshot " ++
        "(`selectShape`); its requests distinct, none among the earlier answers, with them " ++
        "at most `resolve_limit` when it makes a new one (`selectAsks`); its pick's key + " ++
        "source meet `start`'s premises (`pickSound`); the candidates' target, request + " ++
        "pick = their specs (`candExact`)."
    claims :=
      [(``SelectClaims.selectExact, ``FvdepAudit.Grow.Select.Proof.select_iff),
        (``SelectClaims.selectShape, ``FvdepAudit.Grow.Select.Proof.select_shape),
        (``SelectClaims.selectAsks, ``FvdepAudit.Grow.Select.Proof.select_asks),
        (``SelectClaims.pickSound, ``FvdepAudit.Grow.Select.Proof.pick_sound),
        (``SelectClaims.candExact, ``FvdepAudit.Grow.Select.Proof.cand_exact)]
    subject := ``FvdepCore.Grow.select
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U13 A10: the admission bridge. -/
def growAdmissionRow : Row :=
  { component := `FvdepCore.Admit.Bridge
    contract := "U13 A10"
    claim :=
      "`fvdep admit`'s plan = the bridge's typed result, then its writes (`admissionBridge`); " ++
        "a completed run of the bridge = `JudgeRun` over the admission spec's global stage + " ++
        "B6's entries without their writes (`judgeExact`); its outcomes pair with a prefix of " ++
        "the targets, a shorter list ending at an infrastructure outcome (`judgeResults`)."
    claims :=
      [(``AdmissionClaims.admissionBridge, ``FvdepAudit.Grow.Admission.Proof.bridge),
        (``AdmissionClaims.judgeExact, ``FvdepAudit.Grow.Admission.Proof.judge_exact),
        (``AdmissionClaims.judgeResults, ``FvdepAudit.Grow.Admission.Proof.judge_results)]
    subject := ``FvdepCore.Admit.Bridge.judge
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U13 A10 + R4: the admission's text. -/
def growAdmissionTextRow : Row :=
  { component := `FvdepCore.Admit.Bridge
    contract := "U13 A10, R4"
    claim :=
      "`Judged.text` = what `fvdep admit`'s writes print for the result: its stdout lines, " ++
        "its stderr lines, its exit (`textExact`)."
    claims := [(``AdmissionClaims.textExact, ``FvdepAudit.Grow.Admission.Proof.text_exact)]
    subject := ``FvdepCore.Admit.Bridge.Judged.text
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U13 R2: the classification. -/
def growClassifyRow : Row :=
  { component := `FvdepCore.Grow.Classify
    contract := "U13 R2, A5, C2"
    claim :=
      "The classification of a judged admission = `ClassS` written apart: the first " ++
        "infrastructure stop, the first refusal, then the key's new entries by position " ++
        "(`admitted`, `drafted`, the no-entry stop, the first artifact mismatch: " ++
        "`classifyExact`); every text an S4 `<text>` (`classifyForms`); an infrastructure " ++
        "stop ⇔ the admission's exit 2, a refusal ⇔ exit 1 (`classifyExit`)."
    claims :=
      [(``GrowClassifyClaims.classifyExact, ``FvdepAudit.Grow.Classify.Proof.classify_exact),
        (``GrowClassifyClaims.classifyForms, ``FvdepAudit.Grow.Classify.Proof.classify_forms),
        (``GrowClassifyClaims.classifyExit, ``FvdepAudit.Grow.Classify.Proof.classify_exit)]
    subject := ``FvdepCore.Grow.Classify.classify
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U13 G3: the delta reader. -/
def growDeltaReadRow : Row :=
  { component := `FvdepCore.Grow.Delta
    contract := "U13 G3"
    claim :=
      "`read` accepts exactly git's measured `diff-tree -r -z --no-renames --raw` layouts of " ++
        "well-formed records + returns them in order (`deltaReadExact`)."
    claims := [(``DeltaClaims.deltaReadExact, ``FvdepAudit.Grow.Delta.Proof.read_exact)]
    subject := ``FvdepCore.Grow.Delta.read
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U13 G3 + M1: the delta rule. -/
def growDeltaRow : Row :=
  { component := `FvdepCore.Grow.Delta
    contract := "U13 G3, M1"
    claim :=
      "`first` = `DeltaS` written apart: `none` when every record is an addition of a " ++
        "regular file or a modification keeping its mode inside the growth file set, else the " ++
        "first other record's path (`deltaExact`)."
    claims := [(``DeltaClaims.deltaExact, ``FvdepAudit.Grow.Delta.Proof.first_exact)]
    subject := ``FvdepCore.Grow.Delta.first
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U13 C1 + C2: `fvdep-grow`'s command line as a pure function + its routing. -/
def growCliRow : Row :=
  { component := `FvdepCore.Grow.Cli
    contract := "U13 C1, C2, C5"
    claim :=
      "`parse` accepts exactly C1's lines written apart (`cliGrowArgs`: each command's words + " ++
        "operands — Q1's target, S4's `<url>` + `<text>` —, `<n>` = the canonical decimal " ++
        "(`Ids.decimal`, shared) of 1–2^31, `cliGrowAttempt`); every other line = `fixed`'s " ++
        "outcome (`cliGrowFixed`: `--version`, the help texts on stdout, exit 0; else one usage " ++
        "line on stderr, stdout empty, exit 2); a parsed command runs its plan " ++
        "(`cliGrowRoutes`: queue, rank, next, start, input, admit, finish, attach, status). " ++
        "Tested presentation: the help texts + the usage lines' wording."
    claims :=
      [(``GrowCliClaims.cliGrowArgs, ``FvdepAudit.Grow.Cli.Proof.parse_iff),
        (``GrowCliClaims.cliGrowAttempt, ``FvdepAudit.Grow.Cli.Proof.attemptArg_iff),
        (``GrowCliClaims.cliGrowFixed, ``FvdepAudit.Grow.Cli.Proof.fixed_exact),
        (``GrowCliClaims.cliGrowRoutes, ``FvdepAudit.Grow.Cli.Proof.plan_routes)]
    subject := ``FvdepCore.Grow.Cli.plan
    path := [``FvdepIO.Grow.main, ``FvdepCore.Grow.Cli.plan]
    noCaller := ""
    residue := ["growth-io", "interpreter", "sha", "os"]
    unproven := [] }

/-- U13 Q2 + A2: `queue add <t>` as a pure effect plan. -/
def growQueueAddRow : Row :=
  { component := `FvdepCore.Grow.Queue
    contract := "U13 Q2, S1, S3, S4, S7, A2, B6, C5"
    claim :=
      "A completed run of `queue add <t>` = `EditRun` over Q2's decision written apart " ++
        "(`queueAddOrder`: S1's root — the setting, its form, one `lstat`, an absent root " ++
        "created —, then A2's commit step under the state lock, then the outcome's lines); an " ++
        "interrupted run of any queue command = a prefix of a completed one (`queuePrefix`); " ++
        "every effect = one `QueueAllowed` names (`queueAllowed`); a state write = the fourth " ++
        "event of its commit window, the clock within B6's rule, the bytes = Q2's next state's " ++
        "encoding within S7's rule (`queueAddCommit`); every text write = escaped lines " ++
        "(`queueLines`); a parsed `queue add` line runs this plan (`cliGrowRoutes`). Tested " ++
        "presentation: the queue lines + the stop texts."
    claims :=
      [(``GrowQueueClaims.queueAddOrder, ``FvdepAudit.Grow.Queue.Proof.add_exact),
        (``GrowQueueClaims.queuePrefix, ``FvdepAudit.Grow.Queue.Proof.queue_prefix),
        (``GrowQueueClaims.queueAllowed, ``FvdepAudit.Grow.Queue.Proof.queue_allowed),
        (``GrowQueueClaims.queueAddCommit, ``FvdepAudit.Grow.Queue.Proof.add_commit),
        (``GrowQueueClaims.queueLines, ``FvdepAudit.Grow.Queue.Proof.queue_lines),
        (``GrowCliClaims.cliGrowRoutes, ``FvdepAudit.Grow.Cli.Proof.plan_routes)]
    subject := ``FvdepCore.Grow.Queue.addPlan
    path := [``FvdepIO.Grow.main, ``FvdepCore.Grow.Cli.plan, ``FvdepCore.Grow.Queue.addPlan]
    noCaller := ""
    residue := ["growth-io", "sha", "project-snapshot", "sys-shim", "os"]
    unproven := [] }

/-- U13 Q3 + A2: `queue remove <t>` as a pure effect plan. -/
def growQueueRemoveRow : Row :=
  { component := `FvdepCore.Grow.Queue
    contract := "U13 Q3, S1, S3, S4, S7, A2, B6, C5"
    claim :=
      "A completed run of `queue remove <t>` = `EditRun` over Q3's decision written apart " ++
        "(`queueRemoveOrder`); a state write = the fourth event of its commit window, the clock " ++
        "within B6's rule, the bytes = Q3's next state's encoding within S7's rule " ++
        "(`queueRemoveCommit`); a parsed `queue remove` line runs this plan (`cliGrowRoutes`); " ++
        "its prefix, allowed effects + lines = `growQueueAddRow`'s claims."
    claims :=
      [(``GrowQueueClaims.queueRemoveOrder, ``FvdepAudit.Grow.Queue.Proof.remove_exact),
        (``GrowQueueClaims.queueRemoveCommit, ``FvdepAudit.Grow.Queue.Proof.remove_commit),
        (``GrowCliClaims.cliGrowRoutes, ``FvdepAudit.Grow.Cli.Proof.plan_routes)]
    subject := ``FvdepCore.Grow.Queue.removePlan
    path := [``FvdepIO.Grow.main, ``FvdepCore.Grow.Cli.plan, ``FvdepCore.Grow.Queue.removePlan]
    noCaller := ""
    residue := ["growth-io", "sha", "project-snapshot", "sys-shim", "os"]
    unproven := [] }

/-- U13 Q4: `queue list` as a pure effect plan. -/
def growQueueListRow : Row :=
  { component := `FvdepCore.Grow.Queue
    contract := "U13 Q4, S1, S3, S4, C5"
    claim :=
      "A completed run of `queue list` = `ListRun` (`queueListOrder`: S1's root — absent = " ++
        "no output, nothing created —, `state.json` read, one line per entry in queue order; no " ++
        "lock, no clock); `--json`: the envelope over the same entries (`queueS`, its stop " ++
        "codes `stopCodeS`); a parsed `queue list` line runs this plan (`cliGrowRoutes`); its " ++
        "prefix, allowed effects + lines = `growQueueAddRow`'s claims."
    claims :=
      [(``GrowQueueClaims.queueListOrder, ``FvdepAudit.Grow.Queue.Proof.runs_list),
        (``GrowCliClaims.cliGrowRoutes, ``FvdepAudit.Grow.Cli.Proof.plan_routes)]
    subject := ``FvdepCore.Grow.Queue.listPlan
    path := [``FvdepIO.Grow.main, ``FvdepCore.Grow.Cli.plan, ``FvdepCore.Grow.Queue.listPlan]
    noCaller := ""
    residue := ["growth-io", "sha", "project-snapshot", "os"]
    unproven := [] }

/-- U13 S1: the state root's examination. -/
def growRootRow : Row :=
  { component := `FvdepCore.Grow.Run
    contract := "U13 S1"
    claim :=
      "`rootOk` = S1's form written apart (`rootExact`); a completed run of `rooted` = " ++
        "`RootedRun` (`rootedExact`: the setting, its form, one `lstat`, an absent root created " ++
        "by a writing command alone); the default root's path (`statePins`); a refusal = its " ++
        "lines on stderr alone, exit 2 unless named (`refusalExact`)."
    claims :=
      [(``GrowRunClaims.rootExact, ``FvdepAudit.Grow.Run.Proof.rootOk_iff),
        (``GrowRunClaims.rootedExact, ``FvdepAudit.Grow.Run.Proof.runs_rooted),
        (``GrowPinClaims.statePins, ``FvdepAudit.Grow.Pin.Proof.state_pins),
        (``GrowPinClaims.refusalExact, ``FvdepAudit.Grow.Pin.Proof.refusal_exact)]
    subject := ``FvdepCore.Grow.rooted
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U13 A2 + B6 + S7: the commit step. -/
def growCommitRow : Row :=
  { component := `FvdepCore.Grow.Run
    contract := "U13 A2, B6, S3, S4, S7"
    claim :=
      "A completed run of `commit` = `CommitRun` (`commitExact`: the state lock, the re-read " ++
        "state, the clock, the decision, F1's floor at the commit, S7, the publish phase, the " ++
        "replace, F3's sweep; the lock released on every path once held); `clockStop` = B6's " ++
        "rule over every recorded time (`clockExact`); `capacityStop` = S7's rule " ++
        "(`capacityExact`); `floorStop` = F1's rule (`floorExact`); a completed run of the " ++
        "shared step `commitOn` = `CommitOnRun` (`commitOnExact`: the re-read state judged " ++
        "by the command's premise first — another read = the lock released, then the " ++
        "command's continuation, unless S4's read finds it damaged —; a write's files, then its " ++
        "refs, then the state); the literals these relations share with the code: the lock's " ++
        "path, the empty state, the default settings, a commit's default options " ++
        "(`statePins`), the read + output caps + a git run's time (`capsExact`), the refs " ++
        "phase's argvs (`refArgsExact`). The lock's release = an effect the plan issues; its " ++
        "physical release (the descriptor's close) = residue `growth-io`."
    claims :=
      [(``GrowRunClaims.commitExact, ``FvdepAudit.Grow.Run.Proof.runs_commit),
        (``GrowRunClaims.commitOnExact, ``FvdepAudit.Grow.Run.Proof.runs_commitOn),
        (``GrowRunClaims.clockExact, ``FvdepAudit.Grow.Run.Proof.clockStop_none),
        (``GrowRunClaims.capacityExact, ``FvdepAudit.Grow.Run.Proof.capacityStop_none),
        (``GrowRunClaims.floorExact, ``FvdepAudit.Grow.Run.Proof.floorStop_none),
        (``GrowPinClaims.statePins, ``FvdepAudit.Grow.Pin.Proof.state_pins),
        (``GrowPinClaims.capsExact, ``FvdepAudit.Grow.Pin.Proof.caps_exact),
        (``GrowPinClaims.refArgsExact, ``FvdepAudit.Grow.Pin.Proof.ref_args_exact),
        (``GrowPinClaims.endedExact, ``FvdepAudit.Grow.Pin.Proof.ended_exact)]
    subject := ``FvdepCore.Grow.commit
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U13 G1 + G2: the growth repository's base read. -/
def growBaseRow : Row :=
  { component := `FvdepCore.Grow.Base
    contract := "U13 G1, G2"
    claim :=
      "Every effect of a base read (`next`'s index, `start`'s commit + index) = one of G2's " ++
        "three git reads (`rev-parse` of `main`, `ls-tree` of `index.json`, `cat-file` of " ++
        "its blob, at most 1 MiB) under G1's options at the read's own root: hooks off, " ++
        "`--git-dir=<root>/repo.git`, 60 s (`baseAllowed`: the argvs' shape, not which commit " ++
        "or blob they name); `rev-parse`'s stdout read as a commit exactly for its 40 hex " ++
        "digits + LF (`commitLineExact`). Data tier, tested (`lake test` GrowNextT, " ++
        "tester-16's select.base group): the listing's + the blob's decisions (G2), the texts."
    claims :=
      [(``NextClaims.baseAllowed, ``FvdepAudit.Grow.Next.Proof.base_allowed),
        (``GrowPinClaims.endedExact, ``FvdepAudit.Grow.Pin.Proof.ended_exact),
        (``GrowPinClaims.commitLineExact, ``FvdepAudit.Grow.Pin.Proof.commit_line_exact)]
    subject := ``FvdepCore.Grow.Base.readWith
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U13 I1, I2, I5: the registry's requests + reader. -/
def growRegistryRow : Row :=
  { component := `FvdepCore.Grow.Registry
    contract := "U13 I1, I2, I5, I7"
    claim :=
      "Every registry request's URL lies under its ecosystem's origin; its cap = 16 MiB, its " ++
        "time = 60 s, its accepted statuses = 200 + 404; a 404 answers unavailable " ++
        "(`registryRequest`); the URL = npm's name + version or `latest`, crates.io's index " ++
        "file of the name, PyPI's document of the name + version (`registryUrlExact`). Data " ++
        "tier, tested (`lake test` GrowNextT, the growth suite's select.registry + ecosystem " ++
        "groups): the document's checks (I2–I2b), the latest release (I5), the skip causes."
    claims :=
      [(``NextClaims.registryRequest, ``FvdepAudit.Grow.Next.Proof.registry_request),
        (``GrowPinClaims.registryUrlExact, ``FvdepAudit.Grow.Pin.Proof.registry_url_exact)]
    subject := ``FvdepCore.Grow.Registry.answerOf
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U13 C3: `next` as a pure effect plan. -/
def growNextRow : Row :=
  { component := `FvdepCore.Grow.Next
    contract := "U13 C3, E1–E6, G1, G2, I1, I2, I5, I7, S1, S4–S6, B6, F3"
    claim :=
      "A completed run of `next` = `NextRun` over G2's base read (`nextOrder`: S1's root — " ++
        "an absent one = the empty state with every default, nothing created —, S4's state, " ++
        "S5's settings, S6's snapshot, B6's clock, then E5's local result before any base read, " ++
        "else G2's base read + the selection from no earlier answer over the run's answers " ++
        "(`SelectS`), its requests in one staging directory, the staging's removal issued " ++
        "(best effort: a leftover = F3's sweep), then the outcome's lines, or with `--json` the " ++
        "envelope); the lines' stream + exit, the same result as data (`nextReport`: `nextS`); " ++
        "one registry request's effects + outcome (`fetchShape`); an " ++
        "interrupted run = a prefix of a completed one (`nextPrefix`); " ++
        "every effect = one `NextAllowed` names: read-only, each registry request to its " ++
        "ecosystem's origin (16 MiB, 60 s) into a staging directory under a root, " ++
        "each git run one of G2's three reads under G1's options (`nextAllowed`); every text " ++
        "write = escaped lines (`nextLines`); a parsed `next` line runs this plan " ++
        "(`cliGrowRoutes`). Data tier, tested (`lake test` GrowNextT, tester-16's select " ++
        "group): the registry reader (I2), G2's decisions over git's output, the texts."
    claims :=
      [(``NextClaims.nextOrder, ``FvdepAudit.Grow.Next.Proof.next_exact),
        (``NextClaims.nextReport, ``FvdepAudit.Grow.Next.Proof.next_report),
        (``NextClaims.fetchShape, ``FvdepAudit.Grow.Next.Proof.fetch_shape),
        (``GrowPinClaims.registryUrlExact, ``FvdepAudit.Grow.Pin.Proof.registry_url_exact),
        (``NextClaims.nextPrefix, ``FvdepAudit.Grow.Next.Proof.next_prefix),
        (``NextClaims.nextAllowed, ``FvdepAudit.Grow.Next.Proof.next_allowed),
        (``NextClaims.nextLines, ``FvdepAudit.Grow.Next.Proof.next_lines),
        (``GrowCliClaims.cliGrowRoutes, ``FvdepAudit.Grow.Cli.Proof.plan_routes)]
    subject := ``FvdepCore.Grow.Next.plan
    path := [``FvdepIO.Grow.main, ``FvdepCore.Grow.Cli.plan, ``FvdepCore.Grow.Next.plan]
    noCaller := ""
    residue := ["growth-io", "http", "git", "sha", "project-snapshot", "sys-shim", "os"]
    unproven := [] }

/-- U13 G1: every growth git call's argv + environment. -/
def growRepoRow : Row :=
  { component := `FvdepCore.Grow.Repo
    contract := "U13 G1"
    claim :=
      "G1's argv of every growth read + ref write: `args` = hooks off + " ++
        "`--git-dir=<root>/repo.git` before the subcommand (`gitCallExact`; each plan's effect " ++
        "set spells the argv: `baseAllowed`, `startAllowed`, `growStatusAllowed`, " ++
        "`growAdmitAllowed`, whose clone names the repository as its source + whose checkout " ++
        "names the clone); `env` = U5b L3's local list + `GIT_NO_REPLACE_OBJECTS=1` " ++
        "(`gitCallExact`), added by the interpreter (residue `git`); a run counts as ended " ++
        "exactly when it ended by itself within its bounds (`endedExact`). Tested (`lake test` " ++
        "GrowNextT's `Base.args` + `Base.env` cases, tester-16's git settings case): the " ++
        "failure texts."
    claims :=
      [(``GrowPinClaims.gitCallExact, ``FvdepAudit.Grow.Pin.Proof.git_call_exact),
        (``GrowPinClaims.endedExact, ``FvdepAudit.Grow.Pin.Proof.ended_exact)]
    subject := ``FvdepCore.Grow.Base.env
    path := []
    noCaller := "support"
    residue := []
    unproven := ["git"] }

/-- U13 I3: the source archive's URL. -/
def growSourceRow : Row :=
  { component := `FvdepCore.Grow.Source
    contract := "U13 I3, I7"
    claim :=
      "Every source archive URL lies under `https://codeload.github.com/` or PyPI's file " ++
        "host; an archive request = one `Rank.request` of 256 MiB, 300 s, status 200 alone " ++
        "(`archiveRequest`), " ++
        "its effects + outcome `RequestRun`'s (`requestShape`). Data tier, tested (`lake test` " ++
        "GrowStartT, tester-16's upstream cases, `ecosystem.*`): the four repository forms, " ++
        "PyPI's source distribution, the reasons a source stays absent (a crate's always)."
    claims :=
      [(``StartClaims.archiveRequest, ``FvdepAudit.Grow.Start.Proof.archive_request),
        (``GrowRankClaims.requestShape, ``FvdepAudit.Grow.Rank.Proof.request_shape)]
    subject := ``FvdepCore.Grow.Source.sourceOf
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U13 A3: `start` as a pure effect plan. -/
def growStartRow : Row :=
  { component := `FvdepCore.Grow.Start
    contract := "U13 A2, A3, B2, B6, E5, E6, F1–F3, G1, G2, I2, I3, I7, S1, S4–S7"
    claim :=
      "A completed run of `start` = `StartRun` (`startOrder`: S1's root, created when " ++
        "absent; at most two rounds — S4's state (the round's premise), `next` = 2^31 = " ++
        "exhausted before any other effect, S5's settings, S6's snapshot, B6's clock, E5's " ++
        "local result before any base read, else G2's base read (`main`'s commit + its index) " ++
        "+ the selection from the round's earlier answers, F1's floor, one staging directory, " ++
        "the requests, the pick's archives (I3: the package archive under its ecosystem's " ++
        "origin + its identity against the published one, the source or why it is absent), " ++
        "the staging's removal issued (best effort: a leftover = F3's sweep), then A2's commit " ++
        "over the premise: another read = the second round from the first one's answers, whose " ++
        "own change = `busy`); an interrupted run = a prefix of a completed one " ++
        "(`startPrefix`); every effect = one `StartAllowed` names: G2's git reads, each " ++
        "registry request (16 MiB, 60 s) or archive request (256 MiB, 300 s: a package or " ++
        "source archive under one of I3's origins) into a staging directory under a root, the " ++
        "commit " ++
        "step's lock, reads, replace + sweep, attempt `<n>`'s files + ref (`startAllowed`); a " ++
        "commit's write = attempt `st.next` opened as A3's change at the commit's clock reading " ++
        "over the re-read state, its files, its ref at the base (`startCommit`); the " ++
        "selection's pick = the attempt the commit opens over the same state + clock, an " ++
        "attempt number available (`nextStartAgree`); a round's lines' stream + exit " ++
        "(`startReport`); every text write = escaped lines (`startLines`); a parsed `start` " ++
        "line runs this plan over SHA-256 + SHA-512 (`cliGrowRoutes`). Data tier, tested (`lake " ++
        "test` GrowStartT, tester-16's select + fault groups): the archives' checks (I3), the " ++
        "texts."
    claims :=
      [(``StartClaims.startOrder, ``FvdepAudit.Grow.Start.Proof.start_exact),
        (``StartClaims.startPrefix, ``FvdepAudit.Grow.Start.Proof.start_prefix),
        (``StartClaims.startAllowed, ``FvdepAudit.Grow.Start.Proof.start_allowed),
        (``StartClaims.startCommit, ``FvdepAudit.Grow.Start.Proof.start_commit),
        (``StartClaims.startLines, ``FvdepAudit.Grow.Start.Proof.start_lines),
        (``StartClaims.nextStartAgree, ``FvdepAudit.Grow.Start.Proof.next_start_agree),
        (``StartClaims.startReport, ``FvdepAudit.Grow.Start.Proof.start_report),
        (``GrowRankClaims.requestShape, ``FvdepAudit.Grow.Rank.Proof.request_shape),
        (``GrowRunClaims.commitOnExact, ``FvdepAudit.Grow.Run.Proof.runs_commitOn),
        (``GrowCliClaims.cliGrowRoutes, ``FvdepAudit.Grow.Cli.Proof.plan_routes)]
    subject := ``FvdepCore.Grow.Start.plan
    path := [``FvdepIO.Grow.main, ``FvdepCore.Grow.Cli.plan, ``FvdepCore.Grow.Start.plan]
    noCaller := ""
    residue := ["growth-io", "http", "git", "sha", "project-snapshot", "sys-shim", "os"]
    unproven := [] }

/-- U13 A7: `input` as a pure effect plan. -/
def growInputRow : Row :=
  { component := `FvdepCore.Grow.Download
    contract := "U13 A2, A4, A7, B6, F1–F3, I4, I7, S1, S4, S5, S7"
    claim :=
      "A completed run of `input <n> <url>` = `InputRun` (`inputOrder`: S1's root, created " ++
        "when absent; S4's state, S5's settings, B6's clock, then attempt `n` open + live at " ++
        "that reading with a free input slot — a refusal = its line, no request —; F3's " ++
        "listings of the attempt's directories, F1's floor, one staging directory, I4's " ++
        "request, the staging's removal issued, then A2's commit, every read its premise); an " ++
        "interrupted run = a prefix of a completed one (`inputPrefix`); every effect = one " ++
        "`InputAllowed` names: the one request to the URL (64 MiB, 300 s) into a staging " ++
        "directory under a root, attempt `n`'s listings, the commit step's lock, read, " ++
        "replace + sweep, a removal of one of attempt `n`'s unnamed files, its `inputs/` + " ++
        "the input (`inputAllowed`); a commit's write = A7's change at the commit's clock " ++
        "reading over the re-read state — the fence passing, a free slot, a new name —, its " ++
        "files, no ref (`inputCommit`); a write follows the fence passing at that reading " ++
        "(`fenceInput`); every text write = escaped lines (`inputLines`); the request's " ++
        "literals (`inputRequest`) + its effects + outcome (`requestShape`); a parsed `input` " ++
        "line runs this plan over SHA-256 (`cliGrowRoutes`). Data tier, tested (`lake test` " ++
        "GrowInputT, tester-16's attempt + fault groups): the name (`nameOf`), the texts."
    claims :=
      [(``InputClaims.inputOrder, ``FvdepAudit.Grow.Download.Proof.input_exact),
        (``InputClaims.inputPrefix, ``FvdepAudit.Grow.Download.Proof.input_prefix),
        (``InputClaims.inputAllowed, ``FvdepAudit.Grow.Download.Proof.input_allowed),
        (``InputClaims.inputCommit, ``FvdepAudit.Grow.Download.Proof.input_commit),
        (``InputClaims.inputLines, ``FvdepAudit.Grow.Download.Proof.input_lines),
        (``InputClaims.inputRequest, ``FvdepAudit.Grow.Download.Proof.input_request),
        (``GrowRankClaims.requestShape, ``FvdepAudit.Grow.Rank.Proof.request_shape),
        (``FenceClaims.fenceInput, ``FvdepAudit.Grow.Download.Proof.fence_input),
        (``GrowRunClaims.commitOnExact, ``FvdepAudit.Grow.Run.Proof.runs_commitOn),
        (``GrowCliClaims.cliGrowRoutes, ``FvdepAudit.Grow.Cli.Proof.plan_routes)]
    subject := ``FvdepCore.Grow.Download.plan
    path := [``FvdepIO.Grow.main, ``FvdepCore.Grow.Cli.plan, ``FvdepCore.Grow.Download.plan]
    noCaller := ""
    residue := ["growth-io", "http", "sha", "project-snapshot", "sys-shim", "os"]
    unproven := [] }

/-- U13 A6 + A8: `finish` + `attach` as one pure effect plan over the mode. -/
def growFinishRow : Row :=
  { component := `FvdepCore.Grow.Finish
    contract := "U13 A2, A4, A6, A8, B6, F1, F3, R3, S1, S4, S5, S7"
    claim :=
      "A completed run of `finish <n> --decline|--abandon <reason>` | `attach <n>` = " ++
        "`FinishRun` (`finishOrder`: S1's root, created when absent; S4's state, S5's " ++
        "settings, B6's clock, then A4's fence at that reading — `finish`: attempt `n` open " ++
        "+ live; `attach`: open + live, or ended other than `superseded` —, a refusal = its " ++
        "line; F3's listings of the attempt's directories, R3's intake of its `drop/` (the " ++
        "names + kinds + sizes checked, then each file read whole), then A2's commit with F1's " ++
        "floor + F3's sweep, every read its premise); an interrupted run = a prefix of a " ++
        "completed one (`finishPrefix`); every effect = one `FinishAllowed` names: attempt " ++
        "`n`'s listings + drop reads, the commit step's lock, read, replace + sweep, a removal " ++
        "of one of attempt `n`'s unnamed files, its `record/files/` + a copy there, no request " ++
        "or git call (`finishAllowed`); a commit's write = the mode's change at the commit's " ++
        "clock reading over the re-read state — the fence passing, the drop's new files (at " ++
        "least one for `attach`) —, the removals + copies, no ref (`finishCommit`); nothing " ++
        "written = an `attach` whose drop holds no new file (`attachKeep`); a write follows " ++
        "the fence passing at that reading (`fenceFinish`, `fenceAttach`); every text write = " ++
        "escaped lines (`finishLines`); a parsed `finish` | `attach` line runs this plan over " ++
        "SHA-256 (`cliGrowRoutes`). Data tier, tested (`lake test` GrowFinishT, tester-16's " ++
        "attempt + drop groups): the drop's refusal texts, the lines."
    claims :=
      [(``FinishClaims.finishOrder, ``FvdepAudit.Grow.Finish.Proof.finish_exact),
        (``FinishClaims.finishPrefix, ``FvdepAudit.Grow.Finish.Proof.finish_prefix),
        (``FinishClaims.finishAllowed, ``FvdepAudit.Grow.Finish.Proof.finish_allowed),
        (``FinishClaims.finishCommit, ``FvdepAudit.Grow.Finish.Proof.finish_commit),
        (``FinishClaims.attachKeep, ``FvdepAudit.Grow.Finish.Proof.attach_keep),
        (``FinishClaims.finishLines, ``FvdepAudit.Grow.Finish.Proof.finish_lines),
        (``FenceClaims.fenceFinish, ``FvdepAudit.Grow.Finish.Proof.fence_finish),
        (``FenceClaims.fenceAttach, ``FvdepAudit.Grow.Finish.Proof.fence_attach),
        (``GrowRunClaims.commitOnExact, ``FvdepAudit.Grow.Run.Proof.runs_commitOn),
        (``GrowCliClaims.cliGrowRoutes, ``FvdepAudit.Grow.Cli.Proof.plan_routes)]
    subject := ``FvdepCore.Grow.Finish.plan
    path := [``FvdepIO.Grow.main, ``FvdepCore.Grow.Cli.plan, ``FvdepCore.Grow.Finish.plan]
    noCaller := ""
    residue := ["growth-io", "sha", "project-snapshot", "sys-shim", "os"]
    unproven := [] }

/-- U13 A5: `admit <n>` as one pure effect plan over the admission's bridge. -/
def growAdmitPlanRow : Row :=
  { component := `FvdepCore.Grow.Judging
    contract :=
      "U13 A2, A4, A5, A10, B6, C2, F1, F3, G1, G2, G3, I3, R0, R1, R2, R3, R4, S1, S3, S4, S5, " ++
        "S7"
    claim :=
      "A completed run of `admit <n>` = `GrowAdmitRun` (`growAdmitOrder`: S1's root, created " ++
        "when absent; S4's state, S5's settings, B6's clock, then A4's fence at that reading — " ++
        "attempt `n` open + live —, a refusal = its line; the admit lock `attempts/<n>/" ++
        ".admit.lock` (held elsewhere = `busy`), released on every path past it; attempt `n`'s " ++
        "leftover admission directories' removal issued; R0 = `refs/heads/attempt/<n>`'s commit " ++
        "(exit 1 with nothing printed = no draft); the attempt's base an ancestor of R0; G3's " ++
        "delta — a refused path = R2's growth stop, committed at once with no admission run —; " ++
        "the base's `index.json` (G2's reads at the base: `Base.indexAt`, data tier); " ++
        "`registry.json` + the package archive re-hashed against the recorded SHA-256 + the " ++
        "identity the document publishes for the attempt's version (`growAdmitPackage`); F3's " ++
        "listings, R3's intake, F1's floor; one admission directory, R0's clone + detached " ++
        "checkout, the cache `<state>/cache` (a failure = its " ++
        "line, the directory's removal issued); the admission = A10's bridge under `fvdep " ++
        "admit`'s own arguments (`judgeExact`); its stderr lines at once; the directory's " ++
        "removal issued; R2's class (`classifyExact`); A2's commit with F1's floor + F3's " ++
        "sweep, every read its premise; C2's exit for a written state); an interrupted run = a " ++
        "prefix of a completed one (`growAdmitPrefix`); every effect = one `GrowAdmitAllowed` " ++
        "names (`growAdmitAllowed`); a commit's write = a stop's `stops` entry, or the end with " ++
        "its record, copies + `admitted/<n>` = R0 for `admitted` + `drafted` " ++
        "(`growAdmitCommit`), following the fence passing at the commit's reading " ++
        "(`fenceAdmit`); every text write = escaped lines (`growAdmitLines`); a parsed `admit` " ++
        "line runs this plan over SHA-256 + SHA-512 (`cliGrowRoutes`). Data tier, tested (`lake " ++
        "test` GrowJudgingT, tester-16's admission groups): the base index read, the stored " ++
        "inputs' + the drop's reading, the texts."
    claims :=
      [(``GrowAdmitClaims.growAdmitOrder, ``FvdepAudit.Grow.Judging.Proof.grow_admit_exact),
        (``GrowAdmitClaims.growAdmitPrefix, ``FvdepAudit.Grow.Judging.Proof.grow_admit_prefix),
        (``GrowAdmitClaims.growAdmitAllowed, ``FvdepAudit.Grow.Judging.Proof.grow_admit_allowed),
        (``GrowAdmitClaims.growAdmitCommit, ``FvdepAudit.Grow.Judging.Proof.grow_admit_commit),
        (``GrowAdmitClaims.growAdmitPackage, ``FvdepAudit.Grow.Judging.Proof.grow_admit_package),
        (``GrowAdmitClaims.growAdmitLines, ``FvdepAudit.Grow.Judging.Proof.grow_admit_lines),
        (``FenceClaims.fenceAdmit, ``FvdepAudit.Grow.Judging.Proof.fence_admit),
        (``AdmissionClaims.judgeExact, ``FvdepAudit.Grow.Admission.Proof.judge_exact),
        (``GrowClassifyClaims.classifyExact, ``FvdepAudit.Grow.Classify.Proof.classify_exact),
        (``GrowRunClaims.commitOnExact, ``FvdepAudit.Grow.Run.Proof.runs_commitOn),
        (``GrowCliClaims.cliGrowRoutes, ``FvdepAudit.Grow.Cli.Proof.plan_routes)]
    subject := ``FvdepCore.Grow.Judging.plan
    path := [``FvdepIO.Grow.main, ``FvdepCore.Grow.Cli.plan, ``FvdepCore.Grow.Judging.plan]
    noCaller := ""
    residue :=
      ["growth-io", "git", "sha", "project-snapshot", "sys-shim", "interpreter", "cache-fs",
        "sandbox-spawn", "step-helper", "bwrap", "lean-toolchain", "lean-parser", "observe-driver",
        "kernels", "export-parse", "toolchain-install", "toml-parse", "runtime", "os"]
    unproven := [] }

/-- U13 R3: the drop intake (`finish`, `attach`, `admit`). -/
def growDropRow : Row :=
  { component := `FvdepCore.Grow.Drop
    contract := "U13 R3, F3"
    claim :=
      "R3's intake of an attempt's `drop/` runs exactly as `DropS` (`dropIntake`: the listing, " ++
        "the entries checked in name order — plain UTF-8 names, `admission.txt` reserved, " ++
        "regular files of at most 64 MiB, at most 64 names, 256 MiB in all —, then each file " ++
        "read whole); at the commit the items meet the attempt's recorded files as `freshS` " ++
        "(`dropFresh`: a recorded name with the same size + SHA-256 = nothing, with others = " ++
        "the batch refused). The texts = tested presentation (`lake test` GrowFinishT, " ++
        "tester-16's drop group)."
    claims :=
      [(``GrowDropClaims.dropIntake, ``FvdepAudit.Grow.Drop.Proof.runs_intake),
        (``GrowDropClaims.dropFresh, ``FvdepAudit.Grow.Drop.Proof.fresh_eq)]
    subject := ``FvdepCore.Grow.Drop.intake
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U13 G4 + F3: the ref listing's reader + growth's names. -/
def growRefsRow : Row :=
  { component := `FvdepCore.Grow.Refs
    contract := "U13 G4, F3"
    claim :=
      "`for-each-ref`'s output is read exactly: git's measured layout of well-formed refs (40 " ++
        "lowercase hex, SP, a `refs/heads/` name of bytes above the space but DEL, LF), in " ++
        "the listing's order, anything outside the layout refused (`refsReadExact`; the names' " ++
        "ascending order = git's, measured, not checked); an attempt number = exactly the " ++
        "canonical digits (`Ids.decimal`, shared) of a number >= 1 (`refsDecimalExact`); " ++
        "growth's ref names = exactly " ++
        "`refs/heads/attempt/<n>` + `refs/heads/admitted/<n>` (`refsOursExact`). Tested " ++
        "(`lake test` GrowStatusT): the reader's refusal classes, the names."
    claims :=
      [(``GrowStatusClaims.refsReadExact, ``FvdepAudit.Grow.Refs.Proof.read_exact),
        (``GrowStatusClaims.refsDecimalExact, ``FvdepAudit.Grow.Refs.Proof.decimal_exact),
        (``GrowStatusClaims.refsOursExact, ``FvdepAudit.Grow.Refs.Proof.ours_exact)]
    subject := ``FvdepCore.Grow.Refs.read
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U13 C4: `status` as a pure effect plan. -/
def growStatusRow : Row :=
  { component := `FvdepCore.Grow.Overview
    contract := "U13 C4, G1, G4, F2, F3, S1, S4–S6, B1, B6"
    claim :=
      "A completed run of `status` = `StatusRun` (`growStatusOrder`: S1's root — an absent " ++
        "one = its one line, exit 0, nothing created —, S4's state, S5's settings, " ++
        "S6's snapshot, " ++
        "B6's clock, the free space, G4's repository reads, F3's listings, then the report's " ++
        "lines, or with `--json` the envelope over `statusS`, + its exit: 2 while a record is " ++
        "damaged); an interrupted run = a prefix of a " ++
        "completed one (`growStatusPrefix`); every effect = one `StatusAllowed` names: " ++
        "read-only, " ++
        "each git run one of G4's three reads under G1's options, each listing F3's " ++
        "(`growStatusAllowed`); a ref listing's run gives refs exactly when it ended by itself " ++
        "within its bounds with exit 0 + its whole stdout reads as them (`refsSeenExact`); " ++
        "every text write = escaped lines (`growStatusLines`); the report = `reportS` " ++
        "(`growStatusReport`: B1's used minutes, the open attempt + its lost ref, the 10 latest " ++
        "ends, G4's verdicts, the oldest unmerged age, F3's orphans + damaged records); a " ++
        "parsed `status` line runs this plan (`cliGrowRoutes`). Data tier, tested (`lake test` " ++
        "GrowStatusT, tester-16's status cases): `main`'s reading, the texts."
    claims :=
      [(``GrowStatusClaims.growStatusOrder, ``FvdepAudit.Grow.Overview.Proof.plan_exact),
        (``GrowStatusClaims.growStatusPrefix, ``FvdepAudit.Grow.Overview.Proof.plan_prefix),
        (``GrowStatusClaims.growStatusAllowed, ``FvdepAudit.Grow.Overview.Proof.status_allowed),
        (``GrowStatusClaims.growStatusLines, ``FvdepAudit.Grow.Overview.Proof.status_lines),
        (``GrowStatusClaims.growStatusReport, ``FvdepAudit.Grow.Overview.Proof.judge_exact),
        (``GrowPinClaims.refsSeenExact, ``FvdepAudit.Grow.Pin.Proof.refs_seen_exact),
        (``GrowCliClaims.cliGrowRoutes, ``FvdepAudit.Grow.Cli.Proof.plan_routes)]
    subject := ``FvdepCore.Grow.Overview.plan
    path := [``FvdepIO.Grow.main, ``FvdepCore.Grow.Cli.plan, ``FvdepCore.Grow.Overview.plan]
    noCaller := ""
    residue := ["growth-io", "git", "sha", "project-snapshot", "sys-shim", "os"]
    unproven := [] }

/-- U13 K + A2: `rank` as a pure effect plan. -/
def growRankRow : Row :=
  { component := `FvdepCore.Grow.Rank
    contract := "U13 K1–K3, I7, F1, F3, A2, S1, S5, C5"
    claim :=
      "A completed run of `rank` = `RankRun` (`rankOrder`: S1's root, S5's settings, K1's " ++
        "candidates, F1's floor before any staging, one staging directory (its answer a plain " ++
        "name: `plainNameExact`), the fetch, the staging's removal issued, K3's empty check, " ++
        "then A2's commit with F1's floor at the commit + F3's sweep, then the outcome's " ++
        "lines); an interrupted run = a prefix of a completed one (`rankPrefix`); every effect " ++
        "= one `RankAllowed` names: each request to one of K's two host prefixes under its " ++
        "own cap, into a staging directory under a root (`rankAllowed`); the fetch = requests " ++
        "+ their answers' reads + the monotonic clock alone (`fetchAllowed`); a " ++
        "commit's write publishes one file, the canonical bytes of a snapshot fetched at the " ++
        "commit's clock reading, named by their digest, + sets the state's ranking to that " ++
        "digest (`rankCommit`), + an encodable snapshot always yields that write decision " ++
        "(`rankWrites`); every text write = escaped lines (`rankLines`); a parsed " ++
        "`rank` line runs this plan (`cliGrowRoutes`). Data tier, tested (`lake test` " ++
        "GrowRankT, tester-16's rank group): the readers of the candidate file, the page, the " ++
        "window + the counts, the requests' order + K2's deadline, the ranking, the texts."
    claims :=
      [(``GrowRankClaims.rankOrder, ``FvdepAudit.Grow.Rank.Proof.rank_exact),
        (``GrowRankClaims.rankPrefix, ``FvdepAudit.Grow.Rank.Proof.rank_prefix),
        (``GrowRankClaims.rankAllowed, ``FvdepAudit.Grow.Rank.Proof.rank_allowed),
        (``GrowRankClaims.rankCommit, ``FvdepAudit.Grow.Rank.Proof.rank_decide),
        (``GrowRankClaims.rankWrites, ``FvdepAudit.Grow.Rank.Proof.rank_writes),
        (``GrowRankClaims.fetchAllowed, ``FvdepAudit.Grow.Rank.Proof.fetch_allowed),
        (``GrowPinClaims.plainNameExact, ``FvdepAudit.Grow.Rank.Proof.plainName_iff),
        (``GrowRankClaims.rankLines, ``FvdepAudit.Grow.Rank.Proof.rank_lines),
        (``GrowRunClaims.commitExact, ``FvdepAudit.Grow.Run.Proof.runs_commit),
        (``GrowRunClaims.floorExact, ``FvdepAudit.Grow.Run.Proof.floorStop_none),
        (``GrowCliClaims.cliGrowRoutes, ``FvdepAudit.Grow.Cli.Proof.plan_routes)]
    subject := ``FvdepCore.Grow.Rank.plan
    path := [``FvdepIO.Grow.main, ``FvdepCore.Grow.Cli.plan, ``FvdepCore.Grow.Rank.plan]
    noCaller := ""
    residue := ["growth-io", "http", "sha", "project-snapshot", "sys-shim", "os"]
    unproven := [] }

/-- U13 S1–S4, A2, B6, F1, F3, K2: `fvdep-grow`'s interpreter (residues `growth-io` + `http`). -/
def growExecuteRow : Row :=
  { component := `FvdepIO.Grow
    contract := "U13 S1–S4, B6, C2; docs/interface.md §2"
    claim :=
      "The interpreter performs each growth effect on the real state directory: the setting, " ++
        "the root's `lstat` + `mkdir` (0750), the clock (the system's; the dev seam's listed " ++
        "times), the lock files (`lstat` first, `open` + `flock` non-blocking, held until " ++
        "`unlock` or the run's end), `state.json`'s replace (U3 F2, then 0644), `statvfs`, " ++
        "the staging directories (each visible with its `.owner` lock held; removed; F3's " ++
        "sweep), curl (`FvdepIO.Http`), git (`FvdepIO.Git.run` under `Base.env`), the " ++
        "monotonic clock, an immutable file's publish (U3 F2, then 0644; present = read back), " ++
        "F3's listing, a path's removal, directories, a private file's put (never through a " ++
        "link), an attempt's admission directory + the removal of its leftover ones, the " ++
        "admission's cache root; every other effect = `FvdepIO.perform`'s; an " ++
        "output fault = exit 2 (interface §2)."
    claims := []
    subject := ``FvdepIO.Grow.execute
    path := [``FvdepIO.Grow.main, ``FvdepIO.Grow.execute]
    noCaller := ""
    residue := ["os", "runtime", "interpreter", "sys-shim", "project-snapshot"]
    unproven := ["growth-io"] }

/-- U13 I7: curl as a process (tested residue `http`). -/
def growHttpRow : Row :=
  { component := `FvdepIO.Http
    contract := "U13 I7"
    claim :=
      "One request: the stage file's earlier answer removed first, then curl spawned through " ++
        "`PATH` in its own process group with `LANG=C` + `PATH` alone + stdin `/dev/null` " ++
        "(`args`: `-q` first, https alone, TLS 1.2 or later, no redirect, the cap + the time, " ++
        "the client name, the output file, the written status, the URL last), its group killed " ++
        "10 s past `--max-time` or past 64 bytes of stdout while a stream is open, then " ++
        "reaped; the observation = the " ++
        "exit, the backstop, stdout + stderr's head (4 KiB)."
    claims := []
    subject := ``FvdepIO.Http.request
    path := []
    noCaller := "support"
    residue := ["git", "sandbox-spawn", "sys-shim", "os", "runtime"]
    unproven := ["http"] }

/-- U13 C5: a command's writes. -/
def growEmitRow : Row :=
  { component := `FvdepCore.Grow.Run
    contract := "U13 C5; docs/interface.md §1"
    claim :=
      "A completed run of `emit o` = stdout's lines (when any), then stderr's (when any), the " ++
        "exit = `o`'s (`emitExact`)."
    claims := [(``GrowRunClaims.emitExact, ``FvdepAudit.Grow.Run.Proof.runs_emit)]
    subject := ``FvdepCore.Grow.emit
    path := []
    noCaller := "support"
    residue := []
    unproven := [] }

/-- U12 A + E + O: `fvdep scan` as a pure effect plan. -/
def scanPlanRow : Row :=
  { component := `FvdepCore.Workflow.Scan
    contract := "U12 A1–A5, B1, B4, E1, E2, K1, L8, O1–O4"
    claim :=
      "`fvdep scan` as a pure effect plan: E1's places, R1's snapshot, E2's status snapshot, " ++
        "A3's reads in their order through the five readers, then K + L8 + B4 + O's writes " ++
        "exact (`scanOrder`: every stop's code + scan's own lines; no lock file = " ++
        "no_lockfile, a reader's " ++
        "refusal = lockfile, B4 = report_too_large), an interrupted run a prefix of one " ++
        "(`scanPrefix`); " ++
        "every effect = E1's observation, R1's, E2's, a lock file's read or an output " ++
        "(`scanAllowed`: no writer lock, capture, step, build or replace); at most one library " ++
        "snapshot + one lifecycle record read (`scanSnapshot`); every text write = LF-ended " ++
        "lines with no raw Cc, structurally (`scanLines`); the --json envelope (always " ++
        "well-formed, " ++
        "the scan layout whenever that layout is) + a stop's = their layouts written apart " ++
        "(`scanResults`); rows passing B4 = L8 per file (`scanRows`); the `scan` grammar exact " ++
        "(`cliScanArgs`) + a well-formed line routed to this plan (`cliScan`); `scan`'s help = " ++
        "exit 0 + its usage on stdout (`cliScanHelp`); a line outside the grammar = exit 2 + " ++
        "`scan`'s usage alone (`cliScanUsage`, `cliScanUsageLeading`). Scan's own O4 stop " ++
        "sentences = the spec's (`scanOrder`); R1's stops, E2's damaged-record wrapper " ++
        "(`Library.damaged`, U11), a reader's cause (A6), the rows' lines (`lineOf`), the " ++
        "status line (`StatusHead.line`) + the alternatives notice (`altLines`) = tested " ++
        "presentation; which message each line carries = shared tested presentation, " ++
        "its spelling = `escapeExact`."
    claims :=
      [(``ScanPlanClaims.scanOrder, ``FvdepAudit.Workflow.Scan.Proof.scan_exact),
        (``ScanPlanClaims.scanPrefix, ``FvdepAudit.Workflow.Scan.Proof.scan_prefix),
        (``ScanPlanClaims.scanAllowed, ``FvdepAudit.Workflow.Scan.Proof.scan_allowed),
        (``ScanPlanClaims.scanSnapshot, ``FvdepAudit.Workflow.Scan.Proof.scan_snapshot),
        (``ScanPlanClaims.scanLines, ``FvdepAudit.Workflow.Scan.Proof.scan_lines),
        (``ScanPlanClaims.scanResults, ``FvdepAudit.Workflow.Scan.Proof.scan_results),
        (``ScanPlanClaims.scanRows, ``FvdepAudit.Workflow.Scan.Proof.scan_rows),
        (``cliScan, ``Cli.plan_scan),
        (``cliScanArgs, ``FvdepAudit.Workflow.Scan.Proof.scan_args_eq),
        (``cliScanUsage, ``Cli.run_scan_malformed),
        (``cliScanUsageLeading, ``Cli.run_scan_malformed_leading),
        (``cliScanHelp, ``Cli.run_scan_help)]
    subject := ``FvdepCore.Workflow.Scan.plan
    path := [``main, ``Cli.plan, ``FvdepCore.Workflow.Scan.plan]
    noCaller := ""
    residue :=
      ["interpreter", "workflow-io", "sys-shim", "library-store", "git", "project-snapshot", "sha",
        "toml-parse", "runtime", "os"]
    unproven := [] }

def ledger : Ledger :=
  { main := ``main
    interpreter := ``FvdepIO.execute
    plan := ``Cli.plan
    libs := [`FvdepCore, `FvdepIO]
    rows :=
      [cliRow, trustRow, planRow, interpreterRow, versionRow, idsRow, evidenceRow, statusRow,
        jsonValueRow, jsonDecodeRow, jsonPrintRow, docReceiptRow, docLockRow, docEnvelopeRow,
        docClipRow, lineRuleRow, hashFrameRow, sha256DigestRow, sha256StreamRow, sha512Row,
        manifestTextRow, manifestValidateRow, manifestPrintRow, tomlReadRow, sysNamesRow,
        sysCreateRow, sysWriterRow, sysDirectoryRow, sysReplaceRow, sysReadRow, sysLockRow,
        sysLockAtRow, sysRemoveRow, sysNativeRow, protocolRow, protocolSigRow, indexDecodeRow,
        indexEncodeRow, lifecycleDecodeRow, lifecycleEncodeRow, lifecycleProjectionRow,
        lifecycleLocatorRow, recordDecodeRow, recordEncodeRow, recordReadRow, recordTransitionRow,
        packageGrammarRow, profileTargetRow, registryReadRow, registryProofsRow, registryLiteralRow,
        registryCertificateRow, validateRow, closureRow, algebraRow, packageStatementRow,
        statusesRow, profileStatusesRow, closureFilesRow, assembleRow, historyRow, indexCommandRow,
        indexFillerRow, indexReplayRow, sandboxArgsRow, adapterArgsRow, sandboxOutcomeRow,
        buildPlanRow, buildKeyRow, buildEvictRow, buildValidateRow, phaseResultRow, phaseVerdictRow,
        phaseDriveRow, phaseStemRow, phaseSnapRow, phaseImportRow, phaseObserveRow, phaseStepsRow,
        phaseArgvRow, exportReadRow, exportTablesRow, judgeExprRow, judgeDeclRow, judgeViewRow,
        judgeStatementRow, judgeTemplateRow, judgeGraphRow, judgeAxiomsRow, judgeKernelRow,
        judgeRecheckRow, recheckRunRow, recheckRecordsRow, recheckRulesRow, recheckLaunchRow,
        recheckIdentityRow, recheckProfileRow, recheckRegexRow, recheckShaRow, recheckSourceKeyRow,
        recheckPolicyRow, recheckSpecRow, recheckCacheRow, recheckSpecRulesRow, recheckOutcomeRow,
        judgePlanRow, judgeReuseRow, judgeKeptReadRow, judgeKeptWriteRow, indexByNameRow,
        decodeBudgetRow, abiClassRow, observeQuestionsRow, observeLiteralRow, observeAnswersRow,
        observeIntakeRow, observeAskRow, observeJoinRow, observeDriverRow, observeRunRow,
        compiledCodeRow, admitPlanRow, admitDiscoverRow, admitEntryRow, admitJsonRow,
        admitEffectsRow, workflowEffectsRow, judgeKernelStepRow, judgeProfileRow, projectSelectRow,
        librarySourceRow, libraryTreeRow, libraryPlanRow, libraryBatchRow, feedEntryRow,
        libraryHeadRow, libraryStartRow, libraryPinRow, libraryHeadSelectRow, libraryToolchainRow,
        protocolTypesRow, wireArgsRow, wireResultRow, wireNativeRow, wireNativeByteArrayRow,
        wireNativeTextRow, wireNativeUtf16Row, wireNativeNatRow, wireNativeIntRow,
        wireNativeOrderingRow, wireNativeVersionRow, wireAnswerRow, wirePlainAnswerRow,
        wireOptionAnswerRow, wireResultServeRow, wireArgServeRow, oracleMergeRow, gitRunRow,
        librarySnapshotRow, projectReadRow, stepFrameRow, stepFrameOfRow, stepArgsRow,
        stepExecuteRow, stepPlanRow, spawnRow, limitsRow, runnerRow, cacheRow, headerRow,
        toolchainRow, snapshotRow, bundleCoreRow, phaseRunRow, oracleTargetRow, oracleIndexRow,
        oracleCoherenceRow, oracleEntryRow, oracleSigRow, oracleProfileRowRow,
        oracleProfileCoherenceRow, oracleProfileEntryRow, oracleModelsRow, oracleModelRootsRow,
        oracleDispatchRow, oracleInterleaveRow, oracleCommandRow, oracleDriverRow, sampleDriverRow,
        oracleEffectsRow, runDirRow, toolsRow, manifestTreeRow, libraryLimitsRow, versionTypeRow,
        checkPlanRow, lockPlanRow, statusPlanRow, initPlanRow, fetchPlanRow, outdatedPlanRow,
        outdatedRowRow, classifyRow, transportPathRow, transportOriginRow, transportDescriptorRow,
        transportSelectionRow, transportFilesRow, transportSourceRow, transportedRow, diffPlanRow,
        upgradePlanRow, jsonWritesRow, trustJsonRow, listPlanRow, showPlanRow, briefPlanRow,
        profileCheckPlanRow, sampleReadRow, sampleEmitRow, sampleOneArgRow, samplePairArgsRow,
        adapterReplyRow, adapterInputsRow, differentialRow, workflowFilesRow, entryAbiRow,
        fileKindRow, profileTypesRow, profileRecordRow, profileRequestRow, profileTableRow,
        profileGrammarRow, profileDetailRow, profileWalkRow, profileBodyRow, profileHeaderRow,
        profileConcludeRow, profileJudgeRow, parseExecuteRow, parsePlanRow, profileStepRow,
        clibNamesRow, qualifyRow, buildRecordRow, clibPinRow, clibRecipeRow, clibNativeRow,
        clibShimRow, clibBuildRow, deliverRow, buildLibPlanRow, buildWasmPlanRow, wasmNamesRow,
        wasmRecordRow, wasmTextRow, sliceRow, sliceRequestRow, wasmModuleRow, wasmRecipeRow,
        wasmDriverRow, wasmEmitRow, wasmRuntimeRow, wasmValueRow, wasmDigitsRow, wasmPowersRow,
        wasmSignsRow, wasmLoaderRow, scanTextRow, scanTomlRow, scanRegexRow, scanYamlRow,
        scanModelRow, scanGraphRow, scanSriRow, scanClassifyRow, scanCandsRow, scanRowsRow,
        scanBudgetRow, scanLayoutRow, scanCargoRow, scanUvRow, scanLakeRow, scanNpmRow, scanPnpmRow,
        scanTrieRow, scanPlanRow, growTextRow, growStateRow, growRankingRow, growConfigRow,
        growBudgetRow, growMoveRow, growSelectRow, growAdmissionRow, growAdmissionTextRow,
        growClassifyRow, growDeltaReadRow, growDeltaRow, growCliRow, growQueueAddRow,
        growQueueRemoveRow, growQueueListRow, growRankRow, growNextRow, growBaseRow,
        growRegistryRow, growRepoRow, growSourceRow, growStartRow, growInputRow, growFinishRow,
        growDropRow, growAdmitPlanRow, growRefsRow, growStatusRow, growRootRow, growCommitRow,
        growEmitRow, growExecuteRow, growHttpRow]
    residue := residue
    extraRoots :=
      [{  main := ``FvdepIO.Step.main
          interpreter := ``FvdepIO.Step.execute
          plan := ``FvdepIO.Step.plan },
        { main := ``FvdepIO.Parse.main
          interpreter := ``FvdepIO.Parse.execute
          plan := ``FvdepIO.Parse.plan },
        { main := ``FvdepIO.Grow.main
          interpreter := ``FvdepIO.Grow.execute
          plan := ``FvdepCore.Grow.Cli.plan }]
    steps :=
      [{  driver := ``FvdepCore.Oracle.Driver.driverText
          embedded := ``FvdepCore.Oracle.Driver.embedded
          call := ``FvdepCore.Oracle.Driver.call
          classes :=
            [``FvdepCore.Oracle.Wire.Native, ``FvdepCore.Oracle.Wire.Answer,
              ``FvdepCore.Oracle.Wire.Serve] },
        { driver := ``FvdepCore.Oracle.Driver.sampleText
          embedded := ``FvdepCore.Oracle.Driver.sampleEmbedded
          call := ``FvdepCore.Oracle.Driver.sampleCall
          classes :=
            [``FvdepCore.Oracle.Wire.Native, ``FvdepCore.Oracle.Wire.Answer,
              ``FvdepCore.Oracle.Wire.Serve, ``FvdepCore.Oracle.Sample.Args] },
        { driver := ``FvdepIO.Admit.Driver.driverText
          embedded := ``FvdepIO.Admit.Driver.embedded
          call := ``FvdepIO.Admit.Driver.call
          classes := [] },
        { driver := ``FvdepCore.Wasm.Driver.driverText
          embedded := ``FvdepCore.Wasm.Driver.embedded
          call := ``FvdepCore.Wasm.Driver.call
          classes := [] }]
    compiled := [{ text := ``FvdepCore.Wasm.Runtime.digits, module := `FvdepCore.Wasm.Number }] }

end FvdepLedger.Rows

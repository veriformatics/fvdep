import Tests.AdapterT
import Tests.AdmitIO
import Tests.AxiomWalkT
import Tests.BriefT
import Tests.Budget
import Tests.BuildLibT
import Tests.CLibT
import Tests.Cache
import Tests.DiffCmdT
import Tests.DiffT
import Tests.GrowCliT
import Tests.GrowCodecT
import Tests.GrowIOT
import Tests.GrowJudgingT
import Tests.History
import Tests.Index
import Tests.InitT
import Tests.Json
import Tests.JsonDocT
import Tests.LibraryR
import Tests.Manifest
import Tests.ObserveDriverT
import Tests.ObserveT
import Tests.OracleProfileT
import Tests.PhaseD
import Tests.PhaseIO
import Tests.ProfileAlgT
import Tests.ProfileC
import Tests.ProfileIndex
import Tests.ProfileR
import Tests.Sandbox
import Tests.ScanCargoT
import Tests.ScanCmdT
import Tests.ScanLakeT
import Tests.ScanModelT
import Tests.ScanNpmT
import Tests.ScanPnpmT
import Tests.ScanTomlT
import Tests.ScanUvT
import Tests.ScanYamlT
import Tests.Sha512T
import Tests.SnapshotT
import Tests.Spawn
import Tests.Step
import Tests.Sys
import Tests.TransportStageT
import Tests.UpgradeT
import Tests.WasmBuild
import Tests.WasmLoader
import Tests.WasmPlan
import Tests.WireT

/-! `lake test` driver (contract U1 K3): PASS/FAIL per case, the slowest case, exit = failures.
Generated cases use a fixed seed (printed; `FVDEP_TEST_SEED` overrides it for exploration), so a
red reruns from committed state. -/

open FvdepCore.Cli

/-- One case: name, verdict, wall-clock (ms). -/
structure Result where
  name : String
  ok : Bool
  ms : Nat

def check (name : String) (ok : Unit → Bool) : IO Result := do
  let t0 ← IO.monoMsNow
  let held := ok ()
  let t1 ← IO.monoMsNow
  IO.println s!"{if held then "PASS" else "FAIL"} {name}"
  return ⟨name, held, t1 - t0⟩

/-- An exception = FAIL (its message on stderr), never an aborted run. -/
def checkIO (name : String) (ok : IO Bool) : IO Result := do
  let t0 ← IO.monoMsNow
  let held ←
    try
      ok
    catch e =>
      IO.eprintln s!"{name}: {e}"
      pure false
  let t1 ← IO.monoMsNow
  IO.println s!"{if held then "PASS" else "FAIL"} {name}"
  return ⟨name, held, t1 - t0⟩

/-- Tokens near the grammar's edges: real names, case + spacing variants, options, empties. -/
def tokens : Array String :=
  #["help", "--help", "--version", "-h", "-v", "version", "check", "--json", "", " ", "HELP",
    "help ", "--", "-", "fvdep", "--version=1", "--Help", "x", "oracle"]

/-- `count` argument lists of 0–3 tokens from `seed`. -/
def argLists (seed : UInt64) (count : Nat) : List (List String) :=
  Id.run do
    let mut s := seed
    let mut out := []
    for _ in [0:count] do
      let (r, s') := splitmix s
      s := s'
      let mut args := []
      for _ in [0:(r % 4).toNat] do
        let (t, s'') := splitmix s
        s := s''
        args := tokens[(t % tokens.size.toUInt64).toNat]! :: args
      out := args :: out
    return out

/-- The contract's outcome for `args` (K2 + `docs/interface.md` §1: a command's own usage for its
lines, U5b O1 + U8 C1), stated as a table. -/
def expected (args : List String) : Outcome :=
  if args == ["--version"] then ⟨s!"fvdep {Fvdep.version}\n", "", 0⟩
  else
    if [["--help"], ["help"], ["help", "help"], ["help", "--help"]].contains args then
      ⟨usage, "", 0⟩
    else
      if [["oracle", "--help"], ["help", "oracle"]].contains args then
        ⟨FvdepCore.Oracle.Command.usage, "", 0⟩
      else
        if [["check", "--help"], ["help", "check"]].contains args then
          ⟨FvdepCore.Workflow.Check.usage, "", 0⟩
        else
          if args.head? == some "oracle" then ⟨"", FvdepCore.Oracle.Command.usage, 2⟩
          else
            if args.head? == some "check" then ⟨"", FvdepCore.Workflow.Check.usage, 2⟩
            else ⟨"", usage, 2⟩

def main : IO UInt32 := do
  let seed : UInt64 ←
    do
      match (← IO.getEnv "FVDEP_TEST_SEED").bind String.toNat? with
      | some n =>
        pure n.toUInt64
      | none =>
        pure 0x5EEDF0DE00000001
  IO.println s!"seed {seed}"
  -- `FVDEP_TEST_ONLY=<text>` = the cases whose name holds it (the cli checks above always run).
  let only := (← IO.getEnv "FVDEP_TEST_ONLY").getD ""
  let keep (name : String) : Bool := only.isEmpty || (name.splitOn only).length > 1
  let generated := argLists seed 2000
  let results ←
    ([check "cli: --version prints exactly \"fvdep <version>\" + LF on stdout, rc 0" fun _ =>
                run ["--version"] == ⟨s!"fvdep {Fvdep.version}\n", "", 0⟩,
              check "cli: help + --help print usage on stdout, rc 0" fun _ =>
                run ["help"] == ⟨usage, "", 0⟩ && run ["--help"] == ⟨usage, "", 0⟩,
              check "cli: help <command> + <command> --help print usage on stdout, rc 0" fun _ =>
                run ["help", "help"] == ⟨usage, "", 0⟩ && run ["help", "--help"] == ⟨usage, "", 0⟩,
              check "cli: no argument → usage on stderr, rc 2" fun _ => run [] == ⟨"", usage, 2⟩,
              check "cli: unknown command, unknown option, extra argument → usage on stderr, rc 2"
                fun _ =>
                run ["frobnicate"] == ⟨"", usage, 2⟩ && run ["--frobnicate"] == ⟨"", usage, 2⟩ &&
                  run ["--version", "extra"] == ⟨"", usage, 2⟩ &&
                  run ["help", "help", "x"] == ⟨"", usage, 2⟩,
              check "cli: usage starts with the usage line + names every command and option"
                fun _ =>
                usage.startsWith "Usage: fvdep <command>" &&
                  ["help [<command>]", "--help", "--version", "  check ", "  lock ", "  status ",
                        "  init ", "  list ", "  show ", "  brief ", "  build-lib "].all
                    fun s => (usage.splitOn s).length > 1,
              check s!"cli: {generated.length} generated argument lists match the contract table"
                fun _ => generated.all fun args => run args == expected args,
              check "cli: generated lists reach every outcome class" fun _ =>
                [0, 2].all fun rc => generated.any fun args => (run args).exit == rc,
              check "cli: a leading --project routes oracle; two --project options = none (U8 A3)"
                fun _ =>
                (FvdepCore.Cli.oracleArgs ["--project", "p", "oracle", "base64.encode@1.0.0"]).map
                      (·.2) ==
                    some (some "p") &&
                  (FvdepCore.Cli.oracleArgs
                      ["--project", "p", "oracle", "base64.encode@1.0.0", "--project",
                        "q"]).isNone &&
                  (FvdepCore.Cli.oracleArgs ["--project", "p", "oracle", "--project"]).isNone &&
                  run ["--project", "p", "oracle", "--help"] ==
                    ⟨FvdepCore.Oracle.Command.usage, "", 0⟩ &&
                  run ["--project", "p", "oracle"] == ⟨"", FvdepCore.Oracle.Command.usage, 2⟩,
              check "cli: check's grammar (U8 C1 + A3): ids, --json once, one --project" fun _ =>
                let p := FvdepCore.Cli.checkArgs
                (p ["check"]).map (·.ids.length) == some 0 &&
                  (p ["check", "base64.encode", "semver.parse"]).map (·.ids.length) == some 2 &&
                  (p ["check", "base64.encode", "--project", "d"]).map (·.project) ==
                    some (some "d") &&
                  (p ["--project", "d", "check", "base64.encode"]).map (·.project) ==
                    some (some "d") &&
                  (p ["check", "--json"]).map (·.json) == some true &&
                  (p ["--project", "d", "check", "--project", "e"]).isNone &&
                  (p ["check", "--project", "d", "--project", "e"]).isNone &&
                  (p ["check", "--project"]).isNone &&
                  (p ["check", "--json", "--json"]).isNone &&
                  (p ["check", "--frobnicate"]).isNone &&
                  (p ["check", "Not-An-Id"]).isNone &&
                  (p ["checks"]).isNone,
              check
                "cli: every well-formed check line routes (--json too); help + usage (U8 C1, J1)"
                fun _ =>
                (FvdepCore.Cli.checkArgs ["check", "--json"]).isSome &&
                  (FvdepCore.Cli.checkArgs ["check", "base64.encode"]).isSome &&
                  run ["check", "--help"] == ⟨FvdepCore.Workflow.Check.usage, "", 0⟩ &&
                  run ["help", "check"] == ⟨FvdepCore.Workflow.Check.usage, "", 0⟩ &&
                  run ["--project", "p", "check", "--help"] ==
                    ⟨FvdepCore.Workflow.Check.usage, "", 0⟩ &&
                  run ["--project", "p", "check", "x", "--help"] ==
                    ⟨"", FvdepCore.Workflow.Check.usage, 2⟩] ++
            (Core.cases ++ Json.cases ++ Doc.cases ++ Index.cases ++ Registry.cases ++
                  Budget.cases ++
                  ObserveT.cases ++
                  AdmitT.cases ++
                  Rules.cases ++
                  ProfileRules.cases ++
                  Statuses.cases ++
                  Assemble.cases ++
                  ProfileIndex.cases ++
                  History.cases ++
                  Hash.cases ++
                  Sha512T.cases ++
                  Manifest.cases ++
                  Sandbox.cases ++
                  Step.cases ++
                  Cache.cases ++
                  Snapshot.cases ++
                  PhaseD.cases ++
                  ExportR.cases ++
                  JudgeX.cases ++
                  JudgeX.sCases ++
                  JudgeX.gCases ++
                  JudgeX.kCases ++
                  LibraryT.cases seed ++
                  LibraryR.cases seed ++
                  WireT.cases seed ++
                  OracleT.cases ++
                  CheckT.cases ++
                  StatusT.cases ++
                  InitT.cases ++
                  ListT.cases ++
                  ShowT.cases ++
                  ProfileReportT.cases ++
                  OracleProfileT.cases ++
                  ProfileCheckT.cases ++
                  BriefT.cases ++
                  AdapterT.cases ++
                  DiffT.cases ++
                  ProfileR.cases ++
                  ProfileC.cases ++
                  CLibT.cases ++
                  WasmT.cases ++
                  WasmBuildT.cases ++
                  WasmLoaderT.cases ++
                  WasmPlanT.cases ++
                  BuildLibT.cases ++
                  ProfileAlgT.cases ++
                  LifecycleT.cases ++
                  RecordT.cases ++
                  FetchT.cases ++
                  SnapshotT.cases ++
                  OutdatedT.cases ++
                  UpgradeT.cases ++
                  DiffCmdT.cases ++
                  TransportT.cases ++
                  TransportStageT.cases ++
                  ScanTomlT.cases ++
                  ScanYamlT.cases ++
                  ScanModelT.cases ++
                  ScanCargoT.cases ++
                  ScanUvT.cases ++
                  GrowCodecT.cases ++
                  GrowSchedT.cases ++
                  GrowAdmitT.cases ++
                  GrowDeltaT.cases ++
                  GrowCliT.cases ++
                  GrowQueueT.cases ++
                  GrowRankT.cases ++
                  GrowNextT.cases ++
                  GrowStatusT.cases ++
                  GrowStartT.cases ++
                  GrowInputT.cases ++
                  GrowFinishT.cases ++
                  GrowJudgingT.cases ++
                  GrowJudgingT.judgedCases ++
                  JsonDocT.cases ++
                  ScanLakeT.cases ++
                  ScanNpmT.cases ++
                  ScanPnpmT.cases ++
                  ScanCmdT.cases).filterMap
              fun c => if keep c.1 then some (check c.1 c.2) else none).mapM
        id
  let ioResults ←
    (Manifest.ioCases ++ Sys.ioCases ++ Spawn.ioCases ++ Step.ioCases ++ Cache.ioCases ++
              Snapshot.ioCases ++
              Sha512T.ioCases ++
              PhaseIO.ioCases ++
              AdmitIO.ioCases ++
              LibraryT.ioCases ++
              LibraryR.ioCases ++
              OracleT.ioCases ++
              ProfileCheckT.ioCases ++
              CheckT.ioCases ++
              LockT.ioCases ++
              StatusT.ioCases ++
              SnapshotT.ioCases ++
              OutdatedT.ioCases ++
              UpgradeT.ioCases ++
              ListT.ioCases ++
              DiffT.ioCases ++
              GrowIOT.ioCases ++
              GrowIOT.startIoCases ++
              ObserveDriverT.ioCases ++
              WasmBuildT.ioCases ++
              WasmLoaderT.ioCases ++
              Rules.ioCases ++
              AxiomWalkT.ioCases ++
              JudgeX.ioCases ++
              ProfileC.ioCases ++
              ProfileRules.ioCases ++
              CLibT.ioCases).filter
          (fun c => keep c.1) |>.mapM
        fun c => checkIO c.1 c.2
  let results := results ++ ioResults
  let slowest := results.foldl (fun a r => if r.ms > a.ms then r else a) ⟨"none", true, 0⟩
  let failed := (results.filter (!·.ok)).length
  IO.println s!"slowest: {slowest.name} ({slowest.ms} ms)"
  IO.println s!"tests: {results.length - failed} passed, {failed} failed"
  return failed.toUInt32

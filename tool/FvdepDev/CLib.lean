import FvdepCore.CLib
import FvdepCore.Json.Decode
import FvdepCore.Json.Print
import FvdepCore.Oracle.Resolve
import FvdepCore.Workflow.BuildLib
import FvdepIO.CLib
import FvdepIO.Phase
import FvdepIO.Run
import FvdepIO.Tools

/-! `fvdep-dev clib` (contract `docs/contracts/U9-clib.md` N): `qualify --impl <constant>
<c file>…` = Q's reader alone over phase-1 C files, each file's module = its path below the working
directory (`A/B.c` = `A.B`, the phase-1 IR layout): stdout = the bound symbol, its form + the
initializer (exit 0), or Q5's line (exit 2). `helper [--test] [--id <id>] <dir>` = the shared
helper alone through the C step (`--test`: N's test-only controls) into `<dir>`; `build` = the
C step over a directory of closure C (U9-D1's seam); `recipe` = the commands `build` would run,
one JSON array per line (P2's qualification: `tools/clib-native.sh`); `plan <project> <id> --answers
<file>` = the shipped `build-lib` plan + interpreter with one effect's observation scripted (N: the
file = one JSON object `{"effect": …, "answer": …}`; `fingerprint` {actual} = T1's fingerprint,
`native-pins` {path, observed} = that pin's observation (null = absent), `stage-c` {path, observed}
= that frozen `.c` file's recorded SHA-256, `compile-c` = the C step's observation in place of the
step ({exit, stderr} | {exit, paths} | {frame: "invalid"} | {timed_out: true} | {started: false}),
`qualify` {files: {path: text}} = the implementation's frozen `.c` files). -/

namespace FvdepDev.CLib

open FvdepCore.CLib FvdepCore.CLib.Recipe

/-- The module a phase-1 C file holds: its path relative to the working directory, `.c` dropped,
each `/` a name separator (the phase-1 IR layout); none for another path. -/
def moduleOf (p : String) : Option Lean.Name :=
  (cModule p).map fun cs => cs.foldl Lean.Name.str .anonymous

def formWord : Form → String
  | .direct => "direct"
  | .boxed => "boxed"

def usage : String :=
  "Usage: fvdep-dev clib qualify --impl <constant> <c file>...\n" ++
    "       fvdep-dev clib helper [--test] [--id <id>] <dir>\n" ++
    "       fvdep-dev clib build --impl <constant> --abi <constant> --id <id> --out <dir> " ++
    "[--deadline <s>] <c root>\n" ++
    "       fvdep-dev clib recipe --impl <constant> --abi <constant> --id <id> <c root>\n" ++
    "       fvdep-dev clib plan <project> <id> --answers <file>\n"

def qualifyFiles (impl : String) (paths : List String) : IO UInt32 := do
  let mut fs : Array (Lean.Name × ByteArray) := #[]
  for p in paths do
    let b ← IO.FS.readBinFile p
    match moduleOf p with
    | some m =>
      fs := fs.push (m, b)
    | none =>
      IO.eprintln s!"fvdep-dev: {p} is no module path (<A>/<B>.c below the working directory)"
      return 2
  match qualify (FvdepCore.Oracle.nameOf impl) fs.toList with
  | .ok b =>
    IO.println s!"{b.symbol} {formWord b.form} {b.init}"
    return 0
  | .error w =>
    IO.println s!"the compiled implementation {impl} has no form fvdep can bind: {w}"
    return 2

def fail (line : String) : IO UInt32 := do
  IO.eprintln line
  return 2

def faultLine : Fault → String
  | .toolchain d => s!"infra toolchain: {d}"
  | .failed d => s!"infra internal: the C build step failed\n  detail: {d}"
  | .internal d => s!"infra internal: {d}"
  | .infra c d => s!"infra {FvdepIO.Cache.infraText c}: {d}"

/-- T1 + P1 + P2 for a C step: bwrap, the toolchain, the helper copy, the fingerprint =
`verification`'s, the native pins observed afresh, the closed view → `k`; each failure = its `infra`
line, exit 2. -/
def withView (k : FvdepIO.Cache.Env → System.FilePath → IO UInt32) : IO UInt32 := do
  let some r ← FvdepIO.Tools.cacheRoot | fail "infra io: no cache directory"
  let bwrap ←
    match ← FvdepIO.Tools.preflightBwrap with
    | .ok b =>
      pure b
    | .error why =>
      return ← fail s!"infra tool_missing: {why}"
  let run ← FvdepIO.Phase.runDir r
  try
    let (sys, fp) ←
      match ← FvdepIO.Tools.tools r run with
      | .ok x =>
        pure x
      | .error why =>
        return ← fail s!"infra tool_missing: {why}"
    if let some why := fingerprintStop FvdepCore.Judge.verification fp then
      return ← fail s!"infra toolchain: {why}"
    if let some p := nativeStop Native.manifest (← FvdepIO.CLib.observe sys Native.manifest) then
      return ← fail s!"infra toolchain: {p} differs from the pinned toolchain file"
    let e ← FvdepIO.Tools.env r run {} bwrap sys (run / "step") fp
    match ← FvdepIO.CLib.resolve e sys Native.manifest with
    | .error f =>
      fail (faultLine f)
    | .ok view =>
      k e view
  finally
    if ← run.pathExists then
      IO.FS.removeDirAll run

/-- Writes the framed libraries into `dir` + prints `<file> <sha256>` per file. -/
def emit (dir : System.FilePath) (files : List (String × ByteArray)) : IO UInt32 := do
  IO.FS.createDirAll dir
  for (name, bytes) in files.mergeSort fun a b => decide (a.1 ≤ b.1) do
    IO.FS.writeBinFile (dir / name) bytes
    IO.println s!"{name} {FvdepIO.Hash.sha256Hex bytes}"
  return 0

def helper (test : Bool) (id dir : String) : IO UInt32 :=
  withView fun e view => do
    match ← FvdepIO.CLib.build e view [] (helperCommands id test) [helperFile] { deadline } with
    | .error f =>
      fail (faultLine f)
    | .ok files =>
      emit dir files

/-- A directory of closure C: every `.c` below `root` with its module (the phase-1 layout). -/
partial def cFiles (root : System.FilePath) (rel : String := "") :
    IO (List (Lean.Name × ByteArray)) := do
  let mut acc := []
  for d in ← (if rel.isEmpty then root else root / rel).readDir do
    let r := if rel.isEmpty then d.fileName else rel ++ "/" ++ d.fileName
    if (← d.path.symlinkMetadata).type == .dir then
      acc := acc ++ (← cFiles root r)
    else
      if let some m := moduleOf r then
        acc := acc ++ [(m, ← IO.FS.readBinFile d.path)]
  return acc

/-- Q + Q4 over a closure directory: the module id, the binding, the result class, the files. -/
def plan (impl abi id root : String) :
    IO
      (Except String
        (FvdepCore.Ids.ModuleId × Binding × ResultClass × List (String × ByteArray))) :=
  do
  let some mid := FvdepCore.Ids.ModuleId.parse id | return .error s!"{id} is no module id"
  let some cls := resultClass (FvdepCore.Oracle.nameOf abi)
    | return .error s!"build-lib has no C binding for the shape {abi}"
  let fs ← cFiles root
  match qualify (FvdepCore.Oracle.nameOf impl) fs with
  | .error w =>
    return .error s!"the compiled implementation {impl} has no form fvdep can bind: {w}"
  | .ok b =>
    return .ok (mid, b, cls, fs.map fun f => (f.1.toString, f.2))

def build (impl abi id out root : String) (secs : Nat) : IO UInt32 := do
  match ← plan impl abi id root with
  | .error why =>
    fail why
  | .ok (mid, b, cls, fs) =>
    IO.println s!"binding {b.symbol} {formWord b.form} {b.init}"
    withView fun e view => do
        let cmds := commands (fs.map (·.1)) mid b cls shimId
        match
          ←
            FvdepIO.CLib.build e view fs cmds [helperFile, libraryFile mid]
                { deadline := secs } with
        | .error f =>
          fail (faultLine f)
        | .ok files =>
          emit out files

def recipe (impl abi id root : String) : IO UInt32 := do
  match ← plan impl abi id root with
  | .error why =>
    fail why
  | .ok (mid, b, cls, fs) =>
    for c in commands (fs.map (·.1)) mid b cls shimId do
      IO.println (String.fromUTF8! (FvdepCore.Json.print (.arr (c.map .str))))
    return 0

/-- A JSON object's member. -/
def member (v : FvdepCore.Json.Value) (k : String) : Option FvdepCore.Json.Value :=
  match v with
  | .obj ms => ms.lookup k
  | _ => none

def strOf : Option FvdepCore.Json.Value → Option String
  | some (.str s) => some s
  | _ => none

/-- N's `compile-c` answer as the step's observation (no step runs). -/
def compiled (a : FvdepCore.Json.Value) : FvdepCore.Workflow.Response :=
  let none' : FvdepCore.Phase.StepResult :=
    { outcome := .exited 0, frame := .missing, exhausted := false, diagnostic := "" }
  match member a "started", member a "timed_out", member a "frame", member a "exit" with
  | some (.bool false), _, _, _ =>
    .cbuild (.error ⟨.sandboxSetup, "the C build step did not start (scripted)"⟩)
  | _, some (.bool true), _, _ => .cbuild (.ok ⟨{ none' with outcome := .timedOut }, []⟩)
  | _, _, some (.str "invalid"), _ => .cbuild (.ok ⟨{ none' with frame := .invalid }, []⟩)
  | _, _, _, some (.int n) =>
    let first := (((strOf (member a "stderr")).getD "").splitOn "\n").find? (!·.isEmpty) |>.getD ""
    let paths :=
      match member a "paths" with
      | some (.arr ps) => ps.filterMap fun p => strOf (some p)
      | _ => []
    .cbuild
      (.ok ⟨{
            outcome := .exited n.toNat
            frame := .ok (.exited n.toNat) true
            exhausted := false
            diagnostic := first }, paths.map fun p => (p, .empty)⟩)
  | _, _, _, _ => .cbuild (.error ⟨.io, "the scripted compile-c answer has no known form"⟩)

/-- N: the hook replacing one effect's observation (`effect` + its `answer`) over a real run. -/
def hookOf (effect : String) (a : FvdepCore.Json.Value) :
    Except String
      (FvdepCore.Workflow.Eff → IO FvdepCore.Workflow.Response → IO FvdepCore.Workflow.Response) :=
  let sha := FvdepIO.Hash.sha256Hex
  match effect with
  | "fingerprint" =>
    match strOf (member a "actual") with
    | some fp =>
      .ok fun e act =>
        match e with
        | .tools _ => do
          match ← act with
          | .tools (.ok _) =>
            return .tools (.ok fp)
          | r =>
            return r
        | _ => act
    | none => .error "fingerprint: no actual"
  | "native-pins" =>
    match strOf (member a "path") with
    | some p =>
      match FvdepCore.CLib.Native.manifest.findIdx? (·.path == p) with
      | some i =>
        let o := strOf (member a "observed")
        .ok fun e act =>
          match e with
          | .natives => do
            match ← act with
            | .natives (.ok (root, obs)) =>
              return .natives (.ok (root, obs.set i o))
            | r =>
              return r
          | _ => act
      | none => .error s!"native-pins: {p} is no pin"
    | none => .error "native-pins: no path"
  | "stage-c" =>
    match strOf (member a "path"), strOf (member a "observed") with
    | some p, some d =>
      let edit (fs : List FvdepCore.Workflow.CFile) : List FvdepCore.Workflow.CFile :=
        fs.map fun f =>
          if f.record.path == p then { f with record := { f.record with sha256 := d } } else f
      .ok fun e act =>
        match e with
        | .phase1 .. => do
          match ← act with
          | .phase1 (.ok out) =>
            return .phase1
                (.ok
                  { out with
                    impl := edit out.impl, library := edit out.library })
          | r =>
            return r
        | _ => act
    | _, _ => .error "stage-c: no path or observed digest"
  | "compile-c" =>
    .ok fun e act =>
      match e with
      | .cbuild .. => pure (compiled a)
      | _ => act
  | "qualify" =>
    match member a "files" with
    | some (.obj fs) =>
      let files : List FvdepCore.Workflow.CFile :=
        fs.filterMap fun (p, t) =>
          (strOf (some t)).map fun x =>
            let b := x.toUTF8
            ⟨{ path := p, size := b.size, sha256 := sha b }, b⟩
      .ok fun e act =>
        match e with
        | .phase1 .. => do
          match ← act with
          | .phase1 (.ok out) =>
            return .phase1 (.ok { out with impl := files })
          | r =>
            return r
        | _ => act
    | _ => .error "qualify: no files"
  | x => .error s!"{x} is no scripted effect"

/-- `plan <project> <id> --answers <file>`: the shipped plan + interpreter, one answer scripted. -/
def scripted (project id answers : String) : IO UInt32 := do
  let some mid := FvdepCore.Ids.ModuleId.parse id | fail s!"fvdep-dev: {id} is no module id"
  let bytes ← IO.FS.readBinFile answers
  let doc ←
    match FvdepCore.Json.decode bytes with
    | .ok v =>
      pure v
    | .error _ =>
      -- one object + LF: the codec reads one value without the line end
      match FvdepCore.Json.decode (bytes.extract 0 (bytes.size - 1)) with
      | .ok v =>
        pure v
      | .error _ =>
        return ← fail "fvdep-dev: the answers file is no JSON object"
  let some effect := strOf (member doc "effect") | fail "fvdep-dev: the answers name no effect"
  let some answer := member doc "answer" | fail "fvdep-dev: the answers hold no answer"
  match hookOf effect answer with
  | .error why =>
    fail s!"fvdep-dev: {why}"
  | .ok hook =>
    FvdepIO.executeWith none
        (FvdepCore.Workflow.BuildLib.plan FvdepIO.Hash.sha256Hex {}
          { id := mid
            project := some project })
        (some hook)

def run : List String → IO UInt32
  | "qualify" :: "--impl" :: impl :: p :: ps => qualifyFiles impl (p :: ps)
  | ["helper", dir] => helper false shimId dir
  | ["helper", "--test", dir] => helper true shimId dir
  | ["helper", "--test", "--id", id, dir] => helper true id dir
  | ["helper", "--id", id, dir] => helper false id dir
  | ["build", "--impl", impl, "--abi", abi, "--id", id, "--out", out, root] =>
    build impl abi id out root deadline
  | ["build", "--impl", impl, "--abi", abi, "--id", id, "--out", out, "--deadline", s, root] =>
    match s.toNat? with
    | some n => if 0 < n then build impl abi id out root n else fail usage
    | none => fail usage
  | ["recipe", "--impl", impl, "--abi", abi, "--id", id, root] => recipe impl abi id root
  | ["plan", project, id, "--answers", file] => scripted project id file
  | _ => do
    IO.eprint usage
    return 2

end FvdepDev.CLib

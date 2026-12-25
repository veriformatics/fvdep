import FvdepCore.Workflow.Check
import FvdepCore.Workflow.Differential
import FvdepIO.Admit
import FvdepIO.CLib
import FvdepIO.Oracle
import FvdepIO.Sha256
import FvdepIO.Sys
import Std.Time.DateTime.Timestamp

/-! `fvdep check`'s workflow effects (contract `docs/contracts/U8-workflow.md` C2–C6 + W1; residue
`workflow-io`): each effect → its raw observation; the plan decides. The command's run directory,
T1's tools + K5's memo = admission's state (`FvdepIO.Admit.State`, the same IO: `destOf`,
`toolsWith`, `barrierIn`, `kernelsAt`); each module's effects use its own namespace `<run>/m<i>/`
(C6: the barrier's batch, the view, the registry export, the phases' `consumer/`, `phase1/`,
`phase2/`, `exports/`, the kernels' staging). An exception inside an effect = that effect's own
failure (contract O2: an output write alone ends a command as an output failure). -/

namespace FvdepIO.Workflow

open FvdepCore.Workflow

/-- The command's state beside admission's: each module's last discovery (its view builds what its
coherence check hashed). -/
structure State where
  discovered : List (Nat × String × List String × Array FvdepIO.Cache.Source) := []
  /-- K1: the project directory whose writer lock the run holds (W1: `replace` writes there). -/
  guarded : Option FvdepIO.Sys.Path := none
  /-- U9 O2: the output directory whose lock the run holds (`outRemove` + `outPut` write there). -/
  outGuarded : Option FvdepIO.Sys.Path := none
  /-- U11 L5: the library store whose lock the run holds + the lock file's handle (`recordPut`
  writes there; released by `storeUnlock`, else at the run's end). -/
  storeHeld : Option (String × IO.FS.Handle) := none
  /-- A dev seam's hook around each workflow effect's IO (`fvdep-dev clib plan --answers`: U9 N's
  scripted answers); `none` = the IO alone. -/
  hook : Option (Eff → IO Response → IO Response) := none

/-- An exception's text, §1-escaped. -/
def errText (e : IO.Error) : String := FvdepCore.Doc.escapeControls (toString e)

def unprepared : String := "the tools were not prepared"

/-- Module `i`'s run namespace (`<run>/m<i>`), created. -/
def modDir (as : IO.Ref Admit.State) (i : Nat) : IO (Option System.FilePath) := do
  let some run := (← as.get).run | return none
  let d := run.dir / s!"m{i}"
  IO.FS.createDirAll d
  return some d

/-- C2: S1's one capture of `mods` under `dir` (a link, special, oversized or missing file = its
reason). -/
def capture (dir : String) (mods : List String) : IO Response := do
  match ← FvdepIO.Snapshot.read dir mods [] with
  | .ok s =>
    return .capture (.ok s.impl)
  | .error d =>
    return .capture (.error d)

/-- C3: K2's discovery of the modules `roots` reach in `tree`, kept for module `i`'s view. -/
def closure (ws : IO.Ref State) (i : Nat) (tree : String) (roots : List String) : IO Response := do
  match ← FvdepIO.Cache.discover tree roots with
  | .ok srcs =>
    ws.modify fun x =>
        { x with discovered := (i, tree, roots, srcs) :: x.discovered.filter (·.1 != i) }
    return .closure
        (.ok
          (srcs.toList.map fun s =>
            { module := s.module
              bytes := s.bytes
              imports := s.header.imports.map (·.module) }))
  | .error f =>
    return .closure (.error f.detail)

/-- C5: the closure of `roots` built from module `i`'s kept discovery (a fresh one when none
matches) + one view at `<run>/m<i>/view`; its handle = its path. -/
def view (ws : IO.Ref State) (as : IO.Ref Admit.State) (i : Nat) (tree : String)
    (roots : List String) : IO Response := do
  let some env := (← as.get).env | return .view (.error ⟨.io, unprepared⟩)
  let some dir ← modDir as i | return .view (.error ⟨.io, unprepared⟩)
  let built ←
    match (← ws.get).discovered.lookup i with
    | some (t, rs, srcs) =>
      if t == tree && rs == roots then
        FvdepIO.Cache.buildFrom env srcs roots
      else
        FvdepIO.Cache.build env tree roots
    | none =>
      FvdepIO.Cache.build env tree roots
  match built with
  | .error f =>
    return .view (.error ⟨f.code, f.detail⟩)
  | .ok es =>
    match ← FvdepIO.Cache.view env (dir / "view") (es.map fun x => (x.key, x.manifest)) with
    | .ok () =>
      return .view (.ok (dir / "view").toString)
    | .error f =>
      return .view (.error ⟨f.code, f.detail⟩)

/-- C5 (E3): `leanexport imports -- roots` over module `i`'s view (U5's export cap). -/
def leanexport (as : IO.Ref Admit.State) (i : Nat) (view : String) (imports roots : List String) :
    IO Response := do
  let some env := (← as.get).env | return .leanexport (.error ⟨.io, unprepared⟩)
  let some dir ← modDir as i | return .leanexport (.error ⟨.io, unprepared⟩)
  let src := dir / "export-src"
  FvdepIO.Phase.exportSrc src roots
  let (pre, cmd, extra, fam, _) :=
    FvdepIO.Phase.stepCommand
      (FvdepCore.Build.consumer FvdepIO.Toolchain.release env.recipe.fingerprint) .exportStep
      imports roots false
  return .leanexport
      (← FvdepIO.Oracle.step env dir src view {} pre cmd extra fam "export.ndjson" "the export")

/-- C4: U6's parse step over module `i`'s frozen implementation files (its batch staged at
`<run>/m<i>/profile-src`). -/
def barrier (as : IO.Ref Admit.State) (i : Nat) (request : ByteArray)
    (files : List (String × ByteArray)) : IO Response := do
  let some dir ← modDir as i | return .barrier (.error (.io, unprepared))
  return .barrier (← FvdepIO.Admit.barrierIn as (some (dir / "profile-src")) request files)

/-- At most U5's export cap of the frozen export at `path` (absent or past the cap = `none`: the
plan's re-hash against the phase's digest decides). -/
def frozen (path : System.FilePath) (cap : Nat) : IO (Option ByteArray) := do
  match ← FvdepIO.Judge.readCapped path cap with
  | .ok b =>
    return some b
  | .error _ =>
    return none

/-- C6: U5's phases for module `i` (its `consumer/`, `phase1/`, `phase2/`, `exports/` under
`<run>/m<i>`; the pinned tree = the library; T3's default limits) + the frozen exports' bytes. -/
def phases (as : IO.Ref Admit.State) (i : Nat) (req : PhaseReq) : IO Response := do
  let s ← as.get
  let some env := s.env | return .phases (.error ⟨.io, unprepared⟩)
  let some dir ← modDir as i | return .phases (.error ⟨.io, unprepared⟩)
  let setup : FvdepIO.Phase.Setup :=
    { cache := { env with run := dir }
      recipe := FvdepCore.Build.consumer FvdepIO.Toolchain.release s.fp
      limits := {}
      library := req.tree }
  let rep ←
    FvdepIO.Phase.check setup
        { impl := req.impl
          proof := req.proof
          specModule := req.specModule
          spec := req.spec
          abi := req.abi
          roots1 := req.roots1
          roots2 := req.roots2
          trusted := req.trusted }
  let cap := setup.limits.exportCap
  return .phases
      (.ok
        ⟨rep.runs.map (·.obs), ← frozen (dir / "exports" / "e1.ndjson") cap,
          ← frozen (dir / "exports" / "e2.ndjson") cap⟩)

/-- C6 (K): the three kernels on module `i`'s e2 (staged at `<run>/m<i>/e2.ndjson`, their steps
under `<run>/m<i>/kernels`; K5's memo shared by the command). -/
def kernels (as : IO.Ref Admit.State) (i : Nat) (e2 : ByteArray) (digest : String) : IO Response :=
  do
  let some dir ← modDir as i | return .kernels (.error (.io, unprepared))
  return .kernels
      (←
        FvdepIO.Admit.kernelsAt (fun _ => pure ()) as (dir / "e2.ndjson") (dir / "kernels") e2
            digest)

/-- K1: the receipts' check time, UTC, read once. -/
def clock : IO Response := do
  let secs := (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val.toNat
  return .clock (FvdepCore.Library.utcText secs)

/-- K1 + U9 O2: the kind of a node at `<dir>/<name>` (a lock file) that is no regular file (`.ok
none` = absent — `lstat`'s ENOENT alone — or regular: the lock's open takes it, creating it); any
other `lstat` fault = `.error` (the guard's `fault`: an unobserved node is never taken for absent).
`lstat`: never followed, never opened — U3 F's `open` would take a FIFO, so the refusal precedes it
(a node swapped in between = the stable-directory premise). -/
def guardNode (dir name : String) : IO (Except String (Option FvdepCore.Phase.Kind)) := do
  try
    let m ← (System.FilePath.mk dir / name).symlinkMetadata
    match m.type with
    | .file =>
      return .ok none
    | .symlink =>
      return .ok (some .link)
    | .dir =>
      return .ok (some .directory)
    | .other =>
      return .ok (some (.other 0))
  catch e =>
    match e with
    | .noFileOrDirectory .. =>
      return .ok none
    | _ =>
      return .error (toString e)

/-- W1: `replace` = U3 F2 in the guarded project directory (none guarded = a refusal). -/
def replaceIn (ws : IO.Ref State) (f : FvdepCore.ProjectFile) (b : ByteArray) :
    IO FvdepCore.Response := do
  match (← ws.get).guarded, FvdepIO.Sys.Name.ofString? (FvdepCore.Status.fileName f) with
  | some d, some n =>
    return .replace ((← FvdepIO.Sys.replace d n b).mapError FvdepIO.Sys.SysError.reason)
  | _, _ =>
    return .replace (.error "no project directory is guarded")

/-- C10: the adapter frame's digest — argv + the named files' captured bytes (U3 H3
`fvdep/adapter/1`) — or the named-file refusal. -/
def frameOf (dir : String) (argv : List String) : IO (Except String String) := do
  match ← FvdepIO.Snapshot.namedFiles dir argv with
  | .error d =>
    return .error s!"the adapter's file {d}"
  | .ok named =>
    return .ok (FvdepIO.Hash.digest .adapter (FvdepCore.Hash.adapterEntries argv named))

/-- C10: the caller's `PATH` directories the adapter step binds — each `pathCandidate` entry whose
every component is a directory reached through no link (`lstat` per prefix), first occurrence. -/
def pathDirs (path : String) : IO (List String) := do
  let mut out : Array String := #[]
  for d in path.splitOn ":" do
    if Differential.pathCandidate d && !out.contains d then
      let mut ok := true
      let mut pre := ""
      for c in (d.splitOn "/").drop 1 do
        pre := pre ++ "/" ++ c
        match ← (System.FilePath.mk pre).symlinkMetadata.toBaseIO with
        | .ok m =>
          match m.type with
          | .dir =>
            pure ()
          | _ =>
            ok := false
        | .error _ =>
          ok := false
      if ok then
        out := out.push d
  return out.toList

/-- C10: how the adapter step ended, from the runner's observation — the deadline, the helper's
frame (its child's status; output past the frame's cap = the adapter's), or a fault of the step
itself = fvdep's infrastructure in U5's classes, as every step's (`stepVerdict`): bwrap refused to
start or reported twice = `sandboxSetup`, an invalid helper frame = `io`. -/
def endOf (obs : FvdepIO.Sandbox.Observation) : Except FvdepCore.Oracle.Cause AdapterEnd :=
  match obs.outcome, obs.frame with
  | .timedOut, _ => .ok .deadline
  | .setupFailed d, _ => .error ⟨.sandboxSetup, s!"the adapter step could not start: {d}"⟩
  | .protocol, _ => .error ⟨.sandboxSetup, "bwrap reported the adapter step's status twice"⟩
  | .exited _, .ok out =>
    match out.status.child with
    | .exited c => .ok (.exited c)
    | .signaled s => .ok (.signaled s)
    | .notStarted r => .ok (.notStarted r)
  | .exited _, .overflow => .ok .overflow
  | .exited _, .invalid => .error ⟨.io, "the step helper's frame of the adapter step is invalid"⟩

/-- C10: the adapter step for module `i` (residue `adapter-step`) — the frame captured (`frameOf`),
the request lines staged at `<run>/m<i>/adapter/requests`, one runner step (`adapterArgs`: the
project read-only at its real path + the working directory there, `/usr` + the usable `PATH`
directories read-only, `/tmp` + `/fvdep/work` tmpfs, no network; the helper runs `argv` on the
staged lines, its stdout framed), the named files re-read after it. A fault of the step itself =
fvdep's infrastructure (`endOf`; a refused spawn = `sandboxSetup`, as every step's); how the
adapter ended = the plan's (`Differential.pair`). -/
def adapter (as : IO.Ref Admit.State) (i : Nat) (dir : String) (argv : List String)
    (requests : ByteArray) : IO Response := do
  let some env := (← as.get).env | return .adapter (.error ⟨.io, unprepared⟩)
  let some mdir ← modDir as i | return .adapter (.error ⟨.io, unprepared⟩)
  match ← frameOf dir argv with
  | .error d =>
    return .adapter (.error ⟨.io, d⟩)
  | .ok before =>
    let project ← IO.FS.realPath dir
    if project.toString == "/" then
      return .adapter (.error ⟨.io, "the project directory is /: the adapter step cannot bind it"⟩)
    let stage := mdir / "adapter"
    IO.FS.createDirAll stage
    IO.FS.writeBinFile (stage / "requests") requests
    let staged ← IO.FS.realPath (stage / "requests")
    let spec : FvdepCore.Sandbox.AdapterSpec :=
      { project := project.toString
        pathDirs := ← pathDirs ((← IO.getEnv "PATH").getD "")
        requests := staged.toString
        step := env.helper.toString
        workBytes := Differential.limits.workBytes
        tmpBytes := Differential.limits.tmpBytes
        argv := Differential.helperArgs argv }
    match
      ←
        FvdepIO.Sandbox.runArgs env.bwrap (FvdepCore.Sandbox.adapterArgs spec)
            Differential.limits with
    | .error d =>
      return .adapter (.error ⟨.sandboxSetup, d⟩)
    | .ok obs =>
      match endOf obs with
      | .error k =>
        return .adapter (.error k)
      | .ok ended =>
        let replies :=
          match obs.frame with
          | .ok out => ((out.files.find? (·.1 == "replies")).map (·.2)).getD .empty
          | _ => .empty
        return .adapter
            (.ok
              ⟨before, (← frameOf dir argv).toOption, ended, replies,
                FvdepIO.Sandbox.firstLine obs.stderr.head⟩)

/-- C7: the pinned oracle's answers for module `i` — U5b V3's evaluation step over its view
(`Driver.lean` + `requests.txt` under `<run>/m<i>/evaluate`, deadline `seconds`). -/
def evaluate (as : IO.Ref Admit.State) (i : Nat) (view driver : String) (requests : ByteArray)
    (seconds : Nat) : IO Response := do
  let some env := (← as.get).env | return .evaluate (.error ⟨.io, unprepared⟩)
  let some dir ← modDir as i | return .evaluate (.error ⟨.io, unprepared⟩)
  let src := dir / "evaluate"
  IO.FS.createDirAll src
  IO.FS.writeFile (src / "Driver.lean") driver
  IO.FS.writeBinFile (src / "requests.txt") requests
  return .evaluate
      (←
        FvdepIO.Oracle.step env dir src view { deadline := seconds } ["--mkdir", "out"]
            ["lean", "--run", "Driver.lean"] [] ["replies.txt"] "replies.txt" "the evaluation")

/-- U9 O1: `--out` as the plan spells it (`out`) + the cache root — each as `canonical`
resolves it (the existing prefix resolved, the rest appended; relative = from the working directory)
— + `out`'s `lstat` kind; no cache root = `cache` (its message), any other fault = `examine` (its
raw reason: the plan names `out`). -/
def outDir (out : String) : IO Response := do
  let some root ← FvdepIO.Tools.cacheRoot | return .outDir (.error (.cache FvdepIO.Admit.noCache))
  try
    let kind ←
      try
        let m ← (System.FilePath.mk out).symlinkMetadata
        pure
            (match m.type with
            | .dir => OutKind.directory
            | .symlink => .link
            | _ => .other)
      catch e =>
        match e with
        | .noFileOrDirectory .. =>
          pure .absent
        | _ =>
          throw e
    return .outDir
        (.ok
          { outPath := (← FvdepIO.Admit.canonical out).toString
            kind
            cache := root.toString
            cachePath := (← FvdepIO.Admit.canonical root).toString })
  catch e =>
    return .outDir (.error (.examine (errText e)))

/-- U9 P2: each native pin observed afresh under T1's toolchain root (pin order) + that root. -/
def natives (as : IO.Ref Admit.State) : IO Response := do
  let some env := (← as.get).env | return .natives (.error ⟨.io, unprepared⟩)
  return .natives
      (.ok
        (env.sysroot.toString, ← FvdepIO.CLib.observe env.sysroot FvdepCore.CLib.Native.manifest))

/-- U9 P2: the closed view of the native pins (K3's discipline; staged from T1's toolchain root). -/
def sysview (as : IO.Ref Admit.State) : IO Response := do
  let some env := (← as.get).env | return .sysview (.fault ⟨.io, unprepared⟩)
  match ← FvdepIO.CLib.resolve env env.sysroot FvdepCore.CLib.Native.manifest with
  | .ok v =>
    return .sysview (.view v.toString)
  | .error (.toolchain d) =>
    return .sysview (.toolchain d)
  | .error (.infra c d) =>
    return .sysview (.fault ⟨c, d⟩)
  | .error (.internal d) | .error (.failed d) =>
    return .sysview (.fault ⟨.io, d⟩)

/-- U9 R: module `i`'s phase 1 alone (U5's runner under `<run>/m<i>`: `consumer/`, `phase1/`,
`exports/`; the pinned tree = the library; T3's default limits) + each `.c` it froze (its record,
the bytes read back from `phase1/`) + each `.c` of its view's library entries (K6's manifests, the
bytes read from the entries, pinned until the command's end). -/
def phase1 (as : IO.Ref Admit.State) (i : Nat) (req : PhaseReq) : IO Response := do
  let s ← as.get
  let some env := s.env | return .phase1 (.error ⟨.io, unprepared⟩)
  let some dir ← modDir as i | return .phase1 (.error ⟨.io, unprepared⟩)
  for d in ["phase1", "exports", "consumer"] do
    IO.FS.createDirAll (dir / d)
  let setup : FvdepIO.Phase.Setup :=
    { cache := { env with run := dir }
      recipe := FvdepCore.Build.consumer FvdepIO.Toolchain.release s.fp
      limits := {}
      library := req.tree }
  let one ←
    FvdepIO.Phase.phase setup
        { impl := req.impl
          proof := []
          specModule := req.specModule
          spec := req.spec
          abi := req.abi
          roots1 := req.roots1
          roots2 := []
          trusted := req.trusted } 1 req.impl [] [] ""
  let cOf (base : System.FilePath) (rs : List FvdepCore.Build.FileRec) : IO (List CFile) :=
    (rs.filter (·.path.endsWith ".c")).mapM fun r => do
      return ⟨r, ← IO.FS.readBinFile (base / r.path)⟩
  let impl ←
    match one.frozen with
    | some f =>
      cOf (dir / "phase1") f.artifacts
    | none =>
      pure []
  let mut library : Array CFile := #[]
  for (key, m) in one.library do
    library := library ++ (← cOf (env.entries / key) m.artifacts)
  return .phase1 (.ok ⟨one.obs, impl, library.toList⟩)

/-- U9 C: module `i`'s C step (U5's runner, `<run>/m<i>`; deadline C3's) over the closed view
`view`: P5's view of it + the framed files (C3's verdict = the plan's); bwrap's setup failure =
`sandboxSetup`. -/
def cbuild (as : IO.Ref Admit.State) (i : Nat) (view : String) (files : List (String × ByteArray))
    (cmds : List (List String)) : IO Response := do
  let some env := (← as.get).env | return .cbuild (.error ⟨.io, unprepared⟩)
  let some dir ← modDir as i | return .cbuild (.error ⟨.io, unprepared⟩)
  match
    ←
      FvdepIO.CLib.step { env with run := dir } view files cmds
          { deadline := FvdepCore.CLib.Recipe.deadline } with
  | .error why =>
    return .cbuild (.error ⟨.sandboxSetup, why⟩)
  | .ok (r, framed) =>
    return .cbuild (.ok ⟨r, framed⟩)

/-- U9 O2: `out` created when `lstat` finds nothing there (Lean's `IO.FS.createDir`: one `mkdir`,
its parent must exist); present = nothing (the guard re-checks its kind under the lock). -/
def outMake (out : String) : IO Response := do
  let p := System.FilePath.mk out
  match ← p.symlinkMetadata.toBaseIO with
  | .ok _ =>
    return .written (.ok ())
  | .error (.noFileOrDirectory ..) =>
    match ← (IO.FS.createDir p).toBaseIO with
    | .ok () =>
      return .written (.ok ())
    | .error e =>
      return .written (.error (errText e))
  | .error e =>
    return .written (.error (errText e))

/-- U9 O2: under the lock, `out` = a directory (`lstat`: a link or another node = the reason). -/
def outKind (out : String) : IO (Except String Unit) := do
  match ← (System.FilePath.mk out).symlinkMetadata.toBaseIO with
  | .ok m =>
    match m.type with
    | .dir =>
      return .ok ()
    | .symlink =>
      return .error s!"the output directory {out} is a link (never followed)"
    | _ =>
      return .error s!"the output directory {out} is not a directory"
  | .error e =>
    return .error s!"the output directory {out} could not be examined: {errText e}"

/-- U9 O2: the guarded output directory, when it is `out` (else the refusal). -/
def guardedOut (ws : IO.Ref State) (out : String) : IO (Except String FvdepIO.Sys.Path) := do
  match (← ws.get).outGuarded with
  | some d =>
    if d.toString == out then
      return .ok d
    else
      return .error "the output directory is not the guarded one"
  | none =>
    return .error "no output directory is guarded"

/-- U9 O2 (1): the old record removed + `out` synced (U3 F's policy; absent = nothing). -/
def outRemove (ws : IO.Ref State) (out : String) : IO Response := do
  match ← guardedOut ws out, FvdepIO.Sys.Name.ofString? FvdepCore.CLib.recordFile with
  | .ok d, some n =>
    return .written
        ((← FvdepIO.Sys.remove d n).map (fun _ => ()) |>.mapError FvdepIO.Sys.SysError.reason)
  | .error why, _ =>
    return .written (.error why)
  | _, none =>
    return .written (.error "the record's name is no file name")

/-- U9 O2 (2) + (3): `<out>/<name>` by U3 F2's replace in the guarded `out`. -/
def outPut (ws : IO.Ref State) (out name : String) (b : ByteArray) : IO Response := do
  match ← guardedOut ws out, FvdepIO.Sys.Name.ofString? name with
  | .ok d, some n =>
    return .written ((← FvdepIO.Sys.replace d n b).mapError FvdepIO.Sys.SysError.reason)
  | .error why, _ =>
    return .written (.error why)
  | _, none =>
    return .written (.error s!"{name} is no file name")

/-- U11 L1: the library source's store — `FVDEP_LIBRARY_URL` anchored at the working directory (U5b
L1), its key, `<cache>/library/v2/<key>`. -/
def store : IO Response := do
  let some root ← FvdepIO.Tools.cacheRoot | return .store (.error FvdepIO.Oracle.noCache)
  let source :=
    FvdepCore.Library.anchor (← IO.currentDir).toString
      (FvdepCore.Library.sourceOf (← IO.getEnv "FVDEP_LIBRARY_URL"))
  let key := FvdepCore.Library.sourceKey FvdepIO.Hash.sha256Hex source
  return .store (.ok ⟨source, key, (FvdepIO.Library.storeDir root key).toString⟩)

/-- U11 L5: the store lock `<dir>/lock` (U5b L2's: every store write happens under it) within
`seconds` (`FvdepIO.Library.lockStore`: the store's stale temps go before it returns the handle);
the run keeps the handle once held — a fault before then holds nothing. -/
def storeLock (ws : IO.Ref State) (dir : String) (seconds : Nat) : IO Response := do
  if (← ws.get).storeHeld.isSome then
    return .storeLock (.fault "the store lock is held already")
  let some h ←
    FvdepIO.Library.lockStore (dir : System.FilePath) seconds | return .storeLock .stayedLocked
  ws.modify fun x => { x with storeHeld := some (dir, h) }
  return .storeLock .held

/-- U11 L5: the store lock of `dir` released (another store's or none held = the refusal). -/
def storeUnlock (ws : IO.Ref State) (dir : String) : IO Response := do
  match (← ws.get).storeHeld with
  | some (d, h) =>
    if d != dir then
      return .written (.error "the lock of that store is not held")
    ws.modify fun x => { x with storeHeld := none }
    h.unlock
    return .written (.ok ())
  | none =>
    return .written (.error "no store lock is held")

/-- U11 L5: `<dir>/lifecycle.json` by U3 F2's replace, in the locked store alone. -/
def recordPut (ws : IO.Ref State) (dir : String) (b : ByteArray) : IO Response := do
  match (← ws.get).storeHeld with
  | some (d, _) =>
    if d != dir then
      return .written (.error "the lock of that store is not held")
    match FvdepIO.Sys.Path.ofString? dir, FvdepIO.Sys.Name.ofString? "lifecycle.json" with
    | some p, some name =>
      match ← FvdepIO.Sys.replace p name b with
      | .ok () =>
        return .written (.ok ())
      | .error e =>
        return .written (.error e.reason)
    | _, _ =>
      return .written (.error "the store's path holds a NUL")
  | none =>
    return .written (.error "no store lock is held")

/-- U11 F1: the head's feed of `source` (its store under the cache root). -/
def feed (source : String) (lim : FvdepCore.Library.Limits) : IO Response := do
  let some root ← FvdepIO.Tools.cacheRoot | return .feed (.error FvdepIO.Oracle.noCache)
  return .feed (← FvdepIO.Library.feed (← FvdepIO.Library.Store.of root source lim))

/-- U12 E1: `realpath`'s or `stat`'s failure as the scanned directory's fault (`ENOTDIR` = 20). -/
def placeFault (e : IO.Error) : PlaceFault :=
  match e with
  | .noFileOrDirectory .. => .absent
  | .permissionDenied .. => .denied
  | .inappropriateType _ 20 _ => .notDirectory
  | e => .fault (errText e)

/-- U12 E1: `dir` resolved (`realpath`) + checked a searchable directory (`stat` of `<dir>/.`:
one call refuses a file + a directory without search permission), then the cache root resolved
(`FvdepIO.Admit.canonical`: nothing created). Lean 4.35's `IO.FS.realPath` reports every
`realpath` failure as file-not-found ⇒ the operand's own `stat` names the cause (an unsearchable
or non-directory ancestor), a `stat` that succeeds leaves the fault unnamed. -/
def place (dir : String) : IO Response := do
  match ← (IO.FS.realPath dir).toBaseIO with
  | .error _ =>
    match ← (System.FilePath.mk dir).metadata.toBaseIO with
    | .error e =>
      return .place (.error (placeFault e))
    | .ok _ =>
      return .place (.error (.fault "its real path could not be resolved"))
  | .ok d =>
    match ← (d / ".").metadata.toBaseIO with
    | .error e =>
      return .place (.error (placeFault e))
    | .ok _ =>
      let some root ←
        FvdepIO.Tools.cacheRoot | return .place (.error (.noCache FvdepIO.Oracle.noCache))
      return .place (.ok ⟨d.toString, (← FvdepIO.Admit.canonical root).toString⟩)

/-- The run's end: a store lock still held is released. -/
def cleanup (ws : IO.Ref State) : IO Unit := do
  if let some (_, h) := (← ws.get).storeHeld then
    ws.modify fun x => { x with storeHeld := none }
    tryCatch h.unlock fun _ => pure ()

/-- An effect's failure in its own kind, `why` its reason (O2). -/
def failure : Eff → String → Response
  | .dest _, why => .dest (.error why)
  | .capture _ _, why => .capture (.error why)
  | .tools _, why => .tools (.error ⟨.io, why⟩)
  | .rows _, why => .rows (.error why)
  | .closure _ _ _, why => .closure (.error why)
  | .view _ _ _, why => .view (.error ⟨.io, why⟩)
  | .leanexport _ _ _ _, why => .leanexport (.error ⟨.io, why⟩)
  | .barrier _ _ _, why => .barrier (.error (.io, why))
  | .phases _ _, why => .phases (.error ⟨.io, why⟩)
  | .kernels _ _ _, why => .kernels (.error (.io, why))
  | .clock, _ => .clock ""
  | .guard _, why => .guard (.fault why)
  | .diffView _ _ _, why => .view (.error ⟨.io, why⟩)
  | .diffExport _ _ _ _, why => .leanexport (.error ⟨.io, why⟩)
  | .evaluate _ _ _ _ _, why => .evaluate (.error ⟨.io, why⟩)
  | .adapter _ _ _ _, why => .adapter (.error ⟨.io, why⟩)
  | .frame _ _, why => .frame (.error ⟨.io, why⟩)
  | .outDir _, why => .outDir (.error (.examine why))
  | .natives, why => .natives (.error ⟨.io, why⟩)
  | .sysview, why => .sysview (.fault ⟨.io, why⟩)
  | .phase1 _ _, why => .phase1 (.error ⟨.io, why⟩)
  | .cbuild _ _ _ _, why => .cbuild (.error ⟨.io, why⟩)
  | .outMake _, why => .written (.error why)
  | .outGuard _, why => .guard (.fault why)
  | .outRemove _, why => .written (.error why)
  | .outPut _ _ _, why => .written (.error why)
  | .store, why => .store (.error why)
  | .storeLock _ _, why => .storeLock (.fault why)
  | .storeUnlock _, why => .written (.error why)
  | .feed _ _, why => .feed (.error why)
  | .recordPut _ _, why => .written (.error why)
  | .place _, why => .place (.error (.fault why))

/-- One workflow effect → its IO; an exception = `failure`; a dev seam's hook around it (U9 N). -/
def perform (ws : IO.Ref State) (as : IO.Ref Admit.State) (e : Eff) : IO Response := do
  let act :=
    tryCatch (go e) fun ex => pure (failure e s!"a host I/O operation failed: {errText ex}")
  match (← ws.get).hook with
  | some f =>
    f e act
  | none =>
    act
where go : Eff → IO Response
    | .dest dir => do
      return .dest (← FvdepIO.Admit.destOf (← as.get) dir)
    | .capture dir mods => capture dir mods
    | .tools pins => do
      return .tools (← FvdepIO.Admit.toolsWith as pins)
    | .rows tree => do
      return .rows (← FvdepIO.Profile.libraryRows tree)
    | .closure i tree roots => closure ws i tree roots
    | .view i tree roots => view ws as i tree roots
    | .leanexport i v imports roots => leanexport as i v imports roots
    | .barrier i req files => barrier as i req files
    | .phases i req => phases as i req
    | .kernels i e2 d => kernels as i e2 d
    | .clock => clock
    | .guard _ => pure (.guard (.fault "the writer lock is the interpreter's scope"))
    | .diffView i tree roots => view ws as i tree roots
    | .diffExport i v imports roots => leanexport as i v imports roots
    | .evaluate i v d r s => evaluate as i v d r s
    | .adapter i dir argv r => adapter as i dir argv r
    | .frame dir argv => do
      return .frame ((← frameOf dir argv).mapError fun d => ⟨.io, d⟩)
    | .outDir out => outDir out
    | .natives => natives as
    | .sysview => sysview as
    | .phase1 i req => phase1 as i req
    | .cbuild i view files cmds => cbuild as i view files cmds
    | .outMake out => outMake out
    | .outGuard _ => pure (.guard (.fault "the output lock is the interpreter's scope"))
    | .outRemove out => outRemove ws out
    | .outPut out name b => outPut ws out name b
    | .store => store
    | .storeLock dir secs => storeLock ws dir secs
    | .storeUnlock dir => storeUnlock ws dir
    | .feed source lim => feed source lim
    | .recordPut dir b => recordPut ws dir b
    | .place dir => place dir

end FvdepIO.Workflow

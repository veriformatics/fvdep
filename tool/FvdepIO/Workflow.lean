import FvdepCore.Workflow.Check
import FvdepIO.Admit
import FvdepIO.Oracle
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

/-- An exception's text, §1-escaped. -/
def errText (e : IO.Error) : String := FvdepCore.Doc.escapeControls (toString e)

def unprepared : String := "the tools were not prepared"

/-- Module `i`'s run namespace (`<run>/m<i>`), created. -/
def modDir (as : IO.Ref Admit.State) (i : Nat) : IO (Option System.FilePath) := do
  let some run := (← as.get).run | return none
  let d := run / s!"m{i}"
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
  let empty := dir / "export-src"
  IO.FS.createDirAll empty
  let (pre, cmd, extra, fam, _) :=
    FvdepIO.Phase.stepCommand
      (FvdepCore.Build.consumer FvdepIO.Toolchain.release env.recipe.fingerprint) .exportStep
      imports roots false
  return .leanexport
      (← FvdepIO.Oracle.step env dir empty view {} pre cmd extra fam "export.ndjson" "the export")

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

/-- K1: the kind of a node at `<dir>/.fvdep-writer.lock` that is no regular file (`.ok none` =
absent — `lstat`'s ENOENT alone — or regular: `withWriterLock` opens it, creating it); any other
`lstat` fault = `.error` (the guard's `fault`: an unobserved node is never taken for absent).
`lstat`: never followed, never opened — U3 F's `open` would take a FIFO, so the refusal precedes it
(a node swapped in between = the stable-directory premise). -/
def guardNode (dir : String) : IO (Except String (Option FvdepCore.Phase.Kind)) := do
  try
    let m ← (System.FilePath.mk dir / FvdepIO.Sys.lockName).symlinkMetadata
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

/-- One workflow effect → its IO; an exception = `failure`. -/
def perform (ws : IO.Ref State) (as : IO.Ref Admit.State) (e : Eff) : IO Response :=
  tryCatch (go e) fun ex => pure (failure e s!"a host I/O operation failed: {errText ex}")
where go : Eff → IO Response
    | .dest dir => do
      return .dest (← FvdepIO.Admit.destOf dir)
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

end FvdepIO.Workflow

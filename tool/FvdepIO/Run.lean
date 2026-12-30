import FvdepIO.Admit
import FvdepIO.Index
import FvdepIO.Oracle
import FvdepIO.Workflow

/-! The interpreter (contract `docs/contracts/U2-core.md` X6; ledger residue `interpreter`): each
effect → its IO primitive. Tested, never proved: the U1 K2 smoke cases cover the output mapping;
`fvdep index`'s observation effects + the read/replace of `index.json` + `lifecycle-v1.json` =
`FvdepIO.Index` (residue `lean-env`; F2 for the files). -/

namespace FvdepIO

open FvdepCore

/-- One effect against the real streams, the working directory's `index.json` +
`lifecycle-v1.json`, the library observations + the oracle's (`FvdepIO.Oracle`), the workflow's
(`FvdepIO.Workflow`): a project file is read by U8 Q2's `file` effect, U2's generic `read` answers
an error for it; a `replace` of `fvdep.lock` or `fvdep.toml` = U3 F2 in the guarded project
directory (W1), `index.json`'s + `lifecycle-v1.json`'s = U4's route in the working directory. -/
def perform (st : IO.Ref Index.State) (os : IO.Ref Oracle.State) (as : IO.Ref Admit.State)
    (ws : IO.Ref Workflow.State) : Eff → IO Response
  | .out s => do
    let h ← IO.getStdout
    h.putStr s
    h.flush
    pure .done
  | .err s => do
    let h ← IO.getStderr
    h.putStr s
    h.flush
    pure .done
  | .read .index => Index.readNamed "index.json"
  | .read .lifecycle => Index.readNamed "lifecycle-v1.json"
  | .read _ => pure (.read (.error "file reads of the project files arrive with U8"))
  | .replace .index b => Index.replaceNamed "index.json" b
  | .replace .lifecycle b => Index.replaceNamed "lifecycle-v1.json" b
  | .replace f b => Workflow.replaceIn ws f b
  | .probe => Index.probe
  | .libraryFacts => Index.libraryFacts st
  | .replay => Index.replay st
  | .project explicit => Oracle.project explicit
  | .file dir name cap => do
    return .file (← Project.file dir name cap)
  | .parse text => Oracle.parse text
  | .snapshot pin lim => do
    -- U11 L5: the store lock is one per process + file: `snapshot` takes it again (a second
    -- open + flock would wait out `lockSeconds`) ⇒ a plan releases it first.
    if (← ws.get).storeHeld.isSome then
      return .snapshot (.error (.store "internal: the store lock is still held"))
    Oracle.snapshot pin lim
  | .closure tree roots => Oracle.closure os tree roots
  | .view tree roots => Oracle.view os tree roots
  | .leanexport view imports roots => Oracle.leanexport os view imports roots
  | .stdin cap => Oracle.stdin cap
  | .evaluate view driver requests seconds => Oracle.evaluate os view driver requests seconds
  | .outBytes b => do
    let h ← IO.getStdout
    h.write b
    h.flush
    pure .done
  | .admit e => do
    return .admit (← Admit.perform as e)
  | .workflow e => do
    return .workflow (← Workflow.perform ws as e)
  | .grow _ => pure (.grow (.written (.error "growth effects run in fvdep-grow alone")))

def runPlan {α : Type} (st : IO.Ref Index.State) (os : IO.Ref Oracle.State)
    (as : IO.Ref Admit.State) (ws : IO.Ref Workflow.State) : Plan α → IO α
  | .pure a => pure a
  | .step (.workflow (.guard dir)) k => do
    -- K1: the writer lock = a scope over every effect of the plan's rest (its output writes
    -- included); the output-failure diagnostic (§2) follows the release.
    match ← Workflow.guardNode dir Sys.lockName with
    | .ok (some kind) =>
      runPlan st os as ws (k (.workflow (.guard (.nonregular kind))))
    | .error why =>
      runPlan st os as ws (k (.workflow (.guard (.fault why))))
    | .ok none =>
      match Sys.Path.ofString? dir with
      | none =>
        runPlan st os as ws (k (.workflow (.guard (.fault "the project directory is no path"))))
      | some d =>
        let held : IO α := do
          ws.modify fun x => { x with guarded := some d }
          runPlan st os as ws (k (.workflow (.guard .held)))
        match ← Sys.withWriterLock d held with
        | .ok a =>
          pure a
        | .error e =>
          if e.cause == .busy then
            runPlan st os as ws (k (.workflow (.guard .busy)))
          else
            runPlan st os as ws (k (.workflow (.guard (.fault e.reason))))
  | .step (.workflow (.outGuard out lock)) k => do
    -- U9 O2: `<out>/<lock>` = a scope over every effect of the plan's rest (the removal, the
    -- replaces, the output writes), `out` re-checked a directory under it.
    match ← Workflow.guardNode out lock with
    | .ok (some kind) =>
      runPlan st os as ws (k (.workflow (.guard (.nonregular kind))))
    | .error why =>
      runPlan st os as ws (k (.workflow (.guard (.fault why))))
    | .ok none =>
      match Sys.Path.ofString? out, Sys.Name.ofString? lock with
      | none, _ =>
        runPlan st os as ws (k (.workflow (.guard (.fault "the output directory is no path"))))
      | _, none =>
        runPlan st os as ws (k (.workflow (.guard (.fault "the output lock is no file name"))))
      | some d, some n =>
        let held : IO α := do
          match ← Workflow.outKind out with
          | .ok () =>
            ws.modify fun x => { x with outGuarded := some d }
            runPlan st os as ws (k (.workflow (.guard .held)))
          | .error why =>
            runPlan st os as ws (k (.workflow (.guard (.fault why))))
        match ← Sys.withLockFile (d.at n) held with
        | .ok a =>
          pure a
        | .error e =>
          if e.cause == .busy then
            runPlan st os as ws (k (.workflow (.guard .busy)))
          else
            runPlan st os as ws (k (.workflow (.guard (.fault e.reason))))
  | .step e k => do
    let r ← perform st os as ws e
    runPlan st os as ws (k r)

/-- The interpreter; `replies` = the dev seam's substitute evaluation replies (`none` = the step
runs, U5b Q3). A failed write of fvdep's own output = I/O failure (`docs/interface.md` §2): exit 2,
the reason on stderr while stderr accepts it; uncaught, the runtime would exit 1 (= a negative
verdict). A broken pipe (the reader stopped reading, `fvdep … | head -1`) stays quiet, as standard
tools do. The run directories go in every case (U4 C1, U5b O). -/
def executeWith (replies : Option ByteArray) (p : Plan UInt32)
    (hook : Option (Workflow.Eff → IO Workflow.Response → IO Workflow.Response) := none) :
    IO UInt32 := do
  let st ← IO.mkRef ({} : Index.State)
  let os ← IO.mkRef ({ replies } : Oracle.State)
  let as ← IO.mkRef ({} : Admit.State)
  let ws ← IO.mkRef ({ hook } : Workflow.State)
  tryFinally (outputFailure (runPlan st os as ws p))
      (do
        Workflow.cleanup ws;
        Index.cleanup st;
        Oracle.cleanup os;
        Admit.cleanup as)
where outputFailure (run : IO UInt32) : IO UInt32 := do
    try
      run
    catch e =>
      match e with
      | .resourceVanished .. =>
        pure ()
      | _ =>
        try
          let err ← IO.getStderr
          err.putStr s!"Could not write the output: {FvdepCore.Doc.escapeControls (toString e)}.\n"
          err.flush
        catch _ =>
          pure ()
      return 2

/-- `main`'s interpreter. -/
def execute (p : Plan UInt32) : IO UInt32 := executeWith none p

end FvdepIO

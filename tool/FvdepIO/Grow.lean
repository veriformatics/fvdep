import FvdepCore.Grow.Cli
import FvdepIO.Run

/-! `fvdep-grow`'s interpreter (contract `docs/contracts/U13-growth.md` S1–S4, B6; ledger residue
`growth-io`): each growth effect → its IO primitive — `FVDEP_GROWTH_STATE`, the root's `lstat` +
`mkdir` (mode 0750), the clock (the system's; the dev seam's list: each read the next time, the last
repeating), the lock files (a node that is no regular file refused by `lstat` first; `open` with
`O_CREAT | O_NOFOLLOW`, `flock` non-blocking, held until its `unlock` or the run's end),
`state.json`'s replace (U3 F2, then mode 0644); every other effect = `FvdepIO.perform`'s (the
streams, U5 S1's file read). Tested, never proved. -/

namespace FvdepIO.Grow

open FvdepCore

/-- The interpreter's state: the dev seam's clock answers (`none` = the system clock) + the locks
held (path, descriptor). -/
structure State where
  times : Option (List Nat) := none
  held : List (String × Nat) := []

/-- S1: the root's `lstat` (never followed): a directory, absent (`ENOENT` alone), anything else,
or a fault. -/
def examine (root : String) : IO Grow.Response := do
  match ← (System.FilePath.mk root).symlinkMetadata.toBaseIO with
  | .ok m =>
    match m.type with
    | .dir =>
      return .examine .dir
    | _ =>
      return .examine .other
  | .error (.noFileOrDirectory ..) =>
    return .examine .absent
  | .error e =>
    return .examine (.fault (toString e))

/-- S1: the absent root created (one `mkdir`; its parent must exist), then mode 0750. -/
def mkroot (root : String) : IO Grow.Response := do
  match ← (IO.FS.createDir root).toBaseIO with
  | .error e =>
    return .written (.error (toString e))
  | .ok () =>
    match
      ←
        (IO.setAccessRights root
              { user := { read := true, write := true, execution := true }
                group := { read := true, execution := true } }).toBaseIO with
    | .error e =>
      return .written (.error (toString e))
    | .ok () =>
      return .written (.ok ())

/-- B6: the dev seam's next time (the last repeating), else the system clock (POSIX seconds). -/
def clock (gs : IO.Ref State) : IO Grow.Response := do
  match (← gs.get).times with
  | some (t :: rest) =>
    unless rest.isEmpty do
      gs.modify fun s => { s with times := some rest }
    return .now t
  | _ =>
    return .now (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val.toNat

/-- S3: the lock file `path` taken, non-blocking — a node there that is no regular file = a fault
(an `open` would take a FIFO); `open` creating it empty (`O_NOFOLLOW`, mode 0644), `flock`
(`EWOULDBLOCK` = busy, the descriptor closed); held until `unlock` or the run's end. -/
def lock (gs : IO.Ref State) (path : String) : IO Grow.Response := do
  match ← (System.FilePath.mk path).symlinkMetadata.toBaseIO with
  | .ok m =>
    match m.type with
    | .file =>
      pure ()
    | _ =>
      return .lock (.fault "the lock file is not a regular file")
  | .error (.noFileOrDirectory ..) =>
    pure ()
  | .error e =>
    return .lock (.fault (toString e))
  let some p := FvdepIO.Sys.Path.ofString? path
    | return .lock (.fault "the lock path holds a NUL character")
  let sys ← FvdepIO.Sys.plain
  match ← FvdepIO.Sys.Policy.retry sys (.openLock p) FvdepIO.Sys.Model.retryBudget with
  | .error cause =>
    return .lock (.fault (FvdepIO.Sys.Policy.error .openLock p cause).reason)
  | .ok fd =>
    match ← FvdepIO.Sys.Policy.retry sys (.lock fd) FvdepIO.Sys.Model.retryBudget with
    | .error cause =>
      let e := FvdepIO.Sys.Policy.lockRefusal p cause (← sys.call (.close fd))
      if e.cause == .busy then
        return .lock .busy
      else
        return .lock (.fault e.reason)
    | .ok _ =>
      gs.modify fun s => { s with held := (path, fd) :: s.held }
      return .lock .held

/-- S3: the lock of `path` released — forgotten, then its descriptor closed (the close releases the
`flock` lock); none held = nothing to release. -/
def unlock (gs : IO.Ref State) (path : String) : IO Grow.Response := do
  let held := (← gs.get).held
  match held.find? (·.1 == path) with
  | none =>
    return .written (.ok ())
  | some (_, fd) =>
    gs.modify fun s => { s with held := s.held.filter (·.1 != path) }
    match ← FvdepIO.Sys.Native.close fd.toUInt32 with
    | .ok _ =>
      return .written (.ok ())
    | .error n =>
      return .written (.error s!"close failed ({FvdepIO.Spawn.errnoText n})")

/-- F2: `<root>/state.json` replaced (U3 F2: temp, write, fsync, rename, directory fsync), then mode
0644 whatever the umask. -/
def putState (root : String) (b : ByteArray) : IO Grow.Response := do
  match FvdepIO.Sys.Path.ofString? root, FvdepIO.Sys.Name.ofString? "state.json" with
  | some d, some n =>
    match ← FvdepIO.Sys.replace d n b with
    | .error e =>
      return .written (.error e.reason)
    | .ok () =>
      match
        ←
          (IO.setAccessRights (System.FilePath.mk root / "state.json")
                { user := { read := true, write := true }
                  group := { read := true }
                  other := { read := true } }).toBaseIO with
      | .error e =>
        return .written (.error (toString e))
      | .ok () =>
        return .written (.ok ())
  | _, _ =>
    return .written (.error "the state directory holds a NUL character")

/-- One growth effect → its IO (an exception = a fault of that effect's kind). -/
def perform (gs : IO.Ref State) (e : Grow.Eff) : IO Grow.Response := do
  let act : IO Grow.Response :=
    match e with
    | .setting => do
      return .setting (← IO.getEnv "FVDEP_GROWTH_STATE")
    | .examine root => examine root
    | .mkroot root => mkroot root
    | .now => clock gs
    | .lock path => lock gs path
    | .unlock path => unlock gs path
    | .putState root b => putState root b
  tryCatch act fun ex =>
      pure <|
        match e with
        | .setting => .setting none
        | .examine _ => .examine (.fault (toString ex))
        | .lock _ => .lock (.fault (toString ex))
        | .now => .now 0
        | _ => .written (.error (toString ex))

/-- Every lock still held released at the run's end (its descriptor closed). -/
def cleanup (gs : IO.Ref State) : IO Unit := do
  for (_, fd) in (← gs.get).held do
    discard <| FvdepIO.Sys.Native.close fd.toUInt32
  gs.modify fun s => { s with held := [] }

/-- A plan run: a growth effect = `perform`; every other = `FvdepIO.perform`'s. -/
def runPlan {α : Type} (gs : IO.Ref State) (st : IO.Ref FvdepIO.Index.State)
    (os : IO.Ref FvdepIO.Oracle.State) (as : IO.Ref FvdepIO.Admit.State)
    (ws : IO.Ref FvdepIO.Workflow.State) : Plan α → IO α
  | .pure a => pure a
  | .step (.grow e) k => do
    let r ← perform gs e
    runPlan gs st os as ws (k (.grow r))
  | .step e k => do
    let r ← FvdepIO.perform st os as ws e
    runPlan gs st os as ws (k r)

/-- The interpreter; `times` = the dev seam's clock answers (`none` = the system clock). A failed
write of fvdep-grow's own output = I/O failure (interface §2: exit 2, `FvdepIO.executeWith`'s
handling); the locks + run directories go in every case. -/
def executeWith (times : Option (List Nat)) (p : Plan UInt32) : IO UInt32 := do
  let gs ← IO.mkRef ({ times } : State)
  let st ← IO.mkRef ({} : FvdepIO.Index.State)
  let os ← IO.mkRef ({ replies := none } : FvdepIO.Oracle.State)
  let as ← IO.mkRef ({} : FvdepIO.Admit.State)
  let ws ← IO.mkRef ({ hook := none } : FvdepIO.Workflow.State)
  tryFinally (FvdepIO.executeWith.outputFailure (runPlan gs st os as ws p))
      (do
        cleanup gs;
        FvdepIO.Workflow.cleanup ws;
        FvdepIO.Index.cleanup st;
        FvdepIO.Oracle.cleanup os;
        FvdepIO.Admit.cleanup as)

/-- `main`'s interpreter. -/
def execute (p : Plan UInt32) : IO UInt32 := executeWith none p

/-- `fvdep-grow` (contract U13 N1: `Ledger.extraRoots`). -/
def main (args : List String) : IO UInt32 := execute (FvdepCore.Grow.Cli.plan args)

end FvdepIO.Grow

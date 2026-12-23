import FvdepCore.Grow.Cli
import FvdepIO.Http
import FvdepIO.Run

/-! `fvdep-grow`'s interpreter (contract `docs/contracts/U13-growth.md` S1–S4, A2, B6, F1, F3, G1,
K2; ledger residues `growth-io`, `http` + `git`): each growth effect → its IO primitive —
`FVDEP_GROWTH_STATE`, the root's `lstat` + `mkdir` (mode 0750), the clock (the system's; the dev
seam's list: each read the next time, the last repeating), the lock files (a node that is no regular
file refused by `lstat` first; `open` with `O_CREAT | O_NOFOLLOW`, `flock` non-blocking, held until
its `unlock` or the run's end), `state.json`'s replace (U3 F2, then mode 0644), `statvfs`, the
staging directories (created with their `.owner` lock held before they become visible, removed —
`stage/` too when that leaves it empty —, swept), curl (`FvdepIO.Http`), git (`FvdepIO.Git.run`),
the monotonic clock, the immutable files' publish, F3's listing, the attempt files (removal,
directories, private files), the admission directories + their leftovers' removal, the admission's
cache root; every other effect = `FvdepIO.perform`'s (the streams, U5 S1's file read). Tested, never
proved. -/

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

/-- F1: `statvfs(path)` → `#[f_bavail, f_frsize]`. -/
@[extern "fvdep_grow_statvfs"]
opaque statvfs (path : @& String) : IO (Except Nat (Array Nat))

/-- F1: the free bytes an unprivileged writer may use under `path` (`f_bavail · f_frsize`). -/
def free (path : String) : IO Grow.Response := do
  match ← statvfs path with
  | .ok #[a, f] =>
    return .free (.ok (a * f))
  | .ok _ =>
    return .free (.error "statvfs answered no figure")
  | .error n =>
    return .free (.error (FvdepIO.Spawn.errnoText n))

/-- A directory at `path` (`lstat`): present, or created (`mkdir`, then `mode` whatever the
umask; another process creating it meanwhile = present); a link or another kind = its reason. -/
def ensureDir (path : String) (mode : IO.AccessRight) : IO (Option String) := do
  match ← FvdepIO.Library.kind path with
  | some .dir =>
    return none
  | some _ =>
    return some s!"{path} is not a directory"
  | none =>
    match ← (IO.FS.createDir path).toBaseIO with
    | .error (.alreadyExists ..) =>
      return if (← FvdepIO.Library.kind path) matches some .dir then none
        else some s!"{path} is not a directory"
    | .error e =>
      return some (toString e)
    | .ok () =>
      let rights : IO.FileRight :=
        { user := { read := true, write := true, execution := true }
          group := mode }
      match ← (IO.setAccessRights path rights).toBaseIO with
      | .error e =>
        return some (toString e)
      | .ok () =>
        return none

/-- A2: one try at a fresh staging directory under `sdir` (see `stage`), `mk` creating each
dot-led candidate, its name led by `pre` (A5: `<n>-`); `none` = `sdir` vanished before the new
directory was in it (another command's `unstage` removed it while empty: `ENOENT`). -/
def stageIn (gs : IO.Ref State) (sdir : String)
    (mk : String → IO Unit := fun p => IO.FS.createDir p) (pre : String := "") :
    IO (Option Grow.Response) := do
  if let some why := (← ensureDir sdir {}) then
    return some (.staged (.error why))
  let pid := (← IO.Process.getPID).toNat
  for k in List.range 1000 do
    let name := s!"{pre}{pid}-{k}"
    if (← FvdepIO.Library.kind (sdir ++ "/" ++ name)).isSome then
      continue
    let tmp := sdir ++ "/." ++ name
    match ← (mk tmp).toBaseIO with
    | .error (.alreadyExists ..) =>
      continue
    | .error (.noFileOrDirectory ..) =>
      return none
    | .error e =>
      return some (.staged (.error (toString e)))
    | .ok () =>
      pure ()
    let rights : IO.FileRight := { user := { read := true, write := true, execution := true } }
    match ← (IO.setAccessRights tmp rights).toBaseIO with
    | .error e =>
      return some (.staged (.error (toString e)))
    | .ok () =>
      pure ()
    match ← lock gs (tmp ++ "/.owner") with
    | .lock .held =>
      pure ()
    | .lock (.fault why) =>
      return some (.staged (.error why))
    | _ =>
      return some (.staged (.error "its owner lock is held elsewhere"))
    match ← (IO.FS.rename tmp (sdir ++ "/" ++ name)).toBaseIO with
    | .error e =>
      return some (.staged (.error (toString e)))
    | .ok () =>
      gs.modify fun s =>
          { s with
            held :=
              s.held.map fun (p, fd) =>
                if p == tmp ++ "/.owner" then (sdir ++ "/" ++ name ++ "/.owner", fd) else (p, fd) }
      return some (.staged (.ok name))
  return some (.staged (.error "every staging name is taken"))

/-- F3 (U13-P3): at most 16 tries of `once`, the first answer kept; `none` every time (`sdir`
removed under each try) = the error naming `sdir`. -/
def retry (sdir : String) (once : IO (Option Grow.Response)) : IO Grow.Response := do
  for _ in List.range 16 do
    if let some r := (← once) then
      return r
  return .staged (.error s!"{sdir} was removed under each of 16 tries")

/-- A2: a fresh staging directory — `<root>/stage/` (mode 0700) when absent, then
`stage/.<pid>-<k>` (the first `k` free under both names, mode 0700), its `.owner` lock taken
(`lock`), then renamed to `<pid>-<k>`: F3's sweep skips dot-led names, so a staging directory
becomes visible with its owner's lock already held. The answer = `<pid>-<k>`. F3 (U13-P3):
`stage/` is transient — another command's `unstage` removes it once empty, so a try that meets
that removal starts again (`retry`). -/
def stage (gs : IO.Ref State) (root : String) : IO Grow.Response :=
  retry (root ++ "/stage") (stageIn gs (root ++ "/stage"))

/-- A2: the staging directory `dir` removed (never through a link), then its `.owner` lock
released (the lock is held while the files go: no sweep takes them meanwhile), then `stage/` too
when that left it empty (F3, U13-P3: `rmdir`, which keeps a nonempty or absent one as it is). -/
def unstage (gs : IO.Ref State) (dir : String) : IO Grow.Response := do
  let removed ← (FvdepIO.Library.removeAll dir).toBaseIO
  discard <| unlock gs (dir ++ "/.owner")
  if let some p := (System.FilePath.mk dir).parent then
    if p.fileName == some "stage" then
      discard <| (IO.FS.removeDir p).toBaseIO
  match removed with
  | .ok () =>
    return .written (.ok ())
  | .error e =>
    return .written (.error (toString e))

/-- F3: under `d`, each directory whose name `pick` takes (not dot-led, reached through no link)
whose `.owner` lock is free (its creator gone) removed under that lock; a held, absent or
unreadable owner = kept. -/
def sweepArea (gs : IO.Ref State) (d : String) (pick : String → Bool) : IO Unit := do
  unless (← FvdepIO.Library.kind d) matches some .dir do
    return ()
  let entries :=
    match ← (System.FilePath.mk d).readDir.toBaseIO with
    | .ok es => es
    | .error _ => #[]
  for e in entries do
    let p := d ++ "/" ++ e.fileName
    if e.fileName.startsWith "." || !pick e.fileName then
      continue
    unless (← FvdepIO.Library.kind p) matches some .dir do
      continue
    unless (← FvdepIO.Library.kind (p ++ "/.owner")) matches some .file do
      continue
    match ← lock gs (p ++ "/.owner") with
    | .lock .held =>
      discard <| (FvdepIO.Library.removeAll p).toBaseIO
      discard <| unlock gs (p ++ "/.owner")
    | _ =>
      pure ()

/-- F3: `sweepArea` over `<root>/stage/` + `<root>/admit/`, every name. -/
def sweep (gs : IO.Ref State) (root : String) : IO Grow.Response := do
  for area in ["stage", "admit"] do
    sweepArea gs (root ++ "/" ++ area) fun _ => true
  return .written (.ok ())

/-- A5 + F3: attempt `n`'s leftover admission directories — `sweepArea` over `<root>/admit/`, the
names led by `<n>-`. -/
def reclaim (gs : IO.Ref State) (root : String) (n : Nat) : IO Grow.Response := do
  sweepArea gs (root ++ "/admit") fun name => name.startsWith s!"{n}-"
  return .written (.ok ())

/-- A2: the immutable file `<dir>/<name>` — `dir` created when absent (mode 0750); present =
read back (U5 S1, at most the bytes' size), nothing written; absent = written once (U3 F2: temp,
fsync, rename, directory fsync), then mode 0644. -/
def publish (dir name : String) (b : ByteArray) : IO Grow.Response := do
  if let some why := (← ensureDir dir { read := true, execution := true }) then
    return .published (.fault why)
  match ← (System.FilePath.mk (dir ++ "/" ++ name)).symlinkMetadata.toBaseIO with
  | .ok _ =>
    return .published (.present (← FvdepIO.Project.file dir name b.size))
  | .error (.noFileOrDirectory ..) =>
    match FvdepIO.Sys.Path.ofString? dir, FvdepIO.Sys.Name.ofString? name with
    | some d, some n =>
      match ← FvdepIO.Sys.replace d n b with
      | .error e =>
        return .published (.fault e.reason)
      | .ok () =>
        match
          ←
            (IO.setAccessRights (System.FilePath.mk dir / name)
                  { user := { read := true, write := true }
                    group := { read := true }
                    other := { read := true } }).toBaseIO with
        | .error e =>
          return .published (.fault (toString e))
        | .ok () =>
          return .published .created
    | _, _ =>
      return .published (.fault "the path holds a NUL character")
  | .error e =>
    return .published (.fault (toString e))

/-- G1: one git run — `git` through the caller's `PATH`, the environment = `Base.env repo`, stdin
from `/dev/null`, stdout kept to `cap` bytes, stderr's first 4 KiB, the process group killed past
`secs` seconds or `cap` bytes, then reaped. -/
def git (repo : String) (args : List String) (cap secs : Nat) : IO Grow.Response := do
  let deadline := (← IO.monoMsNow) + secs * 1000
  match
    ←
      FvdepIO.Git.run "git" (FvdepCore.Grow.Base.env repo (← IO.getEnv "PATH")) args "" deadline cap
          4096 with
  | .error why =>
    return .git (.unstarted why)
  | .ok r =>
    return .git (.ran r.exit r.timedOut r.out r.outOver r.err)

/-- F3: `fstatat(dir, name, AT_SYMLINK_NOFOLLOW)` → `#[S_IFMT bits, size]` (`c/fvdep_spawn.c`: one
component, else `EINVAL`). -/
@[extern "fvdep_grow_lstatat"]
opaque lstatAt (dir : UInt32) (name : @& ByteArray) : IO (Except Nat (Array Nat))

/-- F3: the entries of the open directory `fd` — its names (more than `cap` = `over`), each
`fstatat`ed without following (never opened; an entry gone since `readdir` left out). -/
def entriesAt (fd : UInt32) (cap : Nat) : IO Grow.Listing := do
  match ← FvdepIO.Snapshot.namesAt fd with
  | .error n =>
    return .fault (FvdepIO.Spawn.errnoText n)
  | .ok names =>
    if cap < names.size then
      return .over
    let mut es : Array Grow.DirEntry := #[]
    for nm in names do
      match ← lstatAt fd nm with
      | .ok #[mode, size] =>
        es := es.push ⟨nm.data.toList, FvdepCore.Phase.Kind.ofMode mode, size⟩
      | .ok _ =>
        return .fault "fstatat answered an unexpected shape"
      | .error 2 =>
        pure ()
      | .error n =>
        return .fault (FvdepIO.Spawn.errnoText n)
    return .entries es.toList

/-- F3: the components `rel` below the open directory `fd`, each opened without following
(`ENOENT` = absent; a link or another non-directory = not a directory), then `entriesAt`; each
descriptor it opens closed. -/
def walkList (cap : Nat) (fd : UInt32) : List String → IO Grow.Listing
  | [] => entriesAt fd cap
  | c :: cs => do
    match ← FvdepIO.Snapshot.openAt fd c with
    | .error 2 =>
      return .absent
    | .error 20 =>
      return .notDir
    | .error 40 =>
      return .notDir
    | .error n =>
      return .fault (FvdepIO.Spawn.errnoText n)
    | .ok #[sub, mode, _] =>
      let sfd := sub.toUInt32
      tryFinally
          (if FvdepCore.Phase.Kind.ofMode mode == .directory then walkList cap sfd cs
          else pure .notDir)
          (discard <| FvdepIO.Sys.Native.close sfd)
    | .ok _ =>
      return .fault "openat answered an unexpected shape"

/-- F3: `<root>/<rel>` listed — the root opened, then `walkList` below it, the root's descriptor
closed after. -/
def list (root : String) (rel : List String) (cap : Nat) : IO Grow.Response := do
  match ← FvdepIO.Sys.Native.openDir root with
  | .error n =>
    return .listed (.fault s!"{root} could not be opened ({FvdepIO.Spawn.errnoText n})")
  | .ok d =>
    let dfd := d.toUInt32
    return .listed (← tryFinally (walkList cap dfd rel) (discard <| FvdepIO.Sys.Native.close dfd))

/-- A3: `<root>/<rel>` removed, never through a link — each component on the way `lstat`ed (absent
= nothing to remove; a link or another non-directory = a fault), then what lies at the end: a
directory removed whole (`Library.removeAll`: a link inside is removed itself), a regular file
unlinked, a link or a special file = a fault. -/
def remove (root : String) (rel : List String) : IO Grow.Response := do
  let mut p := root
  for c in rel.dropLast do
    p := p ++ "/" ++ c
    match ← FvdepIO.Library.kind p with
    | some .dir =>
      pure ()
    | none =>
      return .written (.ok ())
    | some _ =>
      return .written (.error s!"{p} is not a directory")
  let some last := rel.getLast?
    | return .written (.error "no path to remove")
  let q := p ++ "/" ++ last
  match ← FvdepIO.Library.kind q with
  | none =>
    return .written (.ok ())
  | some .dir =>
    match ← (FvdepIO.Library.removeAll q).toBaseIO with
    | .ok () =>
      return .written (.ok ())
    | .error e =>
      return .written (.error (toString e))
  | some .file =>
    match ← (IO.FS.removeFile q).toBaseIO with
    | .ok () =>
      return .written (.ok ())
    | .error e =>
      return .written (.error (toString e))
  | some .symlink =>
    return .written (.error s!"{q} is a link")
  | some _ =>
    return .written (.error s!"{q} is a special file")

/-- A3: each component of `<root>/<rel>` a directory — present (`lstat`) = kept; absent =
created, mode 0700 whatever the umask, then its parent directory `fsync`'d (its entry durable
before the state names it: F2); a link or another kind = a fault. -/
def mkdirs (root : String) (rel : List String) : IO Grow.Response := do
  let mut p := root
  for c in rel do
    let parent := p
    p := p ++ "/" ++ c
    match ← FvdepIO.Library.kind p with
    | some .dir =>
      pure ()
    | some _ =>
      return .written (.error s!"{p} is not a directory")
    | none =>
      if let .error e := (← (IO.FS.createDir p).toBaseIO) then
        return .written (.error (toString e))
      let rights : IO.FileRight := { user := { read := true, write := true, execution := true } }
      if let .error e := (← (IO.setAccessRights p rights).toBaseIO) then
        return .written (.error (toString e))
      let some d := FvdepIO.Sys.Path.ofString? parent
        | return .written (.error "the path holds a NUL character")
      if let .error e := (← FvdepIO.Sys.syncDir d) then
        return .written (.error e.reason)
  return .written (.ok ())

/-- A3: `<root>/<rel>/<name>` = `b` (U3 F2's replace: temp, write, fsync, rename, directory
fsync), then mode 0600 whatever the umask (B3: its directory 0700 before). -/
def put (root : String) (rel : List String) (name : String) (b : ByteArray) : IO Grow.Response := do
  let dir := "/".intercalate (root :: rel)
  match FvdepIO.Sys.Path.ofString? dir, FvdepIO.Sys.Name.ofString? name with
  | some d, some n =>
    match ← FvdepIO.Sys.replace d n b with
    | .error e =>
      return .written (.error e.reason)
    | .ok () =>
      let rights : IO.FileRight := { user := { read := true, write := true } }
      match ← (IO.setAccessRights (System.FilePath.mk dir / name) rights).toBaseIO with
      | .error e =>
        return .written (.error (toString e))
      | .ok () =>
        return .written (.ok ())
  | _, _ =>
    return .written (.error "the path holds a NUL character")

/-- One growth effect → its IO (an exception = a fault of that effect's kind); `as` = the
admission's state (A5: its cache root). -/
def perform (gs : IO.Ref State) (as : IO.Ref FvdepIO.Admit.State) (e : Grow.Eff) :
    IO Grow.Response := do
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
    | .free path => free path
    | .stage root => stage gs root
    | .unstage dir => unstage gs dir
    | .http url cap secs dir => do
      return .http (← FvdepIO.Http.request url cap secs dir)
    | .mono => do
      return .mono (← IO.monoMsNow)
    | .publish dir name b => publish dir name b
    | .sweep root => sweep gs root
    | .git repo args cap secs => git repo args cap secs
    | .list root rel cap => list root rel cap
    | .remove root rel => remove root rel
    | .mkdir root rel => mkdirs root rel
    | .put root rel name b => put root rel name b
    | .admitDir root n => retry (root ++ "/admit") (stageIn gs (root ++ "/admit") (pre := s!"{n}-"))
    | .reclaim root n => reclaim gs root n
    | .admitCache d => do
      as.modify fun s => { s with cache := some (System.FilePath.mk d) }
      return .written (.ok ())
  tryCatch act fun ex =>
      pure <|
        match e with
        | .setting => .setting none
        | .examine _ => .examine (.fault (toString ex))
        | .lock _ => .lock (.fault (toString ex))
        | .now => .now 0
        | .free _ => .free (.error (toString ex))
        | .stage _ => .staged (.error (toString ex))
        | .admitDir _ _ => .staged (.error (toString ex))
        | .http _ _ _ _ => .http (.unstarted (toString ex))
        | .mono => .mono 0
        | .publish _ _ _ => .published (.fault (toString ex))
        | .git _ _ _ _ => .git (.unstarted (toString ex))
        | .list _ _ _ => .listed (.fault (toString ex))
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
    let r ← perform gs as e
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

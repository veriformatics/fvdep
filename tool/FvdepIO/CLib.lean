import FvdepCore.CLib.Native
import FvdepCore.CLib.Recipe
import FvdepCore.CLib.Shim
import FvdepIO.Cache

/-! The C build's IO (contract `docs/contracts/U9-clib.md` P2, C1–C4; residue `c-build`: tested):
P2's observation of the toolchain's files, the closed view (a staged copy under the cache, K3's
locking), the C step. -/

namespace FvdepIO.CLib

open FvdepCore.CLib FvdepCore.CLib.Recipe

/-- P2: each pin's observation in pin order — the SHA-256 of the bytes read through its path (links
followed: the view holds regular copies), `none` when absent or no regular file. -/
def observe (root : System.FilePath) (pins : List NativeFile) : IO (List (Option String)) :=
  pins.mapM fun w => do
    let p := root / w.path
    try
      if (← p.metadata).type != .file then
        return none
      return some (FvdepCore.Hash.hex (← FvdepIO.Hash.sha256File p))
    catch _ =>
      return none

/-- P2: the closed view's key — SHA-256 over the manifest's lines, tag first. -/
def viewKey (pins : List NativeFile) : String :=
  FvdepIO.Hash.sha256Hex
    (String.join
        ("fvdep/c-view/1\n" :: pins.map fun w => s!"{w.path} {w.sha256} {w.mode}\n")).toUTF8

/-- P2: the staged view at `dir` holds exactly the pins — every entry a regular file (a link or a
special file = invalid), the same paths, each with its pinned SHA-256 (the permission bits are
fvdep's own at staging, not re-read: a wrong one can only stop the build). -/
def valid (dir : System.FilePath) (pins : List NativeFile) : IO Bool :=
  tryCatch
    (do
      let some files ← FvdepIO.Cache.listing dir true | return false
      let got :=
        (files.toList.map fun f => (f.path, f.sha256)).mergeSort fun a b => decide (a.1 ≤ b.1)
      let want := (pins.map fun w => (w.path, w.sha256)).mergeSort fun a b => decide (a.1 ≤ b.1)
      return got == want)
    fun _ => pure false

/-- P2's fill (the view's exclusive lock held): each pin copied from the toolchain at `sysroot`
into the temp `tmp` — hashed as copied (another file = `toolchain` naming its path) —, its
permission bits the pin's, every file + directory fsynced; an invalid view at `dir` moved aside +
deleted; the temp renamed to `dir`. -/
def stage (e : FvdepIO.Cache.Env) (name : String) (dir tmp sysroot : System.FilePath)
    (pins : List NativeFile) : IO (Except Fault Unit) := do
  try
    IO.FS.createDirAll tmp
    let mut dirs : Array System.FilePath := #[tmp]
    for w in pins do
      for d in FvdepIO.Cache.parents tmp w.path do
        unless dirs.contains d do
          IO.FS.createDirAll d
          dirs := dirs.push d
      let some bytes ←
        tryCatch (some <$> IO.FS.readBinFile (sysroot / w.path)) fun _ =>
            pure none | return .error (.toolchain s!"{w.path} is missing from the toolchain")
      if FvdepIO.Hash.sha256Hex bytes != w.sha256 then
        return .error (.toolchain s!"{w.path} differs from the pinned toolchain file")
      if let .error why← FvdepIO.Cache.writeDurable (tmp / w.path) bytes then
        return .error (.infra .io why)
      IO.Prim.setAccessRights (tmp / w.path) w.mode.toUInt32
    if let .error why← FvdepIO.Cache.syncDirs dirs.toList then
      return .error (.infra .io why)
    if ← dir.pathExists then
      let aside := e.tmp / (← FvdepIO.Cache.fresh e name)
      IO.FS.rename dir aside
      IO.FS.removeDirAll aside
    let parent := dir.parent.getD "."
    IO.FS.createDirAll parent
    IO.FS.rename tmp dir
    if let .error why← FvdepIO.Cache.syncDirs [parent] then
      return .error (.infra .io why)
    return .ok ()
  catch ex =>
    return .error (.infra .io s!"the toolchain view: {ex}")
  finally
    if ← tmp.pathExists then
      IO.FS.removeDirAll tmp

/-- P2: the closed view of `pins` under the cache, valid + pinned (`LOCK_SH` on
`locks/view-<key>`, held until `unpinAll`) — reused, or staged by this command from the toolchain
at `sysroot` (K3's discipline: `LOCK_SH` + validation; a miss → `LOCK_EX`, revalidated, the
fill, then `LOCK_SH` + revalidation; each wait polled within `lockWait`). Never evicted: one view
per manifest. -/
def resolve (e : FvdepIO.Cache.Env) (sysroot : System.FilePath) (pins : List NativeFile) :
    IO (Except Fault System.FilePath) := do
  let key := viewKey pins
  let name := "view-" ++ key
  let dir := e.dir / "views" / key
  let h ← FvdepIO.Cache.handle e name
  let wait : IO Nat := do
    return (← IO.monoMsNow) + e.limits.lockWait * 1000
  let held : Fault :=
    .infra .io s!"the lock of the toolchain view {key} stayed held past {e.limits.lockWait} s"
  unless ← FvdepIO.Cache.shared h (← wait) do
    return .error held
  if ← valid dir pins then
    return .ok dir
  h.unlock
  unless ← FvdepIO.Cache.exclusive h (← wait) do
    return .error held
  let r ←
    tryFinally
        (do
          if ← valid dir pins then
            pure (Except.ok ())
          else
            FvdepIO.Cache.reclaim e name
            stage e name dir (e.tmp / (← FvdepIO.Cache.fresh e name)) sysroot pins)
        h.unlock
  if let .error f := r then
    return .error f
  unless ← FvdepIO.Cache.shared h (← wait) do
    return .error held
  if ← valid dir pins then
    return .ok dir
  h.unlock
  return .error (.infra .io s!"the toolchain view {key} did not validate after its staging")

/-- C1 + C2: one U5 step runs `cmds` (the helper's `--run` sequence) with P2's view at
`/fvdep/sysroot`, `files` (the closure's C: module → bytes, at `c/<A/B>.c`) + the shim's sources
(`shim/`) at `/fvdep/src`, U5's compile environment + `lim`: P5's view of the step + the files its
frame held (C3's verdict = the caller's), or bwrap's setup failure. -/
def step (e : FvdepIO.Cache.Env) (view : System.FilePath) (files : List (String × ByteArray))
    (cmds : List (List String)) (lim : FvdepCore.Sandbox.Limits) :
    IO (Except String (FvdepCore.Phase.StepResult × List (String × ByteArray))) := do
  let src := e.run / (← FvdepIO.Cache.fresh e "csrc")
  try
    for (module, bytes) in files do
      let f := src / "c" / (FvdepCore.Phase.stem module ++ ".c")
      IO.FS.createDirAll (f.parent.getD src)
      IO.FS.writeBinFile f bytes
    IO.FS.createDirAll (src / "shim")
    for (name, text) in FvdepCore.CLib.Shim.sources do
      IO.FS.writeFile (src / "shim" / name) text
    let spec : FvdepCore.Sandbox.Spec :=
      { ro := [(view.toString, .sysroot), (e.helper.toString, .step), (src.toString, .src)]
        env := FvdepCore.Build.compileEnv
        workBytes := lim.workBytes
        tmpBytes := lim.tmpBytes
        argv := helperArgs lim.fileCap cmds }
    match ← FvdepIO.Sandbox.run e.bwrap spec lim with
    | .error why =>
      return .error why
    | .ok obs =>
      let framed :=
        match obs.frame with
        | .ok o => o.files
        | _ => []
      return .ok (FvdepIO.Cache.result (framed.map (·.1)) obs, framed)
  finally
    if ← src.pathExists then
      IO.FS.removeDirAll src

/-- C1–C3: `step`, then C3's verdict over `want` (the dev seams'): the framed files when it passes,
else the fault. -/
def build (e : FvdepIO.Cache.Env) (view : System.FilePath) (files : List (String × ByteArray))
    (cmds : List (List String)) (want : List String) (lim : FvdepCore.Sandbox.Limits) :
    IO (Except Fault (List (String × ByteArray))) := do
  try
    match ← step e view files cmds lim with
    | .error why =>
      return .error (.infra .sandboxSetup why)
    | .ok (r, framed) =>
      match verdict want (framed.map (·.1)) r with
      | none =>
        return .ok framed
      | some f =>
        return .error f
  catch ex =>
    return .error (.infra .io s!"the C build step: {ex}")

end FvdepIO.CLib

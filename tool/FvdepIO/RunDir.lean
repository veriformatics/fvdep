/-! A command's run directory (contract `docs/contracts/U5-sandbox.md` R7, P0; residue `cache-fs`):
`<base>/<pid>.<ns>/` beside its lock file `<pid>.<ns>.lock`, whose lock the command holds from
before the directory exists until it is gone. `flock` ends with its process, so a free lock = a
command that is gone, whatever ended it (a signal, a kill): the next one removes that directory,
then the lock file. A pid proves nothing here: commands in other PID namespaces share the cache. -/

namespace FvdepIO

/-- A claimed run directory. -/
structure RunDir where
  dir : System.FilePath
  lock : System.FilePath
  handle : IO.FS.Handle

namespace RunDir

/-- A stderr warning, never a verdict (R7). -/
def warn (text : String) : IO Unit := do
  try
    IO.eprintln text
  catch _ =>
    pure ()

/-- `dir`, then its lock file, removed by the lock's holder; a leftover = a warning (its lock file
stays: the next command tries again). -/
def remove (dir lock : System.FilePath) : IO Unit := do
  try
    if ← dir.pathExists then
      IO.FS.removeDirAll dir
    IO.FS.removeFile lock
  catch e =>
    warn s!"The run directory {dir} could not be removed: {e}"

/-- The run directory of `lock`, removed when the lock is free. No file created: one another command
removed meanwhile throws `noFileOrDirectory`. -/
def clear (lock : System.FilePath) : IO Unit := do
  let h ← IO.FS.Handle.mk lock .readWrite
  if ← h.tryLock then
    remove (lock.withExtension "") lock
    h.unlock

/-- Every run directory under `base` whose lock is free, removed; a held one = a live command's; one
that cannot be examined = a warning. -/
def sweep (base : System.FilePath) : IO Unit := do
  match ← base.readDir.toBaseIO with
  | .error e =>
    warn s!"The run directories in {base} could not be listed: {e}"
  | .ok entries =>
    for e in entries do
      if e.path.extension == some "lock" then
        match ← (clear e.path).toBaseIO with
        | .ok () =>
          pure ()
        | .error (.noFileOrDirectory ..) =>
          pure ()
        | .error x =>
          warn s!"The run directory {e.path.withExtension ""} could not be examined: {x}"

/-- A fresh run directory under `base`, the dead ones swept first. Its lock file is new
(`O_EXCL`), then locked; a sweep that locked or removed it in between = another name. -/
def claim (base : System.FilePath) : IO RunDir := do
  IO.FS.createDirAll base
  sweep base
  for _ in [0:16] do
    let name := s!"{← IO.Process.getPID}.{← IO.monoNanosNow}"
    let lock := base / s!"{name}.lock"
    match ← (IO.FS.Handle.mk lock .writeNew).toBaseIO with
    | .error (.alreadyExists ..) =>
      continue
    | .error e =>
      throw e
    | .ok handle =>
      if ← handle.tryLock then
        if ← lock.pathExists then
          IO.FS.createDir (base / name)
          return { dir := base / name, lock, handle }
  throw (IO.userError s!"{base}: no run directory could be claimed")

/-- A step's own inputs, gone once it has answered (P0): a command starts thousands of steps, and a
kernel phase holds its export twice. What cannot go now goes with the run directory. -/
def drop (paths : List System.FilePath) : IO Unit := do
  for p in paths do
    let gone : IO Unit := do
      if ← p.isDir then
        IO.FS.removeDirAll p
      else
        IO.FS.removeFile p
    discard gone.toBaseIO

/-- The command's end. -/
def release (r : RunDir) : IO Unit := do
  remove r.dir r.lock
  try
    r.handle.unlock
  catch _ =>
    pure ()

end RunDir

end FvdepIO

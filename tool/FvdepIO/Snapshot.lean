import FvdepCore.Phase
import FvdepCore.Plan
import FvdepIO.Spawn
import FvdepIO.Sys

/-! S1's project snapshot (contract `docs/contracts/U5-sandbox.md` S1; residue `project-snapshot`):
each listed module's `A/B.lean` under the project directory, read once — every path component
opened by `openat` without following a link + `fstat`ed on its descriptor (`c/fvdep_snapshot.c`),
each step decided by the pure `FvdepCore.Phase.snapDecide` + `snapRead`, the names first by
`snapNames`. A refusal's detail (the caller's `Obs.infra io`) names the file, the component + the
cause. -/

namespace FvdepIO.Snapshot

open FvdepCore.Phase

/-- S1: `openat(dir, name, O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_NOCTTY | O_CLOEXEC)` + `fstat` →
`#[fd, st_mode & S_IFMT, st_size]`; a name other than one plain path component → `EINVAL`. -/
@[extern "fvdep_snapshot_open"]
opaque openAt (dir : UInt32) (name : @& String) : IO (Except Nat (Array Nat))

/-- The project's implementation + proof modules with their bytes, in the listed order. -/
structure Sources where
  impl : List (String × ByteArray)
  proof : List (String × ByteArray)

/-- A descriptor's bytes to its end or until more than `limit` arrived (`EINTR` retried). -/
partial def readCapped (fd : UInt32) (limit : Nat) (acc : ByteArray := .empty) :
    IO (Except Nat ByteArray) := do
  if limit < acc.size then
    return .ok acc
  match ← FvdepIO.Sys.Native.read fd (min 65536 (limit + 1 - acc.size)).toUSize with
  | .error 4 =>
    readCapped fd limit acc
  | .error e =>
    return .error e
  | .ok chunk =>
    if chunk.isEmpty then
      return .ok acc
    else
      readCapped fd limit (acc ++ chunk)

/-- A refusal's cause as text (presentation; ENXIO under `O_RDONLY` = a socket or a device without
a driver, open(2)). -/
def causeText : Refusal → String
  | .notModuleName => "is not a module name"
  | .listedTwice => "is listed twice"
  | .unopened 2 => "does not exist"
  | .unopened 6 => "is a socket or a device without a driver"
  | .unopened 40 => "is a symbolic link"
  | .unopened n => s!"could not be opened ({FvdepIO.Spawn.errnoText n})"
  | .unread n => s!"could not be read ({FvdepIO.Spawn.errnoText n})"
  | .kind .directory => "is a directory"
  | .kind .regular => "is not a directory"
  | .kind .fifo => "is a named pipe (FIFO)"
  | .kind .socket => "is a socket"
  | .kind .charDevice => "is a character device"
  | .kind .blockDevice => "is a block device"
  | .kind .link => "is a symbolic link"
  | .kind (.other m) => s!"has an unsupported file type (mode {m})"
  | .fileOver size cap => s!"has {size} bytes, over the limit of {cap} bytes per source file"
  | .totalOver total cap =>
    s!"brings the sources to {total} bytes, over the limit of {cap} bytes per project snapshot"
  | .grewFile cap => s!"grew past the limit of {cap} bytes per source file while being read"
  | .grewTotal cap => s!"grew while being read, past the limit of {cap} bytes per project snapshot"

/-- A refusal's detail at component path `here` while reading `file`. -/
def detail (file here : String) (r : Refusal) : String :=
  if here == file then s!"{file} {causeText r}" else s!"{file}: {here} {causeText r}"

/-- S1: the file the components `names` lead to from directory `dir` (`seen` = the components
above it): each opened + decided (`snapDecide`), a directory on the way descended into, the leaf
read under its cap (`snapRead`), every descriptor opened here closed on every path → its bytes + the
snapshot's new total, or the refusal + the component path it names (U8 C10 classes it). -/
def walkR (l : SourceLimits) (used : Nat) (file : String) :
    UInt32 → List String → List String → IO (Except (String × Refusal) (ByteArray × Nat))
  | _, _, [] => return .error (file, .unopened 2)
  | dir, seen, name :: rest => do
    let here := "/".intercalate (seen ++ [name])
    let (opened, fd) ←
      do
        match ← openAt dir name with
        | .error n =>
          pure (Opened.error n, none)
        | .ok #[fd, mode, size] =>
          pure (Opened.file (Kind.ofMode mode) size, some fd.toUInt32)
        | .ok _ =>
          pure (Opened.error 5, none)
    let close : IO Unit :=
      match fd with
      | some fd => discard <| FvdepIO.Sys.Native.close fd
      | none => pure ()
    tryFinally
        (do
          match snapDecide l used rest.isEmpty opened, fd with
          | .refuse r, _ =>
            return .error (here, r)
          | .descend, some fd =>
            walkR l used file fd (seen ++ [name]) rest
          | .read cap, some fd =>
            match ← readCapped fd cap with
            | .error n =>
              return .error (here, .unread n)
            | .ok bytes =>
              match snapRead l used cap bytes.size with
              | .error r =>
                return .error (here, r)
              | .ok total =>
                return .ok (bytes, total)
          | _, none =>
            return .error (here, .unopened 5))
        close

/-- S1's `walkR` with the refusal as its detail text. -/
def walk (l : SourceLimits) (used : Nat) (file : String) (dir : UInt32) (seen names : List String) :
    IO (Except String (ByteArray × Nat)) := do
  match ← walkR l used file dir seen names with
  | .ok r =>
    return .ok r
  | .error (here, r) =>
    return .error (detail file here r)

/-- S1: the snapshot of `impl` + `proof` under the project directory `root` (a link at the root
itself is the user's chosen directory, followed): the names checked first (`snapNames`), then each
module's `A/B.lean` read once (`walk`), the total counted over both lists in order → the first
refusal's detail, else the bytes. -/
def read (root : System.FilePath) (impl proof : List String) (l : SourceLimits := {}) :
    IO (Except String Sources) := do
  if let some (m, r) := snapNames (impl ++ proof) then
    return .error s!"{m} {causeText r}"
  let some p := FvdepIO.Sys.Path.ofString? root.toString
    | return .error s!"the project directory {root.toString.quote} holds a NUL character"
  match ← FvdepIO.Sys.Native.openDir p.toString with
  | .error n =>
    return .error s!"the project directory {root} could not be opened ({FvdepIO.Spawn.errnoText n})"
  | .ok rootFd =>
    tryFinally
        (do
          let mut used := 0
          let mut got : Array (String × ByteArray) := #[]
          for m in impl ++ proof do
            match ← walk l used (stem m ++ ".lean") rootFd.toUInt32 [] (snapPath m) with
            | .error d =>
              return .error d
            | .ok (bytes, total) =>
              used := total
              got := got.push (m, bytes)
          return .ok ⟨got.toList.take impl.length, got.toList.drop impl.length⟩)
        (discard <| FvdepIO.Sys.Native.close rootFd.toUInt32)

/-! ## U8 C10: the adapter's named files -/

/-- C10: an argv path's named file under the open project directory — each component in order
(`.` + empty ones dropped) opened without following a link + `fstat`ed + decided by S1's
`snapDecide` (a directory on the way descends; the last component = the leaf, read under S1's
caps), each `..` back to the directory above (above the project = no named file) → the leaf's path
+ bytes + the new total, `none` (no named file: the path ends in a directory, escapes, or meets an
`unnamed` refusal), or the refusal naming the component. `stack` = the open directories, innermost
first, each with its path (the project's = `""`). -/
def namedWalk (l : SourceLimits) (used : Nat) (stack : List (UInt32 × String)) :
    List String → IO (Except (String × Refusal) (Option (String × ByteArray × Nat)))
  | [] => return .ok none
  | c :: rest =>
    if c == "" || c == "." then namedWalk l used stack rest
    else
      if c == ".." then
        match stack with
        | _ :: below@(_ :: _) => namedWalk l used below rest
        | _ => return .ok none
      else do
        let (dir, above) := stack.headD (0, "")
        let here := if above.isEmpty then c else above ++ "/" ++ c
        let leaf := rest.all fun x => x == "" || x == "."
        let (opened, fd) ←
          do
            match ← openAt dir c with
            | .error n =>
              pure (Opened.error n, none)
            | .ok #[fd, mode, size] =>
              pure (Opened.file (Kind.ofMode mode) size, some fd.toUInt32)
            | .ok _ =>
              pure (Opened.error 5, none)
        let close : IO Unit :=
          match fd with
          | some fd => discard <| FvdepIO.Sys.Native.close fd
          | none => pure ()
        tryFinally
            (do
              match snapDecide l used leaf opened, fd with
              | .refuse r, _ =>
                return if unnamed r then .ok none else .error (here, r)
              | .descend, some fd =>
                namedWalk l used ((fd, here) :: stack) rest
              | .read cap, some fd =>
                match ← readCapped fd cap with
                | .error n =>
                  return .error (here, .unread n)
                | .ok bytes =>
                  match snapRead l used cap bytes.size with
                  | .error r =>
                    return .error (here, r)
                  | .ok total =>
                    return .ok (some (here, bytes, total))
              | _, none =>
                return .error (here, .unopened 5))
            close

/-- C10: the named files of `argv` under the project directory `root` (an absolute element names
none; `namedWalk` per element; the first capture of each path kept; S1's caps over them all) →
(path, bytes) in argv order, or the first refusal's detail naming the element + its component. -/
def namedFiles (root : String) (argv : List String) (l : SourceLimits := {}) :
    IO (Except String (List (String × ByteArray))) := do
  let some p := FvdepIO.Sys.Path.ofString? root
    | return .error s!"the project directory {root.quote} holds a NUL character"
  match ← FvdepIO.Sys.Native.openDir p.toString with
  | .error n =>
    return .error s!"the project directory {root} could not be opened ({FvdepIO.Spawn.errnoText n})"
  | .ok rootFd =>
    tryFinally
        (do
          let mut used := 0
          let mut got : Array (String × ByteArray) := #[]
          for a in argv do
            unless a.startsWith "/" do
              match ← namedWalk l used [(rootFd.toUInt32, "")] (a.splitOn "/") with
              | .error (here, r) =>
                return .error (detail a here r)
              | .ok none =>
                pure ()
              | .ok (some (path, bytes, total)) =>
                unless got.any (·.1 == path) do
                  used := total
                  got := got.push (path, bytes)
          return .ok got.toList)
        (discard <| FvdepIO.Sys.Native.close rootFd.toUInt32)

/-! ## U7 B2: the library capture (`fvdep admit`) -/

/-- B2: the names in the open directory `dir`, as read (a `dup` of it listed: `dir` stays open). -/
@[extern "fvdep_snapshot_names"]
opaque namesAt (dir : UInt32) : IO (Except Nat (Array ByteArray))

/-- B2: `st_nlink` of the open `fd` (C4's hard-link alias rule). -/
@[extern "fvdep_snapshot_nlink"]
opaque nlinkAt (fd : UInt32) : IO (Except Nat Nat)

/-- B2's running capture: the sources read, their bytes so far, the entries seen. -/
structure Cap where
  files : Array (String × ByteArray) := #[]
  used : Nat := 0
  entries : Nat := 0

/-- B2: a regular file opened as `fd` (path `here`, `size` bytes by `fstat`): one link, within S1's
caps → its bytes appended. -/
def leaf (l : SourceLimits) (fd : UInt32) (here : String) (size : Nat) (st : Cap) :
    IO (Except String Cap) := do
  match ← nlinkAt fd with
  | .error n =>
    return .error s!"{here} could not be inspected ({FvdepIO.Spawn.errnoText n})"
  | .ok 1 =>
    match snapDecide l st.used true (.file .regular size) with
    | .read cap =>
      match ← readCapped fd cap with
      | .error n =>
        return .error (detail here here (.unread n))
      | .ok bytes =>
        match snapRead l st.used cap bytes.size with
        | .error r =>
          return .error (detail here here r)
        | .ok total =>
          return .ok
              { st with
                files := st.files.push (here, bytes), used := total }
    | .refuse r =>
      return .error (detail here here r)
    | .descend =>
      return .error s!"internal: {here} descended as a file"
  | .ok k =>
    return .error s!"{here} is a hard link ({k} names: one file under two paths)"

/-- B2: the tree under the open directory `dir` (path `rel`, `depth` components): each entry
opened without following + `fstat`ed on its descriptor — a directory descends (a path past C1's 64
components is out), a regular `.lean` file is read (`leaf`), any other regular file is left out, a
link or special file anywhere refuses, naming it; ≤ 65,536 entries. -/
partial def tree (l : SourceLimits) (dir : UInt32) (rel : String) (depth : Nat) (st : Cap) :
    IO (Except String Cap) := do
  match ← namesAt dir with
  | .error n =>
    return .error s!"{rel} could not be listed ({FvdepIO.Spawn.errnoText n})"
  | .ok raw =>
    let mut names : Array String := #[]
    for b in raw do
      match String.fromUTF8? b with
      | some x =>
        names := names.push x
      | none =>
        return .error s!"{rel} holds an entry whose name is not UTF-8"
    let mut st := st
    for name in names.qsort (· < ·) do
      st := { st with entries := st.entries + 1 }
      if 65536 < st.entries then
        return .error "the library holds more than 65,536 entries"
      let here := rel ++ "/" ++ name
      match ← openAt dir name with
      | .error n =>
        return .error (detail here here (.unopened n))
      | .ok #[fd, mode, size] =>
        let fd := fd.toUInt32
        let r ←
          tryFinally
              (do
                match Kind.ofMode mode with
                | .directory =>
                  if 63 ≤ depth then
                    pure (.ok st)
                  else
                    tree l fd here (depth + 1) st
                | .regular =>
                  if name.endsWith ".lean" then
                    leaf l fd here size st
                  else
                    pure (.ok st)
                | k =>
                  pure (.error (detail here here (.kind k))))
              (discard <| FvdepIO.Sys.Native.close fd)
        match r with
        | .error e =>
          return .error e
        | .ok s' =>
          st := s'
      | .ok _ =>
        return .error s!"internal: {here}: an unexpected stat answer"
    return .ok st

/-- B2: one root entry of the library (`name` under the open root): absent = left out, else a
regular file read (`leaf`) or a directory captured (`tree`). -/
def rootEntry (l : SourceLimits) (root : UInt32) (name : String) (dirs : Bool) (st : Cap) :
    IO (Except String Cap) := do
  match ← openAt root name with
  | .error 2 =>
    return .ok st
  | .error n =>
    return .error (detail name name (.unopened n))
  | .ok #[fd, mode, size] =>
    let fd := fd.toUInt32
    tryFinally
        (match Kind.ofMode mode, dirs with
        | .directory, true => tree l fd name 1 st
        | .regular, false => leaf l fd name size st
        | k, _ => pure (.error (detail name name (.kind k))))
        (discard <| FvdepIO.Sys.Native.close fd)
  | .ok _ =>
    return .error s!"internal: {name}: an unexpected stat answer"

/-- B2: `lean-toolchain` under the open root — a regular file of one link (C4's rule, like every
captured file: `leaf`), ≤ 64 KiB → its bytes; absent or another kind = its refusal. -/
def toolchainFile (root : UInt32) : IO (Except String ByteArray) := do
  let name := "lean-toolchain"
  match ← openAt root name with
  | .error n =>
    return .error (detail name name (.unopened n))
  | .ok #[fd, mode, size] =>
    let fd := fd.toUInt32
    tryFinally
        (match Kind.ofMode mode with
        | .regular => do
          match ← leaf { fileBytes := 65536, totalBytes := 65536 } fd name size {} with
          | .ok s =>
            match s.files.toList with
            | [(_, b)] =>
              pure (.ok b)
            | _ =>
              pure (.error s!"internal: {name}: no bytes captured")
          | .error e =>
            pure (.error e)
        | k => pure (.error (detail name name (.kind k))))
        (discard <| FvdepIO.Sys.Native.close fd)
  | .ok _ =>
    return .error s!"internal: {name}: an unexpected stat answer"

/-- U7 B2: the library's sources at `root`, read once through descriptors: `lean-toolchain`
(≤ 64 KiB), the roots `Fvdep.lean`, `FvdepPreview.lean`, `FvdepProofs.lean`, every `.lean` under
`Fvdep/`, `FvdepPreview/`, `FvdepProofs/` (S1's caps over them all), in path order. -/
def capture (root : System.FilePath) (l : SourceLimits := {}) :
    IO (Except String FvdepCore.Admit.Sigma) := do
  let some p := FvdepIO.Sys.Path.ofString? root.toString
    | return .error s!"the library directory {root.toString.quote} holds a NUL character"
  match ← FvdepIO.Sys.Native.openDir p.toString with
  | .error n =>
    return .error s!"the library directory {root} could not be opened ({FvdepIO.Spawn.errnoText n})"
  | .ok rootFd =>
    let fd := rootFd.toUInt32
    tryFinally
        (do
          let tc ←
            match ← toolchainFile fd with
            | .ok b =>
              pure b
            | .error d =>
              return .error d
          let mut st : Cap := {}
          for (name, dirs) in
            [("Fvdep.lean", false), ("FvdepPreview.lean", false), ("FvdepProofs.lean", false),
              ("Fvdep", true), ("FvdepPreview", true), ("FvdepProofs", true)] do
            match ← rootEntry l fd name dirs st with
            | .error e =>
              return .error e
            | .ok s' =>
              st := s'
          return .ok ⟨tc, (st.files.qsort fun a b => a.1 < b.1).toList⟩)
        (discard <| FvdepIO.Sys.Native.close fd)

end FvdepIO.Snapshot

import FvdepCore.Project
import FvdepIO.Snapshot
import FvdepIO.Sys
import FvdepIO.Toml

/-! Project selection, the residue (contract `docs/contracts/U5b-oracle.md` P1–P2; ledger residue
`library-store`'s filesystem reads): each candidate's `fvdep.toml` observed with `lstat` (never
followed, never opened), then the chosen manifest read through U3's reader. The decision =
`FvdepCore.Project.selectProject`. -/

namespace FvdepIO.Project

open FvdepCore.Project

/-- P1: what `dir/fvdep.toml` is by `lstat`: a regular file, a link, anything else = special; no
such file (`ENOENT`, or `ENOTDIR`: `dir` is no directory) = absent; any other failure = a fault
(U8 Q1: never read as absence). -/
def found (dir : System.FilePath) : IO Found :=
  tryCatch
    (do
      match (← (dir / "fvdep.toml").symlinkMetadata).type with
      | .file =>
        return .file
      | .symlink =>
        return .link
      | _ =>
        return .special)
    fun
    | .noFileOrDirectory .. | .inappropriateType _ 20 _ => pure .absent
    | e => pure (.fault (FvdepCore.Doc.escapeControls (toString e)))

/-- `d` and each of its ancestors, nearest first. -/
partial def ancestors (d : System.FilePath) : List System.FilePath :=
  match d.parent with
  | some p => if p == d then [d] else d :: ancestors p
  | none => [d]

/-- P1's observation: `--project <dir>` (its manifest's kind) or the working directory's
ancestors, nearest first, each with its manifest's kind. -/
def observe (explicit : Option String) : IO Seen := do
  match explicit with
  | some d =>
    return .explicit d (← found d)
  | none =>
    return .ancestors (← (ancestors (← IO.currentDir)).mapM fun d => return (d.toString, ← found d))

/-- A manifest refusal: U3's public code + detail, naming the file. -/
def refusal (file : String) (e : FvdepCore.Manifest.ReadError) : String :=
  s!"infra {e.code.spelling}: {file}: {e.detail}"

/-- P2: the chosen project's pin: its `fvdep.toml` read (at most `maxBytes` + 1 bytes: a larger one
is refused like the text stage's `too_large`), then U3's reader (text stage, Lake's parse,
`validate`) → `[library] commit`, or the refusal (exit 2). -/
def pin (dir : String) : IO (Except String String) := do
  let file := s!"{dir}/fvdep.toml"
  match FvdepIO.Sys.Path.ofString? dir, FvdepIO.Sys.Name.ofString? "fvdep.toml" with
  | some p, some n =>
    match ← FvdepIO.Sys.readFile p n (FvdepCore.Manifest.maxBytes + 1) with
    | .ok (some b) =>
      match ← FvdepIO.Toml.readManifest b with
      | .ok m =>
        return .ok (toString m.library)
      | .error e =>
        return .error (refusal file e)
    | .ok none =>
      return .error s!"No fvdep.toml found in {dir}."
    | .error e =>
      if e.cause matches .tooLarge then
        return .error (refusal file (.text .tooLarge))
      return .error s!"infra io: {file} could not be read: {e.reason}"
  | _, _ =>
    return .error s!"infra io: {file}: a path with NUL"

/-- U8 Q2: the project file `name` in `dir` — `openat` with `O_NOFOLLOW | O_NONBLOCK` + `fstat` (U5
S1's primitive; `fileDecide` + `fileRead` decide), every descriptor closed on every path. -/
def file (dir name : String) (cap : Nat) : IO FileObs := do
  let some p := FvdepIO.Sys.Path.ofString? dir
    | return .fault s!"the directory {dir.quote} holds a NUL character"
  match ← FvdepIO.Sys.Native.openDir p.toString with
  | .error n =>
    return .fault s!"the directory could not be opened ({FvdepIO.Spawn.errnoText n})"
  | .ok d =>
    let dfd := d.toUInt32
    tryFinally
        (do
          match ← FvdepIO.Snapshot.openAt dfd name with
          | .error n =>
            match fileDecide cap (.error n) with
            | .done o =>
              return o
            | _ =>
              return .fault (FvdepIO.Snapshot.causeText (.unopened n))
          | .ok #[fd, mode, size] =>
            let ffd := fd.toUInt32
            tryFinally
                (match fileDecide cap (.file (FvdepCore.Phase.Kind.ofMode mode) size) with
                | .done o => return o
                | .fault n => return .fault (FvdepIO.Snapshot.causeText (.unopened n))
                | .read => do
                  match ← FvdepIO.Snapshot.readCapped ffd cap with
                  | .ok b =>
                    return fileRead cap b
                  | .error n =>
                    return .fault (FvdepIO.Snapshot.causeText (.unread n)))
                (discard <| FvdepIO.Sys.Native.close ffd)
          | .ok _ =>
            return .fault "internal: openat answered an unexpected shape")
        (discard <| FvdepIO.Sys.Native.close dfd)

end FvdepIO.Project

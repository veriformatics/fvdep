import FvdepCore.Evidence
import FvdepCore.Index.Command
import FvdepCore.Index.Doc
import FvdepCore.Library
import FvdepCore.Project

/-! U8 Q (contract `docs/contracts/U8-workflow.md` Q1–Q6): the project + its files as pure
decisions over the effects' observations — each stop typed (interface §6's code, the JSON detail,
the one stderr line). Presentation = the lines; the claims bind the codes + the order. -/

namespace FvdepCore.Workflow

open FvdepCore.Doc (PublicCode)
open FvdepCore.Evidence (Code Infra)
open FvdepCore.Project (Choice FileObs)

/-- A stop before (or outside) a module: interface §6's code, the `--json` detail, its stderr
line. -/
structure Stop where
  code : PublicCode
  detail : String
  line : String
  deriving DecidableEq, Repr

/-- A stop whose line is its detail (§1's exact messages). -/
def Stop.plain (c : PublicCode) (d : String) : Stop := ⟨c, d, d⟩

/-- An infrastructure stop: `infra <code>: <detail>`. -/
def Stop.infra (c : PublicCode) (d : String) : Stop := ⟨c, d, s!"infra {c.spelling}: {d}"⟩

/-- Interface §6's code of an infrastructure cause. -/
def publicOf : Infra → PublicCode
  | .sandboxSetup => .sandboxSetup
  | .toolMissing => .toolMissing
  | .adapter => .adapter
  | .fetchFailed => .fetchFailed
  | .io => .io

/-- Interface §6's code of a reason code (the spelling = `codeWord`'s). -/
def publicCode : Code → PublicCode
  | .profileConstruct => .profileConstruct
  | .importNotAllowed => .importNotAllowed
  | .reservedModule => .reservedModule
  | .buildFailed => .buildFailed
  | .statementMismatch => .statementMismatch
  | .graphMismatch => .graphMismatch
  | .axiom => .axiom
  | .kernelReject => .kernelReject
  | .kernelCrash => .kernelCrash
  | .kernelTimeout => .kernelTimeout
  | .kernelDecline => .kernelDecline
  | .sandboxSetup => .sandboxSetup
  | .toolMissing => .toolMissing
  | .adapter => .adapter
  | .fetchFailed => .fetchFailed
  | .io => .io
  | .internal => .internal
  | .mismatch => .mismatch

/-- Q5: L's typed refusal as the command's stop (never a rendered line read back) — a fetch failure
= `fetch_failed` (its line = its detail), a store fault = `io` (`infra io: <detail>`). -/
def snapStop (r : FvdepCore.Library.Refusal) : Stop :=
  match r with
  | .failed _ | .never _ => .plain .fetchFailed r.line
  | .store d => .infra .io d

/-- Interface §1's message outside a project. -/
def noProject : String := "No fvdep.toml found. Run \"fvdep init\" in your project directory."

/-- A project file found where a regular file must be. -/
def irregular (file : String) (k : FvdepCore.Phase.Kind) : String :=
  if k == .link then s!"{file} is a link (never followed)" else s!"{file} is not a regular file"

/-- Q1 (`check`, `status`, `lock`): the project directory, else its stop — none found (search or
`--project`) = `no_project`; a link, special file or `lstat` fault = `io` naming it. -/
def projectDir : Choice → Except Stop String
  | .project d => .ok d
  | .none | .refuse (.notFound _) => .error (.plain .noProject noProject)
  | .refuse (.irregular d f) =>
    .error (.infra .io (irregular s!"{d}/fvdep.toml" (if f == .link then .link else .other 0)))
  | .refuse (.fault d r) => .error (.infra .io s!"{d}/fvdep.toml could not be examined: {r}")

/-- Q3: U3 T's refusal naming the manifest (its code: `schema`, `internal` for `ofLake`'s key). -/
def manifestStop (dir : String) (e : FvdepCore.Manifest.ReadError) : Stop :=
  .infra e.code s!"{dir}/fvdep.toml: {e.detail}"

/-- Q3 before Lake's parse: the manifest's text (U3 T1's text stage), else its stop; absent at the
read = no project (the selection saw it, the read did not). -/
def manifestText (dir : String) : FileObs → Except Stop String
  | .bytes b =>
    match FvdepCore.Manifest.textStage b with
    | .ok t => .ok t
    | .error e => .error (manifestStop dir (.text e))
  | .tooLarge => .error (manifestStop dir (.text .tooLarge))
  | .absent => .error (.plain .noProject noProject)
  | .nonregular k => .error (.infra .io (irregular s!"{dir}/fvdep.toml" k))
  | .fault r => .error (.infra .io s!"{dir}/fvdep.toml could not be read: {r}")

/-- Q3 after Lake's parse: `validate`'s typed manifest, else its stop. -/
def manifestOf (dir : String) :
    Except FvdepCore.Manifest.ParseError FvdepCore.Manifest.Tree →
      Except Stop FvdepCore.Manifest.ManifestFile
  | .ok t =>
    match FvdepCore.Manifest.validate t with
    | .ok m => .ok m
    | .error e => .error (manifestStop dir (.schema e))
  | .error e => .error (manifestStop dir (.parse e))

/-- Q4's cap (bytes) on the lock's read + its encoded write. -/
def lockBytes : Nat := 1048576

/-- Q4: the lock (`none` = absent), else its stop — a link or special file, a fault = `io`; over
the cap = `schema` `too_large`; D4's refusal = `schema` + its pointer. -/
def lockOf (dir : String) : FileObs → Except Stop (Option FvdepCore.Status.Lock)
  | .absent => .ok none
  | .nonregular k => .error (.infra .io (irregular s!"{dir}/fvdep.lock" k))
  | .fault r => .error (.infra .io s!"{dir}/fvdep.lock could not be read: {r}")
  | .tooLarge => .error (.infra .schema s!"{dir}/fvdep.lock: too_large")
  | .bytes b =>
    match FvdepCore.Doc.decodeLock b with
    | .ok l => .ok (some l)
    | .error e => .error (.infra .schema s!"{dir}/fvdep.lock: {e.render}")

/-- Q5: a snapshot's toolchain refusal (§1's message, `toolchain`; `none` = this fvdep's). -/
def toolchainOf (s : FvdepCore.Oracle.Snap) : Option Stop :=
  (FvdepCore.Library.toolchainRefusal s.commit (FvdepCore.Index.Command.textOfBytes s.toolchain)
        FvdepCore.Index.Command.toolchain).map
    (.plain .toolchain ·)

/-- Q5: a snapshot's `index.json` (U4 C6 + U10 I4: outside schemas 1 and 2 = `schema`). -/
def indexOf (s : FvdepCore.Oracle.Snap) : Except Stop FvdepCore.Index.IndexFile :=
  match FvdepCore.Index.decodeIndex s.index with
  | .ok i => .ok i
  | .error e =>
    .error
      (.infra .schema
        (s!"the library snapshot {s.commit} holds an index.json outside schemas 1 and 2: " ++
          e.render))

/-- Q5 after the snapshot: the toolchain check, then the pinned tree's `index.json`. -/
def libraryOf (s : FvdepCore.Oracle.Snap) : Except Stop FvdepCore.Index.IndexFile :=
  match toolchainOf s with
  | some st => .error st
  | none => indexOf s

/-- Q6: Lake's lock names `fvdep` at `rev` when its first `packages` entry named `fvdep` is a git
package whose `rev` is 40 lowercase hex. -/
def lakeRev : FvdepCore.Json.Value → Option String
  | .obj ms =>
    match ms.lookup "packages" with
    | some (.arr ps) =>
      ps.findSome? fun
        | .obj p =>
          match p.lookup "name", p.lookup "type", p.lookup "rev" with
          | some (.str "fvdep"), some (.str "git"), some (.str r) =>
            if r.length == 40 && r.toList.all FvdepCore.Doc.isLowerHex then some r else none
          | _, _, _ => none
        | _ => none
    | _ => none
  | _ => none

/-- Q6: `lake-manifest.json`'s stderr line (`none` = no line): another pin → §1's warning; a link or
special file → never read; unreadable, over 1 MiB or malformed → not compared. Never an exit
change. -/
def lakeLine (pin : String) : FileObs → Option String
  | .absent => none
  | .nonregular _ => some "lake-manifest.json is not a regular file; the Lake pin was not compared."
  | .fault r => some s!"lake-manifest.json could not be read: {r}; the Lake pin was not compared."
  | .tooLarge =>
    some "lake-manifest.json could not be read: it passes 1 MiB; the Lake pin was not compared."
  | .bytes b =>
    match FvdepCore.Json.decode b with
    | .error _ =>
      some "lake-manifest.json could not be read: it is not JSON; the Lake pin was not compared."
    | .ok v =>
      match lakeRev v with
      | some x =>
        if x == pin then none
        else
          some
            (s!"Your Lake package requires fvdep at {x}; fvdep checks {pin}. " ++
              s!"Update the requirement to {pin}.")
      | none => none

end FvdepCore.Workflow

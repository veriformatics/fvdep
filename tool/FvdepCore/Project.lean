import FvdepCore.FileKind

/-! Project selection, the pure part (contract `docs/contracts/U5b-oracle.md` P1–P3 + U8 Q1):
`--project <dir>`, else the nearest ancestor of the working directory holding `fvdep.toml`. The
residue observes each candidate's `fvdep.toml` with `lstat` (never followed); a project file's read
= U8 Q2's reader (`FileObs`). -/

namespace FvdepCore.Project

/-- P1: what a directory's `fvdep.toml` is (`lstat`: a link is never followed); `fault` = an `lstat`
failure other than "no such file" (U8 Q1: never read as absence). -/
inductive Found where
  | absent
  | file
  | link
  | special
  | fault (reason : String)
  deriving DecidableEq, Repr

/-- P1: the observation — `--project <dir>` with its manifest's kind, or the working directory's
ancestors nearest first, each with its manifest's kind. -/
inductive Seen where
  | explicit (dir : String) (found : Found)
  | ancestors (dirs : List (String × Found))
  deriving DecidableEq, Repr

/-- P3 + U8 Q1: why a selection refuses — `--project <dir>` without `fvdep.toml`, a manifest that
is a link or special file, a candidate's `lstat` fault (each a typed cause; texts = each command's
presentation). -/
inductive Refused where
  | notFound (dir : String)
  | irregular (dir : String) (found : Found)
  | fault (dir reason : String)
  deriving DecidableEq, Repr

/-- P1 + P3: no project, a project directory, or a refusal (exit 2). -/
inductive Choice where
  | none
  | project (dir : String)
  | refuse (r : Refused)
  deriving DecidableEq, Repr

/-- A candidate's manifest as P3 judges it: a regular file → the project; absent → (explicit) not
found; a fault → the fault; a link or special file → irregular. -/
def judgeFound (d : String) : Found → Choice
  | .file => .project d
  | .absent => .refuse (.notFound d)
  | .fault r => .refuse (.fault d r)
  | f => .refuse (.irregular d f)

/-- P3: `--project` → that directory (its manifest absent, a link, special or a fault = refused);
else the first ancestor whose manifest is not absent: a regular file → its directory, anything else
→ refused; none → no project. -/
def selectProject : Seen → Choice
  | .explicit d f => judgeFound d f
  | .ancestors ds =>
    match ds.find? (·.2 != .absent) with
    | none => .none
    | some (d, f) => judgeFound d f

/-! ## U8 Q2: a project file as the reader found it -/

/-- Q2: one project file read by `openat(dir, name, O_RDONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC |
O_NOCTTY)` + `fstat` (U5 S1's primitive): absent (`ENOENT` alone), its bytes (a regular file within
the cap), a link or another kind (never followed, never read; a FIFO never blocks), more than the
cap, or another failure's reason. -/
inductive FileObs where
  | absent
  | bytes (b : ByteArray)
  | nonregular (kind : FvdepCore.Phase.Kind)
  | tooLarge
  | fault (reason : String)

/-- Q2's step after `openat` + `fstat`: done (the observation) or read the regular file, at most
`cap` + 1 bytes (`fileRead` decides). An `openat` error: `ENOENT` (2) = absent, `ELOOP` (40: a link
under `O_NOFOLLOW`) = a link, `ENXIO` (6: under `O_RDONLY` a socket or a device node without a
driver, open(2) — a special file `open` refuses before `fstat` can name its kind) = a socket; any
other = a fault (its reason rendered by the residue). -/
inductive FileStep where
  | done (o : FileObs)
  | fault (errno : Nat)
  | read

def fileDecide (cap : Nat) : FvdepCore.Phase.Opened → FileStep
  | .error 2 => .done .absent
  | .error 40 => .done (.nonregular .link)
  | .error 6 => .done (.nonregular .socket)
  | .error n => .fault n
  | .file .regular size => if cap < size then .done .tooLarge else .read
  | .file k _ => .done (.nonregular k)

/-- Q2: a regular file's read of at most `cap` + 1 bytes → its bytes, or `tooLarge` (it grew past
the cap after `fstat`). -/
def fileRead (cap : Nat) (b : ByteArray) : FileObs := if cap < b.size then .tooLarge else .bytes b

end FvdepCore.Project

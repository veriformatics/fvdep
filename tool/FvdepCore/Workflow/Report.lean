import FvdepCore.Workflow.Check

/-! `fvdep list`, `show` + `brief` as plans (contract `docs/contracts/U8-workflow.md` R + J): R1's
snapshot (`select`, shared) — inside a project (Q1) its pin (Q3: the manifest's read, Lake's parse +
validation), else the library source's head (L: a fallback to the last fetched head = its notice on
stderr, first) — then Q5's `libraryOf` (the toolchain check, `index.json` in schema 1) + the
snapshot's commit, then the command. R2 `list`: per operation id its latest version over the
decoded index's order (C6: ids ascending, then versions numerically) with its proven + total
obligation counts; profiles: none in schema 1 (U10), so `--previews` adds none; text = one line
per row, `--json` = J's envelope. No write + no writer lock: R's commands capture no project source
+ build nothing for a verdict (no W1 check, as `init`). -/

namespace FvdepCore.Workflow.Report

open FvdepCore FvdepCore.Status FvdepCore.Workflow.Check
open FvdepCore.Index.Command (lines)

/-! ## R1: the snapshot -/

/-- Q5 after the snapshot's notice: `libraryOf`, the commit, then `k`. -/
def afterNotice (stop : Stop → Plan UInt32)
    (k : Ids.Commit → FvdepCore.Index.IndexFile → FvdepCore.Oracle.Snap → Plan UInt32)
    (s : FvdepCore.Oracle.Snap) : Plan UInt32 :=
  match libraryOf s with
  | .error st => stop st
  | .ok i =>
    match Ids.Commit.parse s.commit with
    | none => stop (internalStop "the snapshot's commit")
    | some c => k c i s

/-- Q5 over the served snapshot: its notice first (stderr), then `afterNotice`. -/
def served (stop : Stop → Plan UInt32)
    (k : Ids.Commit → FvdepCore.Index.IndexFile → FvdepCore.Oracle.Snap → Plan UInt32)
    (s : FvdepCore.Oracle.Snap) : Plan UInt32 :=
  match s.notice with
  | some n => .step (.err (lines [n])) fun _ => afterNotice stop k s
  | none => afterNotice stop k s

/-- L: the pin (a project's) or the head. -/
def fetch (stop : Stop → Plan UInt32)
    (k : Ids.Commit → FvdepCore.Index.IndexFile → FvdepCore.Oracle.Snap → Plan UInt32)
    (lim : Limits) (pin : Option String) : Plan UInt32 :=
  .step (.snapshot pin lim.library) fun
    | .snapshot (.ok s) => served stop k s
    | .snapshot (.error r) => stop (snapStop r)
    | _ => stop (internalStop "the library snapshot")

/-- Q3: the manifest's text, Lake's parse, validation → the pin. -/
def fromDir (stop : Stop → Plan UInt32)
    (k : Ids.Commit → FvdepCore.Index.IndexFile → FvdepCore.Oracle.Snap → Plan UInt32)
    (lim : Limits) (dir : String) : Plan UInt32 :=
  .step (.file dir "fvdep.toml" (FvdepCore.Manifest.maxBytes + 1)) fun
    | .file o =>
      match manifestText dir o with
      | .error st => stop st
      | .ok text =>
        .step (.parse text) fun
          | .parse r =>
            match manifestOf dir r with
            | .error st => stop st
            | .ok mf => fetch stop k lim (some (toString mf.library))
          | _ => stop (internalStop "the manifest parse")
    | _ => stop (internalStop "the manifest read")

/-- R1: Q1's selection — no project = the head, a project = its pin, a refusal = `projectDir`'s
stop. -/
def select (stop : Stop → Plan UInt32)
    (k : Ids.Commit → FvdepCore.Index.IndexFile → FvdepCore.Oracle.Snap → Plan UInt32)
    (lim : Limits) (project : Option String) : Plan UInt32 :=
  .step (.project project) fun
    | .project seen =>
      match FvdepCore.Project.selectProject seen with
      | .none => fetch stop k lim none
      | .project dir => fromDir stop k lim dir
      | .refuse r =>
        match projectDir (.refuse r) with
        | .error st => stop st
        | .ok _ => stop (internalStop "the project selection")
    | _ => stop (internalStop "the project observation")

/-! ## R2: `list` -/

/-- R2: a parsed `list` line — `--previews`, `--json`, `--project <dir>`. -/
structure ListArgs where
  previews : Bool := false
  json : Bool := false
  project : Option String := none
  deriving DecidableEq, Repr

/-- R2: one row — an operation id at its latest version + its obligation counts. -/
structure Row where
  id : Ids.ModuleId
  version : Ids.EntryVersion
  proven : Nat
  total : Nat
  deriving DecidableEq, Repr

/-- The row of an operation: its proven obligations + all of them. -/
def rowOf (o : FvdepCore.Index.Operation) : Row :=
  ⟨o.id, o.version, (o.obligations.filter fun b => b.status == .proven).length,
    o.obligations.length⟩

/-- The last operation of each run of equal id texts: over C6's order (the decoded index: ids
ascending, then versions numerically) = each id's latest version (claim `listRows`). -/
def latest : List FvdepCore.Index.Operation → List FvdepCore.Index.Operation
  | a :: b :: rest =>
    if toString a.id == toString b.id then latest (b :: rest) else a :: latest (b :: rest)
  | ops => ops

/-- R2's rows. -/
def rows (ops : List FvdepCore.Index.Operation) : List Row := (latest ops).map rowOf

/-- R2's text line of a row. -/
def Row.line (r : Row) : String := s!"{r.id}@{r.version}  {r.proven}/{r.total} obligations proven"

/-- J2's object of a row (interface §6, keys ascending). -/
def Row.toJson (r : Row) : FvdepCore.Json.Value :=
  .obj
    [("id", .str (toString r.id)),
      ("obligations", .obj [("proven", .int r.proven), ("total", .int r.total)]),
      ("version", .str (toString r.version))]

/-- J2: `list`'s default result (a stop). -/
def emptyResult : List (String × FvdepCore.Json.Value) :=
  [("operations", .arr []), ("profiles", .arr [])]

/-- J2: the rows' envelope before its layout check — the served commit as the status snapshot's
commit, no trusted base. -/
def envelopeOf (c : Ids.Commit) (rs : List Row) : FvdepCore.Doc.Envelope :=
  { command := .list
    exit := .ok
    error := none
    result := [("operations", .arr (rs.map Row.toJson)), ("profiles", .arr [])]
    status := ⟨some c, none, none⟩
    trusted := [] }

/-- J2's layout check at the producer: a document outside schema 1's layout = fvdep's own fault —
`internal`, exit 2, the default result, the served commit kept. Unreached in every tested run: the
decoded index's caps bound its strings. -/
def envelope (c : Ids.Commit) (rs : List Row) : FvdepCore.Doc.Envelope :=
  let e := envelopeOf c rs
  if e.wellFormed then e
  else
    { e with
      exit := .failure
      error := some ⟨.internal, "the --json document does not fit schema 1"⟩
      result := emptyResult
      status := ⟨e.status.commit, none, none⟩
      trusted := [] }

/-- J2: a stop's envelope (no status snapshot reached). -/
def stopEnvelope (st : Stop) : FvdepCore.Doc.Envelope :=
  { command := .list
    exit := .failure
    error := some ⟨st.code, st.detail⟩
    result := emptyResult
    status := ⟨none, none, none⟩
    trusted := [] }

/-- A stop: its line on stderr, exit 2; `--json` (J1): then its envelope, the last write. -/
def stopped (json : Bool) (st : Stop) : Plan UInt32 :=
  if json then
    .step (.err (lines [st.line])) fun _ =>
      .step (.outBytes (jsonLine (stopEnvelope st))) fun _ => .pure 2
  else FvdepCore.Index.Command.stop [st.line] 2

/-- R2's writes: text = the rows' lines on stdout, exit 0; `--json` = their envelope, its exit. -/
def finish (json : Bool) (c : Ids.Commit) (i : FvdepCore.Index.IndexFile) : Plan UInt32 :=
  if json then
    .step (.outBytes (jsonLine (envelope c (rows i.operations)))) fun _ =>
      .pure (envelope c (rows i.operations)).exit.code
  else .step (.out (lines ((rows i.operations).map Row.line))) fun _ => .pure 0

/-- `fvdep list [--previews] [--json]`: R1, then R2's writes. -/
def listPlan (lim : Limits) (a : ListArgs) : Plan UInt32 :=
  select (stopped a.json) (fun c i _ => finish a.json c i) lim a.project

/-- Human-facing usage text of `fvdep list`. -/
def listUsage : String :=
  "Usage: fvdep list [--previews] [--json] [--project <dir>]\n\n" ++
    "Lists each library operation at its latest version with its proven obligations.\n" ++
    "Inside a project, it reads the library commit that fvdep.toml pins.\n" ++
    "Outside a project, it reads the current head of the library source\n" ++
    "(FVDEP_LIBRARY_URL).\n\n" ++
    "Options:\n" ++
    "  --previews       Also list the preview profiles.\n" ++
    "  --json           Print the result as one JSON document (schema 1).\n" ++
    "  --project <dir>  Use the project in <dir> (before or after the command).\n" ++
    "  --help           Show this help.\n"

end FvdepCore.Workflow.Report

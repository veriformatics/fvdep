import FvdepCore.Scan.Cargo
import FvdepCore.Scan.Lake
import FvdepCore.Scan.Npm
import FvdepCore.Scan.Pnpm
import FvdepCore.Scan.Rows
import FvdepCore.Scan.Uv
import FvdepCore.Workflow.Report
import Std.Data.HashSet

/-! `fvdep scan [<dir>] [--json]` as a plan (contract `docs/contracts/U12-scan.md` A, E, K, L8, B4,
O): E1's places (the scanned directory + the cache root, before any fetch), R1's snapshot (U8 R1,
shared with `list`: its notice first), E2's status snapshot (the library source's lifecycle record),
the five lock files in A3's order (each through its reader, all or nothing), K over every
occurrence, L8's rows per file (files in A3's order), B4 over the rows, then O's writes. Builds
nothing, takes no writer lock, runs no package code. -/

namespace FvdepCore.Workflow.Scan

open FvdepCore FvdepCore.Scan
open FvdepCore.Project (FileObs)
open FvdepCore.Workflow.Check (ask internalStop StatusHead keptState)
open FvdepCore.Doc.Answer (jsonLine)
open FvdepCore.Index.Command (lines)

/-- A1: a parsed `scan` line — the directory operand, `--json`, `--project <dir>`. -/
structure Args where
  dir : Option String := none
  json : Bool := false
  project : Option String := none
  deriving DecidableEq, Repr

/-! ## A3: the lock files -/

/-- A3: a lock file's format. -/
inductive Format where
  | pnpm
  | npm
  | cargo
  | uv
  | lake
  deriving DecidableEq, Repr

/-- A3: the formats in their order. -/
def formats : List Format := [.pnpm, .npm, .cargo, .uv, .lake]

/-- A3: a format's lock file name. -/
def Format.name : Format → String
  | .pnpm => "pnpm-lock.yaml"
  | .npm => "package-lock.json"
  | .cargo => "Cargo.lock"
  | .uv => "uv.lock"
  | .lake => "lake-manifest.json"

/-- F1–F5: a format's reader. -/
def Format.read : Format → ByteArray → Except String (List Occurrence)
  | .pnpm => Pnpm.read
  | .npm => Npm.read
  | .cargo => Cargo.read
  | .uv => Uv.read
  | .lake => Lake.read

/-- B1: a lock file's cap (S1's read cap). -/
def fileCap : Nat := 16777216

/-- O2: a lock file's label — `<dir>/<name>` with the operand as written, `<name>` without one. -/
def label (dir : Option String) (f : Format) : String :=
  match dir with
  | some d => s!"{d}/{f.name}"
  | none => f.name

/-! ## O: texts + the envelope -/

/-- O1: a scope's text. -/
def scopeText (direct : Bool) : String := if direct then "direct" else "indirect"

/-- O1: a covered or conditional row's counts. -/
def countText : Option (Nat × Nat) → String
  | some (k, n) => s!" {k}/{n} operations"
  | none => ""

/-- O1: K3's not-observed texts after `assumes:` (none = nothing). -/
def assumesText : List String → String
  | [] => ""
  | xs => "  assumes: " ++ "; ".intercalate xs

/-- O1: the first suggestion after `suggestion:` (none = nothing). -/
def suggestionText : List String → String
  | s :: _ => s!"  suggestion: {s}"
  | [] => ""

/-- O1: a resolved row's verdict text. -/
def verdictText (ver : Option String) (cls : Class) (v : Verdict) : String :=
  match v.coverage with
  | .covered => "covered" ++ countText v.operations
  | .conditional => "conditional" ++ countText v.operations ++ assumesText v.assumes
  | .preview => "preview" ++ assumesText v.assumes
  | .notCovered =>
    match ver with
    | none => "not covered (no locked version)"
    | some _ =>
      if cls == .registry then "not covered" ++ suggestionText v.suggestions
      else s!"not covered ({cls.text})"
  | .unresolved => "unresolved"

/-- O1: a row's text line (§1's line rule applies at the write). -/
def lineOf (r : FvdepCore.Scan.Row) : String :=
  match r.subject with
  | .resolved (some v) cls =>
    s!"{r.eco.text}:{r.package}@{v}  {scopeText r.direct}  {verdictText (some v) cls r.verdict}"
  | .resolved none cls =>
    s!"{r.eco.text}:{r.package}  {scopeText r.direct}  {verdictText none cls r.verdict}"
  | .unresolved g => s!"{r.eco.text}:{r.package} {g}  unresolved"

/-- O2: the result of no row (a stop's). -/
def emptyResult : List (String × Json.Value) := [("dependencies", .arr [])]

/-- O2: the rows' envelope before its layout check — E2's head, no trusted base. -/
def envelopeOf (head : StatusHead) (rs : List FvdepCore.Scan.Row) : Doc.Envelope :=
  { command := .scan
    exit := .ok
    error := none
    result := [("dependencies", .arr (rs.map FvdepCore.Scan.Row.json))]
    status := head.state
    trusted := [] }

/-- J2's layout check at the producer: a document outside schema 1 = fvdep's own fault —
`internal`, exit 2, no rows, the head's commit + a UTC fetch time kept. Unreached in every tested
run: B4 bounds the rows' strings + integers, a record's fetch time is UTC (U11 L3). -/
def envelope (head : StatusHead) (rs : List FvdepCore.Scan.Row) : Doc.Envelope :=
  let e := envelopeOf head rs
  if e.wellFormed then e
  else
    { e with
      exit := .failure
      error := some ⟨.internal, "the --json document does not fit schema 1"⟩
      result := emptyResult
      status := keptState e.status
      trusted := [] }

/-- O2: a stop's envelope (no status: a stop reports no row). -/
def stopEnvelope (st : Stop) : Doc.Envelope :=
  { command := .scan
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
  else Index.Command.stop [st.line] 2

/-- F4 U8: the package names holding a locked alternative, each once. -/
def altCount (occs : List Occurrence) : Nat :=
  (Std.HashSet.ofList
        (occs.filterMap fun o =>
          match o with
          | .resolved _ p _ _ obs _ => if obs.alternative then some p else none
          | .unresolved .. => none) :
      Std.HashSet String).size

/-- O3: F4 U8's notice of each lock file holding alternatives, in file order. -/
def altLines (files : List (String × List Occurrence)) : List String :=
  files.filterMap fun x =>
    if altCount x.2 == 0 then none
    else
      some
        (s!"{x.1} locks alternatives of {altCount x.2} packages; " ++
          "scan lists every locked alternative.")

/-- O2 + O3 on a completed report: stderr = E2's status line, then the alternatives notices; text =
the rows' lines on stdout, exit 0; `--json` = the envelope, the last write, its exit. -/
def finish (json : Bool) (head : StatusHead) (files : List (String × List Occurrence))
    (rs : List FvdepCore.Scan.Row) : Plan UInt32 :=
  .step (.err (lines (head.line :: altLines files))) fun _ =>
    if json then
      let e := envelope head rs
      .step (.outBytes (jsonLine e)) fun _ => .pure e.exit.code
    else .step (.out (lines (rs.map lineOf))) fun _ => .pure 0

/-! ## The plan -/

/-- `d` + `/` + `n` (one separator). -/
def join (d n : String) : String := if d.endsWith "/" then d ++ n else d ++ "/" ++ n

/-- E1 (a): the scanned directory's fault as its stop (`io`, naming the operand as written, `.`
without one); no cache root = the shared refusal (`infra io`). -/
def placeStop (shown : String) : PlaceFault → Stop
  | .absent => .plain .io s!"Could not read the directory {shown}: it does not exist."
  | .notDirectory => .plain .io s!"Could not read the directory {shown}: it is not a directory."
  | .denied => .plain .io s!"Could not read the directory {shown}: permission denied."
  | .noCache msg => .infra .io msg
  | .fault why => .plain .io s!"Could not read the directory {shown}: {why}."

/-- E1 (b) + (c) over the resolved places: the cache root at or below `<dir>/<name>` for a name of
the five (the first in A3's order), then `<dir>` at or below the cache root; any other place
passes. -/
def placeCheck (p : Place) : Option Stop :=
  match formats.find? fun f => Admit.Plan.inside p.cache (join p.dir f.name) with
  | some f => some (.plain .io s!"The fvdep cache {p.cache} lies at or below {join p.dir f.name}.")
  | none =>
    if Admit.Plan.inside p.dir p.cache then
      some (.plain .io s!"{p.dir} lies inside the fvdep cache {p.cache}.")
    else none

/-- O4: why a lock file cannot be read. -/
def kindText (k : FvdepCore.Phase.Kind) : String :=
  if k == .link then "it is a link (never followed)" else "it is not a regular file"

/-- K + L8 + B4 over the files read: each file's rows under K (K1's candidates = the served index's
current profile rows minus E2's notices), files in A3's order; B4's refusal in its precedence, else
`finish`. -/
def report (json : Bool) (head : StatusHead) (ns : List Index.Notice) (i : Index.IndexFile)
    (files : List (String × List Occurrence)) : Plan UInt32 :=
  let v := classify (cands (Report.currentRows true (i.profiles.getD [])) ns)
  let rs := files.flatMap fun x => FvdepCore.Scan.rows v x.1 x.2
  match budget rs with
  | some .string =>
    stopped json (.plain .reportTooLarge "The scan report would hold a string over 64 KiB.")
  | some .int =>
    stopped json (.plain .internal "internal: the scan report holds an operation count outside J")
  | some .size => stopped json (.plain .reportTooLarge "The scan report would pass 64 MiB.")
  | none => finish json head files rs

/-- A3 after the reads: no lock file = `no_lockfile` (naming the operand as written, else the
resolved working directory), else the report. -/
def afterReads (json : Bool) (shown : String) (head : StatusHead) (ns : List Index.Notice)
    (i : Index.IndexFile) (files : List (String × List Occurrence)) : Plan UInt32 :=
  if files.isEmpty then
    stopped json
      (.plain .noLockfile
        (s!"No lock file in {shown}: scan reads pnpm-lock.yaml, package-lock.json, Cargo.lock, " ++
          "uv.lock or lake-manifest.json."))
  else report json head ns i files

/-- A3: the lock files from `fs` on, each read in the resolved directory `d` (S1's project-file
read: an absent leaf skipped; a link, a special file, a fault or past B1 = `io`; the reader's
refusal = `lockfile`), `files` = those read so far (label + occurrences); then `k` over them. -/
def readFrom (json : Bool) (dir : Option String) (d : String)
    (k : List (String × List Occurrence) → Plan UInt32) :
    List Format → List (String × List Occurrence) → Plan UInt32
  | [], files => k files
  | f :: fs, files =>
    .step (.file d f.name fileCap) fun
      | .file .absent => readFrom json dir d k fs files
      | .file (.bytes b) =>
        match f.read b with
        | .ok occs => readFrom json dir d k fs (files ++ [(label dir f, occs)])
        | .error cause =>
          stopped json
            (.plain .lockfile s!"{label dir f} is outside the supported format: {cause}.")
      | .file .tooLarge =>
        stopped json (.plain .io s!"Could not read {label dir f}: it is larger than 16 MiB.")
      | .file (.nonregular kd) =>
        stopped json (.plain .io s!"Could not read {label dir f}: {kindText kd}.")
      | .file (.fault r) => stopped json (.plain .io s!"Could not read {label dir f}: {r}.")
      | _ => stopped json (internalStop "a lock file read")

/-- E2's notices: the record's observed notices, then the served snapshot's (typed ids: operation +
profile; K1 reads every match). -/
def noticesOf (r : Option Lifecycle.Record) (i : Index.IndexFile) : List Index.Notice :=
  ((r.map Lifecycle.Record.observed).getD []).map
      (fun n => ⟨n.id, n.version, n.reason, n.replacement⟩) ++
    i.notices

/-- E2's head (U11 S2): the record's last fetch, else the served commit (never fetched). -/
def headOf (r : Option Lifecycle.Record) (c : Ids.Commit) : StatusHead :=
  match r with
  | some x => .fetched x.commit x.fetched
  | none => .pinned c

/-- E2 after the store: L3's read of its record (no lock: a replace renames a whole file) — absent
= never fetched, damaged = `io` before any lock read, valid = its observed notices first. -/
def onRecord (json : Bool) (k : Option Lifecycle.Record → Plan UInt32) (id : StoreId) :
    FvdepCore.Response → Plan UInt32
  | .file o =>
    match Lifecycle.readRecord id.key o with
    | .damaged why => stopped json (.infra .io (Library.damaged id.source why))
    | .absent => k none
    | .valid r => k (some r)
  | _ => stopped json (internalStop "the lifecycle record")

/-- E2: the library source's store, then its record. -/
def status (json : Bool) (k : Option Lifecycle.Record → Plan UInt32) : Plan UInt32 :=
  ask .store Workflow.Response.store? (stopped json (internalStop "the library store")) fun
    | .ok id => .step (.file id.dir "lifecycle.json" Lifecycle.recordCap) (onRecord json k id)
    | .error why => stopped json (.infra .io why)

/-- After E1 (a): (b) + (c), then R1's selection (`select`, its notice first + its stops), E2, the
reads in A3's order, then the report. -/
def afterPlace (lim : Check.Limits) (a : Args) (p : Place) : Plan UInt32 :=
  match placeCheck p with
  | some st => stopped a.json st
  | none =>
    Report.select (stopped a.json)
      (fun c i _ =>
        status a.json fun r =>
          readFrom a.json a.dir p.dir
            (afterReads a.json (a.dir.getD p.dir) (headOf r c) (noticesOf r i) i) formats [])
      lim a.project

/-- `fvdep scan [<dir>] [--json]` (contract U12 A3): E1, R1, E2, the lock files, K, L8, B4, O. -/
def plan (lim : Check.Limits) (a : Args) : Plan UInt32 :=
  ask (.place (a.dir.getD ".")) Workflow.Response.place?
    (stopped a.json (internalStop "the scanned directory")) fun
    | .error f => stopped a.json (placeStop (a.dir.getD ".") f)
    | .ok p => afterPlace lim a p

/-- Human-facing usage text of `fvdep scan`. -/
def usage : String :=
  "Usage: fvdep scan [<dir>] [--json] [--project <dir>]\n\n" ++
    "Reads the lock files in <dir>. For each locked dependency, it shows if a\n" ++
    "package profile of the library covers that exact version.\n" ++
    "Without <dir>, it reads the current directory. Write a directory that starts\n" ++
    "with - as ./-name.\n" ++
    "It reads pnpm-lock.yaml, package-lock.json, Cargo.lock, uv.lock and\n" ++
    "lake-manifest.json. If one of them is not in a supported format, it shows no\n" ++
    "dependency and exits with 2.\n" ++
    "Inside a project, it uses the library commit that fvdep.toml pins.\n" ++
    "Outside a project, it uses the current head of the library source\n" ++
    "(FVDEP_LIBRARY_URL). --project selects the project, never the scanned directory.\n" ++
    "It changes no file in <dir>. fvdep's own cache can change.\n\n" ++
    "Options:\n" ++
    "  --json           Print the result as one JSON document (schema 1).\n" ++
    "  --project <dir>  Use the project in <dir> (before or after the command).\n" ++
    "  --help           Show this help.\n"

end FvdepCore.Workflow.Scan

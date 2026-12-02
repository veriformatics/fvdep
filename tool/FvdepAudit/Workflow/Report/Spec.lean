import FvdepAudit.Workflow.Check.Spec
import FvdepCore.Workflow.Report

/-! R's commands written apart (contract `docs/contracts/U8-workflow.md` R + J): `SelectRun` = R1's
snapshot as a relation over the observation answers — Q1's selection (no project = the head, a
project = Q3's manifest read, Lake's parse + validation, then its pin, a refusal = Q1's stop), L's
snapshot (its notice first, on stderr), Q5's `libraryOf`, the snapshot's commit — continued by the
command's own relation; `ListRun` = `list`'s (R2's writes over the shipped `rows`, their
faithfulness = `RowsS`: claim `listRows`). Shared with the shipped code: `check`'s Q readers + their
claims (`projectS`, `manifestTextS`, `manifestOfS`, `libraryOfS`, `snapStopS`), `rows`, `Row.line`,
the envelopes (their layouts: `listResults`), `jsonLine`. -/

namespace FvdepAudit.Workflow.Report.Spec

open FvdepCore FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Limits jsonLine)
open FvdepCore.Workflow.Report (ListArgs Row)
open FvdepAudit.Workflow.Check.Spec (Evs projectS manifestTextS manifestOfS libraryOfS snapStopS
  internalS)
open FvdepAudit.Index.Command.Spec (Out)

/-- A command's stop relation. -/
abbrev StopRel := Stop → Evs → UInt32 → Prop

/-- A command's relation after R1: the served commit, the decoded index, the snapshot. -/
abbrev ContRel :=
  Ids.Commit → FvdepCore.Index.IndexFile → FvdepCore.Oracle.Snap → Evs → UInt32 → Prop

/-- Q5 after the notice: `libraryOf`, the commit, then `K`. -/
def AfterNotice (S : StopRel) (K : ContRel) (s : FvdepCore.Oracle.Snap) (evs : Evs)
    (code : UInt32) : Prop :=
  match libraryOfS s with
  | .error st => S st evs code
  | .ok i =>
    match Ids.Commit.parse s.commit with
    | none => S (internalS "the snapshot's commit") evs code
    | some c => K c i s evs code

/-- L's served snapshot: its notice first (stderr), then `AfterNotice`. -/
def ServedRun (S : StopRel) (K : ContRel) (s : FvdepCore.Oracle.Snap) (evs : Evs) (code : UInt32) :
    Prop :=
  match s.notice with
  | some n => ∃ rest, evs = (.err (Out [n]), .done) :: rest ∧ AfterNotice S K s rest code
  | none => AfterNotice S K s evs code

/-- L: the pin or the head. -/
def FetchRun (S : StopRel) (K : ContRel) (lim : Limits) (pin : Option String) (evs : Evs)
    (code : UInt32) : Prop :=
  ∃ r rest,
    evs = (.snapshot pin lim.library, .snapshot r) :: rest ∧
      match r with
      | .ok s => ServedRun S K s rest code
      | .error x => S (snapStopS x) rest code

/-- Q3 → the pin. -/
def DirRun (S : StopRel) (K : ContRel) (lim : Limits) (dir : String) (evs : Evs) (code : UInt32) :
    Prop :=
  ∃ o rest,
    evs = (.file dir "fvdep.toml" (FvdepCore.Manifest.maxBytes + 1), .file o) :: rest ∧
      match manifestTextS dir o with
      | .error st => S st rest code
      | .ok text =>
        ∃ r rest2,
          rest = (.parse text, .parse r) :: rest2 ∧
            match manifestOfS dir r with
            | .error st => S st rest2 code
            | .ok mf => FetchRun S K lim (some (toString mf.library)) rest2 code

/-- R1: Q1's selection, then the snapshot, then `K`. -/
def SelectRun (S : StopRel) (K : ContRel) (lim : Limits) (project : Option String) (evs : Evs)
    (code : UInt32) : Prop :=
  ∃ seen rest,
    evs = (.project project, .project seen) :: rest ∧
      match FvdepCore.Project.selectProject seen with
      | .none => FetchRun S K lim none rest code
      | .project dir => DirRun S K lim dir rest code
      | .refuse r =>
        match projectS (.refuse r) with
        | .error st => S st rest code
        | .ok _ => S (internalS "the project selection") rest code

/-! ## R2: `list` -/

/-- R2 written apart: the rows of the operations `ops` — their ids' texts strictly ascending (no
repeat), every id of `ops` among them, each row an operation of its id that no operation of its id
exceeds (U2 I2: `EntryVersion.le`), its counts = that operation's proven + all obligations. -/
def RowsS (ops : List FvdepCore.Index.Operation) (rs : List Row) : Prop :=
  (rs.map fun r => toString r.id).Pairwise (· < ·) ∧
    (∀ o ∈ ops, ∃ r ∈ rs, toString r.id = toString o.id) ∧
    ∀ r ∈ rs,
      ∃ o ∈ ops,
        o.id = r.id ∧
          o.version = r.version ∧
          r.proven = (o.obligations.filter fun b => decide (b.status = .proven)).length ∧
          r.total = o.obligations.length ∧
          ∀ o' ∈ ops, toString o'.id = toString o.id → o'.version.le o.version

/-- J2's object of a row written apart (interface §6). -/
def rowS (r : Row) : FvdepCore.Json.Value :=
  .obj
    [("id", .str (toString r.id)),
      ("obligations", .obj [("proven", .int r.proven), ("total", .int r.total)]),
      ("version", .str (toString r.version))]

/-- J2's default `list` result written apart. -/
def listEmptyS : List (String × FvdepCore.Json.Value) :=
  [("operations", .arr []), ("profiles", .arr [])]

/-- J2's `list` envelope written apart: the rows, no profile (schema 1), the served commit as the
status snapshot's commit (never fetched), no trusted base. -/
def listEnvelopeS (c : Ids.Commit) (rs : List Row) : FvdepCore.Doc.Envelope :=
  { command := .list
    exit := .ok
    error := none
    result := [("operations", .arr (rs.map rowS)), ("profiles", .arr [])]
    status := ⟨some c, none, none⟩
    trusted := [] }

/-- J1 + J2: a stop's `list` envelope written apart (no status snapshot reached). -/
def listStopEnvelopeS (st : Stop) : FvdepCore.Doc.Envelope :=
  { command := .list
    exit := .failure
    error := some ⟨st.code, st.detail⟩
    result := listEmptyS
    status := ⟨none, none, none⟩
    trusted := [] }

/-- A stop: its line on stderr, exit 2; `--json` (J1): then its envelope, the last write. -/
def Stopped (json : Bool) (st : Stop) (evs : Evs) (code : UInt32) : Prop :=
  evs =
      (if json then
        [(.err (Out [st.line]), .done),
          (.outBytes (jsonLine (FvdepCore.Workflow.Report.stopEnvelope st)), .done)]
      else [(.err (Out [st.line]), .done)]) ∧
    code = 2

/-- R2's writes over the served commit `c` + the decoded index `i`: text = the rows' lines, exit 0;
`--json` = the envelope, its exit. -/
def Finished (json : Bool) (c : Ids.Commit) (i : FvdepCore.Index.IndexFile) (evs : Evs)
    (code : UInt32) : Prop :=
  if json then
    evs =
        [(.outBytes
              (jsonLine
                (FvdepCore.Workflow.Report.envelope c
                  (FvdepCore.Workflow.Report.rows i.operations))),
            .done)] ∧
      code =
        (FvdepCore.Workflow.Report.envelope c
            (FvdepCore.Workflow.Report.rows i.operations)).exit.code
  else
    evs = [(.out (Out ((FvdepCore.Workflow.Report.rows i.operations).map Row.line)), .done)] ∧
      code = 0

/-- R1 → R2: a complete run of `fvdep list`. -/
def ListRun (lim : Limits) (a : ListArgs) (evs : Evs) (code : UInt32) : Prop :=
  SelectRun (Stopped a.json) (fun c i _ => Finished a.json c i) lim a.project evs code

/-- An effect `fvdep list` may issue: the project observation, the read of `fvdep.toml`, Lake's
parse, the snapshot, an output. -/
def ListAllowed (e : FvdepCore.Eff) : Prop :=
  (∃ x, e = .project x) ∨
    (∃ d c, e = .file d "fvdep.toml" c) ∨
    (∃ t, e = .parse t) ∨
    (∃ p l, e = .snapshot p l) ∨ (∃ s, e = .out s) ∨ (∃ s, e = .err s) ∨ ∃ b, e = .outBytes b

/-- R2 + A3: `list`'s tokens read from `a` to `b` — `--previews` once, `--json` once, one
command-local `--project <dir>`; no other token. -/
inductive ListTokens : ListArgs → List String → ListArgs → Prop
  | done (a : ListArgs) : ListTokens a [] a
  |
  previews (a b : ListArgs) (rest : List String) :
    a.previews = false →
      ListTokens { a with previews := true } rest b → ListTokens a ("--previews" :: rest) b
  |
  json (a b : ListArgs) (rest : List String) :
    a.json = false → ListTokens { a with json := true } rest b → ListTokens a ("--json" :: rest) b
  |
  project (a b : ListArgs) (d : String) (rest : List String) :
    a.project = none →
      ListTokens { a with project := some d } rest b → ListTokens a ("--project" :: d :: rest) b

/-- R2 + A3: a well-formed `list` line — `list` + its tokens from the empty request, or a leading
`--project <dir>` + `list` + tokens holding no command-local `--project`. -/
def ListLine (args : List String) (a : ListArgs) : Prop :=
  (∃ rest, args = "list" :: rest ∧ ListTokens ⟨false, false, none⟩ rest a) ∨
    ∃ d rest b,
      args = "--project" :: d :: "list" :: rest ∧
        ListTokens ⟨false, false, none⟩ rest b ∧ b.project = none ∧ a = { b with project := some d }

end FvdepAudit.Workflow.Report.Spec

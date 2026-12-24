import FvdepAudit.Scan.Model.Spec
import FvdepAudit.Workflow.Report.Spec
import FvdepCore.Workflow.Scan

/-! `fvdep scan` written apart (contract `docs/contracts/U12-scan.md` A, E, K, L8, B4, O):
`ScanRun` = E1's places (the scanned directory observed, then the cache root's two placements), R1's
`SelectRun` (shared with `list`), E2's record read, A3's reads in their order through each format's
reader (each reader's exactness = its own claim: `pnpmExact`, `npmExact`, `cargoExact`, `uvExact`,
`lakeExact`), K + L8 + B4 over the files read (`classify`, `cands`, `currentRows`, `rows`,
`budget`: their own claims), then O's writes. Shared with the shipped code: R1's relation + its
readers, the readers + K + L8 + B4, the texts (`lineOf`, `altLines`, `StatusHead.line`: tested
presentation), the envelope (`envelope`: its layouts = `scanResults`), `jsonLine`, R1's stop texts +
E2's damaged-record wrapper (`Library.damaged`: their owners' tested presentation). Written apart:
the stage order, each stop's code + scan's own O4 sentences, the effects + their arguments, A3's
names + order, B1's cap, O2's labels, E2's notices + head. -/

namespace FvdepAudit.Workflow.Scan.Spec

open FvdepCore FvdepCore.Workflow
open FvdepCore.Workflow.Check (Limits StatusHead)
open FvdepCore.Doc.Answer (jsonLine)
open FvdepCore.Workflow.Scan (Args Format)
open FvdepAudit.Workflow.Check.Spec (Evs Asked plainS infraS internalS)
open FvdepAudit.Workflow.Report.Spec (SelectRun)
open FvdepAudit.Index.Command.Spec (Out)

/-- A stop relation: the stop, the events from it on, the exit. -/
abbrev StopRel := Stop → Evs → UInt32 → Prop

/-! ## A3: the lock files -/

/-- A3's formats in their order. -/
def formatsS : List Format := [.pnpm, .npm, .cargo, .uv, .lake]

/-- A3: each format's lock file name. -/
def nameS : Format → String
  | .pnpm => "pnpm-lock.yaml"
  | .npm => "package-lock.json"
  | .cargo => "Cargo.lock"
  | .uv => "uv.lock"
  | .lake => "lake-manifest.json"

/-- F1–F5: each format's reader (each one's exactness = its own claim). -/
def readS : Format → ByteArray → Except String (List FvdepCore.Scan.Occurrence)
  | .pnpm => FvdepCore.Scan.Pnpm.read
  | .npm => FvdepCore.Scan.Npm.read
  | .cargo => FvdepCore.Scan.Cargo.read
  | .uv => FvdepCore.Scan.Uv.read
  | .lake => FvdepCore.Scan.Lake.read

/-- B1: a lock file's cap, 16 MiB (S1's read cap). -/
def capS : Nat := 16 * 1024 * 1024

/-- O2: a lock file's label — the operand as written + `/` + its name, its name alone without an
operand. -/
def labelS (dir : Option String) (f : Format) : String :=
  match dir with
  | some d => s!"{d}/{nameS f}"
  | none => nameS f

/-! ## O2: the stop's envelope -/

/-- O2: a stop's envelope written apart — no rows, no status (its members null), no trusted base. -/
def stopEnvelopeS (st : Stop) : Doc.Envelope :=
  { command := .scan
    exit := .failure
    error := some ⟨st.code, st.detail⟩
    result := [("dependencies", .arr [])]
    status := ⟨none, none, none⟩
    trusted := [] }

/-- A stop: its line on stderr, exit 2; `--json` (J1): then its envelope, the last write. -/
def Stopped (json : Bool) (st : Stop) (evs : Evs) (code : UInt32) : Prop :=
  evs =
      (if json then
        [(.err (Out [st.line]), .done), (.outBytes (jsonLine (stopEnvelopeS st)), .done)]
      else [(.err (Out [st.line]), .done)]) ∧
    code = 2

/-! ## E1: the places -/

/-- A path's components (no empty one). -/
def compsS (p : String) : List String := (p.splitOn "/").filter fun c => decide (c ≠ "")

/-- E1: path `a` lies at or below path `b` (both resolved): `b`'s components a prefix of `a`'s. -/
def BelowS (a b : String) : Prop := compsS b <+: compsS a

/-- `d` + `/` + `n`, one separator. -/
def joinS (d n : String) : String := if d.endsWith "/" then d ++ n else d ++ "/" ++ n

/-- E1 (a): the scanned directory's fault written apart (`shown` = the operand as written, `.`
without one) = `io`; no cache root = the shared refusal (`infra io`). -/
def placeStopS (shown : String) : PlaceFault → Stop
  | .absent => plainS .io s!"Could not read the directory {shown}: it does not exist."
  | .notDirectory => plainS .io s!"Could not read the directory {shown}: it is not a directory."
  | .denied => plainS .io s!"Could not read the directory {shown}: permission denied."
  | .noCache msg => infraS .io msg
  | .fault why => plainS .io s!"Could not read the directory {shown}: {why}."

/-- E1 (b) + (c) written apart over the resolved places `p`: the cache root at or below
`<dir>/<name>` for a name of A3's (the first such name's `io` line), else `<dir>` at or below the
cache root (its `io` line), else `K`. -/
def PlaceS (S : StopRel) (K : Evs → UInt32 → Prop) (p : Place) (evs : Evs) (code : UInt32) : Prop :=
  (∃ pre f post,
      formatsS = pre ++ f :: post ∧
        (∀ g ∈ pre, ¬BelowS p.cache (joinS p.dir (nameS g))) ∧
        BelowS p.cache (joinS p.dir (nameS f)) ∧
        S (plainS .io s!"The fvdep cache {p.cache} lies at or below {joinS p.dir (nameS f)}.") evs
          code) ∨
    (∀ g ∈ formatsS, ¬BelowS p.cache (joinS p.dir (nameS g))) ∧
      (BelowS p.dir p.cache ∧
          S (plainS .io s!"{p.dir} lies inside the fvdep cache {p.cache}.") evs code ∨
        ¬BelowS p.dir p.cache ∧ K evs code)

/-! ## E2: the status snapshot -/

/-- E2 written apart: the library source's store (a fault = `io`), L3's read of its record — absent
= `K none`, damaged = `io` before any lock read, valid = `K` of it. -/
def StatusS (S : StopRel) (K : Option Lifecycle.Record → Evs → UInt32 → Prop) (evs : Evs)
    (code : UInt32) : Prop :=
  Asked .store Workflow.Response.store evs fun sid rest =>
    match sid with
    | .error why => S (infraS .io why) rest code
    | .ok id =>
      ∃ o rest2,
        rest = (.file id.dir "lifecycle.json" Lifecycle.recordCap, .file o) :: rest2 ∧
          match Lifecycle.readRecord id.key o with
          | .damaged why => S (infraS .io (Library.damaged id.source why)) rest2 code
          | .absent => K none rest2 code
          | .valid r => K (some r) rest2 code

/-- E2's notices written apart: the record's observed notices (typed ids), then the served
snapshot's. -/
def noticesS (r : Option Lifecycle.Record) (i : Index.IndexFile) : List Index.Notice :=
  (match r with
    | some x =>
      x.observed.map fun n =>
        ({  id := n.id, version := n.version, reason := n.reason
            replacement := n.replacement } : Index.Notice)
    | none => []) ++
    i.notices

/-- U11 S2's head written apart: the record's last fetch, else the served commit (never fetched). -/
def headS (r : Option Lifecycle.Record) (c : Ids.Commit) : StatusHead :=
  match r with
  | some x => .fetched x.commit x.fetched
  | none => .pinned c

/-! ## A3: the reads -/

/-- O4: a link's or a special file's reason. -/
def kindS (k : Phase.Kind) : String :=
  if k = .link then "it is a link (never followed)" else "it is not a regular file"

/-- A3's reads written apart: each format in order, its lock file read in the resolved directory `d`
under B1's cap — absent = skipped; its bytes through its reader (a refusal = `lockfile` naming the
file + the cause; else its occurrences kept under its label); past B1, a link or special file, a
fault = `io` naming it —; after the last, `K` over the files read (label + occurrences, A3's
order). -/
def ReadsS (S : StopRel) (dir : Option String) (d : String)
    (K : List (String × List FvdepCore.Scan.Occurrence) → Evs → UInt32 → Prop) :
    List Format → List (String × List FvdepCore.Scan.Occurrence) → Evs → UInt32 → Prop
  | [], files, evs, code => K files evs code
  | f :: fs, files, evs, code =>
    ∃ o rest,
      evs = (.file d (nameS f) capS, .file o) :: rest ∧
        match o with
        | .absent => ReadsS S dir d K fs files rest code
        | .bytes b =>
          match readS f b with
          | .ok occs => ReadsS S dir d K fs (files ++ [(labelS dir f, occs)]) rest code
          | .error cause =>
            S (plainS .lockfile s!"{labelS dir f} is outside the supported format: {cause}.") rest
              code
        | .tooLarge =>
          S (plainS .io s!"Could not read {labelS dir f}: it is larger than 16 MiB.") rest code
        | .nonregular k => S (plainS .io s!"Could not read {labelS dir f}: {kindS k}.") rest code
        | .fault r => S (plainS .io s!"Could not read {labelS dir f}: {r}.") rest code

/-! ## K + L8 + B4 + O -/

/-- O2 + O3 on a completed report: stderr = the head's status line, then the alternatives notices
(`altLines`); text = the rows' lines (`lineOf`) on stdout, exit 0; `--json` = the envelope (its
layouts: `scanResults`), its exit. -/
def FinishedS (json : Bool) (head : StatusHead)
    (files : List (String × List FvdepCore.Scan.Occurrence)) (rs : List FvdepCore.Scan.Row)
    (evs : Evs) (code : UInt32) : Prop :=
  ∃ rest,
    evs = (.err (Out (head.line :: FvdepCore.Workflow.Scan.altLines files)), .done) :: rest ∧
      if json then
        rest = [(.outBytes (jsonLine (FvdepCore.Workflow.Scan.envelope head rs)), .done)] ∧
          code = (FvdepCore.Workflow.Scan.envelope head rs).exit.code
      else rest = [(.out (Out (rs.map FvdepCore.Workflow.Scan.lineOf)), .done)] ∧ code = 0

/-- K + L8 + B4 written apart: each file's rows (`rows` under `classify` over K1's candidates —
`cands` of the served index's `currentRows true` + E2's notices), files in A3's order; B4's
refusal in its precedence (a string = `report_too_large`, an integer = `internal`, the size =
`report_too_large`), else `FinishedS`. -/
def ReportS (S : StopRel) (json : Bool) (head : StatusHead) (ns : List Index.Notice)
    (i : Index.IndexFile) (files : List (String × List FvdepCore.Scan.Occurrence)) (evs : Evs)
    (code : UInt32) : Prop :=
  match
    FvdepCore.Scan.budget
      (files.flatMap fun x =>
        FvdepCore.Scan.rows
          (FvdepCore.Scan.classify
            (FvdepCore.Scan.cands (Report.currentRows true (i.profiles.getD [])) ns))
          x.1 x.2) with
  | some .string =>
    S (plainS .reportTooLarge "The scan report would hold a string over 64 KiB.") evs code
  | some .int =>
    S (plainS .internal "internal: the scan report holds an operation count outside J") evs code
  | some .size => S (plainS .reportTooLarge "The scan report would pass 64 MiB.") evs code
  | none =>
    FinishedS json head files
      (files.flatMap fun x =>
        FvdepCore.Scan.rows
          (FvdepCore.Scan.classify
            (FvdepCore.Scan.cands (Report.currentRows true (i.profiles.getD [])) ns))
          x.1 x.2)
      evs code

/-- A3 after the reads: no lock file read = `no_lockfile` naming `shown` (the operand as written,
else the resolved working directory), else `ReportS`. -/
def AfterReadsS (S : StopRel) (json : Bool) (shown : String) (head : StatusHead)
    (ns : List Index.Notice) (i : Index.IndexFile)
    (files : List (String × List FvdepCore.Scan.Occurrence)) (evs : Evs) (code : UInt32) : Prop :=
  if files = [] then
    S
      (plainS .noLockfile
        (s!"No lock file in {shown}: scan reads pnpm-lock.yaml, package-lock.json, Cargo.lock, " ++
          "uv.lock or lake-manifest.json."))
      evs code
  else ReportS S json head ns i files evs code

/-! ## The run -/

/-- A completed run of `fvdep scan` written apart (A3): E1's observation of the scanned directory
(the operand, `.` without one; a fault = its stop), E1 (b) + (c), R1's selection (`SelectRun`: its
notice first, its stops), E2's status snapshot, A3's reads (`formatsS` from none read), then no lock
file = `no_lockfile`, else K + L8 + B4 + O; every stop = `Stopped`. -/
def ScanRun (lim : Limits) (a : Args) (evs : Evs) (code : UInt32) : Prop :=
  Asked (.place (a.dir.getD ".")) Workflow.Response.place evs fun r rest =>
    match r with
    | .error f => Stopped a.json (placeStopS (a.dir.getD ".") f) rest code
    | .ok p =>
      PlaceS (Stopped a.json)
        (SelectRun (Stopped a.json)
          (fun c i _ =>
            StatusS (Stopped a.json) fun rec =>
              ReadsS (Stopped a.json) a.dir p.dir
                (AfterReadsS (Stopped a.json) a.json (a.dir.getD p.dir) (headS rec c)
                  (noticesS rec i) i)
                formatsS [])
          lim a.project)
        p rest code

/-- A2: an effect `fvdep scan` may issue — E1's observation, R1's (the project observation, the read
of `fvdep.toml`, Lake's parse, the snapshot), E2's (the store, the read of `lifecycle.json` under
L3's cap), a lock file's read (one of A3's names under B1's cap), an output (text lines, the
envelope's bytes). No writer lock, capture, step, build, kernel, clock or replace. -/
def ScanAllowed (e : FvdepCore.Eff) : Prop :=
  (∃ d, e = .workflow (.place d)) ∨
    (∃ x, e = .project x) ∨
    (∃ d c, e = .file d "fvdep.toml" c) ∨
    (∃ t, e = .parse t) ∨
    (∃ p l, e = .snapshot p l) ∨
    e = .workflow .store ∨
    (∃ d, e = .file d "lifecycle.json" Lifecycle.recordCap) ∨
    (∃ d f, f ∈ formatsS ∧ e = .file d (nameS f) capS) ∨
    (∃ s, e = .out s) ∨ (∃ s, e = .err s) ∨ ∃ b, e = .outBytes b

/-! ## O2: the envelope + scanSnapshot's events -/

/-- U11 S2 + U3 D6: a head's status state written apart (no fetch error: a completed report's head
is a successful fetch's record or the served commit). -/
def stateS : StatusHead → Doc.SnapshotState
  | .fetched c t => ⟨some c, some t, none⟩
  | .pinned p => ⟨some p, none, none⟩

/-- O2: the rows' envelope written apart — interface §6's `scan` result (each row's object =
`rowJsonS`), E2's head as the status, no trusted base. -/
def envelopeS (head : StatusHead) (rs : List FvdepCore.Scan.Row) : Doc.Envelope :=
  { command := .scan
    exit := .ok
    error := none
    result := [("dependencies", .arr (rs.map FvdepAudit.Scan.Model.Spec.rowJsonS))]
    status := stateS head
    trusted := [] }

/-- An event reading a library snapshot (R1). -/
def snapshotEv (x : FvdepCore.Eff × FvdepCore.Response) : Bool :=
  match x.1 with
  | .snapshot _ _ => true
  | _ => false

/-- An event reading a lifecycle record (E2: `lifecycle.json`). -/
def recordEv (x : FvdepCore.Eff × FvdepCore.Response) : Bool :=
  match x.1 with
  | .file _ n _ => decide (n = "lifecycle.json")
  | _ => false

/-! ## A1: the grammar -/

/-- A1 + U8 A3: `scan`'s tokens read from `a` to `b` — at most one directory operand (not
starting with `-`), `--json` once, one command-local `--project <dir>`; no other token. -/
inductive ScanTokens : Args → List String → Args → Prop
  | done (a : Args) : ScanTokens a [] a
  |
  json (a b : Args) (rest : List String) :
    a.json = false → ScanTokens { a with json := true } rest b → ScanTokens a ("--json" :: rest) b
  |
  project (a b : Args) (d : String) (rest : List String) :
    a.project = none →
      ScanTokens { a with project := some d } rest b → ScanTokens a ("--project" :: d :: rest) b
  |
  dir (a b : Args) (s : String) (rest : List String) :
    a.dir = none →
      s.startsWith "-" = false →
      ScanTokens { a with dir := some s } rest b → ScanTokens a (s :: rest) b

/-- A1 + U8 A3: a well-formed `scan` line — `scan` + its tokens from the empty request, or a
leading `--project <dir>` + `scan` + tokens holding no command-local `--project`. -/
def ScanLine (args : List String) (a : Args) : Prop :=
  (∃ rest, args = "scan" :: rest ∧ ScanTokens ⟨none, false, none⟩ rest a) ∨
    ∃ d rest b,
      args = "--project" :: d :: "scan" :: rest ∧
        ScanTokens ⟨none, false, none⟩ rest b ∧ b.project = none ∧ a = { b with project := some d }

end FvdepAudit.Workflow.Scan.Spec

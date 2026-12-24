import FvdepAudit.Lifecycle.Classify.Spec
import FvdepAudit.Workflow.Fetch.Spec
import FvdepAudit.Workflow.Init.Spec
import FvdepCore.Workflow.Outdated

/-! `fvdep outdated` written apart (contract `docs/contracts/U11-updates.md` O1–O6): O2's row (the
candidates, the latest, the classification through T2's relation), O1's order as a relation over the
observation answers (Q1, Q3, U8 I1's narrowed W1, F2's `RefreshRun`, the pin's metadata, the rows,
O5's stops), O4's layout, the effects + the command line. Shared with the shipped code: F2's
`RefreshRun`, P8's `retraction` (U2), A4's `decodeLifecycle`, A2's `lifecycleOf` + C6's
`decodeIndex` (each claimed apart), the row (`outdatedRow`: `outdatedRows`), the envelopes
(`outdatedResults`), J's text (`jsonLine`), the texts (`Row.lines`, `failedLine`, the stop lines:
tested presentation). -/

namespace FvdepAudit.Workflow.Outdated.Spec

open FvdepCore FvdepCore.Ids FvdepCore.Status FvdepCore.Lifecycle
open FvdepCore.Project (FileObs selectProject)
open FvdepCore.Workflow (Stop)
open FvdepCore.Workflow.Outdated (Args Kind Row outdatedRow checked rowsEnvelope stopEnvelope)
open FvdepCore.Workflow.Fetch (Refreshed failedLine)
open FvdepCore.Workflow.Check (StatusHead)
open FvdepCore.Doc.Answer (jsonLine)
open FvdepAudit.Lifecycle.Classify.Spec (ClassS)
open FvdepAudit.Workflow.Check.Spec (Evs Asked infraS projectS manifestTextS manifestOfS snapStopS
  irregularS opNoticeS headLineS)
open FvdepAudit.Workflow.Fetch.Spec (RefreshRun FetchAllowed)
open FvdepAudit.Workflow.Init.Spec (cacheS)
open FvdepAudit.Index.Command.Spec (Out)

/-! ## O2: the row -/

/-- An id's nodes in a feed: its operation rows in feed order, each version + compat edge (C5's
status). -/
def nodesS (v : Feed) (m : ModuleId) : List Node :=
  (v.operations.filter fun o => decide (o.id = m)).map fun o =>
    ⟨o.version, o.compat.map fun c => (c.version, c.status)⟩

/-- O2: a candidate of `m` — a version V lists for `m` that P8 over `s` leaves unretracted. -/
def Candidate (v : Feed) (s : Snapshot) (m : ModuleId) (x : EntryVersion) : Prop :=
  (∃ o ∈ v.operations, o.id = m ∧ o.version = x) ∧ retraction s m x = none

/-- O2: the latest candidate (U2's order); none when there is none. -/
def LatestS (v : Feed) (s : Snapshot) (m : ModuleId) : Option EntryVersion → Prop
  | none => ∀ x, ¬Candidate v s m x
  | some l => Candidate v s m l ∧ ∀ x, Candidate v s m x → x.le l

/-- O2: the latest version `l`'s classification against the pinned `p` — equal = `upToDate` after a
successful refresh (`fresh`), `cachedEqual` after a failed one; else T2's relation over V's edges of
`m`. -/
def KindS (v : Feed) (m : ModuleId) (fresh : Bool) (p l : EntryVersion) : Kind → Prop
  | .upToDate => l = p ∧ fresh = true
  | .cachedEqual => l = p ∧ fresh = false
  | .related r => l ≠ p ∧ ClassS (nodesS v m) p l r

/-- O2 written apart: module `m` pinned at `p` — the latest candidate + its classification, P8's
retraction of the pinned version. -/
def RowS (v : Feed) (s : Snapshot) (fresh : Bool) (m : ModuleId) (p : EntryVersion) (r : Row) :
    Prop :=
  r.module = m ∧
    r.pinned = p ∧
    r.retracted = retraction s m p ∧
    LatestS v s m (r.latest.map (·.1)) ∧ ∀ l k, r.latest = some (l, k) → KindS v m fresh p l k

/-! ## O1 + O5: the order -/

/-- S1 for `outdated`: the record's observed notices (the record after this run), then the pin's,
then V's — each operation notice in that order (a profile notice never enters P8's snapshot). -/
def snapshotS (rec : Option Record) (pin v : Feed) : Snapshot :=
  ⟨(((rec.map (·.observed)).getD []) ++ pin.notices ++ v.notices).filterMap fun n =>
      opNoticeS n.id n.version n.reason n.replacement⟩

/-- O1: V — the document of the record after this run, else the pin's metadata. -/
def viewS (rec : Option Record) (pf : Feed) : Feed :=
  match rec with
  | some r => r.document
  | none => pf

/-- S2 for `outdated`: the record after this run (its head commit + fetch time), else the pin. -/
def headS (rec : Option Record) (pin : Commit) : StatusHead :=
  match rec with
  | some r => .fetched r.commit r.fetched
  | none => .pinned pin

/-- O2: the rows — one per manifest module, manifest order. -/
def rowsS (mf : Manifest.ManifestFile) (rec : Option Record) (why : Option String) (pf : Feed) :
    List Row :=
  mf.modules.map fun e =>
    outdatedRow (viewS rec pf) (snapshotS rec pf (viewS rec pf)) why.isNone e.decl.module
      e.decl.version

/-- O1: the pin's metadata — its `lifecycle-v1.json` decoded; absent = its `index.json`'s projection
(every locator null); outside its schema or over 1 MiB = `schema`, a link, special file or fault =
`io`. -/
def pinFeedS (s : Oracle.Snap) : FileObs → Except Stop Feed
  | .bytes b =>
    match decodeLifecycle b with
    | .ok f => .ok f
    | .error e =>
      .error
        (infraS .schema
          (s!"the library snapshot {s.commit} holds a lifecycle-v1.json outside schema 1: " ++
            e.render))
  | .absent =>
    match Index.decodeIndex s.index with
    | .ok i => .ok (lifecycleOf i fun _ _ => none)
    | .error e =>
      .error
        (infraS .schema
          (s!"the library snapshot {s.commit} holds an index.json outside schemas 1 and 2: " ++
            e.render))
  | .tooLarge =>
    .error (infraS .schema s!"the library snapshot {s.commit} holds a lifecycle-v1.json over 1 MiB")
  | .nonregular k => .error (infraS .io (irregularS s!"{s.tree}/lifecycle-v1.json" (k == .link)))
  | .fault r => .error (infraS .io s!"{s.tree}/lifecycle-v1.json could not be read: {r}")

/-- O5: a stop — its line on stderr, exit 2; `--json` (J1): then its envelope, the last write. -/
def StoppedS (json : Bool) (rec : Option Record) (why : Option String) (st : Stop) (evs : Evs)
    (code : UInt32) : Prop :=
  code = 2 ∧
    if json then
      evs =
        [(.err (Out [st.line]), .done),
          (.outBytes (jsonLine (checked (stopEnvelope rec why st))), .done)]
    else evs = [(.err (Out [st.line]), .done)]

/-- O3 + O4 + O5 after the pin's metadata `pf`: text — the rows' lines + the status line on stdout,
exit 0 after a successful refresh, else 2; `--json` — the rows' envelope (its exit). -/
def FinishS (json : Bool) (mf : Manifest.ManifestFile) (rec : Option Record) (why : Option String)
    (pf : Feed) (evs : Evs) (code : UInt32) : Prop :=
  if json then
    evs =
        [(.outBytes
              (jsonLine
                (checked (rowsEnvelope rec why (headS rec mf.library) (rowsS mf rec why pf)))),
            .done)] ∧
      code = (checked (rowsEnvelope rec why (headS rec mf.library) (rowsS mf rec why pf))).exit.code
  else
    evs =
        [(.out
              (Out ((rowsS mf rec why pf).flatMap Row.lines ++ [headLineS (headS rec mf.library)])),
            .done)] ∧
      code = if why.isNone then 0 else 2

/-- O1 after the refresh: the pin's tree (U5b L's typed refusal = its stop), its `lifecycle-v1.json`
(1 MiB), then the rows; a stop keeps the record + F3's reason (O5). -/
def PinS (lim : Library.Limits) (json : Bool) (mf : Manifest.ManifestFile) (rec : Option Record)
    (why : Option String) (evs : Evs) (code : UInt32) : Prop :=
  ∃ sr rest,
    evs = (.snapshot (some (toString mf.library)) lim, .snapshot sr) :: rest ∧
      match sr with
      | .ok s =>
        ∃ o rest2,
          rest = (.file s.tree "lifecycle-v1.json" Index.Command.feedCap, .file o) :: rest2 ∧
            match pinFeedS s o with
            | .ok pf => FinishS json mf rec why pf rest2 code
            | .error st => StoppedS json rec why st rest2 code
      | .error r => StoppedS json rec why (snapStopS r) rest code

/-- O1 + O5 after `refresh`: the new record → the pin's metadata; F3's failure → its line on stderr
first, then the pin's metadata (the prior record + the reason); a stop → no status. -/
def AfterS (lim : Library.Limits) (json : Bool) (mf : Manifest.ManifestFile) (res : Refreshed)
    (evs : Evs) (code : UInt32) : Prop :=
  match res with
  | .ok r => PinS lim json mf (some r) none evs code
  | .failed why prev =>
    ∃ rest,
      evs = (.err (Out [failedLine why prev]), .done) :: rest ∧
        PinS lim json mf prev (some why) rest code
  | .stop st => StoppedS json none none st evs code

/-- U8 I1's narrowed W1 (a cache at or below `fvdep.toml` or `fvdep.lock` = `io`, before the fetch),
then `refresh` + the rest. -/
def DestS (lim : Workflow.Check.Limits) (a : Args) (mf : Manifest.ManifestFile)
    (d : Except String Admit.Dest) (evs : Evs) (code : UInt32) : Prop :=
  match d with
  | .error why => StoppedS a.json none none (infraS .io why) evs code
  | .ok dd =>
    match cacheS dd with
    | some st => StoppedS a.json none none st evs code
    | none =>
      ∃ evs₁ evs₂ res,
        evs = evs₁ ++ evs₂ ∧
          RefreshRun lim.library evs₁ res ∧ AfterS lim.library a.json mf res evs₂ code

/-- O1: a complete run of `fvdep outdated` — Q1's project, Q3's manifest (no lock, no Lake pin), the
cache's place, the refresh, the pin's metadata, the rows (O5's stops on the way). -/
def OutdatedRun (lim : Workflow.Check.Limits) (a : Args) (evs : Evs) (code : UInt32) : Prop :=
  ∃ seen rest,
    evs = (.project a.project, .project seen) :: rest ∧
      match projectS (selectProject seen) with
      | .error st => StoppedS a.json none none st rest code
      | .ok dir =>
        ∃ o rest2,
          rest = (.file dir "fvdep.toml" (Manifest.maxBytes + 1), .file o) :: rest2 ∧
            match manifestTextS dir o with
            | .error st => StoppedS a.json none none st rest2 code
            | .ok text =>
              ∃ pr rest3,
                rest2 = (.parse text, .parse pr) :: rest3 ∧
                  match manifestOfS dir pr with
                  | .error st => StoppedS a.json none none st rest3 code
                  | .ok mf =>
                    Asked (.dest dir) Workflow.Response.dest rest3 fun d rest4 =>
                      DestS lim a mf d rest4 code

/-- O6: an effect `fvdep outdated` may issue — `fetch`'s (the store, its lock + release, the feed,
the record's read + replace, the clock, the text writes), the project + its manifest read + Lake's
parse, the cache's place, the pin's tree + its `lifecycle-v1.json`, the envelope: no writer lock,
project write, capture, step or build. -/
def OutdatedAllowed (e : FvdepCore.Eff) : Prop :=
  FetchAllowed e ∨
    (∃ p, e = .project p) ∨
    (∃ d c, e = .file d "fvdep.toml" c) ∨
    (∃ t, e = .parse t) ∨
    (∃ d, e = .workflow (.dest d)) ∨
    (∃ p l, e = .snapshot p l) ∨ (∃ d c, e = .file d "lifecycle-v1.json" c) ∨ ∃ b, e = .outBytes b

/-! ## O4: the layout -/

/-- §6's `compat` word written apart. -/
def compatS : Option (EntryVersion × Kind) → String
  | none => "none"
  | some (_, .upToDate) => "up_to_date"
  | some (_, .cachedEqual) => "cached_equal"
  | some (_, .related .same) => "same_behaviour"
  | some (_, .related .notStated) => "not_stated"
  | some (_, .related .major) => "major"

/-- A text or null. -/
def optS : Option String → Json.Value
  | some s => .str s
  | none => .null

/-- §6's row object written apart (keys ascending). -/
def rowJsonS (r : Row) : Json.Value :=
  .obj
    [("compat", .str (compatS r.latest)), ("latest", optS (r.latest.map fun x => toString x.1)),
      ("module", .str (toString r.module)), ("pinned", .str (toString r.pinned)),
      ("retracted",
        match r.retracted with
        | some x =>
          .obj [("reason", .str x.reason), ("replacement", optS (x.replacement.map toString))]
        | none => .null)]

/-- S2's state of a head. -/
def headStateS : StatusHead → Doc.SnapshotState
  | .fetched c t => ⟨some c, some t, none⟩
  | .pinned p => ⟨some p, none, none⟩

/-- O4 + O5: the rows' layout — exit 0 after a successful refresh (no error), else F3's
`fetch_failed` (its line), the rows, the head + F3's reason, no trusted base. -/
def rowsEnvelopeS (rec : Option Record) (why : Option String) (head : StatusHead)
    (rows : List Row) : Doc.Envelope :=
  { command := .outdated
    exit :=
      match why with
      | none => .ok
      | some _ => .failure
    error :=
      match why with
      | none => none
      | some w => some ⟨.fetchFailed, failedLine w rec⟩
    result := [("modules", .arr (rows.map rowJsonS))]
    status := ⟨(headStateS head).commit, (headStateS head).fetched, why⟩
    trusted := [] }

/-- O5: a stop's layout — the earliest cause (F3's failure, else the stop), no rows, the record's
head + F3's reason (null + null without a record). -/
def stopEnvelopeS (rec : Option Record) (why : Option String) (st : Stop) : Doc.Envelope :=
  { command := .outdated
    exit := .failure
    error :=
      match why with
      | some w => some ⟨.fetchFailed, failedLine w rec⟩
      | none => some ⟨st.code, st.detail⟩
    result := [("modules", .arr [])]
    status :=
      match rec with
      | some r => ⟨some r.commit, some r.fetched, why⟩
      | none => ⟨none, none, why⟩
    trusted := [] }

/-- J2's fallback status: the commit, a UTC fetch time + the fetch error kept. -/
def keptS (s : Doc.SnapshotState) : Doc.SnapshotState :=
  ⟨s.commit, s.fetched.filter Doc.isUtc, s.fetchError⟩

/-- J2 at the producer: the document = its layout when that layout is well-formed, else fvdep's
`internal` fault (exit 2, no rows, no trusted base, the status kept: `keptS`); either way
well-formed. -/
def CheckedS (layout e : Doc.Envelope) : Prop :=
  e.wellFormed = true ∧
    (layout.wellFormed = true → e = layout) ∧
    (layout.wellFormed = false →
      e.command = layout.command ∧
        e.exit = .failure ∧
        e.error.map (·.code) = some .internal ∧
        e.result = [("modules", .arr [])] ∧ e.trusted = [] ∧ e.status = keptS layout.status)

/-! ## The command line (O1 + U8 A3) -/

/-- O1's tokens read from `a` to `b` — `--json` sets the flag once, one command-local
`--project <dir>`; no other token. -/
inductive OutdatedTokens : Args → List String → Args → Prop
  | done (a : Args) : OutdatedTokens a [] a
  |
  json (a b : Args) (rest : List String) :
    a.json = false →
      OutdatedTokens { a with json := true } rest b → OutdatedTokens a ("--json" :: rest) b
  |
  project (a b : Args) (d : String) (rest : List String) :
    a.project = none →
      OutdatedTokens { a with project := some d } rest b →
      OutdatedTokens a ("--project" :: d :: rest) b

/-- O1 + A3: a well-formed `outdated` line — `outdated` + its tokens from the empty request, or a
leading `--project <dir>` + `outdated` + tokens holding no command-local `--project`. -/
def OutdatedLine (args : List String) (a : Args) : Prop :=
  (∃ rest, args = "outdated" :: rest ∧ OutdatedTokens ⟨false, none⟩ rest a) ∨
    ∃ d rest b,
      args = "--project" :: d :: "outdated" :: rest ∧
        OutdatedTokens ⟨false, none⟩ rest b ∧ b.project = none ∧ a = { b with project := some d }

end FvdepAudit.Workflow.Outdated.Spec

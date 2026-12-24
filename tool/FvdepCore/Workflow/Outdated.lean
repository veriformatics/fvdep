import FvdepCore.Lifecycle.Classify
import FvdepCore.Workflow.Fetch
import FvdepCore.Workflow.Init

/-! `fvdep outdated [--json]` as a plan (contract `docs/contracts/U11-updates.md` O1–O6): Q1's
project + Q3's manifest (no lock, no Lake pin), U8 I1's narrowed W1 (`Init.cacheStop`), `refresh`
(F2), the pin's metadata through U5b L's pinned tree (its `lifecycle-v1.json`, else its
`index.json`'s projection; no toolchain check: metadata alone), the view V (the record after the
refresh: its document, else the pin's), S1's snapshot, one row per manifest module (O2), the lines
(O3) or the envelope (O4), the exit (O5). Builds nothing + takes no writer lock; a pin is served
with no notice (L6 sets one for the head alone). -/

namespace FvdepCore.Workflow.Outdated

open FvdepCore FvdepCore.Ids FvdepCore.Status FvdepCore.Lifecycle
open FvdepCore.Project (FileObs selectProject)
open FvdepCore.Workflow.Check (ask internalStop opNotice StatusHead retractedText)
open FvdepCore.Doc.Answer (jsonLine)
open FvdepCore.Workflow.Fetch (Refreshed failedLine refresh)
open FvdepCore.Index.Command (lines)

/-- O1: a parsed `outdated` line — `--json`, `--project <dir>`. -/
structure Args where
  json : Bool := false
  project : Option String := none
  deriving DecidableEq, Repr

/-- O2: a row's classification once its id has an unretracted version. -/
inductive Kind where
  | related (r : Relation)
  | upToDate
  | cachedEqual
  deriving DecidableEq, Repr

/-- O2: one manifest module's row — its pinned version, the latest unretracted version V lists + its
classification (none = no unretracted version), P8's retraction of the pinned version. -/
structure Row where
  module : ModuleId
  pinned : EntryVersion
  latest : Option (EntryVersion × Kind)
  retracted : Option Retraction
  deriving DecidableEq, Repr

/-- S1 for `outdated`: the record's observed notices (the record after this run), then the pin's,
then V's — each operation notice, in that order (P8 reads the first match). -/
def snapshotOf (rec : Option Record) (pin v : Feed) : Snapshot :=
  ⟨(((rec.map (·.observed)).getD []) ++ pin.notices ++ v.notices).filterMap fun n =>
      opNotice n.id n.version n.reason n.replacement⟩

/-- O2: the highest version of a list (U2's order); none for the empty list. -/
def highest : List EntryVersion → Option EntryVersion
  | [] => none
  | x :: xs =>
    match highest xs with
    | none => some x
    | some y => if x.cmp y == .lt then some y else some x

/-- O2: `m`'s candidates — the versions V lists for it that P8 over `s` leaves unretracted. -/
def candidates (v : Feed) (s : Snapshot) (m : ModuleId) : List EntryVersion :=
  ((v.operations.filter (·.id == m)).map (·.version)).filter fun x => (retraction s m x).isNone

/-- O2: the classification of the latest version `l` against the pinned `p` — equal = `upToDate`
after a successful refresh (`fresh`), `cachedEqual` after a failed one; else T2's relation over V's
edges of `m`. -/
def kindOf (v : Feed) (m : ModuleId) (fresh : Bool) (p l : EntryVersion) : Kind :=
  if l == p then (if fresh then .upToDate else .cachedEqual)
  else .related (classify (nodesOf v m) p l)

/-- O2 (`outdatedRow`): module `m` pinned at `p`, over the view V, S1's snapshot `s` + the
refresh's outcome (`fresh` = it succeeded). -/
def outdatedRow (v : Feed) (s : Snapshot) (fresh : Bool) (m : ModuleId) (p : EntryVersion) : Row :=
  { module := m
    pinned := p
    latest := (highest (candidates v s m)).map fun l => (l, kindOf v m fresh p l)
    retracted := retraction s m p }

/-- O3: a row's lines — its first line by classification, then P8's `not delivered` line. -/
def Row.lines (r : Row) : List String :=
  let h := s!"{r.module}  {r.pinned}"
  let first :=
    match r.latest with
    | some (l, .related x) => s!"{h} → {l}  {x.phrase}"
    | some (_, .upToDate) => h ++ "  up to date"
    | some (_, .cachedEqual) => h ++ "  no newer version in the last recorded status (fetch failed)"
    | none => h ++ "  no unretracted version"
  first :: (r.retracted.map fun x => "  not delivered: " ++ retractedText x).toList

/-- O4: §6's `compat` word of a row's classification. -/
def compatWord : Option (EntryVersion × Kind) → String
  | some (_, .related .same) => "same_behaviour"
  | some (_, .related .notStated) => "not_stated"
  | some (_, .related .major) => "major"
  | some (_, .upToDate) => "up_to_date"
  | some (_, .cachedEqual) => "cached_equal"
  | none => "none"

/-- O4: §6's row object (keys ascending). -/
def Row.toJson (r : Row) : Json.Value :=
  .obj
    [("compat", .str (compatWord r.latest)),
      ("latest", Doc.optStr (r.latest.map fun x => toString x.1)),
      ("module", .str (toString r.module)), ("pinned", .str (toString r.pinned)),
      ("retracted",
        match r.retracted with
        | some x =>
          .obj [("reason", .str x.reason), ("replacement", Doc.optStr (x.replacement.map toString))]
        | none => .null)]

/-- O5: the JSON `error` of a stop after the refresh = the earliest cause: F3's failure when the
refresh failed (`why`), else the stop. -/
def earliest (rec : Option Record) (why : Option String) (st : Stop) : Doc.Failure :=
  match why with
  | some w => ⟨.fetchFailed, failedLine w rec⟩
  | none => ⟨st.code, st.detail⟩

/-- O5: a stop's status — the record's head (+ F3's reason), else null + null. -/
def recordState (rec : Option Record) (why : Option String) : Doc.SnapshotState :=
  match rec with
  | some r => ⟨some r.commit, some r.fetched, why⟩
  | none => ⟨none, none, why⟩

/-- J1 + O5: a stop's envelope — the earliest cause, no rows, the record's state. -/
def stopEnvelope (rec : Option Record) (why : Option String) (st : Stop) : Doc.Envelope :=
  { command := .outdated
    exit := .failure
    error := some (earliest rec why st)
    result := [("modules", .arr [])]
    status := recordState rec why
    trusted := [] }

/-- S2 for `outdated`: the status head — the record after this run, else the pin (never fetched). -/
def headOf (rec : Option Record) (pin : Commit) : StatusHead :=
  match rec with
  | some r => .fetched r.commit r.fetched
  | none => .pinned pin

/-- O4 + O5: the rows' envelope — exit 0 after a successful refresh, else F3's failure (exit 2); the
status head + F3's reason. -/
def rowsEnvelope (rec : Option Record) (why : Option String) (head : StatusHead) (rows : List Row) :
    Doc.Envelope :=
  { command := .outdated
    exit := if why.isNone then .ok else .failure
    error := why.map fun w => ⟨.fetchFailed, failedLine w rec⟩
    result := [("modules", .arr (rows.map Row.toJson))]
    status := { head.state with fetchError := why }
    trusted := [] }

/-- J2's layout check at the producer: a document outside schema 1 = fvdep's `internal` fault (exit
2, no rows), the status's commit + a UTC fetch time + the fetch error kept. Unreached in every
tested run (ids + versions within their grammars, the record's fetch time UTC: L3 + L4). -/
def checked (e : Doc.Envelope) : Doc.Envelope :=
  if e.wellFormed then e
  else
    { e with
      exit := .failure
      error := some ⟨.internal, "the --json document does not fit schema 1"⟩
      result := [("modules", .arr [])]
      status := ⟨e.status.commit, e.status.fetched.filter Doc.isUtc, e.status.fetchError⟩
      trusted := [] }

/-! ## The plan -/

/-- O5: a stop — its line on stderr (after F3's when the refresh failed), exit 2; `--json` (J1):
then its envelope (`stopEnvelope`), the last write. -/
def stopped (json : Bool) (rec : Option Record) (why : Option String) (st : Stop) : Plan UInt32 :=
  if json then
    .step (.err (lines [st.line])) fun _ =>
      .step (.outBytes (jsonLine (checked (stopEnvelope rec why st)))) fun _ => .pure 2
  else Index.Command.stop [st.line] 2

/-- O1 → O5 after the pin's metadata `pf` (`rec` = the record after this run, `why` = F3's reason
when the refresh failed): V, S1, one row per manifest module (manifest order); text — the rows'
lines + the status line on stdout, exit 0 (2 after a failed refresh: F3's line is on stderr);
`--json` (J1) — the envelope, the last write. -/
def finish (json : Bool) (mf : Manifest.ManifestFile) (rec : Option Record) (why : Option String)
    (pf : Feed) : Plan UInt32 :=
  let v := (rec.map (·.document)).getD pf
  let s := snapshotOf rec pf v
  let rows := mf.modules.map fun e => outdatedRow v s why.isNone e.decl.module e.decl.version
  if json then
    .step (.outBytes (jsonLine (checked (rowsEnvelope rec why (headOf rec mf.library) rows))))
      fun _ => .pure (checked (rowsEnvelope rec why (headOf rec mf.library) rows)).exit.code
  else
    .step (.out (lines (rows.flatMap Row.lines ++ [(headOf rec mf.library).line]))) fun _ =>
      .pure (if why.isNone then 0 else 2)

/-- O1: the pin's metadata — its `lifecycle-v1.json` decoded (A4); absent (a pre-U11 pin) = its
`index.json`'s projection (A2: schemas 1 + 2, every locator null); a document outside its schema or
a feed over 1 MiB = `schema`, a link, special file or fault = `io`, each naming it. -/
def pinFeed (s : Oracle.Snap) : FileObs → Except Stop Feed
  | .bytes b =>
    match decodeLifecycle b with
    | .ok f => .ok f
    | .error e =>
      .error
        (.infra .schema
          (s!"the library snapshot {s.commit} holds a lifecycle-v1.json outside schema 1: " ++
            e.render))
  | .absent =>
    match Index.decodeIndex s.index with
    | .ok i => .ok (lifecycleOf i fun _ _ => none)
    | .error e =>
      .error
        (.infra .schema
          (s!"the library snapshot {s.commit} holds an index.json outside schemas 1 and 2: " ++
            e.render))
  | .tooLarge =>
    .error (.infra .schema s!"the library snapshot {s.commit} holds a lifecycle-v1.json over 1 MiB")
  | .nonregular k => .error (.infra .io (irregular s!"{s.tree}/lifecycle-v1.json" k))
  | .fault r => .error (.infra .io s!"{s.tree}/lifecycle-v1.json could not be read: {r}")

/-- O1 after the refresh: the pin's tree (U5b L: served from the store, else fetched + published; a
refusal = its stop), its `lifecycle-v1.json` (`pinFeed`), then `finish`; a stop = `stopped` with
the record + F3's reason (O5). -/
def pinRead (lim : Library.Limits) (json : Bool) (mf : Manifest.ManifestFile) (rec : Option Record)
    (why : Option String) : Plan UInt32 :=
  .step (.snapshot (some (toString mf.library)) lim) fun
    | .snapshot (.ok s) =>
      .step (.file s.tree "lifecycle-v1.json" Index.Command.feedCap) fun
        | .file o =>
          match pinFeed s o with
          | .ok pf => finish json mf rec why pf
          | .error st => stopped json rec why st
        | _ => stopped json rec why (internalStop "the pin's lifecycle feed")
    | .snapshot (.error r) => stopped json rec why (snapStop r)
    | _ => stopped json rec why (internalStop "the library snapshot")

/-- O1 + O5 after `refresh`: the new record → the pin's metadata; F3's failure → its line on stderr
first, then the pin's metadata (the prior record + the reason); a stop → `stopped` (no status). -/
def afterRefresh (lim : Library.Limits) (json : Bool) (mf : Manifest.ManifestFile) :
    Refreshed → Plan UInt32
  | .ok r => pinRead lim json mf (some r) none
  | .failed why prev =>
    .step (.err (lines [failedLine why prev])) fun _ => pinRead lim json mf prev (some why)
  | .stop st => stopped json none none st

/-- U8 I1's narrowed W1 (a cache at or below `fvdep.toml` or `fvdep.lock` = `io`, before the
fetch), then `refresh` + `afterRefresh`. -/
def onDest (lim : Check.Limits) (a : Args) (mf : Manifest.ManifestFile) :
    Except String Admit.Dest → Plan UInt32
  | .error why => stopped a.json none none (.infra .io why)
  | .ok d =>
    match Init.cacheStop d with
    | some st => stopped a.json none none st
    | none => (refresh lim.library).bind (afterRefresh lim.library a.json mf)

/-- Q3 after Lake's parse: `validate`, then the cache's place. -/
def onParse (lim : Check.Limits) (a : Args) (dir : String) : FvdepCore.Response → Plan UInt32
  | .parse r =>
    match manifestOf dir r with
    | .error st => stopped a.json none none st
    | .ok mf =>
      ask (.dest dir) Workflow.Response.dest?
        (stopped a.json none none (internalStop "the cache destinations")) (onDest lim a mf)
  | _ => stopped a.json none none (internalStop "the manifest parse")

/-- Q3: the manifest's text (Q2's read), then Lake's parse. -/
def onManifest (lim : Check.Limits) (a : Args) (dir : String) : FvdepCore.Response → Plan UInt32
  | .file o =>
    match manifestText dir o with
    | .error st => stopped a.json none none st
    | .ok text => .step (.parse text) (onParse lim a dir)
  | _ => stopped a.json none none (internalStop "the manifest read")

/-- Q1: the project, then its manifest. -/
def onProject (lim : Check.Limits) (a : Args) : FvdepCore.Response → Plan UInt32
  | .project seen =>
    match projectDir (selectProject seen) with
    | .error st => stopped a.json none none st
    | .ok dir => .step (.file dir "fvdep.toml" (Manifest.maxBytes + 1)) (onManifest lim a dir)
  | _ => stopped a.json none none (internalStop "the project observation")

/-- `fvdep outdated [--json]` (contract U11 O1): the project, its manifest, the cache's place, the
refresh, the pin's metadata, the rows. -/
def plan (lim : Check.Limits) (a : Args) : Plan UInt32 :=
  .step (.project a.project) (onProject lim a)

/-- Human-facing usage text of `fvdep outdated`. -/
def usage : String :=
  "Usage: fvdep outdated [--json] [--project <dir>]\n\n" ++
    "Shows the newer versions of the modules of fvdep.toml.\n" ++
    "It first records the library's latest versions and retractions, as fvdep fetch does.\n" ++
    "For each module, it names the latest version that is not retracted.\n" ++
    "It also says if the library records a proof that this version behaves the same.\n" ++
    "If the fetch fails, it reports from the last recorded status\n" ++
    "(or from the library commit in fvdep.toml) and exits with 2.\n" ++
    "fvdep.toml and fvdep.lock do not change. fvdep's own cache can change.\n\n" ++
    "Options:\n" ++
    "  --json           Print the result as one JSON document (schema 1).\n" ++
    "  --project <dir>  Use the project in <dir> (before or after the command).\n" ++
    "  --help           Show this help.\n"

end FvdepCore.Workflow.Outdated

import FvdepAudit.Lifecycle.Classify.Spec
import FvdepAudit.Workflow.Check.Spec
import FvdepCore.Workflow.Report

/-! R's commands written apart (contract `docs/contracts/U8-workflow.md` R + J, U10 C1–C3):
`SelectRun` = R1's snapshot as a relation over the observation answers — Q1's selection (no project
= the head, a project = Q3's manifest read, Lake's parse + validation, then its pin, a refusal =
Q1's stop), L's snapshot (its notice first, on stderr), Q5's `libraryOf`, the snapshot's commit —
continued by the command's own relation; `ListRun` = `list`'s (R2's writes over the shipped `rows`
+ `currentRows`, their faithfulness = `RowsS` + `CurrentS`: claims `listRows` + `listProfiles`).
Shared with the shipped code: `check`'s Q readers + their claims (`projectS`, `manifestTextS`,
`manifestOfS`, `libraryOfS`, `snapStopS`), `rows`, `currentRows`, `profileShown` (claim
`showProfiles`), `profileFind` + `profileNotices` (U11 B7: claim `showProfilesRemoved`), the
lines (`Row.line`, `profileLine`, `profileLines`, `profileEntryLines`, `removedProfileLines`:
tested presentation), the envelopes (their layouts: `listResults`), `jsonLine`. -/

namespace FvdepAudit.Workflow.Report.Spec

open FvdepCore FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Limits jsonLine)
open FvdepCore.Workflow.Report (ListArgs Row)
open FvdepCore.Index (ProfileRow Area)
open FvdepCore.Package (ProfileRef)
open FvdepAudit.Workflow.Check.Spec (Evs Asked projectS manifestTextS manifestOfS libraryOfS
  snapStopS internalS)
open FvdepAudit.Index.Command.Spec (Out)
open FvdepAudit.Lifecycle.Classify.Spec (ClassS)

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

/-- U10 P4 + C2 written apart: `sel` = the current entries of the rows `rs` — each a row of `rs`
listing ≥ 1 operation (a preview only under `previews`) that no row of its id + area exceeds in
version (U2 I2), every such row selected, ordered by id (strictly ascending text), the published
entry before the preview of one id. -/
def CurrentS (previews : Bool) (rs sel : List ProfileRow) : Prop :=
  (∀ x ∈ sel,
      x ∈ rs ∧
        x.operations ≠ [] ∧
        (x.area = .preview → previews = true) ∧
        ∀ y ∈ rs, y.id = x.id → y.area = x.area → y.version.le x.version) ∧
    (∀ x ∈ rs,
      x.operations ≠ [] →
        (x.area = .preview → previews = true) →
        (∀ y ∈ rs, y.id = x.id → y.area = x.area → y.version.le x.version) → x ∈ sel) ∧
    sel.Pairwise fun x y => x.id < y.id ∨ x.id = y.id ∧ x.area = .published ∧ y.area = .preview

/-- U10 C3 written apart: `show`'s entries for the target `r` over the rows `rs` — a version = the
rows of that id + version (either area); none = the current entries, both areas, among the rows of
the id. -/
def ShownS (rs : List ProfileRow) (r : ProfileRef) (xs : List ProfileRow) : Prop :=
  match r.version with
  | some v => xs = rs.filter fun x => decide (x.id = r.id ∧ x.version = v)
  | none => CurrentS true (rs.filter fun x => decide (x.id = r.id)) xs

/-- U11 B7 written apart: what `show` prints for the profile target `r` over the index `i` — the
entries `ShownS` selects when it selects any; else a removed record of the profile id `r.id`: the
given version's, or (no version) one that no removed record of the id exceeds in version (U2 I2);
else nothing (B1: an operation's removed record never answers a profile target). -/
def FoundS (i : FvdepCore.Index.IndexFile) (r : ProfileRef) :
    FvdepCore.Workflow.Report.ProfileFound → Prop
  | .rows xs => xs ≠ [] ∧ ShownS (i.profiles.getD []) r xs
  | .removed x =>
    ShownS (i.profiles.getD []) r [] ∧
      x ∈ i.removed ∧
      x.id = .profile r.id ∧
      match r.version with
      | some v => x.version = v
      | none => ∀ y ∈ i.removed, y.id = .profile r.id → y.version.le x.version
  | .unknown =>
    ShownS (i.profiles.getD []) r [] ∧
      ∀ y ∈ i.removed,
        y.id = .profile r.id →
          match r.version with
          | some v => y.version ≠ v
          | none => False

/-- U11 B7 written apart: the notices `show` prints for profile entry (`id`, `v`) — every notice of
that profile id + version, registry order. -/
def NoticesS (i : FvdepCore.Index.IndexFile) (id : String) (v : Ids.EntryVersion)
    (ns : List FvdepCore.Index.Notice) : Prop :=
  ns = i.notices.filter fun n => decide (n.id = .profile id ∧ n.version = v)

/-- An area's text written apart (interface §6). -/
def areaS : Area → String
  | .published => "published"
  | .preview => "preview"

/-- U10 C2 + interface §6 written apart: a current profile entry's object — its area, id, each
operation (contract `<id>@<version>`, name, status = the entry's area), version. -/
def profileS (r : ProfileRow) : FvdepCore.Json.Value :=
  .obj
    [("area", .str (areaS r.area)), ("id", .str r.id),
      ("operations",
        .arr
          (r.operations.map fun o =>
            .obj
              [("contract", .str (toString o.contract.1 ++ "@" ++ toString o.contract.2)),
                ("name", .str o.name), ("status", .str (areaS r.area))])),
      ("version", .str (toString r.version))]

/-- J2's default `list` result written apart. -/
def listEmptyS : List (String × FvdepCore.Json.Value) :=
  [("operations", .arr []), ("profiles", .arr [])]

/-- J2's `list` envelope written apart: the rows, the current profile entries, the served commit as
the status snapshot's commit (never fetched), no trusted base. -/
def listEnvelopeS (c : Ids.Commit) (rs : List Row) (ps : List ProfileRow) :
    FvdepCore.Doc.Envelope :=
  { command := .list
    exit := .ok
    error := none
    result := [("operations", .arr (rs.map rowS)), ("profiles", .arr (ps.map profileS))]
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

/-- R2's writes over the served commit `c` + the decoded index `i`: text = the rows' lines, then the
current profile entries' lines (`previews`: both areas), exit 0; `--json` = the envelope, its
exit. -/
def Finished (json previews : Bool) (c : Ids.Commit) (i : FvdepCore.Index.IndexFile) (evs : Evs)
    (code : UInt32) : Prop :=
  if json then
    evs =
        [(.outBytes
              (jsonLine
                (FvdepCore.Workflow.Report.envelope c (FvdepCore.Workflow.Report.rows i.operations)
                  (FvdepCore.Workflow.Report.currentRows previews (i.profiles.getD [])))),
            .done)] ∧
      code =
        (FvdepCore.Workflow.Report.envelope c (FvdepCore.Workflow.Report.rows i.operations)
            (FvdepCore.Workflow.Report.currentRows previews (i.profiles.getD []))).exit.code
  else
    evs =
        [(.out
              (Out
                ((FvdepCore.Workflow.Report.rows i.operations).map Row.line ++
                  (FvdepCore.Workflow.Report.currentRows previews (i.profiles.getD [])).map
                    FvdepCore.Workflow.Report.profileLine)),
            .done)] ∧
      code = 0

/-- R1 → R2: a complete run of `fvdep list`. -/
def ListRun (lim : Limits) (a : ListArgs) (evs : Evs) (code : UInt32) : Prop :=
  SelectRun (Stopped a.json) (fun c i _ => Finished a.json a.previews c i) lim a.project evs code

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

/-! ## R3: `show` -/

/-- A text-only stop: its line on stderr, exit 2. -/
def TextStopped (st : Stop) (evs : Evs) (code : UInt32) : Prop :=
  evs = [(.err (Out [st.line]), .done)] ∧ code = 2

/-- R3: a stage's failure, naming the target (`<ref>: <detail>` under interface §6's code). -/
def stageStopS (ref : String) (k : FvdepCore.Oracle.Cause) : Stop :=
  .infra (FvdepAudit.Workflow.Check.Spec.publicS k.code) s!"{ref}: {k.detail}"

/-- R3: E3's refusal of the registry entry (U5b E3's texts), naming the target. -/
def entryWhyS (ref : String) (c : Ids.Commit) : FvdepCore.Oracle.Why → Stop
  | .inconsistent r => .infra .schema s!"{ref} is inconsistent in library commit {c}: {r}"
  | .budget => .infra .io s!"{ref}: the registry entry passes its decode budget"
  | .cannotCarry => .infra .schema s!"{ref}: the spec has a type fvdep cannot carry"

/-- R3's relation after its resolution: the shown operation's events + exit. -/
abbrev ShownRel := FvdepCore.Workflow.Report.Shown → Evs → UInt32 → Prop

/-- R3 after the spec export: its read, then `K`. -/
def SpecExportRun (S : StopRel) (K : ShownRel) (ref : String) (o : FvdepCore.Index.Operation)
    (spec : Lean.Name) (abi : Option (Lean.Name × Lean.Name))
    (r : Except FvdepCore.Oracle.Cause ByteArray) (evs : Evs) (code : UInt32) : Prop :=
  match r with
  | .error e => S (stageStopS ref e) evs code
  | .ok b =>
    match FvdepCore.Export.read Lean.githash Lean.versionString b with
    | .error x =>
      S (.infra .io s!"{ref}: the spec export is unreadable at line {x.line}: {x.reason}") evs code
    | .ok ds => K ⟨o, spec, abi, ds⟩ evs code

/-- R3 after E3's export of `M.entry`: `entrySpec` + `entryAbi`, then the spec export (module
index `n`). -/
def EntryExportRun (lim : Limits) (n : Nat) (S : StopRel) (K : ShownRel) (c : Ids.Commit)
    (ref : String) (o : FvdepCore.Index.Operation) (mods : List Lean.Name) (view : String)
    (r : Except FvdepCore.Oracle.Cause ByteArray) (evs : Evs) (code : UInt32) : Prop :=
  match r with
  | .error e => S (stageStopS ref e) evs code
  | .ok b =>
    match FvdepCore.Export.read Lean.githash Lean.versionString b with
    | .error x =>
      S (.infra .io s!"{ref}: the registry export is unreadable at line {x.line}: {x.reason}") evs
        code
    | .ok ds =>
      match FvdepCore.Oracle.entrySpec lim.decodeNodes o.id o.version mods ds,
        FvdepCore.Oracle.entryAbi lim.decodeNodes o.id o.version mods ds with
      | .ok spec, .ok abi =>
        Asked
          (.leanexport n view
            (FvdepCore.Oracle.Command.dotted (Ids.leanModule o.id o.version) ::
              (abi.map fun x => FvdepCore.Oracle.Command.dotted x.1).toList)
            (toString spec :: (abi.map fun x => toString x.2).toList))
          Workflow.Response.leanexport evs fun x rest =>
          SpecExportRun S K ref o spec abi x rest code
      | .error w, _ => S (entryWhyS ref c w) evs code
      | _, .error w => S (entryWhyS ref c w) evs code

/-- R3 after the view: E3's export of `M.entry` (module index `n`). -/
def ViewRun (lim : Limits) (n : Nat) (S : StopRel) (K : ShownRel) (c : Ids.Commit) (ref : String)
    (o : FvdepCore.Index.Operation) (mods : List Lean.Name) (MT : String)
    (r : Except FvdepCore.Oracle.Cause String) (evs : Evs) (code : UInt32) : Prop :=
  match r with
  | .error e => S (stageStopS ref e) evs code
  | .ok view =>
    Asked (.leanexport n view [MT] [MT ++ ".entry"]) Workflow.Response.leanexport evs fun x rest =>
      EntryExportRun lim n S K c ref o mods view x rest code

/-- R3 after K2's discovery: E2's coherence, then the view (module index `n`). -/
def ClosureRun (h : ByteArray → String) (lim : Limits) (n : Nat) (S : StopRel) (K : ShownRel)
    (c : Ids.Commit) (i : FvdepCore.Index.IndexFile) (s : FvdepCore.Oracle.Snap)
    (o : FvdepCore.Index.Operation) (ref MT : String)
    (r : Except String (List FvdepCore.Oracle.Src)) (evs : Evs) (code : UInt32) : Prop :=
  match r with
  | .error why => S (.infra .io s!"{ref}: the library: {why}") evs code
  | .ok srcs =>
    match
      FvdepCore.Oracle.coherence h (FvdepCore.Index.Command.textOfBytes s.toolchain) i o
        (FvdepCore.Index.Rules.entryModule o.id o.version) srcs with
    | some why => S (.infra .schema s!"{ref} is inconsistent in library commit {c}: {why}") evs code
    | none =>
      Asked (.view n s.tree [MT]) Workflow.Response.view evs fun x rest =>
        ViewRun lim n S K c ref o
          (FvdepCore.Index.Rules.closure (FvdepCore.Oracle.factsOf srcs)
            (FvdepCore.Index.Rules.entryModule o.id o.version))
          MT x rest code

/-- R3 for an active operation: T1 (no kernel pins), K2's discovery of the entry module, E2's
coherence, the view, E3's export, the spec export (U5b E's resolution) in the run namespace of
module index `n`. -/
def ResolveRun (h : ByteArray → String) (lim : Limits) (n : Nat) (S : StopRel) (K : ShownRel)
    (c : Ids.Commit) (i : FvdepCore.Index.IndexFile) (s : FvdepCore.Oracle.Snap)
    (o : FvdepCore.Index.Operation) (evs : Evs) (code : UInt32) : Prop :=
  Asked (.tools false) Workflow.Response.tools evs fun x rest =>
    match x with
    | .error e => S (stageStopS s!"{o.id}@{o.version}" e) rest code
    | .ok _ =>
      Asked
        (.closure n s.tree
          [FvdepCore.Oracle.Command.dotted (FvdepCore.Index.Rules.entryModule o.id o.version)])
        Workflow.Response.closure rest fun y rest2 =>
        ClosureRun h lim n S K c i s o s!"{o.id}@{o.version}"
          (FvdepCore.Oracle.Command.dotted (FvdepCore.Index.Rules.entryModule o.id o.version)) y
          rest2 code

/-- R3 after R1: the target's lookup, then its lines (stdout, exit 0) or its stop. -/
def ShowServedRun (h : ByteArray → String) (lim : Limits) (t : FvdepCore.Workflow.Report.Target) :
    ContRel := fun c i s evs code =>
  match t with
  | .profile r =>
    match FvdepCore.Workflow.Report.profileFind i r with
    | .unknown =>
      TextStopped (.plain .usage s!"unknown target {r}: the library snapshot {c} does not list it")
        evs code
    | .removed x =>
      evs = [(.out (Out (FvdepCore.Workflow.Report.removedProfileLines i r.id x)), .done)] ∧
        code = 0
    | .rows xs =>
      evs = [(.out (Out (xs.flatMap (FvdepCore.Workflow.Report.profileEntryLines i))), .done)] ∧
        code = 0
  | .op m v =>
    match FvdepCore.Workflow.Report.find i m v with
    | .unknown =>
      TextStopped (FvdepCore.Workflow.Report.unknownStop (FvdepCore.Workflow.Report.refText m v) c)
        evs code
    | .removed r =>
      evs = [(.out (Out (FvdepCore.Workflow.Report.removedLines i m r)), .done)] ∧ code = 0
    | .active o =>
      ResolveRun h lim 0 TextStopped
        (fun x evs2 code2 =>
          evs2 = [(.out (Out (FvdepCore.Workflow.Report.shownLines i x)), .done)] ∧ code2 = 0)
        c i s o evs code

/-- R3: a complete run of `fvdep show` — a malformed target = `usage` before any read; else R1,
then `ShowServedRun`. -/
def ShowRun (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Report.TargetArgs)
    (evs : Evs) (code : UInt32) : Prop :=
  match FvdepCore.Workflow.Report.Target.parse a.target with
  | none => TextStopped (.plain .usage s!"{a.target} is no operation id or profile target") evs code
  | some t => SelectRun TextStopped (ShowServedRun h lim t) lim a.project evs code

/-- An effect `fvdep show` may issue: R1's, T1 (no kernel pins), K2's discovery, the view, an
export, an output (text alone). -/
def ShowAllowed (e : FvdepCore.Eff) : Prop :=
  (∃ x, e = .project x) ∨
    (∃ d c, e = .file d "fvdep.toml" c) ∨
    (∃ t, e = .parse t) ∨
    (∃ p l, e = .snapshot p l) ∨
    e = .workflow (.tools false) ∨
    (∃ t rs, e = .workflow (.closure 0 t rs)) ∨
    (∃ t rs, e = .workflow (.view 0 t rs)) ∨
    (∃ v im rs, e = .workflow (.leanexport 0 v im rs)) ∨ (∃ s, e = .out s) ∨ ∃ s, e = .err s

/-- R3 + A3: the tokens after the command, read from `(t, p)` to `r` — one target (no leading
`--`), one command-local `--project <dir>`, in either order; no other token. -/
inductive TargetTokens : Option String → Option String → List String → String × Option String → Prop
  | done (t : String) (p : Option String) : TargetTokens (some t) p [] (t, p)
  |
  target (p : Option String) (x : String) (rest : List String) (r : String × Option String) :
    x.startsWith "--" = false → TargetTokens (some x) p rest r → TargetTokens none p (x :: rest) r
  |
  project (t : Option String) (d : String) (rest : List String) (r : String × Option String) :
    TargetTokens t (some d) rest r → TargetTokens t none ("--project" :: d :: rest) r

/-- R3 + A3: a well-formed `show` line — `show` + its tokens, or a leading `--project <dir>` +
`show` + tokens holding no command-local `--project`. -/
def ShowLine (args : List String) (a : FvdepCore.Workflow.Report.TargetArgs) : Prop :=
  (∃ rest, args = "show" :: rest ∧ TargetTokens none none rest (a.target, a.project)) ∨
    ∃ d rest t,
      args = "--project" :: d :: "show" :: rest ∧
        TargetTokens none none rest (t, none) ∧ a = ⟨t, some d⟩

/-! ## R4: `brief` -/

/-- R4 after R1: the lookup (an unknown target = R3's line, a removed one = its stop), then its
lines (stdout, exit 0) over R3's resolution. -/
def BriefServedRun (h : ByteArray → String) (lim : Limits) (m : Ids.ModuleId)
    (v : Option Ids.EntryVersion) : ContRel := fun c i s evs code =>
  match FvdepCore.Workflow.Report.find i m v with
  | .unknown =>
    TextStopped (FvdepCore.Workflow.Report.unknownStop (FvdepCore.Workflow.Report.refText m v) c)
      evs code
  | .removed r => TextStopped (FvdepCore.Workflow.Report.removedBriefStop r) evs code
  | .active o =>
    ResolveRun h lim 0 TextStopped
      (fun x evs2 code2 =>
        evs2 = [(.out (Out (FvdepCore.Workflow.Report.briefLines i x)), .done)] ∧ code2 = 0)
      c i s o evs code

/-- R4: a complete run of `fvdep brief` — a target outside U2's `ModuleRef` = `usage` before any
read; else R1, then `BriefServedRun`. -/
def BriefRun (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Report.TargetArgs)
    (evs : Evs) (code : UInt32) : Prop :=
  match Ids.ModuleRef.parse a.target with
  | none => TextStopped (.plain .usage s!"{a.target} is no operation id") evs code
  | some r => SelectRun TextStopped (BriefServedRun h lim r.id r.version) lim a.project evs code

/-- An effect `fvdep brief` may issue = one `show` may (R4 resolves as R3). -/
abbrev BriefAllowed (e : FvdepCore.Eff) : Prop := ShowAllowed e

/-- R4 + A3: a well-formed `brief` line — `brief` + its tokens, or a leading `--project <dir>` +
`brief` + tokens holding no command-local `--project`. -/
def BriefLine (args : List String) (a : FvdepCore.Workflow.Report.TargetArgs) : Prop :=
  (∃ rest, args = "brief" :: rest ∧ TargetTokens none none rest (a.target, a.project)) ∨
    ∃ d rest t,
      args = "--project" :: d :: "brief" :: rest ∧
        TargetTokens none none rest (t, none) ∧ a = ⟨t, some d⟩

/-! ## U11 D: `diff` -/

/-- D2's nodes written apart: the index's operation rows of `m` in index order, each version + its
compat edge (C5's status). -/
def nodesIndexS (i : FvdepCore.Index.IndexFile) (m : Ids.ModuleId) :
    List FvdepCore.Lifecycle.Node :=
  (i.operations.filter fun o => decide (o.id = m)).map fun o =>
    ⟨o.version, o.compat.map fun c => (c.version, c.status)⟩

/-- D2's first line written apart: T2's relation `r` between `u` + `v` over the snapshot's index
(`ClassS`: a path of proven steps = `same`; else one major version = `notStated`; else
`major`), in O3's words. -/
def DiffHeadS (i : FvdepCore.Index.IndexFile) (m : Ids.ModuleId) (u v : Ids.EntryVersion)
    (l : String) : Prop := ∃ r, ClassS (nodesIndexS i m) u v r ∧ l = s!"{m} {u} → {v}: " ++ r.phrase

/-- D2's write: the relation's line (`DiffHeadS`), `u`'s lines, `v`'s lines, then `u`'s notices
+ `v`'s, on stdout, exit 0. -/
def DiffOutS (i : FvdepCore.Index.IndexFile) (m : Ids.ModuleId) (u v : Ids.EntryVersion)
    (a b : FvdepCore.Workflow.Report.Side) (evs : Evs) (code : UInt32) : Prop :=
  ∃ l,
    DiffHeadS i m u v l ∧
      evs =
        [(.out
              (Out
                (l ::
                  (FvdepCore.Workflow.Report.sideLines u a ++
                    FvdepCore.Workflow.Report.sideLines v b ++
                    FvdepCore.Workflow.Report.diffNotices i m u ++
                    FvdepCore.Workflow.Report.diffNotices i m v))),
            .done)] ∧
      code = 0

/-- D1: a member version's side, then `K` — an active one = R3's resolution in the run namespace of
module index `n` (`ResolveRun`), a removed one as is. -/
def SideRun (h : ByteArray → String) (lim : Limits) (n : Nat) (c : Ids.Commit)
    (i : FvdepCore.Index.IndexFile) (s : FvdepCore.Oracle.Snap)
    (K : FvdepCore.Workflow.Report.Side → Evs → UInt32 → Prop) :
    FvdepCore.Workflow.Report.Member → Evs → UInt32 → Prop
  | .active o => ResolveRun h lim n TextStopped (fun x => K (.active x)) c i s o
  | .removed r => K (.removed r)

/-- D1 after R1: both versions' membership (`u` first; an unknown version = R3's unknown `usage`
line, exit 2) before any resolution, then `u`'s side at module index 0, `v`'s at 1, then D2's
write. -/
def DiffServedRun (h : ByteArray → String) (lim : Limits) (m : Ids.ModuleId)
    (u v : Ids.EntryVersion) : ContRel := fun c i s evs code =>
  match FvdepCore.Workflow.Report.member i m u, FvdepCore.Workflow.Report.member i m v with
  | none, _ =>
    TextStopped
      (FvdepCore.Workflow.Report.unknownStop (FvdepCore.Workflow.Report.refText m (some u)) c) evs
      code
  | some _, none =>
    TextStopped
      (FvdepCore.Workflow.Report.unknownStop (FvdepCore.Workflow.Report.refText m (some v)) c) evs
      code
  | some a, some b =>
    SideRun h lim 0 c i s (fun x => SideRun h lim 1 c i s (fun y => DiffOutS i m u v x y) b) a evs
      code

/-- D1: a complete run of `fvdep diff` — a malformed id or version, or two equal versions =
`usage` before any read; else R1 (no `--project`: the nearest project's pin, else the head), then
`DiffServedRun`. -/
def DiffRun (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Report.DiffArgs)
    (evs : Evs) (code : UInt32) : Prop :=
  match Ids.ModuleId.parse a.id, Ids.EntryVersion.parse a.fromVer,
    Ids.EntryVersion.parse a.toVer with
  | none, _, _ => TextStopped (.plain .usage s!"{a.id} is no operation id") evs code
  | some _, none, _ => TextStopped (FvdepCore.Workflow.Report.versionStop a.fromVer) evs code
  | some _, some _, none => TextStopped (FvdepCore.Workflow.Report.versionStop a.toVer) evs code
  | some m, some u, some v =>
    if u = v then TextStopped (.plain .usage "fvdep diff compares two different versions.") evs code
    else SelectRun TextStopped (DiffServedRun h lim m u v) lim none evs code

/-- An effect `fvdep diff` may issue = one `show` may, at module index 0 or 1 (each version's
resolution in its own run namespace). -/
def DiffAllowed (e : FvdepCore.Eff) : Prop :=
  (∃ x, e = .project x) ∨
    (∃ d c, e = .file d "fvdep.toml" c) ∨
    (∃ t, e = .parse t) ∨
    (∃ p l, e = .snapshot p l) ∨
    e = .workflow (.tools false) ∨
    (∃ n t rs, n ≤ 1 ∧ e = .workflow (.closure n t rs)) ∨
    (∃ n t rs, n ≤ 1 ∧ e = .workflow (.view n t rs)) ∨
    (∃ n v im rs, n ≤ 1 ∧ e = .workflow (.leanexport n v im rs)) ∨
    (∃ s, e = .out s) ∨ ∃ s, e = .err s

/-- D1: a well-formed `diff` line — `diff` + exactly three operands, none starting with `--` (no
option, `--project` included: interface §1). -/
def DiffLine (args : List String) (a : FvdepCore.Workflow.Report.DiffArgs) : Prop :=
  args = ["diff", a.id, a.fromVer, a.toVer] ∧
    a.id.startsWith "--" = false ∧
    a.fromVer.startsWith "--" = false ∧ a.toVer.startsWith "--" = false

end FvdepAudit.Workflow.Report.Spec

import FvdepCore.Lifecycle.Classify
import FvdepCore.Package.Target
import FvdepCore.Workflow.Check

/-! `fvdep list`, `show` + `brief` as plans (contract `docs/contracts/U8-workflow.md` R + J, U10
C1–C3): R1's snapshot (`select`, shared) — inside a project (Q1) its pin (Q3: the manifest's read,
Lake's parse + validation), else the library source's head (L: a fallback to the last fetched head =
its notice on stderr, first) — then Q5's `libraryOf` (the toolchain check, `index.json` in schema 1
or 2) + the snapshot's commit, then the command. R2 `list`: per operation id its latest version
over the decoded index's order (C6: ids ascending, then versions numerically) with its proven +
total obligation counts, then U10 C2's current profile entries (a schema-1 index lists none); text =
one line per row, `--json` = J's envelope. R3 `show` reads a profile target from `index.json` alone
(U10 C3). No write + no writer lock: R's commands capture no project source + build nothing for a
verdict (no W1 check, as `init`). -/

namespace FvdepCore.Workflow.Report

open FvdepCore FvdepCore.Status FvdepCore.Workflow.Check
open FvdepCore.Doc.Answer (jsonLine)
open FvdepCore.Doc.Answer (sealed answerOf stopOf)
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

/-! ### U10 C2: the current profile entries -/

/-- U10 P4: area `a`'s current entry among one id's rows (the index's order: versions ascending) —
its latest version, none when that version lists no operation (never an earlier one). -/
def currentIn (a : FvdepCore.Index.Area) (g : List FvdepCore.Index.ProfileRow) :
    Option FvdepCore.Index.ProfileRow :=
  match (g.filter fun x => x.area == a).getLast? with
  | some r => if r.operations.isEmpty then none else some r
  | none => none

/-- The rows' ids, each once, in the index's order (ids ascending). -/
def idsOf : List FvdepCore.Index.ProfileRow → List String
  | a :: b :: rest => if a.id == b.id then idsOf (b :: rest) else a.id :: idsOf (b :: rest)
  | [a] => [a.id]
  | [] => []

/-- U10 C2: the current entries — per id (ascending) its current published entry, then, with
`previews`, its current preview (claim `listProfiles`). -/
def currentRows (previews : Bool) (rs : List FvdepCore.Index.ProfileRow) :
    List FvdepCore.Index.ProfileRow :=
  (idsOf rs).flatMap fun id =>
    (currentIn .published (rs.filter fun x => x.id == id)).toList ++
      if previews then (currentIn .preview (rs.filter fun x => x.id == id)).toList else []

/-- U10 C2's text line of a current entry. -/
def profileLine (r : FvdepCore.Index.ProfileRow) : String :=
  s!"{r.id}@{r.version}  {r.area.text}  {r.operations.length} operations"

/-- Interface §6's object of a current entry (keys ascending): each operation's status = the
entry's area. -/
def profileJson (r : FvdepCore.Index.ProfileRow) : FvdepCore.Json.Value :=
  .obj
    [("area", .str r.area.text), ("id", .str r.id),
      ("operations",
        .arr
          (r.operations.map fun o =>
            .obj
              [("contract", .str s!"{o.contract.1}@{o.contract.2}"), ("name", .str o.name),
                ("status", .str r.area.text)])),
      ("version", .str (toString r.version))]

/-- J2: the envelope of the rows + the current profile entries before its layout check. -/
def envelopeOf (c : Ids.Commit) (rs : List Row) (ps : List FvdepCore.Index.ProfileRow) :
    FvdepCore.Doc.Envelope :=
  answerOf .list .ok (some c)
    [("operations", .arr (rs.map Row.toJson)), ("profiles", .arr (ps.map profileJson))]

/-- J2's layout check at the producer (`sealed`). Its fault = unreached in every tested run: the
decoded index's caps bound its strings. -/
def envelope (c : Ids.Commit) (rs : List Row) (ps : List FvdepCore.Index.ProfileRow) :
    FvdepCore.Doc.Envelope := sealed emptyResult (envelopeOf c rs ps)

/-- J2: a stop's envelope (no status snapshot reached). -/
def stopEnvelope (st : Stop) : FvdepCore.Doc.Envelope := stopOf .list emptyResult st.code st.detail

/-- A stop: its line on stderr, exit 2; `--json` (J1): then its envelope, the last write. -/
def stopped (json : Bool) (st : Stop) : Plan UInt32 :=
  FvdepCore.Doc.Answer.stop json (stopEnvelope st) st.line

/-- R2's writes: text = the rows' lines, then the current profile entries' lines, on stdout, exit 0;
`--json` = their envelope, its exit. -/
def finish (json previews : Bool) (c : Ids.Commit) (i : FvdepCore.Index.IndexFile) : Plan UInt32 :=
  let ps := currentRows previews (i.profiles.getD [])
  FvdepCore.Doc.Answer.write json (envelope c (rows i.operations) ps)
    ((rows i.operations).map Row.line ++ ps.map profileLine)

/-- `fvdep list [--previews] [--json]`: R1, then R2's writes. -/
def listPlan (lim : Limits) (a : ListArgs) : Plan UInt32 :=
  select (stopped a.json) (fun c i _ => finish a.json a.previews c i) lim a.project

/-- Human-facing usage text of `fvdep list`. -/
def listUsage : String :=
  "Usage: fvdep list [--previews] [--json] [--project <dir>]\n\n" ++
    "Lists each library operation at its latest version with its proven obligations.\n" ++
    "Then lists the current published entry of each package profile, with its\n" ++
    "number of operations.\n" ++
    "Inside a project, it reads the library commit that fvdep.toml pins.\n" ++
    "Outside a project, it reads the current head of the library source\n" ++
    "(FVDEP_LIBRARY_URL).\n\n" ++
    "Options:\n" ++
    "  --previews       Also list each profile's current preview entry.\n" ++
    "  --json           Print the result as one JSON document (schema 1).\n" ++
    "  --project <dir>  Use the project in <dir> (before or after the command).\n" ++
    "  --help           Show this help.\n"

/-! ## R3: `show` (+ R4's shared resolution) -/

/-- R3 + R4: a parsed `show` or `brief` line — the target's text, `--project <dir>`, `show`'s
`--json` (`brief`: always false). -/
structure TargetArgs where
  target : String
  project : Option String := none
  json : Bool := false
  deriving DecidableEq, Repr

/-- R3's target: an operation id + an optional version, or a profile target (U10 C1). -/
inductive Target where
  | op (m : Ids.ModuleId) (v : Option Ids.EntryVersion)
  | profile (r : FvdepCore.Package.ProfileRef)

/-- R3's target grammar: `<id>[@<ver>]` (U2's `ModuleRef`), else a profile target (U10 C1's
`<profile>[@<ver>]`; the two are disjoint: a profile id holds `:`, an operation id none). -/
def Target.parse (s : String) : Option Target :=
  match Ids.ModuleRef.parse s with
  | some r => some (.op r.id r.version)
  | none => (FvdepCore.Package.ProfileRef.parse s).map .profile

/-- R3's lookup in the decoded index: an active operation, a removed record, or nothing. -/
inductive Found where
  | active (o : FvdepCore.Index.Operation)
  | removed (r : FvdepCore.Index.Removed)
  | unknown

/-- `b`'s version is greater than `a`'s (U2 I2). -/
def newer (a b : Ids.EntryVersion) : Bool := Ids.EntryVersion.cmp a b == .lt

/-- The latest operation of `m` (U2 I2's numeric order). -/
def latestOp (m : Ids.ModuleId) (ops : List FvdepCore.Index.Operation) :
    Option FvdepCore.Index.Operation :=
  ops.foldl
    (fun acc o =>
      if o.id == m then
        match acc with
        | some a => if newer a.version o.version then some o else some a
        | none => some o
      else acc)
    none

/-- One step of `latestRemoved`: a record of `m` replaces the accumulator when newer. -/
def latestStep (m : FvdepCore.Index.EntryId) (acc : Option FvdepCore.Index.Removed)
    (r : FvdepCore.Index.Removed) : Option FvdepCore.Index.Removed :=
  if r.id == m then
    match acc with
    | some a => if newer a.version r.version then some r else some a
    | none => some r
  else acc

/-- The latest removed record of `m` (either class: U11 B1). -/
def latestRemoved (m : FvdepCore.Index.EntryId) (rs : List FvdepCore.Index.Removed) :
    Option FvdepCore.Index.Removed := rs.foldl (latestStep m) none

/-- R3: a given version = its operation row, else its removed record; no version = the latest
operation, else the latest removed record. -/
def find (i : FvdepCore.Index.IndexFile) (m : Ids.ModuleId) : Option Ids.EntryVersion → Found
  | some v =>
    match i.operations.find? fun o => o.id == m && o.version == v with
    | some o => .active o
    | none =>
      match i.removed.find? fun r => r.id == .operation m && r.version == v with
      | some r => .removed r
      | none => .unknown
  | none =>
    match latestOp m i.operations with
    | some o => .active o
    | none =>
      match latestRemoved (.operation m) i.removed with
      | some r => .removed r
      | none => .unknown

/-- The target as the user wrote it. -/
def refText (m : Ids.ModuleId) : Option Ids.EntryVersion → String
  | some v => s!"{m}@{v}"
  | none => toString m

/-! ### The type printer (R3's statement line: tested presentation, data tier — a wrong text costs a
reader, never a verdict: `brief`'s templates name types by `type_of%`, never through it) -/

/-- A printed piece: atomic, compound (parenthesized as an argument), an arrow (parenthesized as an
argument or a domain), or an application spine (its head + its argument texts). -/
inductive Piece where
  | atom (s : String)
  | compound (s : String)
  | arrow (s : String)
  | spine (head : Lean.Name) (args : List String)

/-- `Sort l` as Lean writes it: `Prop`, `Type`, `Type u`, `Sort u`; `none` for other levels. -/
def sortPiece : Lean.Level → Option Piece
  | .zero => some (.atom "Prop")
  | .succ .zero => some (.atom "Type")
  | .succ (.param u) => some (.compound s!"Type {u}")
  | .param u => some (.compound s!"Sort {u}")
  | _ => none

/-- The first `k` binders of a constant's type are all explicit. -/
def explicitBinders : Lean.Expr → Nat → Bool
  | _, 0 => true
  | .forallE _ _ b bi, k + 1 => bi == .default && explicitBinders b k
  | .mdata _ e, k => explicitBinders e k
  | _, _ + 1 => false

/-- An application spine's text: a constant alone = `h`; `h a b` when `h`'s binders for its
arguments are explicit (its type from the export), else `@h a b` (a head outside the export
included). -/
def spineText (ds : List Export.Decl) (h : Lean.Name) (args : List String) : String :=
  let explicit :=
    args.isEmpty ||
      match ds.find? (·.name == h) with
      | some d => explicitBinders d.type args.length
      | none => false
  String.intercalate " " ((if explicit then toString h else "@" ++ toString h) :: args)

/-- A piece's text in an argument position. -/
def argText (ds : List Export.Decl) : Piece → String
  | .atom s => s
  | .compound s | .arrow s => "(" ++ s ++ ")"
  | .spine h [] => spineText ds h []
  | .spine h args => "(" ++ spineText ds h args ++ ")"

/-- A piece's text in a domain position (an arrow parenthesized, the rest bare). -/
def domText (ds : List Export.Decl) : Piece → String
  | .arrow s => "(" ++ s ++ ")"
  | .atom s | .compound s => s
  | .spine h args => spineText ds h args

/-- A piece's text at the top. -/
def topText (ds : List Export.Decl) : Piece → String
  | .atom s | .compound s | .arrow s => s
  | .spine h args => spineText ds h args

/-- R3's printable fragment: constants, applications of a constant, nondependent explicit arrows,
sorts (metadata transparent); `none` elsewhere (a bound variable — so a dependent binder —, a
non-explicit binder, a literal, a lambda, a let, a projection). Universe levels of constants are
elided (a reader's line). -/
def piece (ds : List Export.Decl) : Lean.Expr → Option Piece
  | .const n _ => some (.spine n [])
  | .sort l => sortPiece l
  | .mdata _ e => piece ds e
  | .app f a =>
    match piece ds f, piece ds a with
    | some (.spine h xs), some p => some (.spine h (xs ++ [argText ds p]))
    | _, _ => none
  | .forallE _ t b bi =>
    if bi != .default then none
    else
      match piece ds t, piece ds b with
      | some d, some c => some (.arrow (domText ds d ++ " → " ++ topText ds c))
      | _, _ => none
  | _ => none

/-- R3's text of a type, `none` outside the printable fragment. -/
def typeText (ds : List Export.Decl) (e : Lean.Expr) : Option String :=
  (piece ds e).map (topText ds)

/-! ### R3's resolution + output -/

/-- R3's resolution, read: the active operation, the spec constant, the entry's ABI shape (its
module, its constant), the spec export's declarations. -/
structure Shown where
  op : FvdepCore.Index.Operation
  spec : Lean.Name
  abi : Option (Lean.Name × Lean.Name)
  decls : List Export.Decl

/-- A stage's failure, naming the target. -/
def causeStop (ref : String) (k : FvdepCore.Oracle.Cause) : Stop :=
  .infra (publicOf k.code) s!"{ref}: {k.detail}"

/-- E3's refusal of the registry entry (U5b's texts). -/
def whyStop (ref : String) (c : Ids.Commit) : FvdepCore.Oracle.Why → Stop
  | .inconsistent r => .infra .schema s!"{ref} is inconsistent in library commit {c}: {r}"
  | .budget => .infra .io s!"{ref}: the registry entry passes its decode budget"
  | .cannotCarry => .infra .schema s!"{ref}: the spec has a type fvdep cannot carry"

/-- R3 after the spec export: read, then `k`. -/
def onSpecExport (stop : Stop → Plan UInt32) (k : Shown → Plan UInt32) (ref : String)
    (o : FvdepCore.Index.Operation) (spec : Lean.Name) (abi : Option (Lean.Name × Lean.Name)) :
    Except FvdepCore.Oracle.Cause ByteArray → Plan UInt32
  | .error e => stop (causeStop ref e)
  | .ok b =>
    match Export.read Lean.githash Lean.versionString b with
    | .error r =>
      stop (.infra .io s!"{ref}: the spec export is unreadable at line {r.line}: {r.reason}")
    | .ok ds => k ⟨o, spec, abi, ds⟩

/-- R3 after E3's export of `M.entry`: the spec + the ABI shape (`entrySpec`, `entryAbi`), then an
export of the spec (+ the shape), module index `n`. -/
def onEntryExport (lim : Limits) (n : Nat) (stop : Stop → Plan UInt32) (k : Shown → Plan UInt32)
    (c : Ids.Commit) (ref : String) (o : FvdepCore.Index.Operation) (mods : List Lean.Name)
    (view : String) : Except FvdepCore.Oracle.Cause ByteArray → Plan UInt32
  | .error e => stop (causeStop ref e)
  | .ok b =>
    match Export.read Lean.githash Lean.versionString b with
    | .error r =>
      stop (.infra .io s!"{ref}: the registry export is unreadable at line {r.line}: {r.reason}")
    | .ok ds =>
      match FvdepCore.Oracle.entrySpec lim.decodeNodes o.id o.version mods ds,
        FvdepCore.Oracle.entryAbi lim.decodeNodes o.id o.version mods ds with
      | .ok spec, .ok abi =>
        let S := FvdepCore.Oracle.Command.dotted (Ids.leanModule o.id o.version)
        let mods2 := S :: (abi.map fun x => FvdepCore.Oracle.Command.dotted x.1).toList
        let roots := toString spec :: (abi.map fun x => toString x.2).toList
        ask (.leanexport n view mods2 roots) Workflow.Response.leanexport?
          (stop (internalStop "the spec export")) (onSpecExport stop k ref o spec abi)
      | .error w, _ => stop (whyStop ref c w)
      | _, .error w => stop (whyStop ref c w)

/-- R3 after the view: E3's export of `M.entry`, module index `n`. -/
def onView (lim : Limits) (n : Nat) (stop : Stop → Plan UInt32) (k : Shown → Plan UInt32)
    (c : Ids.Commit) (ref : String) (o : FvdepCore.Index.Operation) (mods : List Lean.Name)
    (MT : String) : Except FvdepCore.Oracle.Cause String → Plan UInt32
  | .error e => stop (causeStop ref e)
  | .ok view =>
    ask (.leanexport n view [MT] [MT ++ ".entry"]) Workflow.Response.leanexport?
      (stop (internalStop "the registry export")) (onEntryExport lim n stop k c ref o mods view)

/-- R3 after K2's discovery: E2's coherence of the operation's row, then the view (module index
`n`). -/
def onClosure (h : ByteArray → String) (lim : Limits) (n : Nat) (stop : Stop → Plan UInt32)
    (k : Shown → Plan UInt32) (c : Ids.Commit) (i : FvdepCore.Index.IndexFile)
    (s : FvdepCore.Oracle.Snap) (o : FvdepCore.Index.Operation) (ref MT : String) :
    Except String (List FvdepCore.Oracle.Src) → Plan UInt32
  | .error why => stop (.infra .io s!"{ref}: the library: {why}")
  | .ok srcs =>
    let M := FvdepCore.Index.Rules.entryModule o.id o.version
    match
      FvdepCore.Oracle.coherence h (FvdepCore.Index.Command.textOfBytes s.toolchain) i o M srcs with
    | some why => stop (.infra .schema s!"{ref} is inconsistent in library commit {c}: {why}")
    | none =>
      ask (.view n s.tree [MT]) Workflow.Response.view? (stop (internalStop "the library view"))
        (onView lim n stop k c ref o
          (FvdepCore.Index.Rules.closure (FvdepCore.Oracle.factsOf srcs) M) MT)

/-- R3 for an active operation: T1 (no kernel pins), K2's discovery of the entry module, then
`onClosure`'s chain — U5b E's resolution under the workflow's effects in the run namespace of module
index `n` (`show` + `brief`: 0; `diff`: 0 + 1, U11 D1). -/
def resolve (h : ByteArray → String) (lim : Limits) (n : Nat) (stop : Stop → Plan UInt32)
    (k : Shown → Plan UInt32) (c : Ids.Commit) (i : FvdepCore.Index.IndexFile)
    (s : FvdepCore.Oracle.Snap) (o : FvdepCore.Index.Operation) : Plan UInt32 :=
  let ref := s!"{o.id}@{o.version}"
  let MT := FvdepCore.Oracle.Command.dotted (FvdepCore.Index.Rules.entryModule o.id o.version)
  ask (.tools false) Workflow.Response.tools? (stop (internalStop "the tools")) fun
    | .error e => stop (causeStop ref e)
    | .ok _ =>
      ask (.closure n s.tree [MT]) Workflow.Response.closure?
        (stop (internalStop "the library discovery")) (onClosure h lim n stop k c i s o ref MT)

/-- An obligation's status text (U4 C6). -/
def statusText (b : FvdepCore.Index.Obligation) : String :=
  match b.status with
  | .proven => "proven"
  | .«open» => "open"
  | .trusts => "trusts " ++ String.intercalate ", " b.axioms

/-- A notice's text. -/
def noticeText (n : FvdepCore.Index.Notice) : String :=
  s!"notice: retracted ({n.reason}); " ++
    match n.replacement with
    | some v => s!"replacement {v}"
    | none => "no replacement"

/-- The id's versions in the snapshot: its operations', then its removed records' (marked `true`).
-/
def versionsOf (i : FvdepCore.Index.IndexFile) (m : Ids.ModuleId) :
    List (Ids.EntryVersion × Bool) :=
  ((i.operations.filter (·.id == m)).map fun o => (o.version, false)) ++
    (i.removed.filter (·.id == .operation m)).map fun r => (r.version, true)

/-- The versions' line. -/
def versionsLine (i : FvdepCore.Index.IndexFile) (m : Ids.ModuleId) : String :=
  "versions: " ++
    String.intercalate ", "
      ((versionsOf i m).map fun v => if v.2 then s!"{v.1} (removed)" else toString v.1)

/-- The notices of operation version (`m`, `v`), registry order. -/
def opNotices (i : FvdepCore.Index.IndexFile) (m : Ids.ModuleId) (v : Ids.EntryVersion) :
    List FvdepCore.Index.Notice := i.notices.filter fun n => n.id == .operation m && n.version == v

/-- A constant's type through R3's printer, `none` outside it. -/
def constType (ds : List Export.Decl) (n : Lean.Name) : Option String :=
  (ds.find? (·.name == n)).bind fun d => typeText ds d.type

/-- A constant's line: its name + its type's text, or that the type is outside the printer. -/
def constLine (label : String) (ds : List Export.Decl) (n : Lean.Name) : String :=
  match constType ds n with
  | some t => s!"{label}: {n} : {t}"
  | none => s!"{label}: {n} (its type uses a form fvdep cannot print)"

/-- R3's lines for an active operation. -/
def shownLines (i : FvdepCore.Index.IndexFile) (x : Shown) : List String :=
  [s!"{x.op.id}@{x.op.version}", constLine "spec" x.decls x.spec] ++
    (x.abi.map fun a => constLine "abi" x.decls a.2).toList ++
    [versionsLine i x.op.id] ++
    x.op.obligations.map (fun b => s!"obligation {b.name}: {statusText b}") ++
    (x.op.compat.map fun cp =>
        s!"compat: equals {cp.version} ({statusText ⟨"", cp.status, cp.axioms⟩})").toList ++
    (opNotices i x.op.id x.op.version).map noticeText

/-- R3's lines for a removed record of operation `m`. -/
def removedLines (i : FvdepCore.Index.IndexFile) (m : Ids.ModuleId) (r : FvdepCore.Index.Removed) :
    List String :=
  [s!"{m}@{r.version} (removed)",
      s!"removed: digest {r.digest}, toolchain {r.toolchain}, last commit {r.lastCommit}",
      versionsLine i m] ++
    (opNotices i m r.version).map noticeText

/-! ### U10 C3: a profile target -/

/-- U10 C3: the entries `show` prints for a profile target — a version = that entry (either area),
none = the id's current published entry, then its current preview (claim `showProfiles`). -/
def profileShown (rs : List FvdepCore.Index.ProfileRow) (r : FvdepCore.Package.ProfileRef) :
    List FvdepCore.Index.ProfileRow :=
  match r.version with
  | some v => rs.filter fun x => x.id == r.id && x.version == v
  | none => currentRows true (rs.filter fun x => x.id == r.id)

/-- A claim's development status (U4 C6's rule, as `statusText`). -/
def claimText (c : FvdepCore.Index.ClaimStatus) : String :=
  match c.status with
  | .proven => "proven"
  | .«open» => "open"
  | .trusts => "trusts " ++ String.intercalate ", " c.axioms

/-- U10 C3's lines of one operation. -/
def profileOpLines (a : FvdepCore.Index.Area) (o : FvdepCore.Index.OpRow) : List String :=
  [s!"  operation {o.name}  {a.text}  {o.api}  contract {o.contract.1}@{o.contract.2}",
      s!"    model {o.model}: {o.modelSays}",
      s!"    adapters {o.input} / {o.output}: {o.adapterSays}",
      s!"    domain {o.domain}: {o.domainSays}", s!"    exact relation: {claimText o.exact}"] ++
    o.deviations.flatMap fun d =>
      [s!"    deviation {d.name}: {d.says}", s!"      witness: {claimText d.witness}"]

/-- U10 C3's lines of one entry: its identity, each operation (an emptied entry: `no operations`),
then the package API it does not cover. -/
def profileLines (x : FvdepCore.Index.ProfileRow) : List String :=
  [s!"{x.id}@{x.version}  {x.area.text}", s!"  artifact: {x.artifact}",
      s!"  runtime: {x.runtime}"] ++
    x.options.map (fun o => s!"  option: {o}") ++
    x.notes.map (fun n => s!"  note: {n}") ++
    (if x.operations.isEmpty then ["  no operations"]
    else x.operations.flatMap (profileOpLines x.area)) ++
    ["  not covered: " ++
        if x.uncovered.isEmpty then "none" else String.intercalate ", " x.uncovered]

/-- U11 B7: what `show` prints for a profile target — entries (U10 C3's), a removed record, or
nothing. -/
inductive ProfileFound where
  | rows (xs : List FvdepCore.Index.ProfileRow)
  | removed (r : FvdepCore.Index.Removed)
  | unknown

/-- U10 C3 + U11 B7: the entries `profileShown` selects; none → a given version's removed record,
else (no version) the id's latest removed record; none of them → unknown. -/
def profileFind (i : FvdepCore.Index.IndexFile) (r : FvdepCore.Package.ProfileRef) : ProfileFound :=
  match profileShown (i.profiles.getD []) r with
  | [] =>
    match
      (match r.version with
      | some v => i.removed.find? fun x => x.id == .profile r.id && x.version == v
      | none => latestRemoved (.profile r.id) i.removed) with
    | some x => .removed x
    | none => .unknown
  | xs => .rows xs

/-- U11 B7: the notices of profile entry (id, version), registry order. -/
def profileNotices (i : FvdepCore.Index.IndexFile) (id : String) (v : Ids.EntryVersion) :
    List FvdepCore.Index.Notice := i.notices.filter fun n => n.id == .profile id && n.version == v

/-- U11 B7: an entry's lines, then its notices (after its `not covered` line). -/
def profileEntryLines (i : FvdepCore.Index.IndexFile) (x : FvdepCore.Index.ProfileRow) :
    List String :=
  profileLines x ++ (profileNotices i x.id x.version).map fun n => "  " ++ noticeText n

/-- U11 B7: a removed profile version's lines: its identity, its record, its notices. -/
def removedProfileLines (i : FvdepCore.Index.IndexFile) (p : String) (r : FvdepCore.Index.Removed) :
    List String :=
  [s!"{p}@{r.version} (removed)",
      s!"  removed: digest {r.digest}, toolchain {r.toolchain}, last commit {r.lastCommit}"] ++
    (profileNotices i p r.version).map fun n => "  " ++ noticeText n

/-! ### J2 under `show` -/

/-- Interface §6's object of a constant: its name + its type's text (U3 D1's `clip`; null outside
the printer). -/
def constJson (ds : List Export.Decl) (n : Lean.Name) : FvdepCore.Json.Value :=
  .obj
    [("constant", .str (toString n)),
      ("type", ((constType ds n).map fun t => .str (FvdepCore.Doc.clip t)).getD .null)]

/-- What `show` prints, as data: an operation version (its row or its removed record, its spec + ABI
shape where resolved, its id's versions) or a profile target (its entries or its removed record),
each with its notices. -/
structure ShowDoc where
  abi : Option FvdepCore.Json.Value := none
  notices : List FvdepCore.Index.Notice := []
  operation : Option FvdepCore.Index.Operation := none
  profiles : List FvdepCore.Index.ProfileRow := []
  removed : Option FvdepCore.Index.Removed := none
  spec : Option FvdepCore.Json.Value := none
  versions : List (Ids.EntryVersion × Bool) := []

/-- J2's `show` result (interface §6, keys ascending): `index.json`'s own objects. -/
def ShowDoc.result (d : ShowDoc) : List (String × FvdepCore.Json.Value) :=
  [("abi", d.abi.getD .null), ("notices", .arr (d.notices.map FvdepCore.Index.Notice.toJson)),
    ("operation", (d.operation.map FvdepCore.Index.Operation.toJson).getD .null),
    ("profiles", .arr (d.profiles.map FvdepCore.Index.ProfileRow.toJson)),
    ("removed", (d.removed.map FvdepCore.Index.Removed.toJson).getD .null),
    ("spec", d.spec.getD .null),
    ("versions",
      .arr
        (d.versions.map fun v => .obj [("removed", .bool v.2), ("version", .str (toString v.1))]))]

/-- `shownLines`' data. -/
def shownDoc (i : FvdepCore.Index.IndexFile) (x : Shown) : ShowDoc :=
  { abi := x.abi.map fun a => constJson x.decls a.2
    notices := opNotices i x.op.id x.op.version
    operation := some x.op
    spec := some (constJson x.decls x.spec)
    versions := versionsOf i x.op.id }

/-- `removedLines`' data. -/
def removedDoc (i : FvdepCore.Index.IndexFile) (m : Ids.ModuleId) (r : FvdepCore.Index.Removed) :
    ShowDoc := {
    notices := opNotices i m r.version
    removed := some r
    versions := versionsOf i m }

/-- `profileEntryLines`' data over the shown entries. -/
def profilesDoc (i : FvdepCore.Index.IndexFile) (xs : List FvdepCore.Index.ProfileRow) : ShowDoc :=
  { notices := xs.flatMap fun x => profileNotices i x.id x.version
    profiles := xs }

/-- `removedProfileLines`' data. -/
def removedProfileDoc (i : FvdepCore.Index.IndexFile) (p : String) (r : FvdepCore.Index.Removed) :
    ShowDoc := {
    notices := profileNotices i p r.version
    removed := some r }

/-- J2: `show`'s envelope over the served commit `c`, behind the layout check (`sealed`). -/
def showEnvelope (c : Ids.Commit) (d : ShowDoc) : FvdepCore.Doc.Envelope :=
  sealed ({} : ShowDoc).result (answerOf .«show» .ok (some c) d.result)

/-- J2: a stop's envelope under `show` (no status snapshot reached). -/
def showStopEnvelope (st : Stop) : FvdepCore.Doc.Envelope :=
  stopOf .«show» ({} : ShowDoc).result st.code st.detail

/-- `show`'s stop: its line on stderr, exit 2; `--json`: then its envelope. -/
def showStop (json : Bool) (st : Stop) : Plan UInt32 :=
  FvdepCore.Doc.Answer.stop json (showStopEnvelope st) st.line

/-- `show`'s answer: its lines, or its envelope (`--json`). -/
def showWrite (json : Bool) (c : Ids.Commit) (ls : List String) (d : ShowDoc) : Plan UInt32 :=
  FvdepCore.Doc.Answer.write json (showEnvelope c d) ls

/-- A target absent from the snapshot (R3: `usage`). -/
def unknownStop (ref : String) (c : Ids.Commit) : Stop :=
  .plain .usage s!"{ref} is no operation of library commit {c}"

/-- A text-only stop: its line on stderr, exit 2. -/
def textStop (st : Stop) : Plan UInt32 := FvdepCore.Index.Command.stop [st.line] 2

/-- R3 after R1: the lookup, then its answer (text: the lines on stdout, exit 0; `--json`: the
envelope). -/
def showServed (h : ByteArray → String) (lim : Limits) (json : Bool) (t : Target) (c : Ids.Commit)
    (i : FvdepCore.Index.IndexFile) (s : FvdepCore.Oracle.Snap) : Plan UInt32 :=
  match t with
  | .profile r =>
    match profileFind i r with
    | .unknown =>
      showStop json
        (.plain .usage s!"unknown target {r}: the library snapshot {c} does not list it")
    | .removed x => showWrite json c (removedProfileLines i r.id x) (removedProfileDoc i r.id x)
    | .rows xs => showWrite json c (xs.flatMap (profileEntryLines i)) (profilesDoc i xs)
  | .op m v =>
    match find i m v with
    | .unknown => showStop json (unknownStop (refText m v) c)
    | .removed r => showWrite json c (removedLines i m r) (removedDoc i m r)
    | .active o =>
      resolve h lim 0 (showStop json) (fun x => showWrite json c (shownLines i x) (shownDoc i x)) c
        i s o

/-- `fvdep show <id>[@<ver>]` | `<profile>[@<ver>]` [`--json`]: the target's grammar (a malformed
target = `show`'s usage, before any read), R1, then R3. -/
def showPlan (h : ByteArray → String) (lim : Limits) (a : TargetArgs) : Plan UInt32 :=
  match Target.parse a.target with
  | none => showStop a.json (.plain .usage s!"{a.target} is no operation id or profile target")
  | some t => select (showStop a.json) (showServed h lim a.json t) lim a.project

/-- Human-facing usage text of `fvdep show`. -/
def showUsage : String :=
  "Usage: fvdep show <id>[@<version>] [--json] [--project <dir>]\n" ++
    "       fvdep show <profile>[@<version>] [--json] [--project <dir>]\n\n" ++
    "Shows one library operation: its spec and type, its versions, each obligation\n" ++
    "with its status, its compatibility edge and its notices. Without a version, it\n" ++
    "shows the latest.\n\n" ++
    "Shows one package profile from the library index: its identity, each operation\n" ++
    "with its model, adapters, domain and deviations, and the package API that it\n" ++
    "does not cover. Without a version, it shows the current published entry and the\n" ++
    "current preview.\n\n" ++
    "Inside a project, it reads the library commit that fvdep.toml pins; outside one,\n" ++
    "the current head of the library source (FVDEP_LIBRARY_URL).\n\n" ++
    "Options:\n" ++
    "  --json           Print the result as one JSON document (schema 1).\n" ++
    "  --project <dir>  Use the project in <dir> (before or after the command).\n" ++
    "  --help           Show this help.\n"

/-! ### R4: `brief` -/

/-- R4's names for the reader's files: the implementation `Impl.<n>` + the proof `Proof.<n>_eq`, `n`
= the spec constant's last component. -/
def briefNames (spec : Lean.Name) : String × String :=
  let n :=
    match spec with
    | .str _ s => s
    | _ => "impl"
  (s!"Impl.{n}", s!"Proof.{n}_eq")

/-- R4's `fvdep.toml` entry for `o` in `shape` (U3 T's printer: `basic`, `entryMembers`,
`tomlValue`). -/
def briefEntry (o : FvdepCore.Index.Operation) (shape : Evidence.Shape) (impl proof : String) :
    List String :=
  let e : Manifest.Entry :=
    ⟨⟨o.id, o.version, some shape, .proof, some impl, some proof, none⟩, ["Impl"], ["Proof"], none⟩
  ("[modules." ++ Manifest.basic (toString o.id) ++ "]") ::
    (Manifest.entryMembers e).map fun m => m.1 ++ " = " ++ Manifest.tomlValue m.2

/-- R4's `Proof.lean` template: U7 S's statement with its type named by `type_of%` (no printer) — fn
= `@Eq (type_of% @spec) @impl @spec`, abi = `@Eq (type_of% (@shape @spec)) @impl (@shape @spec)`. -/
def briefTemplate (S : String) (spec : Lean.Name) (shape : Option (Lean.Name × Lean.Name))
    (impl proof : String) : List String :=
  let rhs :=
    match shape with
    | none => s!"@{spec}"
    | some (_, c) => s!"(@{c} @{spec})"
  ["import Impl"] ++ (shape.map fun a => s!"import {FvdepCore.Oracle.Command.dotted a.1}").toList ++
    [s!"import {S}", "", s!"theorem {proof} :", s!"    @Eq (type_of% {rhs}) @{impl}",
      s!"      {rhs} := by", "  sorry"]

/-- R4's steps (human-facing). -/
def briefSteps (ref id impl proof : String) : List String :=
  [s!"To have an implementation of {ref} checked:",
    "1. If the project has no fvdep.toml, run fvdep init.",
    s!"2. Write the implementation in Impl.lean as {impl}.",
    s!"3. Write the proof in Proof.lean as {proof}. Use the template of one shape below.",
    "4. Add the fvdep.toml entry of that shape to fvdep.toml.",
    s!"5. Run fvdep check {id}. When it prints PROVEN, run fvdep lock to record the result.",
    "You can rename Impl, Proof and the two constants. The files, the constants and the",
    "fvdep.toml entry must then agree."]

/-- The implementation profile's rules (U6 v1; human-facing: the witness fixture
`tests/profile/witness/Brief.lean` holds each construct it names as allowed). -/
def briefRules : List String :=
  [s!"Rules for the implementation (implementation profile {FvdepCore.Profile.profileId}):",
    "- Use only def, abbrev, structure, class, inductive, instance and mutual declarations,",
    "  with namespace, section, open, variable, universe, private and protected.",
    "- Do not use attributes or theorem.",
    "- Use by only in decreasing_by, with the tactics omega, decide, all_goals, · and",
    "  parentheses.", "- Import only Init, Std, the fvdep library and your implementation modules.",
    "- Do not give a module a name whose first component is Init, Std, Lean or Lake or starts",
    "  with Fvdep. Do not use a name component that starts with _. Do not declare a name that",
    "  Lean generates (you may use one, such as Nat.rec) or a root declaration named main.",
    "- Derive only DecidableEq, Repr, BEq, Hashable, Ord and Inhabited. On a nested or mutual",
    "  inductive, the derived Repr, BEq, Hashable and Ord helpers are partial; on a recursive",
    "  inductive, the derived Ord helper is partial. fvdep check refuses a partial helper that",
    "  the implementation reaches.",
    "- fvdep check refuses any other construct and names its file, line and kind.", "",
    "Rules for the proof: use any Lean code over the toolchain, the fvdep library, your",
    "implementation modules and your other proof modules. Do not use another package. Replace",
    "sorry with the proof: a proof that uses sorry is NOT PROVEN."]

/-- R4's text for an active operation: show's statement lines + the version's notices, the steps,
the rules, then per shape (fn; abi where the entry has an ABI shape) its `Proof.lean` template + its
`fvdep.toml` entry, each under its label. -/
def briefLines (i : FvdepCore.Index.IndexFile) (x : Shown) : List String :=
  let o := x.op
  let names := briefNames x.spec
  let S := FvdepCore.Oracle.Command.dotted (Ids.leanModule o.id o.version)
  let block (label : String) (shape : Evidence.Shape) (abi : Option (Lean.Name × Lean.Name)) :=
    ["", s!"Shape {label}: Proof.lean"] ++ briefTemplate S x.spec abi names.1 names.2 ++
      ["", s!"Shape {label}: fvdep.toml"] ++
      briefEntry o shape names.1 names.2
  [s!"{o.id}@{o.version}", constLine "spec" x.decls x.spec] ++
    (x.abi.map fun a => constLine "abi" x.decls a.2).toList ++
    (opNotices i o.id o.version).map noticeText ++
    [""] ++
    briefSteps s!"{o.id}@{o.version}" (toString o.id) names.1 names.2 ++
    [""] ++
    briefRules ++
    block "fn (a Lean function)" .fn none ++
    (x.abi.map fun a => block "abi (a C library)" .abi (some a)).getD []

/-- R4: a removed version names its record + the fix. -/
def removedBriefStop (r : FvdepCore.Index.Removed) : Stop :=
  .plain .usage
    (s!"{r.id.text}@{r.version} was removed from the library (last commit {r.lastCommit}). " ++
      s!"Run fvdep show {r.id.text} to see its versions.")

/-- R4 after R1: the lookup (an unknown target = R3's line, a removed one = its stop), then the
resolution + the lines (stdout, exit 0). -/
def briefServed (h : ByteArray → String) (lim : Limits) (m : Ids.ModuleId)
    (v : Option Ids.EntryVersion) (c : Ids.Commit) (i : FvdepCore.Index.IndexFile)
    (s : FvdepCore.Oracle.Snap) : Plan UInt32 :=
  match find i m v with
  | .unknown => textStop (unknownStop (refText m v) c)
  | .removed r => textStop (removedBriefStop r)
  | .active o =>
    resolve h lim 0 textStop (fun x => .step (.out (lines (briefLines i x))) fun _ => .pure 0) c i s
      o

/-- `fvdep brief <id>[@<ver>]`: the operation reference (U2's `ModuleRef`; anything else = `brief`'s
usage, before any read), R1, then R4. -/
def briefPlan (h : ByteArray → String) (lim : Limits) (a : TargetArgs) : Plan UInt32 :=
  match Ids.ModuleRef.parse a.target with
  | none => textStop (.plain .usage s!"{a.target} is no operation id")
  | some r => select textStop (briefServed h lim r.id r.version) lim a.project

/-- Human-facing usage text of `fvdep brief`. -/
def briefUsage : String :=
  "Usage: fvdep brief <id>[@<version>] [--project <dir>]\n\n" ++
    "Prints what you need to implement one library operation and have it checked:\n" ++
    "its spec, the rules for the implementation and the proof, a proof template and\n" ++
    "the fvdep.toml entry for each shape, and the check command. Without a version, it\n" ++
    "uses the latest. Inside a project, it reads the library commit that fvdep.toml\n" ++
    "pins; outside one, the current head of the library source (FVDEP_LIBRARY_URL).\n\n" ++
    "Options:\n" ++
    "  --project <dir>  Use the project in <dir> (before or after the command).\n" ++
    "  --help           Show this help.\n"

/-! ## U11 D: `diff` -/

/-- D1: a parsed `diff` line — the operation id + the two versions, each as given. -/
structure DiffArgs where
  id : String
  fromVer : String
  toVer : String
  deriving DecidableEq, Repr

/-- D1: a version of the id in the snapshot — a listed operation or a removed record. -/
inductive Member where
  | active (o : FvdepCore.Index.Operation)
  | removed (r : FvdepCore.Index.Removed)

/-- D1: R3's lookup of the given version `v` of `m` (`none` = an unknown version). -/
def member (i : FvdepCore.Index.IndexFile) (m : Ids.ModuleId) (v : Ids.EntryVersion) :
    Option Member :=
  match find i m (some v) with
  | .active o => some (.active o)
  | .removed r => some (.removed r)
  | .unknown => none

/-- D2: one version after D1's resolution — an active operation as R3 resolved it, or a removed
record. -/
inductive Side where
  | active (x : Shown)
  | removed (r : FvdepCore.Index.Removed)

/-- D2's first line: `<id> <from> → <to>: <relation>` in O3's words — T2 over the snapshot's
`index.json` (a removed version lists no compat edge, so it relates by its label alone). -/
def diffHead (i : FvdepCore.Index.IndexFile) (m : Ids.ModuleId) (u v : Ids.EntryVersion) : String :=
  s!"{m} {u} → {v}: " ++
    (FvdepCore.Lifecycle.classify (FvdepCore.Lifecycle.nodesOfIndex i m) u v).phrase

/-- D2: an obligation list's text — the names in entry order, `none` for none. -/
def obligationNames (bs : List FvdepCore.Index.Obligation) : String :=
  if bs.isEmpty then "none" else String.intercalate ", " (bs.map (·.name))

/-- D2: version `v`'s lines — an active one: its spec constant + type (R3's printer + its
fallback), its ABI shape when one, its obligations; a removed one: its record. -/
def sideLines (v : Ids.EntryVersion) : Side → List String
  | .active x =>
    [constLine s!"  {v}" x.decls x.spec] ++
      (x.abi.map fun a => s!"  {v}: ABI shape {a.2}").toList ++
      [s!"  {v} obligations: {obligationNames x.op.obligations}"]
  | .removed r => [s!"  {v}: removed (toolchain {r.toolchain}, last commit {r.lastCommit})"]

/-- D2: version `v`'s notices, registry order. -/
def diffNotices (i : FvdepCore.Index.IndexFile) (m : Ids.ModuleId) (v : Ids.EntryVersion) :
    List String :=
  (opNotices i m v).map fun n => s!"  {v}: " ++ retractedText ⟨n.reason, n.replacement⟩

/-- D2's lines: the relation, `u`'s lines, `v`'s lines, then `u`'s notices + `v`'s. -/
def diffOut (i : FvdepCore.Index.IndexFile) (m : Ids.ModuleId) (u v : Ids.EntryVersion)
    (a b : Side) : List String :=
  diffHead i m u v :: (sideLines u a ++ sideLines v b ++ diffNotices i m u ++ diffNotices i m v)

/-- D1: one member version's side, then `k` — an active one resolved by R3 in its own run
namespace (module index `n`), a removed one as is. -/
def side (h : ByteArray → String) (lim : Limits) (n : Nat) (c : Ids.Commit)
    (i : FvdepCore.Index.IndexFile) (s : FvdepCore.Oracle.Snap) (k : Side → Plan UInt32) :
    Member → Plan UInt32
  | .active o => resolve h lim n textStop (fun x => k (.active x)) c i s o
  | .removed r => k (.removed r)

/-- D1 after R1: both versions' membership (`u` first; an unknown version = R3's unknown line, exit
2) before any resolution, then `u`'s side (module index 0), `v`'s (index 1), then D2's lines on
stdout, exit 0. -/
def diffServed (h : ByteArray → String) (lim : Limits) (m : Ids.ModuleId) (u v : Ids.EntryVersion)
    (c : Ids.Commit) (i : FvdepCore.Index.IndexFile) (s : FvdepCore.Oracle.Snap) : Plan UInt32 :=
  match member i m u, member i m v with
  | none, _ => textStop (unknownStop (refText m (some u)) c)
  | some _, none => textStop (unknownStop (refText m (some v)) c)
  | some a, some b =>
    side h lim 0 c i s
      (fun x =>
        side h lim 1 c i s (fun y => .step (.out (lines (diffOut i m u v x y))) fun _ => .pure 0) b)
      a

/-- D1: a malformed version operand's usage line. -/
def versionStop (t : String) : Stop := .plain .usage s!"{t} is no version of the form x.y.z"

/-- `fvdep diff <id> <from> <to>`: the operands' grammar (a malformed id or version, or two equal
versions = `usage` before any read), R1 (no `--project`: the nearest project's pin, else the
head), then D1 + D2. -/
def diffPlan (h : ByteArray → String) (lim : Limits) (a : DiffArgs) : Plan UInt32 :=
  match Ids.ModuleId.parse a.id, Ids.EntryVersion.parse a.fromVer,
    Ids.EntryVersion.parse a.toVer with
  | none, _, _ => textStop (.plain .usage s!"{a.id} is no operation id")
  | some _, none, _ => textStop (versionStop a.fromVer)
  | some _, some _, none => textStop (versionStop a.toVer)
  | some m, some u, some v =>
    if u == v then textStop (.plain .usage "fvdep diff compares two different versions.")
    else select textStop (diffServed h lim m u v) lim none

/-- Human-facing usage text of `fvdep diff`. -/
def diffUsage : String :=
  "Usage: fvdep diff <id> <from> <to>\n\n" ++
    "Compares two versions of one library operation. The first line tells whether\n" ++
    "the library records a proof that the two versions have the same behaviour.\n" ++
    "Then it shows each version: its spec and type, its ABI shape and its\n" ++
    "obligations, or the record of a removed version. Then it shows the notices\n" ++
    "of each version.\n\n" ++
    "Inside a project, it reads the library commit that fvdep.toml pins; outside one,\n" ++
    "the current head of the library source (FVDEP_LIBRARY_URL).\n\n" ++
    "Options:\n" ++
    "  --help  Show this help.\n"

end FvdepCore.Workflow.Report

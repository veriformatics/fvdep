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

/-! ## R3: `show` (+ R4's shared resolution) -/

/-- R3 + R4: a parsed `show` or `brief` line — the target's text + `--project <dir>`. -/
structure TargetArgs where
  target : String
  project : Option String := none
  deriving DecidableEq, Repr

/-- R3's target: an operation id + an optional version, or a profile target (U10). -/
inductive Target where
  | op (m : Ids.ModuleId) (v : Option Ids.EntryVersion)
  | profile (text : String)

/-- R3's profile target, provisional until U10 (U5b E1's characters): `<eco>:<pkg>@<ver>`
(`Oracle.profileShape`) or `<eco>:<pkg>` (`eco` one id segment; `pkg` nonempty, of profile
characters, with no `@` past a leading npm scope's). -/
def profileTarget (cs : List Char) : Bool :=
  FvdepCore.Oracle.profileShape cs ||
    match cs.dropWhile (· != ':') with
    | ':' :: rest =>
      (Ids.Seg.parse (cs.takeWhile (· != ':'))).isSome && !rest.isEmpty &&
        rest.all FvdepCore.Oracle.profileChar &&
        !((rest.drop 1).contains '@')
    | _ => false

/-- R3's target grammar: `<id>[@<ver>]` (U2's `ModuleRef`), else a profile target. -/
def Target.parse (s : String) : Option Target :=
  match Ids.ModuleRef.parse s with
  | some r => some (.op r.id r.version)
  | none => if profileTarget s.toList then some (.profile s) else none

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

/-- The latest removed record of `m`. -/
def latestRemoved (m : Ids.ModuleId) (rs : List FvdepCore.Index.Removed) :
    Option FvdepCore.Index.Removed :=
  rs.foldl
    (fun acc r =>
      if r.id == m then
        match acc with
        | some a => if newer a.version r.version then some r else some a
        | none => some r
      else acc)
    none

/-- R3: a given version = its operation row, else its removed record; no version = the latest
operation, else the latest removed record. -/
def find (i : FvdepCore.Index.IndexFile) (m : Ids.ModuleId) : Option Ids.EntryVersion → Found
  | some v =>
    match i.operations.find? fun o => o.id == m && o.version == v with
    | some o => .active o
    | none =>
      match i.removed.find? fun r => r.id == m && r.version == v with
      | some r => .removed r
      | none => .unknown
  | none =>
    match latestOp m i.operations with
    | some o => .active o
    | none =>
      match latestRemoved m i.removed with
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
export of the spec (+ the shape). -/
def onEntryExport (lim : Limits) (stop : Stop → Plan UInt32) (k : Shown → Plan UInt32)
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
        ask (.leanexport 0 view mods2 roots) Workflow.Response.leanexport?
          (stop (internalStop "the spec export")) (onSpecExport stop k ref o spec abi)
      | .error w, _ => stop (whyStop ref c w)
      | _, .error w => stop (whyStop ref c w)

/-- R3 after the view: E3's export of `M.entry`. -/
def onView (lim : Limits) (stop : Stop → Plan UInt32) (k : Shown → Plan UInt32) (c : Ids.Commit)
    (ref : String) (o : FvdepCore.Index.Operation) (mods : List Lean.Name) (MT : String) :
    Except FvdepCore.Oracle.Cause String → Plan UInt32
  | .error e => stop (causeStop ref e)
  | .ok view =>
    ask (.leanexport 0 view [MT] [MT ++ ".entry"]) Workflow.Response.leanexport?
      (stop (internalStop "the registry export")) (onEntryExport lim stop k c ref o mods view)

/-- R3 after K2's discovery: E2's coherence of the operation's row, then the view. -/
def onClosure (h : ByteArray → String) (lim : Limits) (stop : Stop → Plan UInt32)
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
      ask (.view 0 s.tree [MT]) Workflow.Response.view? (stop (internalStop "the library view"))
        (onView lim stop k c ref o (FvdepCore.Index.Rules.closure (FvdepCore.Oracle.factsOf srcs) M)
          MT)

/-- R3 for an active operation: T1 (no kernel pins), K2's discovery of the entry module, then
`onClosure`'s chain — U5b E's resolution under the workflow's effects (module index 0). -/
def resolve (h : ByteArray → String) (lim : Limits) (stop : Stop → Plan UInt32)
    (k : Shown → Plan UInt32) (c : Ids.Commit) (i : FvdepCore.Index.IndexFile)
    (s : FvdepCore.Oracle.Snap) (o : FvdepCore.Index.Operation) : Plan UInt32 :=
  let ref := s!"{o.id}@{o.version}"
  let MT := FvdepCore.Oracle.Command.dotted (FvdepCore.Index.Rules.entryModule o.id o.version)
  ask (.tools false) Workflow.Response.tools? (stop (internalStop "the tools")) fun
    | .error e => stop (.infra (publicOf e.code) e.detail)
    | .ok _ =>
      ask (.closure 0 s.tree [MT]) Workflow.Response.closure?
        (stop (internalStop "the library discovery")) (onClosure h lim stop k c i s o ref MT)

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

/-- The id's versions in the snapshot: its operations', then its removed records' (each marked). -/
def versionsLine (i : FvdepCore.Index.IndexFile) (m : Ids.ModuleId) : String :=
  "versions: " ++
    String.intercalate ", "
      ((i.operations.filter (·.id == m)).map (fun o => toString o.version) ++
        (i.removed.filter (·.id == m)).map fun r => s!"{r.version} (removed)")

/-- A constant's line: its name + its type's text, or that the type is outside the printer. -/
def constLine (label : String) (ds : List Export.Decl) (n : Lean.Name) : String :=
  match (ds.find? (·.name == n)).bind fun d => typeText ds d.type with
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
    (i.notices.filter fun n => n.id == x.op.id && n.version == x.op.version).map noticeText

/-- R3's lines for a removed record. -/
def removedLines (i : FvdepCore.Index.IndexFile) (r : FvdepCore.Index.Removed) : List String :=
  [s!"{r.id}@{r.version} (removed)",
      s!"removed: digest {r.digest}, toolchain {r.toolchain}, last commit {r.lastCommit}",
      versionsLine i r.id] ++
    (i.notices.filter fun n => n.id == r.id && n.version == r.version).map noticeText

/-- A target absent from the snapshot (R3: `usage`). -/
def unknownStop (ref : String) (c : Ids.Commit) : Stop :=
  .plain .usage s!"{ref} is no operation of library commit {c}"

/-- A text-only stop: its line on stderr, exit 2. -/
def textStop (st : Stop) : Plan UInt32 := FvdepCore.Index.Command.stop [st.line] 2

/-- R3 after R1: the lookup, then the lines (stdout, exit 0). -/
def showServed (h : ByteArray → String) (lim : Limits) (t : Target) (c : Ids.Commit)
    (i : FvdepCore.Index.IndexFile) (s : FvdepCore.Oracle.Snap) : Plan UInt32 :=
  match t with
  | .profile p =>
    textStop (.plain .usage s!"unknown target {p}: the library snapshot {c} does not list it")
  | .op m v =>
    match find i m v with
    | .unknown => textStop (unknownStop (refText m v) c)
    | .removed r => .step (.out (lines (removedLines i r))) fun _ => .pure 0
    | .active o =>
      resolve h lim textStop (fun x => .step (.out (lines (shownLines i x))) fun _ => .pure 0) c i s
        o

/-- `fvdep show <id>[@<ver>]`: the target's grammar (a malformed target = `show`'s usage, before
any read), R1, then R3. -/
def showPlan (h : ByteArray → String) (lim : Limits) (a : TargetArgs) : Plan UInt32 :=
  match Target.parse a.target with
  | none => textStop (.plain .usage s!"{a.target} is no operation id or profile target")
  | some t => select textStop (showServed h lim t) lim a.project

/-- Human-facing usage text of `fvdep show`. -/
def showUsage : String :=
  "Usage: fvdep show <id>[@<version>] [--project <dir>]\n\n" ++
    "Shows one library operation: its spec and type, its versions, each obligation\n" ++
    "with its status, its compatibility edge and its notices. Without a version, it\n" ++
    "shows the latest. Inside a project, it reads the library commit that fvdep.toml\n" ++
    "pins; outside one, the current head of the library source (FVDEP_LIBRARY_URL).\n\n" ++
    "Options:\n" ++
    "  --project <dir>  Use the project in <dir> (before or after the command).\n" ++
    "  --help           Show this help.\n"

end FvdepCore.Workflow.Report

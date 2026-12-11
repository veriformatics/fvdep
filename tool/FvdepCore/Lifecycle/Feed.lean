import FvdepCore.Index.Doc

/-! `lifecycle-v1.json` schema 1 (contract `docs/contracts/U11-updates.md` A): the feed record, its
canonical JSON, the D5 schema data (`lifecycleTy`), the relational clauses (B2, A1's compat edge,
B3), `encodeLifecycle` (refuses an out-of-domain value, never clips) + `decodeLifecycle`, and the
projection `lifecycleOf` of an index (A2). -/

namespace FvdepCore.Lifecycle

open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc
open FvdepCore.Index (Status Area EntryId IndexFile IndexError labelTy statusOf areaOf versionAt
  moduleAt arrAt dropFinalLF)

/-- A1: a notice of an operation or a profile entry. -/
structure Notice where
  id : EntryId
  version : EntryVersion
  reason : String
  replacement : Option EntryVersion
  deriving DecidableEq, Repr

/-- A1: a compat edge — the older version, C5's status + the transport locator (the counted
theorem's plain name, else none; JSON member `theorem`). -/
structure Compat where
  version : EntryVersion
  status : Status
  locator : Option String
  deriving DecidableEq, Repr

structure Op where
  id : ModuleId
  version : EntryVersion
  compat : Option Compat
  deriving DecidableEq, Repr

structure Profile where
  area : Area
  id : String
  version : EntryVersion
  deriving DecidableEq, Repr

/-- A1: a removed-entry record without its digest; `kind` = its id's class. -/
structure Removed where
  id : EntryId
  version : EntryVersion
  lastCommit : Commit
  toolchain : String
  deriving DecidableEq

structure Feed where
  toolchain : String
  notices : List Notice
  operations : List Op
  profiles : List Profile
  removed : List Removed
  deriving DecidableEq

/-! ## Schema data (D5) -/

def noticeTy : Ty :=
  .obj none
    [("id", .scalar [.str] .entryId), ("reason", .scalar [.str] .reason),
      ("replacement", .scalar [.null, .str] .versionOrNull), ("version", .scalar [.str] .version)]

def opTy : Ty :=
  .obj none
    [("compat", .scalar [.null, .obj] .feedCompat), ("id", .scalar [.str] .moduleId),
      ("version", .scalar [.str] .version)]

def profileTy : Ty :=
  .obj none
    [("area", .scalar [.str] (.oneOf ["preview", "published"])), ("id", .scalar [.str] .packageId),
      ("version", .scalar [.str] .version)]

/-- B1: `kind` discriminates the id's grammar (judged first: D5 (a)). -/
def removedTy : Ty :=
  .obj (some (.str "kind" ["operation", "profile"]))
    [("id",
        .byTag [("operation", .scalar [.str] .moduleId), ("profile", .scalar [.str] .packageId)]),
      ("last_commit", .scalar [.str] .commit), ("toolchain", labelTy),
      ("version", .scalar [.str] .version)]

/-- A1: the feed root; `schema` = 1 is its discriminator; operations + profile rows strictly by
(id, version). -/
def lifecycleTy : Ty :=
  .obj (some (.int "schema" 1))
    [("notices", .arr [.arr] noticeTy noticeTy .any),
      ("operations", .arr [.arr] opTy opTy .idVersion),
      ("profiles", .arr [.arr] profileTy profileTy .idVersion),
      ("removed", .arr [.arr] removedTy removedTy .any), ("toolchain", labelTy)]

/-! ## Encoding (A1 layout; members in key order) -/

def versionJson : Option EntryVersion → Value
  | some v => .str (toString v)
  | none => .null

def locatorJson : Option String → Value
  | some s => .str s
  | none => .null

def Compat.toJson (c : Compat) : Value :=
  .obj
    [("status", .str c.status.text), ("theorem", locatorJson c.locator),
      ("version", .str (toString c.version))]

def compatJson : Option Compat → Value
  | some c => c.toJson
  | none => .null

def Op.toJson (o : Op) : Value :=
  .obj
    [("compat", compatJson o.compat), ("id", .str (toString o.id)),
      ("version", .str (toString o.version))]

def Notice.toJson (n : Notice) : Value :=
  .obj
    [("id", .str n.id.text), ("reason", .str n.reason), ("replacement", versionJson n.replacement),
      ("version", .str (toString n.version))]

def Profile.toJson (r : Profile) : Value :=
  .obj [("area", .str r.area.text), ("id", .str r.id), ("version", .str (toString r.version))]

def Removed.toJson (r : Removed) : Value :=
  .obj
    [("id", .str r.id.text), ("kind", .str r.id.kind),
      ("last_commit", .str (toString r.lastCommit)), ("toolchain", .str r.toolchain),
      ("version", .str (toString r.version))]

def Feed.toJson (f : Feed) : Value :=
  .obj
    [("notices", .arr (f.notices.map Notice.toJson)),
      ("operations", .arr (f.operations.map Op.toJson)),
      ("profiles", .arr (f.profiles.map Profile.toJson)),
      ("removed", .arr (f.removed.map Removed.toJson)), ("schema", .int 1),
      ("toolchain", .str f.toolchain)]

/-! ## Extraction (total: a value the walk accepts never reaches a fallback) -/

/-- B1: a notice's id by its grammar (an operation id holds no `:`, a profile id does). -/
def entryIdOf (s : String) : EntryId :=
  match ModuleId.parse s with
  | some m => .operation m
  | none => .profile s

def noticeOfValue (v : Value) : Notice :=
  let ms := membersOf (some v)
  { id := entryIdOf (textOf (member? ms "id"))
    version := versionAt (member? ms "version")
    reason := textOf (member? ms "reason")
    replacement := (textOpt (member? ms "replacement")).bind EntryVersion.parse }

def compatOfValue : Option Value → Option Compat
  | some (.obj ms) =>
    some
      ⟨versionAt (member? ms "version"), statusOf (textOf (member? ms "status")),
        textOpt (member? ms "theorem")⟩
  | _ => none

def opOfValue (v : Value) : Op :=
  let ms := membersOf (some v)
  ⟨moduleAt (member? ms "id"), versionAt (member? ms "version"),
    compatOfValue (member? ms "compat")⟩

def profileOfValue (v : Value) : Profile :=
  let ms := membersOf (some v)
  ⟨areaOf (textOf (member? ms "area")), textOf (member? ms "id"), versionAt (member? ms "version")⟩

/-- B1: a removed record's id read under its `kind`. -/
def removedOfValue (v : Value) : Removed :=
  let ms := membersOf (some v)
  { id :=
      if textOf (member? ms "kind") == "profile" then .profile (textOf (member? ms "id"))
      else .operation (moduleAt (member? ms "id"))
    version := versionAt (member? ms "version")
    lastCommit := (Commit.parse (textOf (member? ms "last_commit"))).getD defaultCommit
    toolchain := textOf (member? ms "toolchain") }

def feedOfValue (v : Value) : Feed :=
  let ms := membersOf (some v)
  { toolchain := textOf (member? ms "toolchain")
    notices := (arrAt (member? ms "notices")).map noticeOfValue
    operations := (arrAt (member? ms "operations")).map opOfValue
    profiles := (arrAt (member? ms "profiles")).map profileOfValue
    removed := (arrAt (member? ms "removed")).map removedOfValue }

/-! ## Relational clauses (A1 + A4: B2, the compat edge, B3) -/

/-- B2: (id, version) listed by a row of its class — an operation, or a profile row of either
area. -/
def listedIn (f : Feed) : EntryId → EntryVersion → Bool
  | .operation m, v => f.operations.any fun o => o.id == m && o.version == v
  | .profile p, v => f.profiles.any fun r => r.id == p && r.version == v

/-- B2: listed, or a removed record of its class. -/
def knownIn (f : Feed) (id : EntryId) (v : EntryVersion) : Bool :=
  listedIn f id v || f.removed.any fun r => r.id == id && r.version == v

/-- B2 (V8): a notice names a listed or removed entry of its class; a replacement = another listed
or removed version of that id. -/
def noticeOk (f : Feed) (n : Notice) : Bool :=
  knownIn f n.id n.version &&
    match n.replacement with
    | some v => v != n.version && knownIn f n.id v
    | none => true

/-- A1: a compat edge names a listed operation of the row's id, below the row's version. -/
def opOk (f : Feed) (o : Op) : Bool :=
  match o.compat with
  | some c =>
    c.version.cmp o.version == .lt &&
      f.operations.any fun x => x.id == o.id && x.version == c.version
  | none => true

/-- B3 (V9): a removed record is listed by no row of its class, recorded once, named by a
notice. -/
def removedOk (f : Feed) (earlier : List Removed) (r : Removed) : Bool :=
  !listedIn f r.id r.version && !(earlier.any fun e => e.id == r.id && e.version == r.version) &&
    f.notices.any fun n => n.id == r.id && n.version == r.version

def firstNotice (f : Feed) : Nat → List Notice → Option DocError
  | _, [] => none
  | k, n :: ns =>
    if noticeOk f n then firstNotice f (k + 1) ns
    else some ⟨[.key "notices", .index k], .badValue, some n.toJson⟩

def firstOp (f : Feed) : Nat → List Op → Option DocError
  | _, [] => none
  | k, o :: os =>
    if opOk f o then firstOp f (k + 1) os
    else some ⟨[.key "operations", .index k], .badValue, some o.toJson⟩

def firstRemoved (f : Feed) : Nat → List Removed → List Removed → Option DocError
  | _, _, [] => none
  | k, earlier, r :: rs =>
    if removedOk f earlier r then firstRemoved f (k + 1) (earlier ++ [r]) rs
    else some ⟨[.key "removed", .index k], .badValue, some r.toJson⟩

/-- A4: the first relational violation, in member order: notices, operations, removed records. -/
def relational (f : Feed) : Option DocError :=
  (firstNotice f 0 f.notices).orElse fun _ =>
    (firstOp f 0 f.operations).orElse fun _ => firstRemoved f 0 [] f.removed

/-! ## Decoding + encoding -/

/-- A4: the feed a value denotes, else the walk's first violation, else the first relational
one. -/
def Feed.ofJson (v : Value) : Except DocError Feed :=
  match walk "" lifecycleTy [] v with
  | some e => .error e
  | none =>
    match relational (feedOfValue v) with
    | some e => .error e
    | none => .ok (feedOfValue v)

/-- A1 `LifecycleWellFormed` as a check. -/
def Feed.wellFormed (f : Feed) : Bool :=
  (walk "" lifecycleTy [] f.toJson).isNone && (relational f).isNone

/-- A1: the canonical bytes (J4 text + LF) of a well-formed feed; anything else is refused with its
first violation (the walk's, else the first relational one), never clipped. -/
def encodeLifecycle (f : Feed) : Except DocError ByteArray :=
  match walk "" lifecycleTy [] f.toJson with
  | some e => .error e
  | none =>
    match relational f with
    | some e => .error e
    | none => .ok ((print f.toJson).push 0x0A)

/-- A4: the feed the bytes denote (one final LF dropped, the rest J's text), else the first
refusal. -/
def decodeLifecycle (b : ByteArray) : Except IndexError Feed :=
  match decode (dropFinalLF b) with
  | .error j => .error (.text j)
  | .ok v =>
    match Feed.ofJson v with
    | .ok f => .ok f
    | .error d => .error (.doc d)

/-! ## A2 projection -/

/-- A2: an index's feed — its notices, each operation's (id, version) + compat edge (C5's status +
`loc`'s locator for that row), each profile row's (area, id, version), each removed record without
its digest, its toolchain. -/
def lifecycleOf (i : IndexFile) (loc : ModuleId → EntryVersion → Option String) : Feed :=
  { toolchain := i.toolchain
    notices := i.notices.map fun n => ⟨.operation n.id, n.version, n.reason, n.replacement⟩
    operations :=
      i.operations.map fun o =>
        ⟨o.id, o.version, o.compat.map fun c => ⟨c.version, c.status, loc o.id o.version⟩⟩
    profiles := (i.profiles.getD []).map fun r => ⟨r.area, r.id, r.version⟩
    removed := i.removed.map fun r => ⟨.operation r.id, r.version, r.lastCommit, r.toolchain⟩ }

end FvdepCore.Lifecycle

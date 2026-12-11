import FvdepCore.Doc

/-! `index.json` schemas 1 + 2 (contracts `docs/contracts/U4-library.md` C6, `U10-profiles.md`
I3 + I4, `U11-updates.md` B): the index record, its canonical JSON, the D5 schema data (`indexTy` =
schema 1, operation ids alone; `indexTy2` = schema 2 with `profiles` + typed notice and removed ids,
`indexTyOf` selecting by the `schema` member), the relational clauses (C3 V8 + V9 per id class,
U10 I3's per profile row), `encodeIndex` (refuses an out-of-domain value, never clips) +
`decodeIndex`. -/

namespace FvdepCore.Index

open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc

/-- C5: an obligation's or a compat edge's status. -/
inductive Status where
  | proven
  | «open»
  | trusts
  deriving DecidableEq, Repr

def Status.text : Status → String
  | .proven => "proven"
  | .«open» => "open"
  | .trusts => "trusts"

/-- An obligation: its constant's last component, status + the axioms beyond the standard three
(full names, byte order). -/
structure Obligation where
  name : String
  status : Status
  axioms : List String
  deriving DecidableEq, Repr

/-- A compat edge: the older version this spec equals + the status of its proof. -/
structure Compat where
  version : EntryVersion
  status : Status
  axioms : List String
  deriving DecidableEq, Repr

structure Operation where
  id : ModuleId
  version : EntryVersion
  digest : String
  obligations : List Obligation
  compat : Option Compat
  deriving DecidableEq, Repr

/-- U11 B1: a notice's or removed record's id — an operation id or a profile id (U10 P2: it holds
`:`, so the grammars are disjoint); a lookup never coerces one class into the other. -/
inductive EntryId where
  | operation (m : ModuleId)
  | profile (p : String)
  deriving DecidableEq, Repr

def EntryId.text : EntryId → String
  | .operation m => toString m
  | .profile p => p

/-- B1: the id's class, as the `kind` member spells it. -/
def EntryId.kind : EntryId → String
  | .operation _ => "operation"
  | .profile _ => "profile"

structure Notice where
  id : EntryId
  version : EntryVersion
  reason : String
  replacement : Option EntryVersion
  deriving DecidableEq, Repr

/-- A removed-entry record; its `kind` = its id's class (U11 B1). -/
structure Removed where
  id : EntryId
  version : EntryVersion
  digest : String
  lastCommit : Commit
  toolchain : String
  deriving DecidableEq

/-- U10 I3: a profile entry's area. -/
inductive Area where
  | published
  | preview
  deriving DecidableEq, Repr

def Area.text : Area → String
  | .published => "published"
  | .preview => "preview"

/-- U10 I3: a claim's status (C6's obligation rule); `claim` = its constant's full name. -/
structure ClaimStatus where
  claim : String
  status : Status
  axioms : List String
  deriving DecidableEq, Repr

/-- U10 I3: a deviation of an operation row. -/
structure DevRow where
  name : String
  says : String
  witness : ClaimStatus
  deriving DecidableEq, Repr

/-- U10 I3: an operation of a profile row (record order). -/
structure OpRow where
  name : String
  api : String
  contract : ModuleId × EntryVersion
  model : String
  modelSays : String
  domain : String
  domainSays : String
  input : String
  output : String
  adapterSays : String
  exact : ClaimStatus
  deviations : List DevRow
  deriving DecidableEq, Repr

/-- U10 I3: one profile entry. -/
structure ProfileRow where
  area : Area
  id : String
  version : EntryVersion
  module : String
  digest : String
  artifact : String
  runtime : String
  options : List String
  notes : List String
  operations : List OpRow
  uncovered : List String
  deriving DecidableEq, Repr

/-- The index; `profiles` = `none` for schema 1 (U4 C6's layout), `some` for schema 2 (U10 I4). -/
structure IndexFile where
  toolchain : String
  operations : List Operation
  notices : List Notice
  removed : List Removed
  profiles : Option (List ProfileRow) := none
  deriving DecidableEq

/-! ## Schema data (D5) -/

def labelTy : Ty := .scalar [.str] .label

/-- An obligation's axioms under each status (C6 status consistency). -/
def axiomsTy : Ty :=
  .byTag
    [("open", .arr [.arr] labelTy labelTy (.ascendingHas "sorryAx")),
      ("proven", .arr [.arr] labelTy labelTy .ascendingEmpty),
      ("trusts", .arr [.arr] labelTy labelTy (.ascendingWithout "sorryAx"))]

def obligationTy : Ty :=
  .obj (some (.str "status" ["open", "proven", "trusts"])) [("axioms", axiomsTy), ("name", labelTy)]

def operationTy : Ty :=
  .obj none
    [("compat", .scalar [.null, .obj] .compat), ("digest", .scalar [.str] .digest),
      ("id", .scalar [.str] .moduleId),
      ("obligations", .arr [.arr] obligationTy obligationTy (.unique ["name"])),
      ("version", .scalar [.str] .version)]

def noticeTy : Ty :=
  .obj none
    [("id", .scalar [.str] .moduleId), ("reason", .scalar [.str] .reason),
      ("replacement", .scalar [.null, .str] .versionOrNull), ("version", .scalar [.str] .version)]

def removedTy : Ty :=
  .obj none
    [("digest", .scalar [.str] .digest), ("id", .scalar [.str] .moduleId),
      ("kind", .scalar [.str] (.oneOf ["operation"])), ("last_commit", .scalar [.str] .commit),
      ("toolchain", labelTy), ("version", .scalar [.str] .version)]

/-- U11 B4: schema 2's notice — its id an operation id or a profile id (B1). -/
def noticeTy2 : Ty :=
  .obj none
    [("id", .scalar [.str] .entryId), ("reason", .scalar [.str] .reason),
      ("replacement", .scalar [.null, .str] .versionOrNull), ("version", .scalar [.str] .version)]

/-- U11 B1 + B4: schema 2's removed record — `kind` discriminates the id's grammar (judged first:
D5 (a)). -/
def removedTy2 : Ty :=
  .obj (some (.str "kind" ["operation", "profile"]))
    [("digest", .scalar [.str] .digest),
      ("id",
        .byTag [("operation", .scalar [.str] .moduleId), ("profile", .scalar [.str] .packageId)]),
      ("last_commit", .scalar [.str] .commit), ("toolchain", labelTy),
      ("version", .scalar [.str] .version)]

/-- C6: the index root; `schema` = 1 is its discriminator. -/
def indexTy : Ty :=
  .obj (some (.int "schema" 1))
    [("notices", .arr [.arr] noticeTy noticeTy .any),
      ("operations", .arr [.arr] operationTy operationTy .idVersion),
      ("removed", .arr [.arr] removedTy removedTy .any), ("toolchain", labelTy)]

def plainTy : Ty := .scalar [.str] .plainName

/-- U10 I3: a claim's status: C6's obligation object with `claim` (a plain name) for `name`. -/
def claimTy : Ty :=
  .obj (some (.str "status" ["open", "proven", "trusts"]))
    [("axioms", axiomsTy), ("claim", plainTy)]

def deviationTy : Ty :=
  .obj none [("name", .scalar [.str] .devName), ("says", labelTy), ("witness", claimTy)]

/-- A named function + its text (`model`, `domain`). -/
def namedTy : Ty := .obj none [("name", plainTy), ("says", labelTy)]

def adaptersTy : Ty := .obj none [("input", plainTy), ("output", plainTy), ("says", labelTy)]

def opRowTy : Ty :=
  .obj none
    [("adapters", adaptersTy), ("api", labelTy), ("contract", .scalar [.str] .contractRef),
      ("deviations", .arr [.arr] deviationTy deviationTy (.uniqueAtMost 31 ["name"])),
      ("domain", namedTy), ("exact", claimTy), ("model", namedTy), ("name", .scalar [.str] .opName)]

def optionTy : Ty := .scalar [.str] .option

def uncoveredTy : Ty := .scalar [.str] (.text 256)

def profileRowTy : Ty :=
  .obj none
    [("area", .scalar [.str] (.oneOf ["preview", "published"])),
      ("artifact", .scalar [.str] .artifact), ("digest", .scalar [.str] .digest),
      ("id", .scalar [.str] .packageId), ("module", .scalar [.str] .profileModule),
      ("notes", .arr [.arr] labelTy labelTy (.atMost 16)),
      ("operations", .arr [.arr] opRowTy opRowTy (.uniqueAtMost 64 ["name"])),
      ("options", .arr [.arr] optionTy optionTy (.optionsAtMost 32)),
      ("runtime", .scalar [.str] .runtime),
      ("uncovered", .arr [.arr] uncoveredTy uncoveredTy (.uniqueAtMost 1024 [])),
      ("version", .scalar [.str] .version)]

/-- U10 I3: the schema-2 root; `profiles` by id (bytes) then version, strictly (P3: one entry per
(id, version) across both areas). -/
def indexTy2 : Ty :=
  .obj (some (.int "schema" 2))
    [("notices", .arr [.arr] noticeTy2 noticeTy2 .any),
      ("operations", .arr [.arr] operationTy operationTy .idVersion),
      ("profiles", .arr [.arr] profileRowTy profileRowTy .idVersion),
      ("removed", .arr [.arr] removedTy2 removedTy2 .any), ("toolchain", labelTy)]

/-- U10 I4: the schema a document's `schema` member selects (2 → `indexTy2`; anything else, a
missing member included, is judged by schema 1's discriminator). -/
def indexTyOf : Value → Ty
  | .obj ms =>
    match member? ms "schema" with
    | some (.int n) => if n = 2 then indexTy2 else indexTy
    | _ => indexTy
  | _ => indexTy

/-! ## Encoding (C6 layout; members in key order) -/

def strsJson (xs : List String) : Value := .arr (xs.map .str)

def Obligation.toJson (o : Obligation) : Value :=
  .obj [("axioms", strsJson o.axioms), ("name", .str o.name), ("status", .str o.status.text)]

def Compat.toJson (c : Compat) : Value :=
  .obj
    [("axioms", strsJson c.axioms), ("status", .str c.status.text),
      ("version", .str (toString c.version))]

def Operation.toJson (o : Operation) : Value :=
  .obj
    [("compat",
        match o.compat with
        | some c => c.toJson
        | none => .null),
      ("digest", .str o.digest), ("id", .str (toString o.id)),
      ("obligations", .arr (o.obligations.map Obligation.toJson)),
      ("version", .str (toString o.version))]

def Notice.toJson (n : Notice) : Value :=
  .obj
    [("id", .str n.id.text), ("reason", .str n.reason),
      ("replacement",
        match n.replacement with
        | some v => .str (toString v)
        | none => .null),
      ("version", .str (toString n.version))]

def Removed.toJson (r : Removed) : Value :=
  .obj
    [("digest", .str r.digest), ("id", .str r.id.text), ("kind", .str r.id.kind),
      ("last_commit", .str (toString r.lastCommit)), ("toolchain", .str r.toolchain),
      ("version", .str (toString r.version))]

def ClaimStatus.toJson (c : ClaimStatus) : Value :=
  .obj [("axioms", strsJson c.axioms), ("claim", .str c.claim), ("status", .str c.status.text)]

def DevRow.toJson (d : DevRow) : Value :=
  .obj [("name", .str d.name), ("says", .str d.says), ("witness", d.witness.toJson)]

/-- A contract reference's text `<id>@<version>`. -/
def contractText (c : ModuleId × EntryVersion) : String := toString (ModuleRef.mk c.1 (some c.2))

def OpRow.toJson (o : OpRow) : Value :=
  .obj
    [("adapters",
        .obj [("input", .str o.input), ("output", .str o.output), ("says", .str o.adapterSays)]),
      ("api", .str o.api), ("contract", .str (contractText o.contract)),
      ("deviations", .arr (o.deviations.map DevRow.toJson)),
      ("domain", .obj [("name", .str o.domain), ("says", .str o.domainSays)]),
      ("exact", o.exact.toJson),
      ("model", .obj [("name", .str o.model), ("says", .str o.modelSays)]), ("name", .str o.name)]

def ProfileRow.toJson (r : ProfileRow) : Value :=
  .obj
    [("area", .str r.area.text), ("artifact", .str r.artifact), ("digest", .str r.digest),
      ("id", .str r.id), ("module", .str r.module), ("notes", strsJson r.notes),
      ("operations", .arr (r.operations.map OpRow.toJson)), ("options", strsJson r.options),
      ("runtime", .str r.runtime), ("uncovered", strsJson r.uncovered),
      ("version", .str (toString r.version))]

def IndexFile.toJson (i : IndexFile) : Value :=
  match i.profiles with
  | none =>
    .obj
      [("notices", .arr (i.notices.map Notice.toJson)),
        ("operations", .arr (i.operations.map Operation.toJson)),
        ("removed", .arr (i.removed.map Removed.toJson)), ("schema", .int 1),
        ("toolchain", .str i.toolchain)]
  | some ps =>
    .obj
      [("notices", .arr (i.notices.map Notice.toJson)),
        ("operations", .arr (i.operations.map Operation.toJson)),
        ("profiles", .arr (ps.map ProfileRow.toJson)),
        ("removed", .arr (i.removed.map Removed.toJson)), ("schema", .int 2),
        ("toolchain", .str i.toolchain)]

/-! ## Extraction (total: a value the walk accepts never reaches a fallback) -/

def statusOf (s : String) : Status :=
  if s = "proven" then .proven else if s = "trusts" then .trusts else .«open»

def strsAt (o : Option Value) : List String :=
  match o with
  | some (.arr xs) => (strsOf xs).getD []
  | _ => []

def versionAt (o : Option Value) : EntryVersion := (EntryVersion.parse (textOf o)).getD ⟨0, 0, 0⟩

def moduleAt (o : Option Value) : ModuleId := (ModuleId.parse (textOf o)).getD defaultModule

def obligationOfValue (v : Value) : Obligation :=
  let ms := membersOf (some v)
  ⟨textOf (member? ms "name"), statusOf (textOf (member? ms "status")),
    strsAt (member? ms "axioms")⟩

def compatOfValue : Option Value → Option Compat
  | some (.obj ms) =>
    some
      ⟨versionAt (member? ms "version"), statusOf (textOf (member? ms "status")),
        strsAt (member? ms "axioms")⟩
  | _ => none

def operationOfValue (v : Value) : Operation :=
  let ms := membersOf (some v)
  { id := moduleAt (member? ms "id")
    version := versionAt (member? ms "version")
    digest := textOf (member? ms "digest")
    obligations :=
      match member? ms "obligations" with
      | some (.arr xs) => xs.map obligationOfValue
      | _ => []
    compat := compatOfValue (member? ms "compat") }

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

/-- B1: a removed record's id read under its `kind`. -/
def removedOfValue (v : Value) : Removed :=
  let ms := membersOf (some v)
  { id :=
      if textOf (member? ms "kind") == "profile" then .profile (textOf (member? ms "id"))
      else .operation (moduleAt (member? ms "id"))
    version := versionAt (member? ms "version")
    digest := textOf (member? ms "digest")
    lastCommit := (Commit.parse (textOf (member? ms "last_commit"))).getD defaultCommit
    toolchain := textOf (member? ms "toolchain") }

def arrAt (o : Option Value) :
    List Value := match o with
  | some (.arr xs) => xs
  | _ => []

def areaOf (s : String) : Area := if s = "preview" then .preview else .published

def contractAt (o : Option Value) : ModuleId × EntryVersion :=
  match ModuleRef.parse (textOf o) with
  | some ⟨m, some v⟩ => (m, v)
  | _ => (defaultModule, ⟨0, 0, 0⟩)

def claimOfValue (o : Option Value) : ClaimStatus :=
  let ms := membersOf o
  ⟨textOf (member? ms "claim"), statusOf (textOf (member? ms "status")),
    strsAt (member? ms "axioms")⟩

def devRowOfValue (v : Value) : DevRow :=
  let ms := membersOf (some v)
  ⟨textOf (member? ms "name"), textOf (member? ms "says"), claimOfValue (member? ms "witness")⟩

def opRowOfValue (v : Value) : OpRow :=
  let ms := membersOf (some v)
  let model := membersOf (member? ms "model")
  let domain := membersOf (member? ms "domain")
  let ad := membersOf (member? ms "adapters")
  { name := textOf (member? ms "name")
    api := textOf (member? ms "api")
    contract := contractAt (member? ms "contract")
    model := textOf (member? model "name")
    modelSays := textOf (member? model "says")
    domain := textOf (member? domain "name")
    domainSays := textOf (member? domain "says")
    input := textOf (member? ad "input")
    output := textOf (member? ad "output")
    adapterSays := textOf (member? ad "says")
    exact := claimOfValue (member? ms "exact")
    deviations := (arrAt (member? ms "deviations")).map devRowOfValue }

def profileRowOfValue (v : Value) : ProfileRow :=
  let ms := membersOf (some v)
  { area := areaOf (textOf (member? ms "area"))
    id := textOf (member? ms "id")
    version := versionAt (member? ms "version")
    module := textOf (member? ms "module")
    digest := textOf (member? ms "digest")
    artifact := textOf (member? ms "artifact")
    runtime := textOf (member? ms "runtime")
    options := strsAt (member? ms "options")
    notes := strsAt (member? ms "notes")
    operations := (arrAt (member? ms "operations")).map opRowOfValue
    uncovered := strsAt (member? ms "uncovered") }

def indexOfValue (v : Value) : IndexFile :=
  let ms := membersOf (some v)
  { toolchain := textOf (member? ms "toolchain")
    operations := (arrAt (member? ms "operations")).map operationOfValue
    notices := (arrAt (member? ms "notices")).map noticeOfValue
    removed := (arrAt (member? ms "removed")).map removedOfValue
    profiles :=
      match member? ms "profiles" with
      | some (.arr xs) => some (xs.map profileRowOfValue)
      | _ => none }

/-! ## Relational clauses (C3 V8 + V9 over the document) -/

/-- U11 B2: (id, version) listed by a row of its class — an operation, or a profile row of either
area (schema 1 holds none). -/
def listedIn (i : IndexFile) : EntryId → EntryVersion → Bool
  | .operation m, v => i.operations.any fun o => o.id == m && o.version == v
  | .profile p, v => (i.profiles.getD []).any fun r => r.id == p && r.version == v

/-- B2: listed, or a removed record of its class. -/
def knownIn (i : IndexFile) (id : EntryId) (v : EntryVersion) : Bool :=
  listedIn i id v || i.removed.any fun r => r.id == id && r.version == v

/-- V8 (B2): a notice names a listed or removed entry of its class; its replacement, another listed
or removed version of that id. -/
def noticeOk (i : IndexFile) (n : Notice) : Bool :=
  knownIn i n.id n.version &&
    match n.replacement with
    | some v => v != n.version && knownIn i n.id v
    | none => true

/-- V9 (B3): a removed record is listed by no row of its class, not recorded earlier, and some
notice names it. -/
def removedOk (i : IndexFile) (earlier : List Removed) (r : Removed) : Bool :=
  !listedIn i r.id r.version && !(earlier.any fun e => e.id == r.id && e.version == r.version) &&
    i.notices.any fun n => n.id == r.id && n.version == r.version

def firstNotice (i : IndexFile) : Nat → List Notice → Option DocError
  | _, [] => none
  | k, n :: ns =>
    if noticeOk i n then firstNotice i (k + 1) ns
    else some ⟨[.key "notices", .index k], .badValue, some n.toJson⟩

def firstRemoved (i : IndexFile) : Nat → List Removed → List Removed → Option DocError
  | _, _, [] => none
  | k, earlier, r :: rs =>
    if removedOk i earlier r then firstRemoved i (k + 1) (earlier ++ [r]) rs
    else some ⟨[.key "removed", .index k], .badValue, some r.toJson⟩

/-! ## U10 I3: a profile row's relational clauses -/

open Package.Grammar in
/-- R3: the module's first component = the area's library, its 4th = the id's ecosystem
capitalized, its last = the version's `V<x>_<y>_<z>`. -/
def moduleOk (r : ProfileRow) : Bool :=
  match cut '.' r.module.toList with
  | a :: _ :: _ :: e :: rest =>
    a ==
        (match r.area with
        | .published => fvdepChars
        | .preview => previewChars) &&
      e == capitalized (ecoOf r.id) &&
      rest.getLast? == some (vPart r.version)
  | _ => false

/-- P5: a published entry lists ≥ 1 operation; an empty preview needs an earlier preview version of
its id (≤ 64 = the walk's). -/
def opCountOk (ps : List ProfileRow) (r : ProfileRow) : Bool :=
  !r.operations.isEmpty ||
    (r.area == .preview &&
      ps.any fun x => x.area == .preview && x.id == r.id && x.version.cmp r.version == .lt)

/-- P5: each operation's contract = an operation (id, version) of the index. -/
def contractsOk (i : IndexFile) (r : ProfileRow) : Bool :=
  r.operations.all fun o =>
    i.operations.any fun x => x.id == o.contract.1 && x.version == o.contract.2

/-- P5: no uncovered name is an operation's. -/
def uncoveredOk (r : ProfileRow) : Bool := r.uncovered.all fun u => !r.operations.any (·.name == u)

/-- A row's claims: per operation its exact claim, then its deviations' witness claims. -/
def claimsOf (r : ProfileRow) : List String :=
  r.operations.flatMap fun o => o.exact.claim :: o.deviations.map (·.witness.claim)

/-- P6: each claim named once in the row. -/
def claimsOk (r : ProfileRow) : Bool := decide (claimsOf r).Nodup

/-- No row of `x`'s id in area `a` has a greater version. -/
def latestIn (ps : List ProfileRow) (a : Area) (x : ProfileRow) : Bool :=
  !ps.any fun y => y.area == a && y.id == x.id && x.version.cmp y.version == .lt

/-- An entry's inventory: its operation names + its uncovered names. -/
def inventory (r : ProfileRow) : List String := r.operations.map (·.name) ++ r.uncovered

/-- P4: no operation name of `r` is `pub`'s. -/
def disjointOps (pub r : ProfileRow) : Bool :=
  r.operations.all fun o => !pub.operations.any (·.name == o.name)

/-- P4: the same inventory, as sets. -/
def sameInventory (pub r : ProfileRow) : Bool :=
  (inventory pub).all (inventory r).contains && (inventory r).all (inventory pub).contains

/-- P4: one measured configuration (artifact, runtime, options). -/
def sameIdentity (pub r : ProfileRow) : Bool :=
  pub.artifact == r.artifact && pub.runtime == r.runtime && pub.options == r.options

/-- P4, subject = the current preview (the latest preview of its id, listing ≥ 1 operation): against
the latest published row of the id, operation names disjoint, the same inventory (as sets) + the
same identity (artifact, runtime, options). -/
def currentOk (ps : List ProfileRow) (r : ProfileRow) : Bool :=
  !(r.area == .preview && !r.operations.isEmpty && latestIn ps .preview r) ||
    ps.all fun pub =>
      !(pub.area == .published && pub.id == r.id && latestIn ps .published pub) ||
        disjointOps pub r && sameInventory pub r && sameIdentity pub r

/-- U10 I3: a row's relational clauses, in order. -/
def rowOk (i : IndexFile) (ps : List ProfileRow) (r : ProfileRow) : Bool :=
  moduleOk r && opCountOk ps r && contractsOk i r && uncoveredOk r && claimsOk r && currentOk ps r

def firstProfile (i : IndexFile) (ps : List ProfileRow) : Nat → List ProfileRow → Option DocError
  | _, [] => none
  | k, r :: rs =>
    if rowOk i ps r then firstProfile i ps (k + 1) rs
    else some ⟨[.key "profiles", .index k], .badValue, some r.toJson⟩

/-- The first relational violation, in key order: notices, profile rows, removed records. -/
def relational (i : IndexFile) : Option DocError :=
  (firstNotice i 0 i.notices).orElse fun _ =>
    (firstProfile i (i.profiles.getD []) 0 (i.profiles.getD [])).orElse fun _ =>
      firstRemoved i 0 [] i.removed

/-! ## Decoding + encoding -/

/-- C6: the index a value denotes, else the walk's first violation (under the schema its `schema`
member selects), else the first relational one. -/
def IndexFile.ofJson (v : Value) : Except DocError IndexFile :=
  match walk "" (indexTyOf v) [] v with
  | some e => .error e
  | none =>
    match relational (indexOfValue v) with
    | some e => .error e
    | none => .ok (indexOfValue v)

/-- C6 `IndexWellFormed` as a check. -/
def IndexFile.wellFormed (i : IndexFile) : Bool :=
  (walk "" (indexTyOf i.toJson) [] i.toJson).isNone && (relational i).isNone

/-- Why `index.json`'s bytes are refused: the text (J3) or the document. -/
inductive IndexError where
  | text (e : DecodeError)
  | doc (e : DocError)
  deriving Repr, BEq

def IndexError.render : IndexError → String
  | .text .malformed => "malformed"
  | .text .tooLarge => "too_large"
  | .text (.duplicateKey (p, k)) => "duplicate_key " ++ pointer (p ++ [.key k])
  | .doc e => e.render

/-- C6: the canonical bytes (J4 text + LF) of a well-formed index; anything else is refused with its
first violation (the walk's, else the first relational one), never clipped. -/
def encodeIndex (i : IndexFile) : Except DocError ByteArray :=
  match walk "" (indexTyOf i.toJson) [] i.toJson with
  | some e => .error e
  | none =>
    match relational i with
    | some e => .error e
    | none => .ok ((print i.toJson).push 0x0A)

/-- The bytes without one final LF (C6's text = canonical JSON + LF): one byte read + one copy
(`ByteArray.data` boxes every byte). -/
def dropFinalLF (b : ByteArray) : ByteArray :=
  if h : 0 < b.size then if b[b.size - 1] = 0x0A then b.extract 0 (b.size - 1) else b else b

/-- C6: the index the bytes denote (one final LF dropped, the rest J's text), else the first
refusal. -/
def decodeIndex (b : ByteArray) : Except IndexError IndexFile :=
  match decode (dropFinalLF b) with
  | .error j => .error (.text j)
  | .ok v =>
    match IndexFile.ofJson v with
    | .ok i => .ok i
    | .error d => .error (.doc d)

end FvdepCore.Index

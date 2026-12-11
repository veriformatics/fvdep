import FvdepAudit.Index.Rules.Spec
import FvdepAudit.Index.Spec
import FvdepCore.Index.Statuses
import FvdepCore.Lifecycle.Feed

/-! `lifecycle-v1.json` schema 1 written apart from the shipped schema data (contract
`docs/contracts/U11-updates.md` A1 + A2 + A4, B1–B3): a feed's layout, its well-formedness (each
node's syntax + the relational clauses: B2, the compat edge, B3), the order of relational refusals,
every field's general JSON type, A2's projection of an index + the transport locator. Shared with
the code (data): the index spec's `statusText`, `areaText`, `withoutFinalLF`; `strComps` (through
`PlainName`). -/

namespace FvdepAudit.Lifecycle.Spec

open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc FvdepCore.Lifecycle FvdepAudit.Doc.Spec
open FvdepCore.Index (Status Area EntryId IndexFile)
open FvdepAudit.Index.Spec (statusText areaText)

/-! ## Layout (A1: members in key order) -/

/-- B1: an id's printed text. -/
def idText : EntryId → String
  | .operation m => toString m
  | .profile p => p

/-- B1: an id's class, as `kind` spells it. -/
def kindText : EntryId → String
  | .operation _ => "operation"
  | .profile _ => "profile"

def optVersionLayout : Option EntryVersion → Value
  | some v => .str (toString v)
  | none => .null

def locatorLayout : Option String → Value
  | some s => .str s
  | none => .null

def compatLayout : Option Compat → Value
  | some c =>
    .obj
      [("status", .str (statusText c.status)), ("theorem", locatorLayout c.locator),
        ("version", .str (toString c.version))]
  | none => .null

def opLayout (o : Op) : Value :=
  .obj
    [("compat", compatLayout o.compat), ("id", .str (toString o.id)),
      ("version", .str (toString o.version))]

def noticeLayout (n : Notice) : Value :=
  .obj
    [("id", .str (idText n.id)), ("reason", .str n.reason),
      ("replacement", optVersionLayout n.replacement), ("version", .str (toString n.version))]

def profileLayout (r : Profile) : Value :=
  .obj [("area", .str (areaText r.area)), ("id", .str r.id), ("version", .str (toString r.version))]

def removedLayout (r : Removed) : Value :=
  .obj
    [("id", .str (idText r.id)), ("kind", .str (kindText r.id)),
      ("last_commit", .str (toString r.lastCommit)), ("toolchain", .str r.toolchain),
      ("version", .str (toString r.version))]

def feedLayout (f : Feed) : Value :=
  .obj
    [("notices", .arr (f.notices.map noticeLayout)),
      ("operations", .arr (f.operations.map opLayout)),
      ("profiles", .arr (f.profiles.map profileLayout)),
      ("removed", .arr (f.removed.map removedLayout)), ("schema", .int 1),
      ("toolchain", .str f.toolchain)]

/-! ## Each node (what the D5 walk judges) -/

/-- B1: an id fits its class — an operation id's spelling within the document bound, a profile id
under U10 P2 (it holds `:`; no operation id does). -/
def IdWF : EntryId → Prop
  | .operation m => SpellingFits (toString m)
  | .profile p => FvdepAudit.Package.Grammar.Spec.PackageIdText p

def NoticeNodeWF (n : Notice) : Prop :=
  IdWF n.id ∧
    SpellingFits (toString n.version) ∧
    TextFits 65536 n.reason ∧ ∀ v, n.replacement = some v → SpellingFits (toString v)

/-- A1: a compat edge's version spelling + its locator (a plain name, U10 P6) when set. -/
def CompatWF (c : Compat) : Prop :=
  SpellingFits (toString c.version) ∧
    ∀ s, c.locator = some s → FvdepAudit.Package.Grammar.Spec.PlainNameText s

def OpWF (o : Op) : Prop :=
  SpellingFits (toString o.id) ∧
    SpellingFits (toString o.version) ∧ ∀ c, o.compat = some c → CompatWF c

def ProfileWF (r : Profile) : Prop :=
  FvdepAudit.Package.Grammar.Spec.PackageIdText r.id ∧ SpellingFits (toString r.version)

def RemovedNodeWF (r : Removed) : Prop :=
  IdWF r.id ∧ SpellingFits (toString r.version) ∧ TextFits 1024 r.toolchain

/-- Operations strictly ascending by (id, version) (C6's order). -/
def OpsAscend : List Op → Prop
  | a :: b :: rest =>
    IdVersionBefore (toString a.id) (toString a.version) (toString b.id) (toString b.version) ∧
      OpsAscend (b :: rest)
  | _ => True

/-- Profile rows strictly ascending by (id, version) (I3's order). -/
def ProfilesAscend : List Profile → Prop
  | a :: b :: rest =>
    IdVersionBefore a.id (toString a.version) b.id (toString b.version) ∧ ProfilesAscend (b :: rest)
  | _ => True

def FeedNodeWF (f : Feed) : Prop :=
  TextFits 1024 f.toolchain ∧
    (∀ n ∈ f.notices, NoticeNodeWF n) ∧
    (∀ o ∈ f.operations, OpWF o) ∧
    OpsAscend f.operations ∧
    (∀ r ∈ f.profiles, ProfileWF r) ∧ ProfilesAscend f.profiles ∧ ∀ r ∈ f.removed, RemovedNodeWF r

/-! ## Relational clauses (A1 + A4: B2, the compat edge, B3) -/

/-- B2: (id, version) listed by a row of its class — an operation, or a profile row of either area,
any version line. -/
def Listed (f : Feed) : EntryId → EntryVersion → Prop
  | .operation m, v => ∃ o ∈ f.operations, o.id = m ∧ o.version = v
  | .profile p, v => ∃ r ∈ f.profiles, r.id = p ∧ r.version = v

/-- B2: listed, or a removed record of the same id (its class included). -/
def Known (f : Feed) (id : EntryId) (v : EntryVersion) : Prop :=
  Listed f id v ∨ ∃ r ∈ f.removed, r.id = id ∧ r.version = v

/-- B2 (V8): the notice names a listed or removed entry of its class; a replacement = another listed
or removed version of the same id. -/
def NoticeRel (f : Feed) (n : Notice) : Prop :=
  Known f n.id n.version ∧ ∀ v, n.replacement = some v → v ≠ n.version ∧ Known f n.id v

/-- A1: a compat edge names a listed operation of the row's id, below the row's version. -/
def OpRel (f : Feed) (o : Op) : Prop :=
  ∀ c,
    o.compat = some c →
      VersionBefore c.version o.version ∧ ∃ x ∈ f.operations, x.id = o.id ∧ x.version = c.version

/-- B3 (V9): a removed record is listed by no row of its class, no earlier record has its (id,
version), and a notice names it. -/
def RemovedRel (f : Feed) (earlier : List Removed) (r : Removed) : Prop :=
  ¬Listed f r.id r.version ∧
    (¬∃ e ∈ earlier, e.id = r.id ∧ e.version = r.version) ∧
    ∃ n ∈ f.notices, n.id = r.id ∧ n.version = r.version

/-- A1 `LifecycleWellFormed`: every node + every relational clause. -/
def LifecycleWF (f : Feed) : Prop :=
  FeedNodeWF f ∧
    (∀ n ∈ f.notices, NoticeRel f n) ∧
    (∀ o ∈ f.operations, OpRel f o) ∧
    (f.removed.map fun r => (r.id, r.version)).Nodup ∧
    ∀ r ∈ f.removed, ¬Listed f r.id r.version ∧ ∃ n ∈ f.notices, n.id = r.id ∧ n.version = r.version

open Classical in
/-- Every failing notice in order (its position + layout). -/
noncomputable def noticeViolations (f : Feed) : Nat → List Notice → List DocError
  | _, [] => []
  | k, n :: ns =>
    (if NoticeRel f n then []
      else [⟨[.key "notices", .index k], .badValue, some (noticeLayout n)⟩]) ++
      noticeViolations f (k + 1) ns

open Classical in
/-- Every failing operation row in order (its position + layout). -/
noncomputable def opViolations (f : Feed) : Nat → List Op → List DocError
  | _, [] => []
  | k, o :: os =>
    (if OpRel f o then [] else [⟨[.key "operations", .index k], .badValue, some (opLayout o)⟩]) ++
      opViolations f (k + 1) os

open Classical in
/-- Every failing removed record in order, judged against the records before it. -/
noncomputable def removedViolations (f : Feed) : Nat → List Removed → List Removed → List DocError
  | _, _, [] => []
  | k, earlier, r :: rs =>
    (if RemovedRel f earlier r then []
      else [⟨[.key "removed", .index k], .badValue, some (removedLayout r)⟩]) ++
      removedViolations f (k + 1) (earlier ++ [r]) rs

/-- A4: the relational refusals in member order: notices, operations, removed records. -/
noncomputable def relationViolations (f : Feed) : List DocError :=
  noticeViolations f 0 f.notices ++ opViolations f 0 f.operations ++
    removedViolations f 0 [] f.removed

/-! ## General types (A1): the kinds each field's `wrong_type` is judged against -/

def noticeKinds (p : List String) : List (List String × List JKind) :=
  [(p, [.obj]), (p ++ ["id"], [.str]), (p ++ ["reason"], [.str]),
    (p ++ ["replacement"], [.null, .str]), (p ++ ["version"], [.str])]

def opKinds (p : List String) : List (List String × List JKind) :=
  [(p, [.obj]), (p ++ ["compat"], [.null, .obj]), (p ++ ["id"], [.str]), (p ++ ["version"], [.str])]

def profileKinds (p : List String) : List (List String × List JKind) :=
  [(p, [.obj]), (p ++ ["area"], [.str]), (p ++ ["id"], [.str]), (p ++ ["version"], [.str])]

/-- B1: a removed record: its discriminator `kind` (a string), then each variant's fields under
`@<kind>` (`id` read by the variant's grammar). -/
def removedKinds (p : List String) : List (List String × List JKind) :=
  [(p, [.obj]), (p ++ ["kind"], [.str]), (p ++ ["@operation", "id"], [.str]),
    (p ++ ["@operation", "last_commit"], [.str]), (p ++ ["@operation", "toolchain"], [.str]),
    (p ++ ["@operation", "version"], [.str]), (p ++ ["@profile", "id"], [.str]),
    (p ++ ["@profile", "last_commit"], [.str]), (p ++ ["@profile", "toolchain"], [.str]),
    (p ++ ["@profile", "version"], [.str])]

/-- A1: the feed root, its discriminator `schema` (an integer), then its members in key order. -/
def lifecycleKinds : List (List String × List JKind) :=
  [([], [.obj]), (["schema"], [.int]), (["notices"], [.arr])] ++ noticeKinds ["notices", "0"] ++
    noticeKinds ["notices", "*"] ++
    [(["operations"], [.arr])] ++
    opKinds ["operations", "0"] ++
    opKinds ["operations", "*"] ++
    [(["profiles"], [.arr])] ++
    profileKinds ["profiles", "0"] ++
    profileKinds ["profiles", "*"] ++
    [(["removed"], [.arr])] ++
    removedKinds ["removed", "0"] ++
    removedKinds ["removed", "*"] ++
    [(["toolchain"], [.str])]

/-! ## A2: the projection of an index -/

/-- A2 written apart: the feed of index `i` under the locator `loc` — the index's toolchain; each
notice (operation class) with its version, reason + replacement; each operation's (id, version) with
its compat edge's version + status + `loc`'s locator for that row; each profile row's (area, id,
version) (none for schema 1); each removed record (operation class) without its digest — every list
in the index's order. -/
def LifecycleS (i : IndexFile) (loc : ModuleId → EntryVersion → Option String) (f : Feed) : Prop :=
  f.toolchain = i.toolchain ∧
    f.notices.length = i.notices.length ∧
    (∀ x ∈ f.notices.zip i.notices,
      x.1 = ⟨.operation x.2.id, x.2.version, x.2.reason, x.2.replacement⟩) ∧
    f.operations.length = i.operations.length ∧
    (∀ x ∈ f.operations.zip i.operations,
      x.1 =
        ⟨x.2.id, x.2.version,
          x.2.compat.map fun c => ⟨c.version, c.status, loc x.2.id x.2.version⟩⟩) ∧
    f.profiles.length = (i.profiles.getD []).length ∧
    (∀ x ∈ f.profiles.zip (i.profiles.getD []), x.1 = ⟨x.2.area, x.2.id, x.2.version⟩) ∧
    f.removed.length = i.removed.length ∧
    ∀ x ∈ f.removed.zip i.removed,
      x.1 = ⟨.operation x.2.id, x.2.version, x.2.lastCommit, x.2.toolchain⟩

/-- A2 written apart: the transport locator of (m, v) under the statuses `rs` — the first status
row whose entry has (m, v)'s id + version texts: the compat theorem C5 counts there (`counted`),
when plain (U10 P6), printed as its string components joined by `.`. -/
def LocatorS (rs : List (FvdepCore.Index.Registry.Entry × FvdepCore.Index.Statuses.EntryStatus))
    (m : ModuleId) (v : EntryVersion) (s : String) : Prop :=
  ∃ pre x post,
    rs = pre ++ x :: post ∧
      (∀ y ∈ pre, ¬(y.1.id = toString m ∧ y.1.version = toString v)) ∧
      x.1.id = toString m ∧
      x.1.version = toString v ∧
      ∃ t cs,
        x.2.counted = some t ∧
          FvdepAudit.Index.Rules.Spec.PlainName t ∧
          FvdepAudit.Package.Grammar.Spec.compsS t = some cs ∧ s = ".".intercalate cs

end FvdepAudit.Lifecycle.Spec

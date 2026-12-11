import FvdepAudit.Doc.Spec
import FvdepCore.Index.Doc

/-! `index.json` schemas 1 + 2 written apart from the shipped schema data (contracts
`docs/contracts/U4-library.md` C6 + C8, `U10-profiles.md` I3 + I4, `U11-updates.md` B1–B4): an
index record's layout (schema 1 without `profiles`, operation ids alone; schema 2 with, a notice's
or removed record's id of either class), its well-formedness (each node's syntax + the relational
clauses: C3 V8 + V9 per id class, U10 I3's per profile row), the order of relational refusals, and
every field's general JSON type. Shared with the code (data): `capitalized` (R3's `<Eco>`), `vPart`,
`join`. -/

namespace FvdepAudit.Index.Spec

open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc FvdepCore.Index FvdepAudit.Doc.Spec

/-! ## Layout (C6: members in key order) -/

def statusText : Status → String
  | .proven => "proven"
  | .«open» => "open"
  | .trusts => "trusts"

def namesLayout (xs : List String) : Value := .arr (xs.map .str)

def obligationLayout (o : Obligation) : Value :=
  .obj
    [("axioms", namesLayout o.axioms), ("name", .str o.name),
      ("status", .str (statusText o.status))]

def compatLayout : Option Compat → Value
  | some c =>
    .obj
      [("axioms", namesLayout c.axioms), ("status", .str (statusText c.status)),
        ("version", .str (toString c.version))]
  | none => .null

def operationLayout (o : Operation) : Value :=
  .obj
    [("compat", compatLayout o.compat), ("digest", .str o.digest), ("id", .str (toString o.id)),
      ("obligations", .arr (o.obligations.map obligationLayout)),
      ("version", .str (toString o.version))]

def replacementLayout : Option EntryVersion → Value
  | some v => .str (toString v)
  | none => .null

/-- U11 B1: an id's printed text. -/
def idText : EntryId → String
  | .operation m => toString m
  | .profile p => p

/-- B1: an id's class, as `kind` spells it. -/
def kindText : EntryId → String
  | .operation _ => "operation"
  | .profile _ => "profile"

def noticeLayout (n : Notice) : Value :=
  .obj
    [("id", .str (idText n.id)), ("reason", .str n.reason),
      ("replacement", replacementLayout n.replacement), ("version", .str (toString n.version))]

def removedLayout (r : Removed) : Value :=
  .obj
    [("digest", .str r.digest), ("id", .str (idText r.id)), ("kind", .str (kindText r.id)),
      ("last_commit", .str (toString r.lastCommit)), ("toolchain", .str r.toolchain),
      ("version", .str (toString r.version))]

def areaText : Area → String
  | .published => "published"
  | .preview => "preview"

def claimLayout (c : ClaimStatus) : Value :=
  .obj
    [("axioms", namesLayout c.axioms), ("claim", .str c.claim),
      ("status", .str (statusText c.status))]

def devLayout (d : DevRow) : Value :=
  .obj [("name", .str d.name), ("says", .str d.says), ("witness", claimLayout d.witness)]

/-- A contract's text `<id>@<version>` (U2 I4's reference printing). -/
def contractSpelling (c : ModuleId × EntryVersion) : String :=
  toString (ModuleRef.mk c.1 (some c.2))

def opRowLayout (o : OpRow) : Value :=
  .obj
    [("adapters",
        .obj [("input", .str o.input), ("output", .str o.output), ("says", .str o.adapterSays)]),
      ("api", .str o.api), ("contract", .str (contractSpelling o.contract)),
      ("deviations", .arr (o.deviations.map devLayout)),
      ("domain", .obj [("name", .str o.domain), ("says", .str o.domainSays)]),
      ("exact", claimLayout o.exact),
      ("model", .obj [("name", .str o.model), ("says", .str o.modelSays)]), ("name", .str o.name)]

def profileRowLayout (r : ProfileRow) : Value :=
  .obj
    [("area", .str (areaText r.area)), ("artifact", .str r.artifact), ("digest", .str r.digest),
      ("id", .str r.id), ("module", .str r.module), ("notes", namesLayout r.notes),
      ("operations", .arr (r.operations.map opRowLayout)), ("options", namesLayout r.options),
      ("runtime", .str r.runtime), ("uncovered", namesLayout r.uncovered),
      ("version", .str (toString r.version))]

def indexLayout (i : IndexFile) : Value :=
  match i.profiles with
  | none =>
    .obj
      [("notices", .arr (i.notices.map noticeLayout)),
        ("operations", .arr (i.operations.map operationLayout)),
        ("removed", .arr (i.removed.map removedLayout)), ("schema", .int 1),
        ("toolchain", .str i.toolchain)]
  | some ps =>
    .obj
      [("notices", .arr (i.notices.map noticeLayout)),
        ("operations", .arr (i.operations.map operationLayout)),
        ("profiles", .arr (ps.map profileRowLayout)),
        ("removed", .arr (i.removed.map removedLayout)), ("schema", .int 2),
        ("toolchain", .str i.toolchain)]

/-! ## Each node (what the D5 walk judges) -/

/-- A status + its axioms: names of 1–1,024 bytes without a control character, strictly ascending,
consistent with the status. -/
def AxiomsWF (s : Status) (axs : List String) : Prop :=
  (∀ a ∈ axs, TextFits 1024 a) ∧ Ascends axs ∧ StatusAxioms (statusText s) axs

def ObligationWF (o : Obligation) : Prop := TextFits 1024 o.name ∧ AxiomsWF o.status o.axioms

def CompatWF (c : Compat) : Prop := AxiomsWF c.status c.axioms ∧ SpellingFits (toString c.version)

def OperationWF (o : Operation) : Prop :=
  SpellingFits (toString o.id) ∧
    SpellingFits (toString o.version) ∧
    DigestText o.digest ∧
    (∀ b ∈ o.obligations, ObligationWF b) ∧
    (o.obligations.map (·.name)).Nodup ∧ ∀ c, o.compat = some c → CompatWF c

/-- Operations strictly ascending by (id, version): each before the next. -/
def OpsAscend : List Operation → Prop
  | a :: b :: rest =>
    IdVersionBefore (toString a.id) (toString a.version) (toString b.id) (toString b.version) ∧
      OpsAscend (b :: rest)
  | _ => True

/-- U11 B1: an id fits its class — an operation id's spelling within the document bound, a profile
id under U10 P2 (it holds `:`; no operation id does). -/
def IdWF : EntryId → Prop
  | .operation m => SpellingFits (toString m)
  | .profile p => FvdepAudit.Package.Grammar.Spec.PackageIdText p

/-- C6 (schema 1): an operation id. -/
def OpId (id : EntryId) : Prop := ∃ m, id = .operation m

def NoticeNodeWF (n : Notice) : Prop :=
  IdWF n.id ∧
    SpellingFits (toString n.version) ∧
    TextFits 65536 n.reason ∧ ∀ v, n.replacement = some v → SpellingFits (toString v)

def RemovedNodeWF (r : Removed) : Prop :=
  IdWF r.id ∧ SpellingFits (toString r.version) ∧ DigestText r.digest ∧ TextFits 1024 r.toolchain

open FvdepAudit.Package.Grammar.Spec in
/-- U10 I3: a claim status: a plain claim name + C6's axioms rule. -/
def ClaimWF (c : ClaimStatus) : Prop := PlainNameText c.claim ∧ AxiomsWF c.status c.axioms

open FvdepAudit.Package.Grammar.Spec in
def DevWF (d : DevRow) : Prop := DevNameText d.name ∧ TextFits 1024 d.says ∧ ClaimWF d.witness

open FvdepAudit.Package.Grammar.Spec in
/-- U10 I3: an operation row: P5's name + ≤ 31 deviations with unique names, P6's plain names, P10's
texts, the contract's spelling within the document bound. -/
def OpRowWF (o : OpRow) : Prop :=
  OpNameText o.name ∧
    TextFits 1024 o.api ∧
    SpellingFits (contractSpelling o.contract) ∧
    PlainNameText o.model ∧
    TextFits 1024 o.modelSays ∧
    PlainNameText o.domain ∧
    TextFits 1024 o.domainSays ∧
    PlainNameText o.input ∧
    PlainNameText o.output ∧
    TextFits 1024 o.adapterSays ∧
    ClaimWF o.exact ∧
    (∀ d ∈ o.deviations, DevWF d) ∧ o.deviations.length ≤ 31 ∧ (o.deviations.map (·.name)).Nodup

open FvdepAudit.Package.Grammar.Spec in
/-- U10 I3: a profile row's nodes: P2, R3's form, P5's counts + uniqueness, P10's texts. -/
def ProfileRowWF (r : ProfileRow) : Prop :=
  ArtifactText r.artifact ∧
    DigestText r.digest ∧
    PackageIdText r.id ∧
    ProfileModuleText r.module ∧
    (∀ n ∈ r.notes, TextFits 1024 n) ∧
    r.notes.length ≤ 16 ∧
    (∀ o ∈ r.operations, OpRowWF o) ∧
    r.operations.length ≤ 64 ∧
    (r.operations.map (·.name)).Nodup ∧
    (∀ o ∈ r.options, OptionText o ∧ ∀ c ∈ o.toList, ¬Control c) ∧
    r.options.length ≤ 32 ∧
    (r.options.map optKey).Nodup ∧
    Ascends r.options ∧
    RuntimeText r.runtime ∧
    (∀ u ∈ r.uncovered, TextFits 256 u) ∧
    r.uncovered.length ≤ 1024 ∧ r.uncovered.Nodup ∧ SpellingFits (toString r.version)

/-- Profile rows strictly ascending by (id, version) (P3: one entry per (id, version)). -/
def RowsAscend : List ProfileRow → Prop
  | a :: b :: rest =>
    IdVersionBefore a.id (toString a.version) b.id (toString b.version) ∧ RowsAscend (b :: rest)
  | _ => True

def IndexNodeWF (i : IndexFile) : Prop :=
  TextFits 1024 i.toolchain ∧
    (∀ o ∈ i.operations, OperationWF o) ∧
    OpsAscend i.operations ∧
    (∀ n ∈ i.notices, NoticeNodeWF n) ∧
    (∀ r ∈ i.removed, RemovedNodeWF r) ∧
    (∀ ps, i.profiles = some ps → (∀ r ∈ ps, ProfileRowWF r) ∧ RowsAscend ps) ∧
    (i.profiles = none → (∀ n ∈ i.notices, OpId n.id) ∧ ∀ r ∈ i.removed, OpId r.id)

/-! ## Relational clauses (C3 V8 + V9 over the document) -/

/-- U11 B2: (id, version) listed by a row of its class — an operation, or a profile row of either
area (schema 1 lists none). -/
def Listed (i : IndexFile) : EntryId → EntryVersion → Prop
  | .operation m, v => ∃ o ∈ i.operations, o.id = m ∧ o.version = v
  | .profile p, v => ∃ r ∈ i.profiles.getD [], r.id = p ∧ r.version = v

/-- B2: listed, or a removed record of the same id (its class included). -/
def Known (i : IndexFile) (id : EntryId) (v : EntryVersion) : Prop :=
  Listed i id v ∨ ∃ r ∈ i.removed, r.id = id ∧ r.version = v

/-- V8 (B2): the notice names a listed or removed entry of its class; a replacement = another
listed or removed version of the same id. -/
def NoticeRel (i : IndexFile) (n : Notice) : Prop :=
  Known i n.id n.version ∧ ∀ v, n.replacement = some v → v ≠ n.version ∧ Known i n.id v

/-- V9 (B3): a removed record is listed by no row of its class, no earlier record has its (id,
version), and a notice names it. -/
def RemovedRel (i : IndexFile) (earlier : List Removed) (r : Removed) : Prop :=
  ¬Listed i r.id r.version ∧
    (¬∃ e ∈ earlier, e.id = r.id ∧ e.version = r.version) ∧
    ∃ n ∈ i.notices, n.id = r.id ∧ n.version = r.version

/-! ## U10 I3: a profile row's relational clauses -/

/-- R3: the library an area's entry modules sit in. -/
def libChars : Area → List Char
  | .published => ['F', 'v', 'd', 'e', 'p']
  | .preview => ['F', 'v', 'd', 'e', 'p', 'P', 'r', 'e', 'v', 'i', 'e', 'w']

/-- P2: an id's ecosystem (the characters before its first `:`). -/
def ecoText (id : String) : List Char := id.toList.takeWhile (· ≠ ':')

/-- R3: the module = the area's library, two components, the id's ecosystem capitalized, any
components, the version's `V<x>_<y>_<z>`. -/
def ModuleRel (r : ProfileRow) : Prop :=
  ∃ (x y : List Char) (mid : List (List Char)),
    '.' ∉ x ∧
      '.' ∉ y ∧
      (∀ m ∈ mid, '.' ∉ m) ∧
      r.module.toList =
        join '.'
          ([libChars r.area, x, y, FvdepCore.Package.Grammar.capitalized (ecoText r.id)] ++ mid ++
            [vPart r.version])

/-- P5: a published entry lists ≥ 1 operation; an empty preview has an earlier preview version
of its id. -/
def CountRel (ps : List ProfileRow) (r : ProfileRow) : Prop :=
  r.operations ≠ [] ∨
    r.area = .preview ∧
      ∃ x ∈ ps, x.area = .preview ∧ x.id = r.id ∧ VersionBefore x.version r.version

/-- P5: each operation's contract = an operation (id, version) of the index. -/
def ContractsRel (i : IndexFile) (r : ProfileRow) : Prop :=
  ∀ o ∈ r.operations, ∃ x ∈ i.operations, x.id = o.contract.1 ∧ x.version = o.contract.2

/-- P5: no uncovered name is an operation's. -/
def UncoveredRel (r : ProfileRow) : Prop := ∀ u ∈ r.uncovered, ∀ o ∈ r.operations, o.name ≠ u

/-- P6: each claim (an operation's exact relation, its deviations' witnesses) named once. -/
def ClaimsRel (r : ProfileRow) : Prop :=
  (r.operations.flatMap fun o => o.exact.claim :: o.deviations.map (·.witness.claim)).Nodup

/-- P4: no row of `x`'s id in area `a` has a greater version. -/
def LatestIn (ps : List ProfileRow) (a : Area) (x : ProfileRow) : Prop :=
  ∀ y ∈ ps, y.area = a → y.id = x.id → ¬VersionBefore x.version y.version

/-- P4: the current preview (the latest preview of its id, listing ≥ 1 operation) against the latest
published row of its id: operation names disjoint, the same inventory (operation names ∪
`uncovered`), the same artifact, runtime + options. -/
def CurrentRel (ps : List ProfileRow) (r : ProfileRow) : Prop :=
  r.area = .preview →
    r.operations ≠ [] →
    LatestIn ps .preview r →
    ∀ pub ∈ ps,
      pub.area = .published →
        pub.id = r.id →
        LatestIn ps .published pub →
        (∀ o ∈ r.operations, ∀ q ∈ pub.operations, q.name ≠ o.name) ∧
          (∀ n,
            n ∈ pub.operations.map (·.name) ++ pub.uncovered ↔
              n ∈ r.operations.map (·.name) ++ r.uncovered) ∧
          pub.artifact = r.artifact ∧ pub.runtime = r.runtime ∧ pub.options = r.options

/-- U10 I3: a profile row's relational clauses (`ps` = every row of the index). -/
def RowRel (i : IndexFile) (ps : List ProfileRow) (r : ProfileRow) : Prop :=
  ModuleRel r ∧ CountRel ps r ∧ ContractsRel i r ∧ UncoveredRel r ∧ ClaimsRel r ∧ CurrentRel ps r

/-- C6 `IndexWellFormed` (+ U10 I3, U11 B2 + B3): every node + every relational clause. -/
def IndexWF (i : IndexFile) : Prop :=
  IndexNodeWF i ∧
    (∀ n ∈ i.notices, NoticeRel i n) ∧
    (∀ ps, i.profiles = some ps → ∀ r ∈ ps, RowRel i ps r) ∧
    ((i.removed.map fun r => (r.id, r.version)).Nodup ∧
      ∀ r ∈ i.removed,
        ¬Listed i r.id r.version ∧ ∃ n ∈ i.notices, n.id = r.id ∧ n.version = r.version)

open Classical in
/-- Every failing notice in order (its position + layout). -/
noncomputable def noticeViolations (i : IndexFile) : Nat → List Notice → List DocError
  | _, [] => []
  | k, n :: ns =>
    (if NoticeRel i n then []
      else [⟨[.key "notices", .index k], .badValue, some (noticeLayout n)⟩]) ++
      noticeViolations i (k + 1) ns

open Classical in
/-- Every failing removed record in order, judged against the records before it. -/
noncomputable def removedViolations (i : IndexFile) :
    Nat → List Removed → List Removed → List DocError
  | _, _, [] => []
  | k, earlier, r :: rs =>
    (if RemovedRel i earlier r then []
      else [⟨[.key "removed", .index k], .badValue, some (removedLayout r)⟩]) ++
      removedViolations i (k + 1) (earlier ++ [r]) rs

open Classical in
/-- Every failing profile row in order (its position + layout). -/
noncomputable def profileViolations (i : IndexFile) (ps : List ProfileRow) :
    Nat → List ProfileRow → List DocError
  | _, [] => []
  | k, r :: rs =>
    (if RowRel i ps r then []
      else [⟨[.key "profiles", .index k], .badValue, some (profileRowLayout r)⟩]) ++
      profileViolations i ps (k + 1) rs

/-- The relational refusals in key order: notices, profile rows, removed records. -/
noncomputable def relationViolations (i : IndexFile) : List DocError :=
  noticeViolations i 0 i.notices ++
    profileViolations i (i.profiles.getD []) 0 (i.profiles.getD []) ++
    removedViolations i 0 [] i.removed

/-! ## General types (C6 + interface §6): the kinds each field's `wrong_type` is judged against -/

def namesKinds (p : List String) : List (List String × List JKind) :=
  [(p, [.arr]), (p ++ ["0"], [.str]), (p ++ ["*"], [.str])]

def obligationKinds (p : List String) : List (List String × List JKind) :=
  (p, [.obj]) ::
    (p ++ ["status"], [.str]) ::
    ["open", "proven", "trusts"].flatMap fun v =>
      namesKinds (p ++ ["@" ++ v, "axioms"]) ++ [(p ++ ["@" ++ v, "name"], [.str])]

def operationKinds (p : List String) : List (List String × List JKind) :=
  [(p, [.obj]), (p ++ ["compat"], [.null, .obj]), (p ++ ["digest"], [.str]), (p ++ ["id"], [.str]),
      (p ++ ["obligations"], [.arr])] ++
    obligationKinds (p ++ ["obligations", "0"]) ++
    obligationKinds (p ++ ["obligations", "*"]) ++
    [(p ++ ["version"], [.str])]

def noticeKinds (p : List String) : List (List String × List JKind) :=
  [(p, [.obj]), (p ++ ["id"], [.str]), (p ++ ["reason"], [.str]),
    (p ++ ["replacement"], [.null, .str]), (p ++ ["version"], [.str])]

def removedKinds (p : List String) : List (List String × List JKind) :=
  [(p, [.obj]), (p ++ ["digest"], [.str]), (p ++ ["id"], [.str]), (p ++ ["kind"], [.str]),
    (p ++ ["last_commit"], [.str]), (p ++ ["toolchain"], [.str]), (p ++ ["version"], [.str])]

/-- U11 B1 + B4: schema 2's removed record — its discriminator `kind` (a string), then each
variant's fields under `@<kind>` (`id` read by the variant's grammar). -/
def removedKinds2 (p : List String) : List (List String × List JKind) :=
  (p, [.obj]) ::
    (p ++ ["kind"], [.str]) ::
    ["operation", "profile"].flatMap fun k =>
      [(p ++ ["@" ++ k, "digest"], [.str]), (p ++ ["@" ++ k, "id"], [.str]),
        (p ++ ["@" ++ k, "last_commit"], [.str]), (p ++ ["@" ++ k, "toolchain"], [.str]),
        (p ++ ["@" ++ k, "version"], [.str])]

/-- C6: the index root, its discriminator `schema` (an integer), then its members in key order. -/
def indexKinds : List (List String × List JKind) :=
  [([], [.obj]), (["schema"], [.int]), (["notices"], [.arr])] ++ noticeKinds ["notices", "0"] ++
    noticeKinds ["notices", "*"] ++
    [(["operations"], [.arr])] ++
    operationKinds ["operations", "0"] ++
    operationKinds ["operations", "*"] ++
    [(["removed"], [.arr])] ++
    removedKinds ["removed", "0"] ++
    removedKinds ["removed", "*"] ++
    [(["toolchain"], [.str])]

/-! ## U10 I3: schema 2's general types -/

def claimKinds (p : List String) : List (List String × List JKind) :=
  (p, [.obj]) ::
    (p ++ ["status"], [.str]) ::
    ["open", "proven", "trusts"].flatMap fun v =>
      namesKinds (p ++ ["@" ++ v, "axioms"]) ++ [(p ++ ["@" ++ v, "claim"], [.str])]

def devKinds (p : List String) : List (List String × List JKind) :=
  [(p, [.obj]), (p ++ ["name"], [.str]), (p ++ ["says"], [.str])] ++ claimKinds (p ++ ["witness"])

def namedKinds (p : List String) : List (List String × List JKind) :=
  [(p, [.obj]), (p ++ ["name"], [.str]), (p ++ ["says"], [.str])]

def opRowKinds (p : List String) : List (List String × List JKind) :=
  [(p, [.obj]), (p ++ ["adapters"], [.obj]), (p ++ ["adapters", "input"], [.str]),
      (p ++ ["adapters", "output"], [.str]), (p ++ ["adapters", "says"], [.str]),
      (p ++ ["api"], [.str]), (p ++ ["contract"], [.str]), (p ++ ["deviations"], [.arr])] ++
    devKinds (p ++ ["deviations", "0"]) ++
    devKinds (p ++ ["deviations", "*"]) ++
    namedKinds (p ++ ["domain"]) ++
    claimKinds (p ++ ["exact"]) ++
    namedKinds (p ++ ["model"]) ++
    [(p ++ ["name"], [.str])]

def profileRowKinds (p : List String) : List (List String × List JKind) :=
  [(p, [.obj]), (p ++ ["area"], [.str]), (p ++ ["artifact"], [.str]), (p ++ ["digest"], [.str]),
      (p ++ ["id"], [.str]), (p ++ ["module"], [.str])] ++
    namesKinds (p ++ ["notes"]) ++
    [(p ++ ["operations"], [.arr])] ++
    opRowKinds (p ++ ["operations", "0"]) ++
    opRowKinds (p ++ ["operations", "*"]) ++
    namesKinds (p ++ ["options"]) ++
    [(p ++ ["runtime"], [.str])] ++
    namesKinds (p ++ ["uncovered"]) ++
    [(p ++ ["version"], [.str])]

/-- U10 I3: the schema-2 root, its discriminator `schema`, then its members in key order. -/
def indexKinds2 : List (List String × List JKind) :=
  [([], [.obj]), (["schema"], [.int]), (["notices"], [.arr])] ++ noticeKinds ["notices", "0"] ++
    noticeKinds ["notices", "*"] ++
    [(["operations"], [.arr])] ++
    operationKinds ["operations", "0"] ++
    operationKinds ["operations", "*"] ++
    [(["profiles"], [.arr])] ++
    profileRowKinds ["profiles", "0"] ++
    profileRowKinds ["profiles", "*"] ++
    [(["removed"], [.arr])] ++
    removedKinds2 ["removed", "0"] ++
    removedKinds2 ["removed", "*"] ++
    [(["toolchain"], [.str])]

/-! ## Bytes (C6: canonical JSON + LF) -/

/-- The bytes with one final LF removed, read as a byte list. -/
def withoutFinalLF (b : ByteArray) : ByteArray :=
  if b.data.toList.getLast? = some 0x0A then ⟨b.data.toList.dropLast.toArray⟩ else b

/-- U10 I4's selector, written apart: a root object whose `schema` member (the first of that key, as
`List.lookup` reads it) is the integer 2 = schema 2; any other value = schema 1's discriminator. -/
def SchemaTwo : Value → Prop
  | .obj ms => ms.lookup "schema" = some (.int 2)
  | _ => False

end FvdepAudit.Index.Spec

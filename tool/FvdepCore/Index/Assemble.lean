import FvdepCore.Hash.Frame
import FvdepCore.Index.Statuses

/-! `index.json`'s value, schema 2 (contracts `docs/contracts/U4-library.md` C6,
`docs/contracts/U10-profiles.md` I1–I3) from a validated registry: the registry strings, each
entry's statuses + digest (C4 + I1: `h` over the H3 `fvdep/entry/1` frame of its closure files;
IO = SHA-256 hex), operations + profile rows in (id, version) order, notices + removed records in
registry order, the trimmed `lean-toolchain` text; C9's warnings beside it (operations in `modules`
order, then the published profiles + the previews in registry order). C8 `AssembleExact` states it
against the layout written apart (`FvdepAudit.Index.Assemble`). -/

namespace FvdepCore.Index.Assemble

open Lean FvdepCore.Json FvdepCore.Ids FvdepCore.Index.Registry FvdepCore.Index.Rules
open FvdepCore.Index.Statuses FvdepCore.Package.Grammar

/-- C4: the bytes an entry's digest hashes (H3 `fvdep/entry/1` over its closure's files). -/
def entryFrame (F : Facts) (M : Name) : ByteArray :=
  FvdepCore.Hash.frame FvdepCore.Hash.Tag.entry.spelling (closureFiles F M)

/-- C6: an obligation's `name` = its constant's last component (V4: `S.<name>`). -/
def lastName : Name → String
  | .str _ s => s
  | n => toString n

def namesValue (xs : List String) : Value := .arr (xs.map .str)

def obligationValue (x : Name × FvdepCore.Index.Status × List String) : Value :=
  .obj [("axioms", namesValue x.2.2), ("name", .str (lastName x.1)), ("status", .str x.2.1.text)]

def compatValue : Option (String × FvdepCore.Index.Status × List String) → Value
  | some x =>
    .obj [("axioms", namesValue x.2.2), ("status", .str x.2.1.text), ("version", .str x.1)]
  | none => .null

def operationValue (h : ByteArray → String) (F : Facts) (x : Entry × EntryStatus) : Value :=
  .obj
    [("compat", compatValue x.2.compat), ("digest", .str (h (entryFrame F x.1.module))),
      ("id", .str x.1.id), ("obligations", .arr (x.2.obligations.map obligationValue)),
      ("version", .str x.1.version)]

def noticeValue (n : Registry.Notice) : Value :=
  .obj
    [("id", .str n.id), ("reason", .str n.reason),
      ("replacement",
        match n.replacement with
        | some r => .str r
        | none => .null),
      ("version", .str n.version)]

def kindText : Registry.Kind → String
  | .operation => "operation"
  | .profile => "profile"

def removedValue (r : Registry.Removed) : Value :=
  .obj
    [("digest", .str r.digest), ("id", .str r.id), ("kind", .str (kindText r.kind)),
      ("last_commit", .str r.lastCommit), ("toolchain", .str r.toolchain),
      ("version", .str r.version)]

/-- C6: the `lean-toolchain` text without its leading + trailing whitespace
(`Char.isWhitespace`). -/
def trimText (s : String) : String :=
  String.ofList ((s.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

/-- An entry's place in C6's order: its id, then its version (an unparseable version keys as
`0.0.0`; `validate` excludes it). -/
def opKey (e : Entry) : String × EntryVersion :=
  (e.id, (EntryVersion.parse e.version).getD ⟨0, 0, 0⟩)

/-- The keys' order: the id's string order (code point = UTF-8 byte order), then the version
numerically — total on every input, so the sort's order laws hold everywhere. -/
def keyLe (a b : String × EntryVersion) : Bool :=
  decide (a.1 < b.1) || (a.1 == b.1 && a.2.cmp b.2 != .gt)

/-- The entries in C6's operation order. -/
def sortOps (rs : List (Entry × EntryStatus)) : List (Entry × EntryStatus) :=
  rs.mergeSort fun a b => keyLe (opKey a.1) (opKey b.1)

/-! ## U10 I1 + I3: profile rows -/

/-- I3: a claim's status (C6's obligation fields, `claim` = the constant's name). -/
def claimValue (x : Name × FvdepCore.Index.Status × List String) : Value :=
  .obj [("axioms", namesValue x.2.2), ("claim", .str (nameText x.1)), ("status", .str x.2.1.text)]

def devValue (x : ProfileDev × (Name × FvdepCore.Index.Status × List String)) : Value :=
  .obj [("name", .str x.1.name), ("says", .str x.1.says), ("witness", claimValue x.2)]

/-- A named function + its text (`model`, `domain`). -/
def namedValue (n : Name) (says : String) : Value :=
  .obj [("name", .str (nameText n)), ("says", .str says)]

/-- I3: an operation (record order) with its claims' statuses in statement order (the exact claim
first, then the deviations' witnesses). -/
def opValue (x : ProfileOp × List (Name × FvdepCore.Index.Status × List String)) : Value :=
  .obj
    [("adapters",
        .obj
          [("input", .str (nameText x.1.input)), ("output", .str (nameText x.1.output)),
            ("says", .str x.1.adapterSays)]),
      ("api", .str x.1.api), ("contract", .str x.1.contract),
      ("deviations", .arr ((x.1.deviations.zip x.2.tail).map devValue)),
      ("domain", namedValue x.1.domain x.1.domainSays),
      ("exact", (x.2.head?.map claimValue).getD .null),
      ("model", namedValue x.1.model x.1.modelSays), ("name", .str x.1.name)]

/-- I1: the bytes a profile entry's digest hashes (H3 `fvdep/entry/1` over its closure's files,
`Fvdep` + `FvdepPreview` modules: P9 keeps a published entry's closure inside `Fvdep`). -/
def profileFrame (F : Facts) (M : Name) : ByteArray :=
  FvdepCore.Hash.frame FvdepCore.Hash.Tag.entry.spelling (closureFilesIn F profileLibs M)

/-- I3: an area's text (`pre` = the preview area). -/
def areaText (pre : Bool) : String := if pre then "preview" else "published"

/-- I3: a profile row from its registry strings, area, statuses + digest. -/
def profileValue (h : ByteArray → String) (F : Facts) (x : ProfileEntry × Bool × ProfileStatus) :
    Value :=
  .obj
    [("area", .str (areaText x.2.1)), ("artifact", .str x.1.artifact),
      ("digest", .str (h (profileFrame F x.1.module))), ("id", .str x.1.id),
      ("module", .str (nameText x.1.module)), ("notes", namesValue x.1.notes),
      ("operations", .arr ((x.1.operations.zip x.2.2.ops).map opValue)),
      ("options", namesValue x.1.options), ("runtime", .str x.1.runtime),
      ("uncovered", namesValue x.1.uncovered), ("version", .str x.1.version)]

/-- A profile entry's place in I3's order: its id, then its version. -/
def profileKey (e : ProfileEntry) : String × EntryVersion :=
  (e.id, (EntryVersion.parse e.version).getD ⟨0, 0, 0⟩)

/-- The profile entries in I3's order (P3: one entry per (id, version) across both areas). -/
def sortProfiles (ps : List (ProfileEntry × Bool × ProfileStatus)) :
    List (ProfileEntry × Bool × ProfileStatus) :=
  ps.mergeSort fun a b => keyLe (profileKey a.1) (profileKey b.1)

/-- I3's value: notices, operations (sorted), profiles (sorted), removed records, schema 2, the
toolchain. -/
def indexValue (toolchain : String) (h : ByteArray → String) (F : Facts) (l : Lists)
    (rs : List (Entry × EntryStatus)) (ps : List (ProfileEntry × Bool × ProfileStatus)) : Value :=
  .obj
    [("notices", .arr (l.notices.map noticeValue)),
      ("operations", .arr ((sortOps rs).map (operationValue h F))),
      ("profiles", .arr ((sortProfiles ps).map (profileValue h F))),
      ("removed", .arr (l.removed.map removedValue)), ("schema", .int 2),
      ("toolchain", .str (trimText toolchain))]

/-- The index value + C9's warnings (operations in `modules` order, then the profiles: published,
then previews, registry order), from the raw `lean-toolchain` text; a theorem without an observed
axiom list refuses as load (`statuses`, then `profileStatuses`). -/
def assemble (F : Facts) (ax : List (Name × List Name)) (l : Lists) (toolchain : String)
    (h : ByteArray → String) : Except Found (Value × List Warning) :=
  match statuses F ax l, profileStatuses F ax l with
  | .ok rs, .ok ps =>
    .ok (indexValue toolchain h F l rs ps, rs.flatMap (·.2.warnings) ++ ps.flatMap (·.2.2.warnings))
  | .error f, _ => .error f
  | _, .error f => .error f

end FvdepCore.Index.Assemble

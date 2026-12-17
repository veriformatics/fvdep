import FvdepAudit.Json.Spec
import FvdepAudit.Package.Grammar.Spec
import FvdepAudit.Scan.Layout.Spec
import FvdepCore.Scan.Lake

/-! F5's relation (`docs/contracts/U12-scan.md` V1–V4, J1, L1, L7, B3), written from the contract
apart from the shipped reader (`FvdepCore.Scan.Lake`): J's value (`Json.Spec.Outcome`), its layout
(V1, V2), V3's names as a grammar over the characters, B3's count + V3's uniqueness, V4's
occurrences (no graph). The shipped record type `Entry` = shared data. -/

namespace FvdepAudit.Scan.Lake.Spec

open FvdepCore.Scan FvdepAudit.Scan.Layout.Spec
open FvdepCore.Scan.Lake (Entry)
open FvdepCore.Json (Value)

/-! ## V3 names -/

/-- V3: an ASCII identifier's first character: a letter or `_`. -/
def IdStartS (c : Char) : Prop := 'A' ≤ c ∧ c ≤ 'Z' ∨ 'a' ≤ c ∧ c ≤ 'z' ∨ c = '_'

/-- V3: an ASCII identifier's later character: a first character, a digit, `'`, `!` or `?`. -/
def IdRestS (c : Char) : Prop := IdStartS c ∨ '0' ≤ c ∧ c ≤ '9' ∨ c = '\'' ∨ c = '!' ∨ c = '?'

/-- V3: a Unicode `Cc` character (U+0000–U+001F, U+007F–U+009F). -/
def CcS (c : Char) : Prop := c.toNat < 0x20 ∨ 0x7f ≤ c.toNat ∧ c.toNat ≤ 0x9f

/-- V3: one component's spelling (its characters) + the component — an ASCII identifier, or
`«…»` around a nonempty text without `»` or a `Cc` character (the component = that text). -/
inductive SpellS : List Char → String → Prop
  |
  ident {c : Char} {cs : List Char} :
    IdStartS c → (∀ d ∈ cs, IdRestS d) → SpellS (c :: cs) (String.ofList (c :: cs))
  |
  quoted {cs : List Char} :
    cs ≠ [] → (∀ d ∈ cs, d ≠ '»' ∧ ¬CcS d) → SpellS ('«' :: cs ++ ['»']) (String.ofList cs)

/-- V3: a name's characters + its components — one spelling, or a spelling, `.`, then a name. -/
inductive NamesS : List Char → List String → Prop
  | one {sp : List Char} {x : String} : SpellS sp x → NamesS sp [x]
  |
  cons {sp cs : List Char} {x : String} {xs : List String} :
    SpellS sp x → NamesS cs xs → NamesS (sp ++ '.' :: cs) (x :: xs)

/-- V3: a name text's components. -/
def NameS (s : String) (xs : List String) : Prop := NamesS s.toList xs

/-! ## Layout (V1, V2) -/

/-- V3: a J string holding a name. -/
def IsName (v : Value) : Prop := ∃ s xs, v = .str s ∧ NameS s xs

/-- V2: a git revision = 40 lowercase hex digits. -/
def RevS (s : String) : Prop :=
  s.toList.length = 40 ∧ ∀ c ∈ s.toList, FvdepAudit.Package.Grammar.Spec.HexDigit c

/-- V2: a git entry's members + their forms. -/
def gitRulesS : RulesS Value :=
  ⟨[("type", fun _ => True), ("url", IsJStr), ("rev", fun v => ∃ s, v = .str s ∧ RevS s),
      ("name", IsName), ("inherited", IsJBool), ("inputRev", IsJStrOrNull),
      ("subDir", IsJStrOrNull), ("manifestFile", IsJStrOrNull), ("scope", IsJStr),
      ("configFile", IsJStr)],
    []⟩

/-- V2: a path entry's members + their forms (`copy` from 1.3.0 alone: `v13`). -/
def pathRulesS (v13 : Bool) : RulesS Value :=
  ⟨[("type", fun _ => True), ("dir", IsJStr), ("name", IsName), ("inherited", IsJBool),
        ("scope", IsJStr), ("configFile", IsJStr), ("manifestFile", IsJStrOrNull)] ++
      (if v13 then [("copy", IsJBool)] else []),
    []⟩

/-- V2: a git entry's members — of type `git`, its members' forms, `url` + `rev` present (the
record's revision = `rev`). -/
def GitS (ms : List (String × Value)) (e : Entry) : Prop :=
  ms.lookup "type" = some (.str "git") ∧
    PassS gitRulesS ms ∧
    (∃ u, ms.lookup "url" = some u) ∧ ∃ r, ms.lookup "rev" = some (.str r) ∧ e.rev = some r

/-- V2: a path entry's members — of type `path`, its members' forms, `dir` present (the record
has no revision). -/
def PathS (v13 : Bool) (ms : List (String × Value)) (e : Entry) : Prop :=
  ms.lookup "type" = some (.str "path") ∧
    PassS (pathRulesS v13) ms ∧ (∃ d, ms.lookup "dir" = some d) ∧ e.rev = none

/-- V2: an entry = an object holding `name` (the record's components) + `inherited` (the
record's flag), a git or a path entry. -/
def EntryS (v13 : Bool) (v : Value) (e : Entry) : Prop :=
  ∃ ms,
    v = .obj ms ∧
      (∃ s, ms.lookup "name" = some (.str s) ∧ NameS s e.name) ∧
      ms.lookup "inherited" = some (.bool e.inherited) ∧ (GitS ms e ∨ PathS v13 ms e)

/-- V1: the supported format versions. -/
def versionsS : List String := ["1.1.0", "1.2.0", "1.3.0"]

/-- V1: the top-level members + their forms (`fixedToolchain` from 1.2.0 on: `fixed`). -/
def topRulesS (fixed : Bool) : RulesS Value :=
  ⟨[("version", fun _ => True), ("packages", IsJArr), ("name", IsName), ("lakeDir", IsJStr),
        ("packagesDir", IsJStrOrNull)] ++
      (if fixed then [("fixedToolchain", IsJBool)] else []),
    []⟩

/-- V1 + V2: the layout — an object, a supported `version`, its members, `name` + `lakeDir`
present, `packages` = an array of entries (the records `es`, in order). -/
def LayoutS (v : Value) (es : List Entry) : Prop :=
  ∃ (ms : List (String × Value)) (ver : String) (xs : List Value),
    v = .obj ms ∧
      ms.lookup "version" = some (.str ver) ∧
      ver ∈ versionsS ∧
      PassS (topRulesS (decide (ver ≠ "1.1.0"))) ms ∧
      (∃ n, ms.lookup "name" = some n) ∧
      (∃ d, ms.lookup "lakeDir" = some d) ∧
      ms.lookup "packages" = some (.arr xs) ∧
      xs.length = es.length ∧ ∀ q ∈ xs.zip es, EntryS (decide (ver = "1.3.0")) q.1 q.2

/-! ## Graph (B3, V3) -/

/-- B3 + V3: at most 2^18 identities (every entry), no two entries of one name (its components). -/
def GraphS (es : List Entry) : Prop := es.length ≤ 2 ^ 18 ∧ (es.map (·.name)).Nodup

/-! ## Occurrences (V4, L1, L7) -/

/-- V4 + L1 + L7: a git entry's occurrence — ecosystem `lake`, the components joined by `.`, its
revision, class `git`, no observation, direct iff `inherited` is false; a path entry's = none. -/
def occS (e : Entry) : Option Occurrence :=
  match e.rev with
  | some r =>
    some
      (.resolved .lake (".".intercalate e.name) (some r) .git ⟨.unrecorded, none, none, false⟩
        (decide (e.inherited = false)))
  | none => none

/-- V4: the occurrences — each git entry's, in file order. -/
def OccsS (es : List Entry) : List Occurrence := es.filterMap occS

/-- F5 over a J value: the layout, the graph rules, the occurrences. -/
def LockS (v : Value) (occs : List Occurrence) : Prop :=
  ∃ es, LayoutS v es ∧ GraphS es ∧ occs = OccsS es

/-- F5 over the bytes: J's value (`Json.Spec.Outcome`) + `LockS`. -/
def LakeS (b : ByteArray) (occs : List Occurrence) : Prop :=
  ∃ v, FvdepAudit.Json.Spec.Outcome b.data.toList (.ok v) ∧ LockS v occs

/-- F5 apart from L5 (`lakeScopeExact`): an occurrence of the entries = a git entry's, direct
exactly when its `inherited` is false. -/
def ScopeS (es : List Entry) (o : Occurrence) : Prop :=
  ∃ e ∈ es,
    ∃ (r : String) (d : Bool),
      e.rev = some r ∧
        o =
          .resolved .lake (".".intercalate e.name) (some r) .git ⟨.unrecorded, none, none, false⟩
            d ∧
        (d = true ↔ e.inherited = false)

end FvdepAudit.Scan.Lake.Spec

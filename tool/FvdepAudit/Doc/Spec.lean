import FvdepAudit.Grow.Text.Spec
import FvdepAudit.Json.Spec
import FvdepAudit.Package.Grammar.Spec
import FvdepCore.Doc
import FvdepCore.Grow.State

/-! Specs for fvdep's documents (contract `docs/contracts/U3-codecs.md` D1–D8), written from the
contract apart from `FvdepCore.Doc`'s code: the text bound (D1), field syntax + well-formedness
(D2–D4, D6), the refusal walk as the ordered list of EVERY violation (D5; the first is reported),
the layouts (D3, D4, D6). Shared with the code (data, not semantics): the schema syntax (`Ty`,
`Rule`, `Disc`, `Order`, `kindOf`) + the schema values `receiptTy`, `lockTy`; `ReceiptSchemaExact`
+ `LockSchemaExact` check those values against the layouts + `WellFormed` written here. Byte order:
schema fields are stored in ascending key order (`receiptTy_sorted`, `lockTy_sorted`) + a decoded
value's members ascend (J1 `Valid`), so this walk's stored order = D5's byte order. -/

namespace FvdepAudit.Doc.Spec

noncomputable section

open Classical
open FvdepCore.Json FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Doc

/-! ## D1 text bound -/

/-- UTF-8 bytes of a scalar list. -/
def bytes (cs : List Char) : Nat := (cs.map Char.utf8Size).sum

/-- Every prefix of `xs`, shortest first. -/
def prefixes {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => [] :: (prefixes xs).map (x :: ·)

/-- The longest prefix of `cs` within `n` UTF-8 bytes (a prefix of scalars ends on a scalar
boundary). -/
def longestPrefix (n : Nat) (cs : List Char) : List Char :=
  (((prefixes cs).filter fun p => bytes p ≤ n).getLast?).getD []

/-- D1: `s` within 65,536 bytes, else its longest prefix of ≤ 65,520 bytes + ` [truncated]`. -/
def clipSpec (s : String) : String :=
  if s.utf8ByteSize ≤ 65536 then s
  else String.ofList (longestPrefix 65520 s.toList) ++ " [truncated]"

/-! ## D2 field syntax -/

def Digit (c : Char) : Prop := '0' ≤ c ∧ c ≤ '9'

/-- 64 lowercase hex digits (`0`–`9`, `a`–`f`). -/
def DigestText (s : String) : Prop :=
  s.toList.length = 64 ∧ ∀ c ∈ s.toList, Digit c ∨ 'a' ≤ c ∧ c ≤ 'f'

/-- Two decimal digits as a number. -/
def num2 (a b : Char) : Nat := 10 * (a.toNat - '0'.toNat) + (b.toNat - '0'.toNat)

/-- `YYYY-MM-DDTHH:MM:SSZ`: digits; month 01–12, day 01–31, hour 00–23, minute 00–59, second 00–60
(no calendar check). -/
def UtcText (s : String) : Prop :=
  ∃ y1 y2 y3 y4 o1 o2 d1 d2 h1 h2 m1 m2 s1 s2 : Char,
    s.toList =
        [y1, y2, y3, y4, '-', o1, o2, '-', d1, d2, 'T', h1, h2, ':', m1, m2, ':', s1, s2, 'Z'] ∧
      (∀ c ∈ [y1, y2, y3, y4, o1, o2, d1, d2, h1, h2, m1, m2, s1, s2], Digit c) ∧
      1 ≤ num2 o1 o2 ∧
      num2 o1 o2 ≤ 12 ∧
      1 ≤ num2 d1 d2 ∧ num2 d1 d2 ≤ 31 ∧ num2 h1 h2 ≤ 23 ∧ num2 m1 m2 ≤ 59 ∧ num2 s1 s2 ≤ 60

/-- 1–1,024 UTF-8 bytes, no control character (U+0000–U+001F, U+007F). -/
def ConstantText (s : String) : Prop :=
  1 ≤ s.utf8ByteSize ∧ s.utf8ByteSize ≤ 1024 ∧ ∀ c ∈ s.toList, 0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F

/-- 1–256 bytes, each an ASCII letter, a digit or one of `.` `_` `@` `+` `/` `-` (U8 A1: U7's
`fvdep/verification/1`). -/
def ProfileText (s : String) : Prop :=
  1 ≤ s.utf8ByteSize ∧
    s.utf8ByteSize ≤ 256 ∧
    ∀ c ∈ s.toList,
      'A' ≤ c ∧ c ≤ 'Z' ∨ 'a' ≤ c ∧ c ≤ 'z' ∨ Digit c ∨ c ∈ ['.', '_', '@', '+', '/', '-']

/-- An adapter argument: ≤ 65,536 UTF-8 bytes (`argv[0]`: ≥ 1), no U+0000. -/
def ArgText (first : Bool) (s : String) : Prop :=
  (first = true → 1 ≤ s.utf8ByteSize) ∧ s.utf8ByteSize ≤ 65536 ∧ '\x00' ∉ s.toList

/-- D2 adapter argv: ≥ 1 element, `argv[0]` 1–65,536 bytes, every later element 0–65,536. -/
def Argv (argv : List String) : Prop :=
  ∃ a rest, argv = a :: rest ∧ ArgText true a ∧ ∀ x ∈ rest, ArgText false x

/-- D2: a module id or entry version's printed spelling fits the document bound. -/
def SpellingFits (s : String) : Prop := s.utf8ByteSize ≤ 65536

/-- Unicode `Cc`: U+0000–U+001F, U+007F–U+009F. -/
def Control (c : Char) : Prop := c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159

/-- U4 C6: 1 to `cap` UTF-8 bytes, no control character. -/
def TextFits (cap : Nat) (s : String) : Prop :=
  1 ≤ s.utf8ByteSize ∧ s.utf8ByteSize ≤ cap ∧ ∀ c ∈ s.toList, ¬Control c

/-- Strictly ascending: each string before the next. -/
def Ascends : List String → Prop
  | a :: b :: rest => a < b ∧ Ascends (b :: rest)
  | _ => True

/-- U4 C6 status consistency: `proven` with no axiom; `open` with none or with `sorryAx`; `trusts`
with some, `sorryAx` not among them. -/
def StatusAxioms (st : String) (ns : List String) : Prop :=
  st = "proven" ∧ ns = [] ∨
    st = "open" ∧ (ns = [] ∨ "sorryAx" ∈ ns) ∨ st = "trusts" ∧ ns ≠ [] ∧ "sorryAx" ∉ ns

/-- U11 A1: an operation id (U2) within the document bound, or a profile id (U10 P2). -/
def EntryIdText (s : String) : Prop :=
  (∃ m : ModuleId, s = toString m ∧ SpellingFits (toString m)) ∨
    FvdepAudit.Package.Grammar.Spec.PackageIdText s

/-- U11 A1: a lifecycle compat edge object — exactly `status` (one of C5's three), `theorem` (null
or a plain name: the transport locator), `version` (canonical, within the document bound). -/
def FeedCompatValue (v : Value) : Prop :=
  ∃ (st : String) (t : Value) (x : EntryVersion),
    v = .obj [("status", .str st), ("theorem", t), ("version", .str (toString x))] ∧
      st ∈ ["open", "proven", "trusts"] ∧
      (t = .null ∨ ∃ s, t = .str s ∧ FvdepAudit.Package.Grammar.Spec.PlainNameText s) ∧
      SpellingFits (toString x)

/-! ## U13 S4 members judged whole (D5 has no nullable object or untagged union) -/

/-- U13 S4 `<rec>`'s layout. -/
def recLayout (r : FvdepCore.Grow.Rec) : Value :=
  .obj [("bytes", .int r.bytes), ("name", .str r.name), ("sha256", .str r.sha256)]

/-- U13 S4 `<rec>`: `<int>` bytes (J's integers: ≤ 2^53 − 1), S4's name, a SHA-256 digest. -/
def RecNodeWF (r : FvdepCore.Grow.Rec) : Prop :=
  r.bytes ≤ 9007199254740991 ∧ FvdepAudit.Grow.Text.Spec.GrowNameText r.name ∧ DigestText r.sha256

/-- U13 R1's spellings. -/
def resultTextS : FvdepCore.Grow.Result → String
  | .admitted => "admitted"
  | .drafted => "drafted"
  | .refused => "refused"
  | .declined => "declined"
  | .abandoned => "abandoned"
  | .superseded => "superseded"

/-- U13 S4 `<end>`'s layout (`at` = the end's time; an absent option = null). -/
def endLayout (e : FvdepCore.Grow.End) : Value :=
  .obj
    [("admission", (e.admission.map recLayout).getD .null), ("at", .int e.time),
      ("charged", .int e.charged), ("reason", (e.reason.map .str).getD .null),
      ("result", .str (resultTextS e.result)),
      ("tip", (e.tip.map fun c => .str (toString c)).getD .null)]

/-- U13 S4 `<end>`: its record well formed, `<t>` (≤ 253,402,300,799: 9999-12-31T23:59:59Z),
`<min>` (≤ 1,440), a reason text of 1–1,024 bytes without a Unicode `Cc`. -/
def EndNodeWF (e : FvdepCore.Grow.End) : Prop :=
  (∀ r, e.admission = some r → RecNodeWF r) ∧
    e.time ≤ 253402300799 ∧ e.charged ≤ 1440 ∧ ∀ s, e.reason = some s → TextFits 1024 s

/-- U13 S4 `<input>`'s two layouts. -/
def inputLayout : FvdepCore.Grow.Input → Value
  | .stored t b n d u =>
    .obj [("at", .int t), ("bytes", .int b), ("name", .str n), ("sha256", .str d), ("url", .str u)]
  | .absent a t n u =>
    .obj [("absent", .str a), ("at", .int t), ("name", .str n), ("url", (u.map .str).getD .null)]

/-- U13 S4 `<input>`: a stored input's `<t>`, `<int>`, name, digest + URL; an absent input's
reason text, `<t>`, name + URL (or none). -/
def InputNodeWF : FvdepCore.Grow.Input → Prop
  | .stored t b n d u =>
    t ≤ 253402300799 ∧
      b ≤ 9007199254740991 ∧
      FvdepAudit.Grow.Text.Spec.GrowNameText n ∧ DigestText d ∧ FvdepAudit.Grow.Text.Spec.UrlText u
  | .absent a t n u =>
    TextFits 1024 a ∧
      t ≤ 253402300799 ∧
      FvdepAudit.Grow.Text.Spec.GrowNameText n ∧
      ∀ x, u = some x → FvdepAudit.Grow.Text.Spec.UrlText x

/-- The meaning of each scalar rule (D2 syntax, enumerations, the evidence kind's nullness). -/
def ruleHolds : Rule → Value → Prop
  | .null, v => v = .null
  | .commit, v => ∃ c : Commit, v = .str (toString c)
  | .digest, v => ∃ s, v = .str s ∧ DigestText s
  | .utc, v => ∃ s, v = .str s ∧ UtcText s
  | .moduleId, v => ∃ m : ModuleId, v = .str (toString m) ∧ SpellingFits (toString m)
  | .version, v => ∃ x : EntryVersion, v = .str (toString x) ∧ SpellingFits (toString x)
  | .constant, v => ∃ s, v = .str s ∧ ConstantText s
  | .profile, v => ∃ s, v = .str s ∧ ProfileText s
  | .oneOf xs, v => ∃ s, v = .str s ∧ s ∈ xs
  | .arg first, v => ∃ s, v = .str s ∧ ArgText first s
  | .label, v => ∃ s, v = .str s ∧ TextFits 1024 s
  | .reason, v => ∃ s, v = .str s ∧ TextFits 65536 s
  | .versionOrNull, v =>
    v = .null ∨ ∃ x : EntryVersion, v = .str (toString x) ∧ SpellingFits (toString x)
  | .compat, v =>
    v = .null ∨
      ∃ (st : String) (ns : List String) (x : EntryVersion),
        v =
            .obj
              [("axioms", .arr (ns.map .str)), ("status", .str st),
                ("version", .str (toString x))] ∧
          (∀ n ∈ ns, TextFits 1024 n) ∧ Ascends ns ∧ StatusAxioms st ns ∧ SpellingFits (toString x)
  | .packageId, v => ∃ s, v = .str s ∧ FvdepAudit.Package.Grammar.Spec.PackageIdText s
  | .artifact, v => ∃ s, v = .str s ∧ FvdepAudit.Package.Grammar.Spec.ArtifactText s
  | .runtime, v => ∃ s, v = .str s ∧ FvdepAudit.Package.Grammar.Spec.RuntimeText s
  | .option, v =>
    ∃ s, v = .str s ∧ FvdepAudit.Package.Grammar.Spec.OptionText s ∧ ∀ c ∈ s.toList, ¬Control c
  | .opName, v => ∃ s, v = .str s ∧ FvdepAudit.Package.Grammar.Spec.OpNameText s
  | .devName, v => ∃ s, v = .str s ∧ FvdepAudit.Package.Grammar.Spec.DevNameText s
  | .plainName, v => ∃ s, v = .str s ∧ FvdepAudit.Package.Grammar.Spec.PlainNameText s
  | .contractRef, v =>
    ∃ (m : ModuleId) (x : EntryVersion),
      v = .str (toString (ModuleRef.mk m (some x))) ∧
        SpellingFits (toString (ModuleRef.mk m (some x)))
  | .profileModule, v => ∃ s, v = .str s ∧ FvdepAudit.Package.Grammar.Spec.ProfileModuleText s
  | .text cap, v => ∃ s, v = .str s ∧ TextFits cap s
  | .entryId, v => ∃ s, v = .str s ∧ EntryIdText s
  | .feedCompat, v => v = .null ∨ FeedCompatValue v
  | .range lo hi, v => ∃ n : Nat, v = .int (n : Int) ∧ lo ≤ n ∧ n ≤ hi
  | .rangeOrNull lo hi, v => v = .null ∨ ∃ n : Nat, v = .int (n : Int) ∧ lo ≤ n ∧ n ≤ hi
  | .digestOrNull, v => v = .null ∨ ∃ s, v = .str s ∧ DigestText s
  | .growName, v => ∃ s, v = .str s ∧ FvdepAudit.Grow.Text.Spec.GrowNameText s
  | .growTarget, v => ∃ s, v = .str s ∧ FvdepAudit.Grow.Text.Spec.TargetText s
  | .growPid, v => ∃ s, v = .str s ∧ FvdepAudit.Grow.Text.Spec.PidText s
  | .growPkg, v => ∃ s, v = .str s ∧ FvdepAudit.Grow.Text.Spec.TransportNameText s
  | .date, v => ∃ s, v = .str s ∧ FvdepAudit.Grow.Text.Spec.DateText s
  | .growEnd, v => v = .null ∨ ∃ e, EndNodeWF e ∧ v = endLayout e
  | .growInput, v => ∃ i, InputNodeWF i ∧ v = inputLayout i

/-! ## D5 refusal walk: every violation, in order -/

/-- `t` under the nearest enclosing string discriminator's value. -/
def resolveSpec (tag : String) : Ty → Ty
  | .byTag cs => (cs.lookup tag).getD (.byTag [])
  | t => t

/-- D5 (a): absent → `missing_field`; JSON kind outside the discriminator's → `wrong_type`; another
value → `bad_value` (nothing else in the object judged); else the tag for nested `byTag` types +
the discriminator's key (known, judged here). -/
def discSpec (tag : String) (p : List PathSeg) (ms : List (String × Value)) :
    Option Disc → Except DocError (String × List String)
  | none => .ok (tag, [])
  | some (.int k n) =>
    match ms.lookup k with
    | none => .error ⟨p ++ [.key k], .missingField, none⟩
    | some x =>
      if kindOf x ≠ .int then .error ⟨p ++ [.key k], .wrongType, some x⟩
      else if x = .int n then .ok (tag, [k]) else .error ⟨p ++ [.key k], .badValue, some x⟩
  | some (.str k xs) =>
    match ms.lookup k with
    | none => .error ⟨p ++ [.key k], .missingField, none⟩
    | some (.str s) =>
      if s ∈ xs then .ok (s, [k]) else .error ⟨p ++ [.key k], .badValue, some (.str s)⟩
    | some x => .error ⟨p ++ [.key k], .wrongType, some x⟩

/-- D5 (b): every member whose key the object does not define, in member order. -/
def unknownSpec (known : List String) (p : List PathSeg) (ms : List (String × Value)) :
    List DocError :=
  (ms.filter fun m => m.1 ∉ known).map fun m => ⟨p ++ [.key m.1], .unknownField, some m.2⟩

/-- D5 (d): every field the object lacks, in field order. -/
def missingSpec (ms : List (String × Value)) (p : List PathSeg) (keys : List String) :
    List DocError :=
  (keys.filter fun k => ms.lookup k = none).map fun k => ⟨p ++ [.key k], .missingField, none⟩

/-- A scalar type: `wrong_type` ⟺ the value's kind lies outside the general type; `bad_value` ⟺
inside it but the rule fails (one kind per value). -/
def leafSpec (ks : List JKind) (r : Rule) (p : List PathSeg) (v : Value) : List DocError :=
  if kindOf v ∈ ks then if ruleHolds r v then [] else [⟨p, .badValue, some v⟩]
  else [⟨p, .wrongType, some v⟩]

/-- An array type met by a value that is no array. -/
def kindMissSpec (ks : List JKind) (p : List PathSeg) (v : Value) : List DocError :=
  if kindOf v ∈ ks then [⟨p, .badValue, some v⟩] else [⟨p, .wrongType, some v⟩]

/-- The value at a key path inside nested objects. -/
def atPath : List String → Value → Option Value
  | [], v => some v
  | k :: ks, .obj ms => (ms.lookup k).bind (atPath ks)
  | _ :: _, _ => none

/-- D4: every element (index `i` onward) whose string at `path` is ≤ its predecessor's. -/
def descentsSpec (p : List PathSeg) (path : List String) : Nat → List Value → List DocError
  | i, a :: b :: rest =>
    (match atPath path a, atPath path b with
      | some (.str x), some (.str y) =>
        if x < y then [] else [⟨p ++ [.index i] ++ path.map .key, .badValue, some (.str y)⟩]
      | _, _ => []) ++
      descentsSpec p path (i + 1) (b :: rest)
  | _, _ => []

/-- The strings of a list whose every element is a string. -/
def strsSpec : List Value → Option (List String)
  | [] => some []
  | .str s :: xs => (strsSpec xs).map (s :: ·)
  | _ :: _ => none

/-- Every element (index `i` onward) whose string at `path` an earlier element has. -/
def nameRepeatsSpec (p : List PathSeg) (path : List String) :
    Nat → List String → List Value → List DocError
  | _, _, [] => []
  | i, seen, x :: xs =>
    match atPath path x with
    | some (.str s) =>
      (if s ∈ seen then [⟨p ++ [.index i] ++ path.map .key, .badValue, some (.str s)⟩] else []) ++
        nameRepeatsSpec p path (i + 1) (s :: seen) xs
    | _ => nameRepeatsSpec p path (i + 1) seen xs

/-- Strictly before by version fields, major first. -/
def VersionBefore (x y : EntryVersion) : Prop :=
  x.major < y.major ∨
    x.major = y.major ∧ (x.minor < y.minor ∨ x.minor = y.minor ∧ x.patch < y.patch)

instance (x y : EntryVersion) : Decidable (VersionBefore x y) := by
  unfold VersionBefore
  infer_instance

/-- U4 C6 operation order: the id's string order, then the version numerically. -/
def IdVersionBefore (ia va ib vb : String) : Prop :=
  ia < ib ∨
    ia = ib ∧
      match EntryVersion.parse va, EntryVersion.parse vb with
      | some x, some y => VersionBefore x y
      | _, _ => False

instance (ia va ib vb : String) : Decidable (IdVersionBefore ia va ib vb) := by
  unfold IdVersionBefore
  split <;> infer_instance

/-- The string at a key path, if any. -/
def strAtSpec (path : List String) (v : Value) : Option String :=
  match atPath path v with
  | some (.str s) => some s
  | _ => none

/-- Two elements' `id` + `version` strings, when all four are strings. -/
def keysSpec (a b : Value) : Option (String × String × String × String) := do
  let ia ← strAtSpec ["id"] a
  let va ← strAtSpec ["version"] a
  let ib ← strAtSpec ["id"] b
  let vb ← strAtSpec ["version"] b
  some (ia, va, ib, vb)

/-- Every element (index `i` onward) not after its predecessor by (id, version). -/
def misordersSpec (p : List PathSeg) : Nat → List Value → List DocError
  | i, a :: b :: rest =>
    (match keysSpec a b with
      | some (ia, va, ib, vb) =>
        if IdVersionBefore ia va ib vb then [] else [⟨p ++ [.index i], .badValue, some b⟩]
      | none => []) ++
      misordersSpec p (i + 1) (b :: rest)
  | _, _ => []

/-- Every option (index `i` onward) whose key (U10 P10: the text before its first `=`) an earlier
option has. -/
def keyRepeatsSpec (p : List PathSeg) : Nat → List (List Char) → List Value → List DocError
  | _, _, [] => []
  | i, seen, x :: xs =>
    match x with
    | .str s =>
      (if FvdepAudit.Package.Grammar.Spec.optKey s ∈ seen then
          [⟨p ++ [.index i], .badValue, some x⟩]
        else []) ++
        keyRepeatsSpec p (i + 1) (FvdepAudit.Package.Grammar.Spec.optKey s :: seen) xs
    | _ => keyRepeatsSpec p (i + 1) seen xs

/-- More than `n` elements: one violation at the array. -/
def overSpec (p : List PathSeg) (xs : List Value) (n : Nat) : List DocError :=
  if n < xs.length then [⟨p, .badValue, some (.arr xs)⟩] else []

/-- D5 (e): an array's constraint, after its elements. -/
def orderSpec (p : List PathSeg) (xs : List Value) : Order → List DocError
  | .nonempty => if xs = [] then [⟨p, .badValue, some (.arr [])⟩] else []
  | .ascending path => descentsSpec p path 1 xs
  | .any => []
  | .ascendingEmpty =>
    descentsSpec p [] 1 xs ++ if xs = [] then [] else [⟨p, .badValue, some (.arr xs)⟩]
  | .ascendingHas s =>
    descentsSpec p [] 1 xs ++
      match xs, strsSpec xs with
      | [], _ => []
      | _, some ns => if s ∈ ns then [] else [⟨p, .badValue, some (.arr xs)⟩]
      | _, none => [⟨p, .badValue, some (.arr xs)⟩]
  | .ascendingWithout s =>
    descentsSpec p [] 1 xs ++
      match xs, strsSpec xs with
      | [], _ => [⟨p, .badValue, some (.arr xs)⟩]
      | _, some ns => if s ∈ ns then [⟨p, .badValue, some (.arr xs)⟩] else []
      | _, none => [⟨p, .badValue, some (.arr xs)⟩]
  | .unique path => nameRepeatsSpec p path 0 [] xs
  | .idVersion => misordersSpec p 1 xs
  | .atMost n => overSpec p xs n
  | .uniqueAtMost n path => overSpec p xs n ++ nameRepeatsSpec p path 0 [] xs
  | .optionsAtMost n => overSpec p xs n ++ keyRepeatsSpec p 0 [] xs ++ descentsSpec p [] 1 xs

mutual
/-- D5: every violation of `v` against `t` in walk order: the value's kind against the type; an
object's discriminator (alone when it fails), then unknown members, missing members, member
values in member order (recursively); an array's elements in index order, then its constraint. -/
def violations (tag : String) (t : Ty) (p : List PathSeg) : Value → List DocError
  | .obj ms =>
    match resolveSpec tag t with
    | .obj d fs =>
      match discSpec tag p ms d with
      | .error e => [e]
      | .ok (tag', extra) =>
        unknownSpec (extra ++ fs.map (·.1)) p ms ++ missingSpec ms p (fs.map (·.1)) ++
          memberViolations tag' fs p ms
    | .scalar ks r => leafSpec ks r p (.obj ms)
    | .arr ks .. => kindMissSpec ks p (.obj ms)
    | .byTag _ => [⟨p, .wrongType, some (.obj ms)⟩]
  | .arr xs =>
    match resolveSpec tag t with
    | .arr _ h tl o => elemViolations tag h tl p 0 xs ++ orderSpec p xs o
    | .scalar ks r => leafSpec ks r p (.arr xs)
    | .obj .. => [⟨p, .wrongType, some (.arr xs)⟩]
    | .byTag _ => [⟨p, .wrongType, some (.arr xs)⟩]
  | v =>
    match resolveSpec tag t with
    | .scalar ks r => leafSpec ks r p v
    | .arr ks .. => kindMissSpec ks p v
    | .obj .. => [⟨p, .wrongType, some v⟩]
    | .byTag _ => [⟨p, .wrongType, some v⟩]
/-- Member values in member order; a member without a field (unknown) has none here. -/
def memberViolations (tag : String) (fs : List (String × Ty)) (p : List PathSeg) :
    List (String × Value) → List DocError
  | [] => []
  | (k, x) :: ms =>
    (match fs.lookup k with
      | some t => violations tag t (p ++ [.key k]) x
      | none => []) ++
      memberViolations tag fs p ms
/-- Array elements in index order: element 0 against `h`, the rest against `tl`. -/
def elemViolations (tag : String) (h tl : Ty) (p : List PathSeg) (i : Nat) :
    List Value → List DocError
  | [] => []
  | x :: xs =>
    violations tag (if i = 0 then h else tl) (p ++ [.index i]) x ++
      elemViolations tag h tl p (i + 1) xs
end

/-- D5: the reported refusal = the first violation. -/
def firstViolation (t : Ty) (v : Value) : Option DocError := (violations "" t [] v).head?

/-! ## D3 + D4 layouts + well-formedness -/

def nullOr : Option String → Value
  | some s => .str s
  | none => .null

/-- D3: a receipt's JSON object; `evidence` = the receipt constructor's kind. -/
def receiptLayout (r : Receipt) : Value :=
  let c := r.common
  let q := c.request
  let d := q.decl
  .obj
    [("checked", .str c.checked),
      ("digests",
        .obj
          [("adapter", nullOr q.adapter), ("impl_sources", nullOr q.implSources),
            ("phase1_export",
              match r with
              | .proof _ e1 _ => .str e1
              | .differential _ => .null),
            ("proof_sources", nullOr q.proofSources),
            ("solution_export",
              match r with
              | .proof _ _ e2 => .str e2
              | .differential _ => .null),
            ("spec_closure", .str q.specClosure)]),
      ("evidence",
        match r with
        | .proof .. => .str "proof"
        | .differential _ => .str "differential"),
      ("library", .str (toString c.library)),
      ("policy",
        match c.policy with
        | .required => .str "required"
        | .development => .str "development"),
      ("request",
        .obj
          [("adapter",
              match d.adapter with
              | some argv => .arr (argv.map .str)
              | none => .null),
            ("impl", nullOr d.impl), ("module", .str (toString d.module)),
            ("proof", nullOr d.proof),
            ("shape",
              match d.shape with
              | some .fn => .str "fn"
              | some .abi => .str "abi"
              | none => .null),
            ("version", .str (toString d.version))]),
      ("verification_profile", .str c.profile)]

/-- D2 + D3: every field meets its syntax; the constructor = the declaration's evidence kind; a
proof receipt carries shape, constants, both source digests + both exports, no adapter; a
differential receipt the adapter argv + its digest, none of the proof fields. -/
def ReceiptWF (r : Receipt) : Prop :=
  let c := r.common
  let q := c.request
  let d := q.decl
  UtcText c.checked ∧
    ProfileText c.profile ∧
    SpellingFits (toString d.module) ∧
    SpellingFits (toString d.version) ∧
    DigestText q.specClosure ∧
    match r with
    | .proof _ e1 e2 =>
      d.kind = .proof ∧
        d.shape ≠ none ∧
        (∃ i, d.impl = some i ∧ ConstantText i) ∧
        (∃ x, d.proof = some x ∧ ConstantText x) ∧
        d.adapter = none ∧
        (∃ x, q.implSources = some x ∧ DigestText x) ∧
        (∃ x, q.proofSources = some x ∧ DigestText x) ∧
        q.adapter = none ∧ DigestText e1 ∧ DigestText e2
    | .differential _ =>
      d.kind = .differential ∧
        d.shape = none ∧
        d.impl = none ∧
        d.proof = none ∧
        (∃ argv, d.adapter = some argv ∧ Argv argv) ∧
        q.implSources = none ∧ q.proofSources = none ∧ ∃ x, q.adapter = some x ∧ DigestText x

/-- The id a lock orders by: the module id's printed spelling. -/
def idOf (r : Receipt) : String := toString r.common.request.decl.module

/-- D4: `{"library":commit,"modules":[receipt…],"schema":1}`. -/
def lockLayout (l : Lock) : Value :=
  .obj
    [("library", .str (toString l.library)), ("modules", .arr (l.entries.map receiptLayout)),
      ("schema", .int 1)]

/-- D2 + D4: every receipt well-formed; module ids strictly ascending in byte order. -/
def LockWF (l : Lock) : Prop :=
  (∀ r ∈ l.entries, ReceiptWF r) ∧ (l.entries.map idOf).Pairwise (· < ·)

/-! ## D6 envelope -/

/-! ## D5 general types (reviewer-3 D10): the kinds a field's `wrong_type` is judged against,
written from interface §6 + D3 + D4 apart from the shipped schema data. -/

mutual
/-- Each node's general JSON kinds by key path, pre-order: an object = `obj`, then its
discriminator, then its fields in stored order (a string discriminator: every accepted variant's
fields under `@<variant>`, in accepted order); an array = its kinds, then element 0 (`0`) + every
later element (`*`); a variant type = its case for the enclosing variant. -/
def kindTable (tag : String) (p : List String) : Ty → List (List String × List JKind)
  | .scalar ks _ => [(p, ks)]
  | .obj none fs => (p, [.obj]) :: fieldKinds tag p fs
  | .obj (some (.int k _)) fs => (p, [.obj]) :: (p ++ [k], [.int]) :: fieldKinds tag p fs
  | .obj (some (.str k vs)) fs =>
    (p, [.obj]) :: (p ++ [k], [.str]) :: vs.flatMap fun v => fieldKinds v (p ++ ["@" ++ v]) fs
  | .arr ks h t _ => (p, ks) :: (kindTable tag (p ++ ["0"]) h ++ kindTable tag (p ++ ["*"]) t)
  | .byTag cs => caseKinds tag p cs
/-- The fields' tables, in stored order. -/
def fieldKinds (tag : String) (p : List String) :
    List (String × Ty) → List (List String × List JKind)
  | [] => []
  | (k, t) :: fs => kindTable tag (p ++ [k]) t ++ fieldKinds tag p fs
/-- The first case named `tag`. -/
def caseKinds (tag : String) (p : List String) :
    List (String × Ty) → List (List String × List JKind)
  | [] => []
  | (v, t) :: cs => if v == tag then kindTable tag p t else caseKinds tag p cs
end

/-- Interface §6 `<receipt>` for one evidence variant: `T` = `[str]`, `T|null` = `[null, str]`,
objects `[obj]`; `request.adapter` = `[argv…]|null`, its elements strings under differential
evidence (proof evidence: null alone, elements never judged). -/
def receiptVariantKinds (v : String) : List (List String × List JKind) :=
  let at_ (ks : List String) := ["@" ++ v] ++ ks
  [(at_ ["checked"], [.str]), (at_ ["digests"], [.obj]),
      (at_ ["digests", "adapter"], [.null, .str]), (at_ ["digests", "impl_sources"], [.null, .str]),
      (at_ ["digests", "phase1_export"], [.null, .str]),
      (at_ ["digests", "proof_sources"], [.null, .str]),
      (at_ ["digests", "solution_export"], [.null, .str]),
      (at_ ["digests", "spec_closure"], [.str]), (at_ ["library"], [.str]),
      (at_ ["policy"], [.str]), (at_ ["request"], [.obj]),
      (at_ ["request", "adapter"], [.arr, .null])] ++
    (if v == "differential" then
      [(at_ ["request", "adapter", "0"], [.str]), (at_ ["request", "adapter", "*"], [.str])]
    else []) ++
    [(at_ ["request", "impl"], [.null, .str]), (at_ ["request", "module"], [.str]),
      (at_ ["request", "proof"], [.null, .str]), (at_ ["request", "shape"], [.null, .str]),
      (at_ ["request", "version"], [.str]), (at_ ["verification_profile"], [.str])]

/-- D3: a receipt object, its discriminator `evidence` (a string), both variants. -/
def receiptKinds : List (List String × List JKind) :=
  ([], [.obj]) ::
    (["evidence"], [.str]) :: (receiptVariantKinds "differential" ++ receiptVariantKinds "proof")

/-- D4: the lock root, its discriminator `schema` (an integer), `library`, `modules` = an array of
receipts. -/
def lockKinds : List (List String × List JKind) :=
  [([], [.obj]), (["schema"], [.int]), (["library"], [.str]), (["modules"], [.arr])] ++
    receiptKinds.map (fun e => (["modules", "0"] ++ e.1, e.2)) ++
    receiptKinds.map (fun e => (["modules", "*"] ++ e.1, e.2))

/-- Interface §6: the name of each command with `--json` output. -/
def commandText : Command → String
  | .admit => "admit"
  | .check => "check"
  | .growNext => "fvdep-grow next"
  | .growQueue => "fvdep-grow queue list"
  | .growStatus => "fvdep-grow status"
  | .list => "list"
  | .lock => "lock"
  | .outdated => "outdated"
  | .profile => "profile"
  | .scan => "scan"
  | .«show» => "show"
  | .status => "status"
  | .trust => "trust"
  | .upgrade => "upgrade"

/-- Interface §6's codes + `busy` (contract F): each public code's spelling. -/
def codeText : PublicCode → String
  | .profileConstruct => "profile_construct"
  | .importNotAllowed => "import_not_allowed"
  | .reservedModule => "reserved_module"
  | .buildFailed => "build_failed"
  | .statementMismatch => "statement_mismatch"
  | .graphMismatch => "graph_mismatch"
  | .axiom => "axiom"
  | .kernelReject => "kernel_reject"
  | .kernelCrash => "kernel_crash"
  | .kernelTimeout => "kernel_timeout"
  | .kernelDecline => "kernel_decline"
  | .sandboxSetup => "sandbox_setup"
  | .toolMissing => "tool_missing"
  | .staleReceipt => "stale_receipt"
  | .retracted => "retracted"
  | .policyProofRequired => "policy_proof_required"
  | .mismatch => "mismatch"
  | .notDelivered => "not_delivered"
  | .usage => "usage"
  | .noProject => "no_project"
  | .schema => "schema"
  | .toolchain => "toolchain"
  | .adapter => "adapter"
  | .fetchFailed => "fetch_failed"
  | .io => "io"
  | .commitIo => "commit_io"
  | .noLockfile => "no_lockfile"
  | .lockfile => "lockfile"
  | .reportTooLarge => "report_too_large"
  | .internal => "internal"
  | .busy => "busy"

/-- D6's layout; `detail`, `fetch_error` + `trusted` lines pass D1. -/
def envelopeLayout (e : Envelope) : Value :=
  .obj
    [("command", .str (commandText e.command)),
      ("error",
        match e.error with
        | none => .null
        | some f => .obj [("code", .str (codeText f.code)), ("detail", .str (clipSpec f.detail))]),
      ("exit",
        match e.exit with
        | .ok => .int 0
        | .negative => .int 1
        | .failure => .int 2),
      ("result", .obj e.result), ("schema", .int 1),
      ("status",
        .obj
          [("commit",
              match e.status.commit with
              | some c => .str (toString c)
              | none => .null),
            ("fetch_error", nullOr (e.status.fetchError.map clipSpec)),
            ("fetched", nullOr e.status.fetched)]),
      ("trusted", .arr (e.trusted.map fun s => .str (clipSpec s)))]

/-- D6: an error exactly when exit = 2; the result object J1-valid at depth ≤ 31 (the envelope
adds one level); `fetched` a UTC time when set. -/
def EnvelopeWF (e : Envelope) : Prop :=
  (e.error ≠ none ↔ e.exit = .failure) ∧
    FvdepAudit.Json.Spec.Valid (.obj e.result) ∧
    FvdepAudit.Json.Spec.depth (.obj e.result) ≤ 31 ∧ ∀ f, e.status.fetched = some f → UtcText f

end

end FvdepAudit.Doc.Spec

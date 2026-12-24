import FvdepAudit.Package.Grammar.Spec
import FvdepCore.Grow.Text

/-! U13's growth texts written apart (contract `docs/contracts/U13-growth.md` I1, Q1, S4, S6): each
text = a decomposition into its parts + each part's characters; dates = digits denoting a calendar
day + the day after it. Shared with the code (data): `Target` (Q1's parts) + `Target.text` (Q1's
spelling), P2's spec (`PackageIdText`, `KebabText`). -/

namespace FvdepAudit.Grow.Text.Spec

open FvdepAudit.Package.Grammar.Spec FvdepCore.Grow.Text

/-! ## I1 transport names + versions -/

/-- I1: a segment character after the first, `[A-Za-z0-9._~-]`. -/
def SegChar (c : Char) : Prop := Alnum c ∨ c ∈ ['.', '_', '~', '-']

/-- I1: a segment `[A-Za-z0-9][A-Za-z0-9._~-]*`. -/
def SegText (cs : List Char) : Prop := ∃ c rest, cs = c :: rest ∧ Alnum c ∧ ∀ x ∈ rest, SegChar x

/-- I1: no `..` anywhere. -/
def NoDotDot (cs : List Char) : Prop := ¬∃ a b, cs = a ++ '.' :: '.' :: b

/-- I1: an npm transport name: 1–214 bytes, `<seg>` or `@<seg>/<seg>`, no `..`. -/
def TransportNameText (s : String) : Prop :=
  s.utf8ByteSize ≤ 214 ∧
    NoDotDot s.toList ∧
    (SegText s.toList ∨
      ∃ scope name, s.toList = '@' :: (scope ++ '/' :: name) ∧ SegText scope ∧ SegText name)

/-- I1: a version character `[A-Za-z0-9.+_~-]`. -/
def VerChar (c : Char) : Prop := Alnum c ∨ c ∈ ['.', '_', '~', '+', '-']

/-- I1: a package version: 1–256 bytes of `[A-Za-z0-9.+_~-]`, not `.`-led. -/
def VersionText (s : String) : Prop :=
  s.utf8ByteSize ≤ 256 ∧
    ∃ c rest, s.toList = c :: rest ∧ c ≠ '.' ∧ VerChar c ∧ ∀ x ∈ rest, VerChar x

/-- I1: a crates.io name: 1–64 bytes, a letter, then `[A-Za-z0-9_-]*`. -/
def CrateNameText (s : String) : Prop :=
  s.utf8ByteSize ≤ 64 ∧
    ∃ c rest, s.toList = c :: rest ∧ (Upper c ∨ Lower c) ∧ ∀ x ∈ rest, Alnum x ∨ x ∈ ['_', '-']

/-- I1: a PyPI name in its normalized form: 1–214 bytes, `[a-z0-9]+` parts joined by `-`. -/
def PypiNameText (s : String) : Prop := s.utf8ByteSize ≤ 214 ∧ KebabText s.toList

/-! ## Q1 targets -/

/-- I1: a package name of the ecosystem. -/
def PkgText : Eco → String → Prop
  | .npm, s => TransportNameText s
  | .crates, s => CrateNameText s
  | .pypi, s => PypiNameText s

/-- Q1: well-formed parts — I1's name, I1's version when present, P2's variant when present; the
spelling ≤ 256 bytes; a versioned target's spelling = a U10 P2 profile id. -/
def TargetWF (t : Target) : Prop :=
  PkgText t.eco t.pkg ∧
    (∀ v, t.ver = some v → VersionText v) ∧
    (∀ v, t.variant = some v → KebabText v.toList) ∧
    t.text.utf8ByteSize ≤ 256 ∧ (t.ver ≠ none → PackageIdText t.text)

/-- S4 `<target>`: Q1's spelling of well-formed parts. -/
def TargetText (s : String) : Prop := ∃ t, TargetWF t ∧ s = t.text

/-- S4 `<pid>`: a versioned target (Q1's profile id). -/
def PidText (s : String) : Prop := ∃ t, TargetWF t ∧ t.ver ≠ none ∧ s = t.text

/-! ## S4 names + URLs -/

/-- S4: a name character `[A-Za-z0-9._-]`. -/
def NameChar (c : Char) : Prop := Alnum c ∨ c ∈ ['.', '_', '-']

/-- S4 `<name>`: 1–128 of `[A-Za-z0-9._-]`, not `.`-led. -/
def GrowNameText (s : String) : Prop :=
  s.utf8ByteSize ≤ 128 ∧
    ∃ c rest, s.toList = c :: rest ∧ c ≠ '.' ∧ NameChar c ∧ ∀ x ∈ rest, NameChar x

/-- S4 `<url>`: `https://`, then the authority (nonempty, no `/`, `?`, `#`, `@` (userinfo) or
`\`), then the rest (empty, or led by `/`, `?` or `#`); every character after `https://`
printable ASCII without the space (0x21–0x7E); ≤ 2,048 bytes. -/
def UrlText (s : String) : Prop :=
  s.utf8ByteSize ≤ 2048 ∧
    ∃ auth tail,
      s.toList = ['h', 't', 't', 'p', 's', ':', '/', '/'] ++ auth ++ tail ∧
        auth ≠ [] ∧
        (∀ c ∈ auth ++ tail, 0x21 ≤ c.toNat ∧ c.toNat ≤ 0x7E) ∧
        (∀ c ∈ auth, c ∉ ['/', '?', '#', '@', '\\']) ∧ ∀ c t', tail = c :: t' → c ∈ ['/', '?', '#']

/-! ## S6 dates -/

/-- Gregorian month lengths (February: 29 in a year divisible by 400, or by 4 and not by 100). -/
def daysInS (y m : Nat) : Nat :=
  match m with
  | 1 | 3 | 5 | 7 | 8 | 10 | 12 => 31
  | 4 | 6 | 9 | 11 => 30
  | 2 => if y % 400 = 0 ∨ y % 4 = 0 ∧ y % 100 ≠ 0 then 29 else 28
  | _ => 0

/-- A decimal digit's value. -/
def digitS (c : Char) : Nat := c.toNat - '0'.toNat

/-- S6 `<date>` `YYYY-MM-DD` denoting the day (y, m, d): ten characters, digits around two `-`,
month 1–12, day 1 to the month's length. -/
def DateIs (s : String) (y m d : Nat) : Prop :=
  ∃ y1 y2 y3 y4 m1 m2 d1 d2 : Char,
    s.toList = [y1, y2, y3, y4, '-', m1, m2, '-', d1, d2] ∧
      (∀ c ∈ [y1, y2, y3, y4, m1, m2, d1, d2], Dig c) ∧
      y = 1000 * digitS y1 + 100 * digitS y2 + 10 * digitS y3 + digitS y4 ∧
      m = 10 * digitS m1 + digitS m2 ∧
      d = 10 * digitS d1 + digitS d2 ∧ 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysInS y m

/-- S6 `<date>`. -/
def DateText (s : String) : Prop := ∃ y m d, DateIs s y m d

/-- The day after (y, m, d). -/
def succS (x : Nat × Nat × Nat) : Nat × Nat × Nat :=
  if x.2.2 < daysInS x.1 x.2.1 then (x.1, x.2.1, x.2.2 + 1)
  else if x.2.1 = 12 then (x.1 + 1, 1, 1) else (x.1, x.2.1 + 1, 1)

/-- S6: `stop` = the sixth day after `start` (`end − start = 6 days`). -/
def SixDaysS (start stop : String) : Prop :=
  ∃ a b : Nat × Nat × Nat,
    DateIs start a.1 a.2.1 a.2.2 ∧
      DateIs stop b.1 b.2.1 b.2.2 ∧ b = succS (succS (succS (succS (succS (succS a)))))

end FvdepAudit.Grow.Text.Spec

import FvdepCore.Ids

/-! U10 P2, P5, P6, P10 + R3 text grammars written apart (contract
`docs/contracts/U10-profiles.md`): each text = a decomposition into its parts + each part's
characters. Shared with the code (data): `join` (separator-joined parts), `vPart` (an entry
version's `V<x>_<y>_<z>`). -/

namespace FvdepAudit.Package.Grammar.Spec

open FvdepCore.Ids

/-- A name's string components, written apart (`none`: a numeric component): the spelling every
printed library name takes (I3's `nameText`, the steps' `dotted`, C4's `modulePath` pinned to it).
-/
def compsS : Lean.Name → Option (List String)
  | .anonymous => some []
  | .str p s => (compsS p).map fun cs => cs ++ [s]
  | .num _ _ => none

def Lower (c : Char) : Prop := 'a' ≤ c ∧ c ≤ 'z'

def Upper (c : Char) : Prop := 'A' ≤ c ∧ c ≤ 'Z'

def Dig (c : Char) : Prop := '0' ≤ c ∧ c ≤ '9'

def LowerAlnum (c : Char) : Prop := Lower c ∨ Dig c

def Alnum (c : Char) : Prop := Upper c ∨ Lower c ∨ Dig c

/-- `[a-z0-9]+(-[a-z0-9]+)*`. -/
def KebabText (cs : List Char) : Prop :=
  ∃ parts : List (List Char),
    parts ≠ [] ∧ cs = join '-' parts ∧ ∀ p ∈ parts, p ≠ [] ∧ ∀ c ∈ p, LowerAlnum c

/-- `#<variant>` when present. -/
def hashed : Option (List Char) → List Char
  | some v => '#' :: v
  | none => []

/-- P2: `<eco>:<pkg>@<pkgver>[#<variant>]` ≤ 256 bytes: `<eco>` `[a-z][a-z0-9]*`; `<pkg>` an
optional `@` + 1+ of `[A-Za-z0-9/._~+-]`; `<pkgver>` 1+ of `[A-Za-z0-9._~+-]`; `<variant>`
`[a-z0-9]+(-[a-z0-9]+)*`. -/
def PackageIdText (s : String) : Prop :=
  s.utf8ByteSize ≤ 256 ∧
    ∃ (e : Char) (eco scope pkg ver : List Char) (var : Option (List Char)),
      s.toList = e :: eco ++ ':' :: (scope ++ pkg ++ '@' :: (ver ++ hashed var)) ∧
        Lower e ∧
        (∀ c ∈ eco, LowerAlnum c) ∧
        (scope = [] ∨ scope = ['@']) ∧
        pkg ≠ [] ∧
        (∀ c ∈ pkg, Alnum c ∨ c ∈ ['/', '.', '_', '~', '+', '-']) ∧
        ver ≠ [] ∧
        (∀ c ∈ ver, Alnum c ∨ c ∈ ['.', '_', '~', '+', '-']) ∧ ∀ v, var = some v → KebabText v

/-- P5: an operation name `[A-Za-z_][A-Za-z0-9_.]*`, ≤ 256 bytes. -/
def OpNameText (s : String) : Prop :=
  s.utf8ByteSize ≤ 256 ∧
    ∃ c cs,
      s.toList = c :: cs ∧ (Upper c ∨ Lower c ∨ c = '_') ∧ ∀ x ∈ cs, Alnum x ∨ x = '_' ∨ x = '.'

/-- P5: a deviation name `[a-z0-9]+(-[a-z0-9]+)*`, ≤ 64 bytes. -/
def DevNameText (s : String) : Prop := s.utf8ByteSize ≤ 64 ∧ KebabText s.toList

/-- T3's name component `[A-Za-z_][A-Za-z0-9_']*`. -/
def CompText (cs : List Char) : Prop :=
  ∃ c rest,
    cs = c :: rest ∧ (Upper c ∨ Lower c ∨ c = '_') ∧ ∀ x ∈ rest, Alnum x ∨ x = '_' ∨ x = '\''

/-- P6: a plain name: T3 components joined by `.`, ≤ 1,024 bytes. -/
def PlainNameText (s : String) : Prop :=
  s.utf8ByteSize ≤ 1024 ∧ ∃ parts, parts ≠ [] ∧ s.toList = join '.' parts ∧ ∀ p ∈ parts, CompText p

/-- `[a-z][a-z0-9-]*` (a runtime's name, an option's key). -/
def KeyText (cs : List Char) : Prop :=
  ∃ c rest, cs = c :: rest ∧ Lower c ∧ ∀ x ∈ rest, LowerAlnum x ∨ x = '-'

/-- P10: `<name> <version>` ≤ 64 bytes: the name `[a-z][a-z0-9-]*`, one space, the version 1+
of `[0-9A-Za-z.+-]`. -/
def RuntimeText (s : String) : Prop :=
  s.utf8ByteSize ≤ 64 ∧
    ∃ n v, s.toList = n ++ ' ' :: v ∧ KeyText n ∧ v ≠ [] ∧ ∀ c ∈ v, Alnum c ∨ c ∈ ['.', '+', '-']

/-- P10: `<key>=<value>`: the key `[a-z][a-z0-9-]*` ≤ 64 bytes, the value 1–256 bytes. -/
def OptionText (s : String) : Prop :=
  ∃ k v,
    s.toList = k ++ '=' :: v ∧
      KeyText k ∧ k.length ≤ 64 ∧ v ≠ [] ∧ (String.ofList v).utf8ByteSize ≤ 256

/-- An option's key: the characters before its first `=`. -/
def optKey (s : String) : List Char := s.toList.takeWhile (· ≠ '=')

def HexDigit (c : Char) : Prop := Dig c ∨ 'a' ≤ c ∧ c ≤ 'f'

/-- P10: `sha256:` + 64 | `sha512:` + 128 lowercase hex digits. -/
def ArtifactText (s : String) : Prop :=
  ∃ h,
    (s.toList = ['s', 'h', 'a', '2', '5', '6', ':'] ++ h ∧ h.length = 64 ∨
        s.toList = ['s', 'h', 'a', '5', '1', '2', ':'] ++ h ∧ h.length = 128) ∧
      ∀ c ∈ h, HexDigit c

/-- `[A-Z][A-Za-z0-9]*`. -/
def UpperCompText (cs : List Char) : Prop :=
  ∃ c rest, cs = c :: rest ∧ Upper c ∧ ∀ x ∈ rest, Alnum x

/-- R3's entry-module form, the area left to the row: `Fvdep` | `FvdepPreview`, `Registry`,
`Profiles`, ≥ 2 components `[A-Z][A-Za-z0-9]*`, then an entry version's `V<x>_<y>_<z>`; ≤ 1,024
bytes. -/
def ProfileModuleText (s : String) : Prop :=
  s.utf8ByteSize ≤ 1024 ∧
    ∃ (lib : List Char) (mid : List (List Char)) (v : EntryVersion),
      s.toList =
          join '.'
            ([lib, ['R', 'e', 'g', 'i', 's', 't', 'r', 'y'],
                ['P', 'r', 'o', 'f', 'i', 'l', 'e', 's']] ++
              mid ++
              [vPart v]) ∧
        (lib = ['F', 'v', 'd', 'e', 'p'] ∨
          lib = ['F', 'v', 'd', 'e', 'p', 'P', 'r', 'e', 'v', 'i', 'e', 'w']) ∧
        2 ≤ mid.length ∧ ∀ m ∈ mid, UpperCompText m

end FvdepAudit.Package.Grammar.Spec

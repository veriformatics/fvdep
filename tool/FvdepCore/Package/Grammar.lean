import FvdepCore.Ids

/-! Package-profile text grammars (contract `docs/contracts/U10-profiles.md` P2, P5, P6, P10, R3):
the texts a profile record + its index row (I3) carry, shared by the index document + `fvdep
index`'s rules (P). Each = a check over the text's characters; a Unicode `Cc` check stays the
document's text rule (`FvdepCore.Doc.isControl`). -/

namespace FvdepCore.Package.Grammar

open FvdepCore.Ids

/-! ## Character classes -/

/-- `[a-z]`. -/
def lower (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'

/-- `[A-Z]`. -/
def upper (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'

/-- `[0-9]`. -/
def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- `[a-z0-9]`. -/
def lowerAlnum (c : Char) : Bool := lower c || digit c

/-- `[A-Za-z0-9]`. -/
def alnum (c : Char) : Bool := upper c || lower c || digit c

/-- P2's package characters `[A-Za-z0-9/._~+-]`. -/
def pkgChar (c : Char) : Bool := alnum c || ['/', '.', '_', '~', '+', '-'].contains c

/-- P2's package-version characters `[A-Za-z0-9._~+-]`. -/
def verChar (c : Char) : Bool := alnum c || ['.', '_', '~', '+', '-'].contains c

/-- A lowercase hex digit. -/
def hexChar (c : Char) : Bool := digit c || ('a' ≤ c && c ≤ 'f')

/-! ## Splits -/

/-- The characters before the first `sep` + the rest after it (`none`: no `sep`). -/
def brk (sep : Char) : List Char → List Char × Option (List Char)
  | [] => ([], none)
  | c :: cs =>
    if c == sep then ([], some cs)
    else
      match brk sep cs with
      | (a, b) => (c :: a, b)

/-! ## P2 ids -/

/-- `[a-z][a-z0-9]*` (P2's ecosystem). -/
def isEco : List Char → Bool
  | c :: cs => lower c && cs.all lowerAlnum
  | [] => false

/-- `[a-z0-9]+(-[a-z0-9]+)*` (P2's variant, P5's deviation name). -/
def isKebab (cs : List Char) : Bool := (cut '-' cs).all fun p => !p.isEmpty && p.all lowerAlnum

/-- After P2's `:`, an npm scope's `@` dropped. -/
def unscoped : List Char → List Char
  | c :: cs => if c == '@' then cs else c :: cs
  | [] => []

/-- P2: `<eco>:<pkg>@<pkgver>[#<variant>]`, ≤ 256 bytes; `<pkg>` = an optional leading `@` + 1+
`pkgChar`, `<pkgver>` = 1+ `verChar` (neither holds `@` or `#`) ⇒ the `@` before `<pkgver>` =
the first `@` after `<pkg>`'s first character. -/
def isPackageId (s : String) : Bool :=
  decide (s.utf8ByteSize ≤ 256) &&
    match brk ':' s.toList with
    | (eco, some r) =>
      isEco eco &&
        match brk '@' (unscoped r) with
        | (pkg, some r') =>
          !pkg.isEmpty && pkg.all pkgChar &&
            match brk '#' r' with
            | (ver, var) => !ver.isEmpty && ver.all verChar && var.all isKebab
        | (_, none) => false
    | (_, none) => false

/-- An id's ecosystem (the text before its first `:`). -/
def ecoOf (id : String) : List Char := (brk ':' id.toList).1

/-- R3's `<Eco>`: the ecosystem, its first letter upper-cased. -/
def capitalized : List Char → List Char
  | c :: cs => Char.ofNat (c.toNat - 32) :: cs
  | [] => []

/-! ## P5 names -/

/-- P5: an operation name `[A-Za-z_][A-Za-z0-9_.]*`, ≤ 256 bytes. -/
def isOpName (s : String) : Bool :=
  decide (s.utf8ByteSize ≤ 256) &&
    match s.toList with
    | c :: cs => (upper c || lower c || c == '_') && cs.all fun x => alnum x || x == '_' || x == '.'
    | [] => false

/-- P5: a deviation name `[a-z0-9]+(-[a-z0-9]+)*`, ≤ 64 bytes. -/
def isDevName (s : String) : Bool := decide (s.utf8ByteSize ≤ 64) && isKebab s.toList

/-! ## P6 plain names -/

/-- T3's name component `[A-Za-z_][A-Za-z0-9_']*` (= `FvdepCore.Manifest.isComponent`, which
imports the document module: a ledger theorem pins the two equal). -/
def isComp : List Char → Bool
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun x => x.isAlphanum || x == '_' || x == '\''
  | [] => false

/-- P6 (U7 B4's grammar): string components (T3's) joined by `.`, ≤ 1,024 bytes. -/
def isPlainText (s : String) : Bool :=
  decide (s.utf8ByteSize ≤ 1024) && (cut '.' s.toList).all isComp

/-! ## P10 identity texts -/

/-- `[a-z][a-z0-9-]*` (a runtime's name, an option's key). -/
def isKey : List Char → Bool
  | c :: cs => lower c && cs.all fun x => lowerAlnum x || x == '-'
  | [] => false

/-- P10: `<name> <version>` = `[a-z][a-z0-9-]*`, one space, `[0-9A-Za-z.+-]+`; ≤ 64 bytes. -/
def isRuntime (s : String) : Bool :=
  decide (s.utf8ByteSize ≤ 64) &&
    match brk ' ' s.toList with
    | (n, some v) => isKey n && !v.isEmpty && v.all fun x => alnum x || ['.', '+', '-'].contains x
    | (_, none) => false

/-- An option's key (the text before its first `=`). -/
def keyOf (o : String) : List Char := (brk '=' o.toList).1

/-- P10: `<key>=<value>`: key `[a-z][a-z0-9-]*` ≤ 64 bytes, value 1–256 bytes. -/
def isOption (s : String) : Bool :=
  match brk '=' s.toList with
  | (k, some v) =>
    isKey k && decide (k.length ≤ 64) && !v.isEmpty && decide ((String.ofList v).utf8ByteSize ≤ 256)
  | (_, none) => false

/-- `n` lowercase hex digits. -/
def isHex (n : Nat) (cs : List Char) : Bool := cs.length == n && cs.all hexChar

/-- `sha256`. -/
def sha256Chars : List Char := ['s', 'h', 'a', '2', '5', '6']

/-- `sha512`. -/
def sha512Chars : List Char := ['s', 'h', 'a', '5', '1', '2']

/-- P10: `sha256:` + 64 | `sha512:` + 128 lowercase hex digits. -/
def isArtifact (s : String) : Bool :=
  match brk ':' s.toList with
  | (a, some h) => (a == sha256Chars && isHex 64 h) || (a == sha512Chars && isHex 128 h)
  | (_, none) => false

/-! ## R3 entry modules -/

def fvdepChars : List Char := ['F', 'v', 'd', 'e', 'p']

def previewChars : List Char := ['F', 'v', 'd', 'e', 'p', 'P', 'r', 'e', 'v', 'i', 'e', 'w']

def registryChars : List Char := ['R', 'e', 'g', 'i', 's', 't', 'r', 'y']

def profilesChars : List Char := ['P', 'r', 'o', 'f', 'i', 'l', 'e', 's']

/-- `[A-Z][A-Za-z0-9]*` (R3's `<P>` components). -/
def isUpperComp : List Char → Bool
  | c :: cs => upper c && cs.all alnum
  | [] => false

/-- `'_' → '.'` (an entry version's spelling inside `V<x>_<y>_<z>`). -/
def dotOf (c : Char) : Char := if c == '_' then '.' else c

/-- `V<x>_<y>_<z>` spelling a canonical entry version (parsed, then printed back exactly). -/
def isVPart : List Char → Bool
  | c :: cs => c == 'V' && (EntryVersion.parseChars (cs.map dotOf)).any fun v => vPart v == c :: cs
  | [] => false

/-- R3's entry-module form, the area left to the row: `Fvdep.Registry.Profiles.` |
`FvdepPreview.Registry.Profiles.`, ≥ 2 components `[A-Z][A-Za-z0-9]*`, then `V<x>_<y>_<z>`; ≤ 1,024
bytes (a plain name: U7 B4). -/
def isProfileModule (s : String) : Bool :=
  decide (s.utf8ByteSize ≤ 1024) &&
    match cut '.' s.toList with
    | a :: b :: c :: rest =>
      (a == fvdepChars || a == previewChars) && b == registryChars && c == profilesChars &&
        decide (3 ≤ rest.length) &&
        (rest.dropLast).all isUpperComp &&
        (rest.getLast?).any isVPart
    | _ => false

/-! ## P6 plain names over `Name`s -/

/-- A name's string components, in order (`none`: a numeric component). -/
def strComps : Lean.Name → Option (List String)
  | .anonymous => some []
  | .str p s => (strComps p).map (· ++ [s])
  | .num _ _ => none

/-- P6 (U7 B4's grammar) on a name: ≥ 1 string components, each T3's, ≤ 1,024 bytes spelled with
`.`. -/
def isPlainName (n : Lean.Name) : Bool :=
  match strComps n with
  | some cs =>
    !cs.isEmpty && cs.all (fun c => isComp c.toList) &&
      decide ((".".intercalate cs).utf8ByteSize ≤ 1024)
  | none => false

/-- A name spelled as P6 measures it: its string components joined by `.` (U10 I3's printed names,
independent of Lean's printer options). -/
def nameText (n : Lean.Name) : String := ".".intercalate ((strComps n).getD [])

end FvdepCore.Package.Grammar

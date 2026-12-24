import FvdepCore.Package.Grammar

/-! The growth texts (contract `docs/contracts/U13-growth.md` I1, Q1, S4, S6): package names +
versions per ecosystem (I1), targets + profile ids (Q1), the state's file names (S4 `<name>`), input
URLs (S4 `<url>`), Gregorian dates + the six-day window (S6). Each = a check over the text's
characters; a target parses to its parts + prints back to the same text. -/

namespace FvdepCore.Grow.Text

open FvdepCore.Ids FvdepCore.Package.Grammar

/-- S4 `<t>`'s bound: 9999-12-31T23:59:59Z in POSIX seconds. -/
def maxTime : Nat := 253402300799

/-- The text after `p` when `cs` begins with it. -/
def afterPrefix : List Char → List Char → Option (List Char)
  | [], cs => some cs
  | p :: ps, c :: cs => if p == c then afterPrefix ps cs else none
  | _ :: _, [] => none

/-- R1's result names, in R1's order. -/
def resultNames : List String :=
  ["admitted", "drafted", "refused", "declined", "abandoned", "superseded"]

/-! ## I1 transport names + versions -/

/-- I1's segment characters after the first: `[A-Za-z0-9._~-]`. -/
def segChar (c : Char) : Bool := alnum c || ['.', '_', '~', '-'].contains c

/-- I1's segment `[A-Za-z0-9][A-Za-z0-9._~-]*`. -/
def isSeg : List Char → Bool
  | c :: cs => alnum c && cs.all segChar
  | [] => false

/-- No two consecutive `.` (I1: a name holds no `..`). -/
def noDotDot : List Char → Bool
  | c :: cs => !(c == '.' && cs.head? == some '.') && noDotDot cs
  | [] => true

/-- I1's name body: `<seg>` or `@<seg>/<seg>`. -/
def isNameBody : List Char → Bool
  | c :: rest =>
    if c == '@' then
      match brk '/' rest with
      | (scope, some name) => isSeg scope && isSeg name
      | (_, none) => false
    else isSeg (c :: rest)
  | [] => false

/-- I1: an npm transport name, 1–214 bytes, `<seg>` | `@<seg>/<seg>`, no `..`. -/
def isTransportName (s : String) : Bool :=
  decide (s.utf8ByteSize ≤ 214) && noDotDot s.toList && isNameBody s.toList

/-- I1: a package version, 1–256 bytes of `[A-Za-z0-9.+_~-]`, not `.`-led. -/
def isVersion (s : String) : Bool :=
  decide (s.utf8ByteSize ≤ 256) &&
    match s.toList with
    | c :: cs => c != '.' && verChar c && cs.all verChar
    | [] => false

/-! ## Q1 targets -/

/-- Q1's ecosystems. -/
inductive Eco where
  | npm
  | crates
  | pypi
  deriving DecidableEq, Repr

/-- Q1: an ecosystem's spelling with its colon. -/
def Eco.chars : Eco → List Char
  | .npm => ['n', 'p', 'm', ':']
  | .crates => ['c', 'r', 'a', 't', 'e', 's', ':']
  | .pypi => ['p', 'y', 'p', 'i', ':']

/-- The ecosystem a text begins with + the text after its colon. -/
def splitEco (cs : List Char) : Option (Eco × List Char) :=
  match afterPrefix Eco.npm.chars cs with
  | some r => some (.npm, r)
  | none =>
    match afterPrefix Eco.crates.chars cs with
    | some r => some (.crates, r)
    | none =>
      match afterPrefix Eco.pypi.chars cs with
      | some r => some (.pypi, r)
      | none => none

/-- A crate name's characters after the first: `[A-Za-z0-9_-]`. -/
def crateChar (c : Char) : Bool := alnum c || ['_', '-'].contains c

/-- I1: a crates.io name, a letter + `[A-Za-z0-9_-]*`, ≤ 64 bytes. -/
def isCrateName (s : String) : Bool :=
  decide (s.utf8ByteSize ≤ 64) &&
    match s.toList with
    | c :: cs => (upper c || lower c) && cs.all crateChar
    | [] => false

/-- I1: a PyPI name in its normalized form (PEP 503), `[a-z0-9]+(-[a-z0-9]+)*`, ≤ 214 bytes. -/
def isPypiName (s : String) : Bool := decide (s.utf8ByteSize ≤ 214) && isKebab s.toList

/-- I1: a package name of the ecosystem. -/
def isPkg : Eco → String → Bool
  | .npm => isTransportName
  | .crates => isCrateName
  | .pypi => isPypiName

/-- Q1: `<eco>:<pkg>[@<ver>][#<variant>]` parted (the texts without their `@` + `#`). -/
structure Target where
  eco : Eco
  pkg : String
  ver : Option String
  variant : Option String
  deriving DecidableEq

/-- Q1's spelling, as characters. -/
def Target.chars (t : Target) : List Char :=
  t.eco.chars ++ t.pkg.toList ++ (t.ver.map fun v => '@' :: v.toList).getD [] ++
    (t.variant.map fun v => '#' :: v.toList).getD []

/-- Q1's spelling. -/
def Target.text (t : Target) : String := String.ofList t.chars

/-- The package before a version: a scoped name keeps its leading `@` (P2's `unscoped`). -/
def splitVer : List Char → List Char × Option (List Char)
  | c :: rest =>
    if c == '@' then
      match brk '@' rest with
      | (p, v) => ('@' :: p, v)
    else brk '@' (c :: rest)
  | [] => ([], none)

/-- Q1's parts of the text after `<eco>:`, each checked: I1's name + version, P2's variant. -/
def partsOf (eco : Eco) (rest : List Char) : Option Target :=
  match brk '#' rest with
  | (body, var) =>
    match splitVer body with
    | (pkg, ver) =>
      if
          isPkg eco (String.ofList pkg) && ver.all (fun v => isVersion (String.ofList v)) &&
            var.all isKebab then
        some ⟨eco, String.ofList pkg, ver.map String.ofList, var.map String.ofList⟩
      else none

/-- Q1: a target text (≤ 256 bytes; a profile id when versioned: P2 checked) → its parts. -/
def Target.parse (s : String) : Option Target :=
  if s.utf8ByteSize ≤ 256 then
    match splitEco s.toList with
    | some (eco, rest) =>
      match partsOf eco rest with
      | some t => if t.ver.isNone || isPackageId s then some t else none
      | none => none
    | none => none
  else none

/-- S4 `<target>`: a Q1 text. -/
def isTarget (s : String) : Bool := (Target.parse s).isSome

/-- S4 `<pid>`: a Q1 text with its version (a U10 P2 profile id). -/
def isPid (s : String) : Bool := (Target.parse s).any (·.ver.isSome)

/-! ## S4 names + URLs -/

/-- S4 `<name>` characters `[A-Za-z0-9._-]`. -/
def nameChar (c : Char) : Bool := alnum c || ['.', '_', '-'].contains c

/-- S4 `<name>`: 1–128 of `[A-Za-z0-9._-]`, not `.`-led. -/
def isName (s : String) : Bool :=
  decide (s.utf8ByteSize ≤ 128) &&
    match s.toList with
    | c :: cs => c != '.' && nameChar c && cs.all nameChar
    | [] => false

/-- A URL character: printable ASCII without the space (0x21–0x7E). -/
def urlChar (c : Char) : Bool := 0x21 ≤ c.toNat && c.toNat ≤ 0x7E

/-- Ends the authority: `/`, `?`, `#`. -/
def authEnd (c : Char) : Bool := c == '/' || c == '?' || c == '#'

/-- `https://`. -/
def httpsChars : List Char := ['h', 't', 't', 'p', 's', ':', '/', '/']

/-- S4 `<url>`: `https://` + printable ASCII without the space, ≤ 2,048 bytes; the authority (up
to the first `/`, `?` or `#`) nonempty, without `@` (userinfo) or `\`. -/
def isUrl (s : String) : Bool :=
  decide (s.utf8ByteSize ≤ 2048) &&
    match afterPrefix httpsChars s.toList with
    | some rest =>
      let auth := rest.takeWhile (fun c => !authEnd c)
      rest.all urlChar && !auth.isEmpty && !auth.contains '@' && !auth.contains '\\'
    | none => false

/-! ## S6 dates -/

/-- A digit's value. -/
def dval (c : Char) : Nat := c.toNat - 48

/-- Gregorian leap year. -/
def leap (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

/-- Days in month `m` (1–12) of year `y`. -/
def monthDays (y m : Nat) : Nat :=
  if m == 2 then if leap y then 29 else 28
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

/-- A calendar date. -/
structure Ymd where
  y : Nat
  m : Nat
  d : Nat
  deriving DecidableEq

/-- S6 `<date>`: `YYYY-MM-DD`, month 01–12, day 01 to the month's length. -/
def Ymd.ofChars : List Char → Option Ymd
  | [y1, y2, y3, y4, s1, m1, m2, s2, d1, d2] =>
    if s1 == '-' && s2 == '-' && [y1, y2, y3, y4, m1, m2, d1, d2].all digit then
      let y := 1000 * dval y1 + 100 * dval y2 + 10 * dval y3 + dval y4
      let m := 10 * dval m1 + dval m2
      let d := 10 * dval d1 + dval d2
      if 1 ≤ m && m ≤ 12 && 1 ≤ d && d ≤ monthDays y m then some ⟨y, m, d⟩ else none
    else none
  | _ => none

/-- S6 `<date>`. -/
def isDate (s : String) : Bool := (Ymd.ofChars s.toList).isSome

/-- The next calendar day. -/
def Ymd.next (x : Ymd) : Ymd :=
  if x.d < monthDays x.y x.m then ⟨x.y, x.m, x.d + 1⟩
  else if x.m < 12 then ⟨x.y, x.m + 1, 1⟩ else ⟨x.y + 1, 1, 1⟩

/-- S6: `stop` = six days after `start` (both dates). -/
def sixDays (start stop : String) : Bool :=
  match Ymd.ofChars start.toList, Ymd.ofChars stop.toList with
  | some a, some b => a.next.next.next.next.next.next == b
  | _, _ => false

end FvdepCore.Grow.Text

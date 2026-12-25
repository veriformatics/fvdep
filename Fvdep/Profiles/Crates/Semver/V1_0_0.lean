import Fvdep.Profile.V1_0_0
import Fvdep.Semver.Compare.V1_0_0
import Fvdep.Semver.Parse.V1_0_0

/-! Profile `crates:semver@1.0.28` 1.0.0 (contract `docs/contracts/U10-profiles.md`): 1.0.28's
`Version::parse`, `Version::cmp_precedence` + `Version`'s `Ord::cmp`, ported from the `.crate`'s
`src/` (upstream commit 7625c7aa3f0e8ba21e099d1765bcebcb72aa8816; each locator below = a file there)
at the algorithm's level — the cursor over the text (`numeric_identifier`, `dot`, `identifier`) with
u64 core numbers, `Ord for Prerelease` + `Ord for BuildMetadata` over the text of the identifiers.
The crate keeps a version's pre-release + build parts as text; a `Version` here holds their
identifiers. -/

namespace Fvdep.Profiles.Crates.Semver.V1_0_0

open Fvdep.Profile.V1_0_0
open Fvdep.Semver.Version.V1_0_0
open Fvdep.Semver.Parse.V1_0_0 (identChar joinDot renderIdent)

/-- `u64::MAX`. -/
def u64Max : Nat := 18446744073709551615

/-- 2^56 − 1: the longest pre-release or build part. `Identifier::new_unchecked` panics on a longer
one before it allocates (`identifier.rs` lines 104–165). -/
def identMax : Nat := 72057594037927935

/-! ## `Version::parse` -/

/-- `numeric_identifier`'s loop (`parse.rs` lines 156–184): `seen` = a digit was read (`len > 0`),
`value` so far. A digit after a leading zero, a value above `u64::MAX` (`checked_mul` +
`checked_add`) + a text that begins with no digit are errors; else the value + the text after it. -/
def numberGo : Bool → Nat → List Char → Option (Nat × List Char)
  | seen, value, [] => if seen then some (value, []) else none
  | seen, value, c :: s =>
    if c.isDigit then
      if value = 0 && seen then none
      else
        let sum := 10 * value + (c.toNat - 48)
        if sum > u64Max then none else numberGo true sum s
    else if seen then some (value, c :: s) else none

/-- `numeric_identifier`. -/
def number (s : List Char) : Option (Nat × List Char) := numberGo false 0 s

/-- `dot` (`parse.rs` lines 198–206): the text after its leading `.`. -/
def dot : List Char → Option (List Char)
  | [] => none
  | c :: s => if c = '.' then some s else none

/-- One segment at its boundary (`parse.rs` lines 220–260): nonempty +, in the pre-release part, no
leading zero before other digits alone. -/
def segment (pre : Bool) (w : List Char) : Option (List Char) :=
  if w.isEmpty || (pre && w.length > 1 && w.all Char.isDigit && w.head? == some '0') then none
  else some w

/-- `identifier`'s loop (`parse.rs` lines 220–260): the segments before the cursor's, that segment
so far, the text ahead → the segments up to the first character outside `[0-9A-Za-z-]` + `.`, + the
text from it on. -/
def identifierGo (pre : Bool) :
    List (List Char) → List Char → List Char → Option (List (List Char) × List Char)
  | ws, w, [] =>
    match segment pre w with
    | none => none
    | some v => some (ws ++ [v], [])
  | ws, w, c :: s =>
    if identChar c then identifierGo pre ws (w ++ [c]) s
    else
      match segment pre w with
      | none => none
      | some v => if c = '.' then identifierGo pre (ws ++ [v]) [] s else some (ws ++ [v], c :: s)

/-- An optional part behind its `mark` (`-`, `+`; `parse.rs` lines 48–68, 208–218): none written =
no segment; an empty one is an error. -/
def part (mark : Char) (pre : Bool) (s : List Char) : Option (List (List Char) × List Char) :=
  match s with
  | [] => some ([], [])
  | c :: rest => if c = mark then identifierGo pre [] [] rest else some ([], c :: rest)

/-- A pre-release segment as an identifier: digits alone = numeric. -/
def identOf (w : List Char) : Ident :=
  if w.all Char.isDigit then .num (w.foldl (fun n c => 10 * n + (c.toNat - 48)) 0) else .alnum w

/-- `Version::parse` (`lib.rs` lines 422–424 → `parse.rs` lines 28–81): `Err` = none. -/
def parse (s : List Char) : Option Version :=
  match number s with
  | none => none
  | some (major, s) =>
    match (dot s).bind number with
    | none => none
    | some (minor, s) =>
      match (dot s).bind number with
      | none => none
      | some (patch, s) =>
        match part '-' true s with
        | none => none
        | some (pre, s) =>
          match part '+' false s with
          | none => none
          | some (build, s) =>
            if s.isEmpty then some { major, minor, patch, pre := pre.map identOf, build } else none

/-! ## `Ord` -/

/-- `Ord` on `str`: by bytes, which is by code point on UTF-8 text. -/
def text : List Char → List Char → Ordering := Fvdep.Semver.Compare.V1_0_0.chars

/-- `Ord` on the integers. -/
def int : Nat → Nat → Ordering := Fvdep.Semver.Compare.V1_0_0.nat

/-- Two pre-release identifiers (`impls.rs` lines 50–105): numbers by length, then text; a number
below any other. -/
def preIdent (a b : List Char) : Ordering :=
  if a.all Char.isDigit then
    if b.all Char.isDigit then (int a.length b.length).then (text a b) else .lt
  else if b.all Char.isDigit then .gt else text a b

/-- The text without its leading zeros. -/
def stripZeros (w : List Char) : List Char := w.dropWhile fun c => c == '0'

/-- Two build identifiers (`impls.rs` lines 107–150): numbers by value, then by length (`0 < 00 < 1
< 01`); a number below any other. -/
def buildIdent (a b : List Char) : Ordering :=
  if a.all Char.isDigit then
    if b.all Char.isDigit then
      ((int (stripZeros a).length (stripZeros b).length).then
            (text (stripZeros a) (stripZeros b))).then
        (int a.length b.length)
    else .lt
  else if b.all Char.isDigit then .gt else text a b

/-- The loop over two `split('.')`s: the first unequal pair decides, else the longer one is above.
-/
def segments (cmp : List Char → List Char → Ordering) :
    List (List Char) → List (List Char) → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => (cmp a b).then (segments cmp as bs)

/-- `Ord for Prerelease` (`impls.rs` lines 50–105): an empty one above any other, else identifier by
identifier. The crate's shortcut for two equal representations (`ptr_eq`, line 52) answers `Equal`,
as the loop does on equal text. -/
def prerelease (a b : List Ident) : Ordering :=
  match a, b with
  | [], [] => .eq
  | [], _ :: _ => .gt
  | _ :: _, [] => .lt
  | a :: as, b :: bs => segments preIdent ((a :: as).map renderIdent) ((b :: bs).map renderIdent)

/-- `split('.')` of the build text: one empty segment without build metadata. -/
def buildText (b : List (List Char)) : List (List Char) := if b.isEmpty then [[]] else b

/-- `Ord for BuildMetadata` (`impls.rs` lines 107–150; its `ptr_eq` shortcut as above). -/
def buildMetadata (a b : List (List Char)) : Ordering :=
  segments buildIdent (buildText a) (buildText b)

/-- `Version::cmp_precedence` (`lib.rs` lines 466–471): major, minor, patch, pre-release. -/
def cmpPrecedence (a b : Version) : Ordering :=
  (int a.major b.major).then <|
    (int a.minor b.minor).then <| (int a.patch b.patch).then (prerelease a.pre b.pre)

/-- `Version`'s derived `Ord::cmp` (`lib.rs` lines 157–164): `cmp_precedence`'s fields, then the
build metadata. -/
def cmp (a b : Version) : Ordering := (cmpPrecedence a b).then (buildMetadata a.build b.build)

/-! ## Domains, adapters, deviations -/

/-- A `&str` of at most `identMax` bytes of UTF-8: no part of it reaches the panic. -/
def textDomain (s : List Char) : Bool := (s.map Char.utf8Size).sum ≤ identMax

/-- Text in unchanged. -/
def textIn (s : List Char) : Option (List Char) := some s

/-- The parsed version out unchanged. -/
def versionOut (r : Option Version) : Option Version := r

/-- A core number above `u64::MAX`. -/
def aboveU64 (v : Version) : Bool := v.major > u64Max || v.minor > u64Max || v.patch > u64Max

/-- `core-above-u64` (parse): the text is a version with a core number above `u64::MAX`. -/
def aboveGuard (s : List Char) : Bool := (Fvdep.Semver.Parse.V1_0_0.parse s).any aboveU64

/-- Rejected. -/
def aboveBehaviour (_ : List Char) : Option Version := none

/-- `18446744073709551616.0.0`. -/
def aboveWitness : List Char := "18446744073709551616.0.0".toList

/-- A valid pre-release identifier (`semver.parse@1.0.0`'s `Valid`, decided). -/
def validIdent : Ident → Bool
  | .num _ => true
  | .alnum s => !s.isEmpty && s.all identChar && s.any fun c => !c.isDigit

/-- A `Version` the crate can hold: valid identifiers, u64 core numbers, each part's text at most
`identMax` bytes. -/
def operand (v : Version) : Bool :=
  v.pre.all validIdent && v.build.all (fun b => !b.isEmpty && b.all identChar) &&
    v.major ≤ u64Max &&
    v.minor ≤ u64Max &&
    v.patch ≤ u64Max &&
    (joinDot (v.pre.map renderIdent)).length ≤ identMax &&
    (joinDot v.build).length ≤ identMax

/-- Both operands. -/
def pairDomain (p : Version × Version) : Bool := operand p.1 && operand p.2

/-- Both versions in unchanged. -/
def pairIn (p : Version × Version) : Option (Version × Version) := some p

/-- The order out unchanged. -/
def orderOut (o : Ordering) : Ordering := o

/-- `build-ordered` (cmp): equal precedence, different build metadata. -/
def buildGuard (p : Version × Version) : Bool :=
  Fvdep.Semver.Compare.V1_0_0.compare p.1 p.2 == .eq && p.1.build != p.2.build

/-- The order of the build metadata. -/
def buildBehaviour (p : Version × Version) : Ordering := buildMetadata p.1.build p.2.build

/-- `1.0.0` vs `1.0.0+0`. -/
def buildWitness : Version × Version :=
  ({ major := 1, minor := 0, patch := 0, pre := [], build := [] },
    { major := 1, minor := 0, patch := 0, pre := [], build := [['0']] })

/-! ## Samples -/

/-- The crate's own parse tests, the grammar's boundaries, u64's boundary in every core position,
non-ASCII text. -/
def parseSamples : List (List Char) :=
  ["1.2.3", "1.2.3-alpha1", "1.2.3+build5", "1.2.3+5build", "1.2.3-alpha1+build5",
        "1.2.3-1.alpha1.9+build5.7.3aedf", "1.2.3-0a.alpha1.9+05build.7.3aedf",
        "0.4.0-beta.1+0851523", "1.1.0-beta-10", "", "1", "1.2", "1.2.", "1.2.3-", "a.b.c",
        "1.2.3 abc", "1.2.3-01", "1.2.3++", "07", "111111111111111111111.0.0", "8\u0000",
        "1.2.3-a..b", "1.2.3+a..b", "1.2.3-.", "1.2.3+.", "1.2.3-a.", "1.2.3+a.", "1.2.3-+a",
        "1.2.3+a+b", "1.2.3+a-b", "1.2.3-a_b", "1.2.3_", "1.2.3.4", "01.2.3", "1.02.3", "1.2.03",
        "0.0.0", "00.0.0", "0.0.0-0", "0.0.0-00", "0.0.0-0-", "0.0.0+00", "0.0.0--", "0.0.0---.--",
        "v1.2.3", " 1.2.3", "1.2.3 ", "1..3", ".1.2.3", "1.2.3-é", "1.2.3+é", "é", "1.2.3é",
        "1.2.3-0.00a.a00", "1.2.3-123456789012345678901234567890",
        "18446744073709551615.18446744073709551615.18446744073709551615",
        "18446744073709551616.0.0", "0.18446744073709551616.0", "0.0.18446744073709551616",
        "184467440737095516150.0.0", "99999999999999999999.x", "1.0.0-alpha.beta.1+exp.sha-5"].map
    String.toList

/-- A sample's version (`0.0.0` for a text outside the grammar). -/
def versionOf (t : String) : Version :=
  match Fvdep.Semver.Parse.V1_0_0.parse t.toList with
  | some v => v
  | none => { major := 0, minor := 0, patch := 0, pre := [], build := [] }

/-- SemVer 2.0.0 §11's chain, the crate's own order tests, big numeric identifiers, u64's boundary,
every rule of the build order; each pair in both orders. -/
def pairSamples : List (Version × Version) :=
  ([("0.0.0", "1.2.3"), ("1.2.3", "1.2.3"), ("1.2.3", "1.2.4"), ("1.2.3", "1.3.0"),
        ("1.10.0", "1.9.9"), ("1.2.3-alpha", "1.2.3"), ("1.2.3-alpha1", "1.2.3-alpha2"),
        ("1.0.0-alpha", "1.0.0-alpha.1"), ("1.0.0-alpha.1", "1.0.0-alpha.beta"),
        ("1.0.0-alpha.beta", "1.0.0-beta"), ("1.0.0-beta", "1.0.0-beta.2"),
        ("1.0.0-beta.2", "1.0.0-beta.11"), ("1.0.0-beta.11", "1.0.0-rc.1"), ("1.0.0-rc.1", "1.0.0"),
        ("1.0.0-99", "1.0.0-100"), ("1.0.0-9", "1.0.0-a"),
        ("1.0.0-9007199254740992", "1.0.0-9007199254740993"),
        ("1.0.0-123456789012345678901234567890", "1.0.0-123456789012345678901234567891"),
        ("1.0.0-Z", "1.0.0-a"), ("1.0.0--", "1.0.0-0a"),
        ("18446744073709551614.0.0", "18446744073709551615.0.0"), ("1.2.3", "1.2.3+0"),
        ("1.2.3+0", "1.2.3+00"), ("1.2.3+00", "1.2.3+1"), ("1.2.3+1", "1.2.3+01"),
        ("1.2.3+01", "1.2.3+001"), ("1.2.3+001", "1.2.3+2"), ("1.2.3+002", "1.2.3+10"),
        ("1.2.3+10", "1.2.3+a"), ("1.2.3+23", "1.2.3+42"), ("1.2.3+Z", "1.2.3+a"),
        ("1.2.3+a", "1.2.3+a.0"), ("1.2.3+a.b", "1.2.3+a.b"), ("1.2.3-1+a", "1.2.3-2"),
        ("1.2.3-1+b", "1.2.3-1+a.b")].flatMap
    fun p => [(versionOf p.1, versionOf p.2), (versionOf p.2, versionOf p.1)])

/-! ## Claims -/

/-- `Version::parse` = `semver.parse@1.0.0` (SemVer 2.0.0 items 2, 9, 10), `core-above-u64`
applied. -/
def parseExact : Prop :=
  @Exact (List Char) (Option Version) (List Char) (Option Version) parse textDomain
    [@Deviation.mk (List Char) (Option Version) aboveGuard aboveBehaviour] textIn versionOut
    Fvdep.Semver.Parse.V1_0_0.parse

/-- `core-above-u64`. -/
def aboveClaim : Prop :=
  @Witness (List Char) (Option Version) (List Char) (Option Version) textDomain []
    (@Deviation.mk (List Char) (Option Version) aboveGuard aboveBehaviour) textIn versionOut
    Fvdep.Semver.Parse.V1_0_0.parse aboveWitness

/-- `Version::cmp_precedence` = `semver.compare@1.0.0` (SemVer 2.0.0 item 11). -/
def cmpPrecedenceExact : Prop :=
  @Exact (Version × Version) Ordering (Version × Version) Ordering
    (@uncurry2 Version Version Ordering cmpPrecedence) pairDomain [] pairIn orderOut
    (@uncurry2 Version Version Ordering Fvdep.Semver.Compare.V1_0_0.compare)

/-- `Ord::cmp` = `semver.compare@1.0.0`, `build-ordered` applied (item 10 leaves build metadata
out of precedence). -/
def cmpExact : Prop :=
  @Exact (Version × Version) Ordering (Version × Version) Ordering
    (@uncurry2 Version Version Ordering cmp) pairDomain
    [@Deviation.mk (Version × Version) Ordering buildGuard buildBehaviour] pairIn orderOut
    (@uncurry2 Version Version Ordering Fvdep.Semver.Compare.V1_0_0.compare)

/-- `build-ordered`. -/
def buildClaim : Prop :=
  @Witness (Version × Version) Ordering (Version × Version) Ordering pairDomain []
    (@Deviation.mk (Version × Version) Ordering buildGuard buildBehaviour) pairIn orderOut
    (@uncurry2 Version Version Ordering Fvdep.Semver.Compare.V1_0_0.compare) buildWitness

end Fvdep.Profiles.Crates.Semver.V1_0_0

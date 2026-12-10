import Fvdep.Profile.V1_0_0
import Fvdep.Semver.Compare.V1_0_0
import Fvdep.Semver.Parse.V1_0_0

/-! Profile `npm:semver@7.7.3` 1.0.0 (contract `docs/contracts/U10-profiles.md` L4): 7.7.3's
`parse`, `valid` + `compare` with default options, ported at the algorithm's level — the raw length
check, ECMAScript `trim`, one optional leading `v`, FULL read as `semver.parse@1.0.0`'s grammar
(FULL = `^v?` + SemVer 2.0.0's grammar), the core bound, `compareMain` + `comparePre` +
`compareIdentifiers` with numeric identifiers as V8 doubles. -/

namespace Fvdep.Profiles.Npm.Semver.V1_0_0

open Fvdep.Profile.V1_0_0
open Fvdep.Semver.Version.V1_0_0

/-- `Number.MAX_SAFE_INTEGER` = 2^53 − 1. -/
def maxSafe : Nat := 9007199254740991

/-- ECMAScript's `trim` set (WhiteSpace + LineTerminator): U+0009–U+000D, U+0020, U+00A0, U+1680,
U+2000–U+200A, U+2028, U+2029, U+202F, U+205F, U+3000, U+FEFF. -/
def jsSpace (u : UInt16) : Bool :=
  let n := u.toNat
  (9 ≤ n && n ≤ 13) || n = 32 || n = 160 || n = 5760 || (8192 ≤ n && n ≤ 8202) || n = 8232 ||
    n = 8233 ||
    n = 8239 ||
    n = 8287 ||
    n = 12288 ||
    n = 65279

/-- `String.prototype.trim`: the code units without the leading + trailing `jsSpace` ones. -/
def trim (s : List UInt16) : List UInt16 :=
  ((s.dropWhile jsSpace).reverse.dropWhile jsSpace).reverse

/-- One leading `v` dropped (FULL's `v?`). -/
def dropV (s : List UInt16) : List UInt16 :=
  match s with
  | u :: rest => if u = 118 then rest else s
  | [] => []

/-- FULL read as the contract's grammar over the trimmed text, one leading `v` dropped. -/
def full (s : List UInt16) : Option Version :=
  Fvdep.Semver.Parse.V1_0_0.parse (scalars (dropV (trim s)))

/-- A core number above `MAX_SAFE_INTEGER` (the constructor's
`Invalid major|minor|patch version`). -/
def unsafeCore (v : Version) : Bool := v.major > maxSafe || v.minor > maxSafe || v.patch > maxSafe

/-- `semver.parse(s)`: `null` past 256 code units (before trimming); else the trimmed text through
FULL; `null` for a core number above `MAX_SAFE_INTEGER`; build metadata kept. -/
def parse (s : List UInt16) : Option Version :=
  if s.length > 256 then none
  else
    match full s with
    | some v => if unsafeCore v then none else some v
    | none => none

/-- `.version` = `format()`: the render without build metadata, as code units. -/
def versionText (v : Version) : List UInt16 :=
  utf16 (Fvdep.Semver.Parse.V1_0_0.render { v with build := [] })

/-- `semver.valid(s)` = `parse(s)?.version`. -/
def valid (s : List UInt16) : Option (List UInt16) := (parse s).map versionText

/-- A JavaScript string of V8 x64's (≤ 536,870,888 code units). -/
def textDomain (s : List UInt16) : Bool := s.length ≤ 536870888

/-- Code units as scalar values (the contract reads text). -/
def scalarsIn (s : List UInt16) : Option (List Char) := some (scalars s)

/-- The parsed version out unchanged. -/
def versionOut (r : Option Version) : Option Version := r

/-- The contract's parse rendered as code units (build metadata kept). -/
def renderOut (r : Option Version) : Option (List UInt16) :=
  r.map fun v => utf16 (Fvdep.Semver.Parse.V1_0_0.render v)

/-- `too-long` (parse, valid): a text longer than 256 code units is rejected. -/
def tooLongGuard (s : List UInt16) : Bool := s.length > 256

/-- Rejected. -/
def tooLongBehaviour (_ : List UInt16) : Option Version := none

/-- Rejected. -/
def tooLongValidBehaviour (_ : List UInt16) : Option (List UInt16) := none

/-- `0.0.0-` + 251 × `a` (257 code units). -/
def tooLongWitness : List UInt16 := [48, 46, 48, 46, 48, 45] ++ List.replicate 251 97

/-- `unsafe-core`: the trimmed text parses with a core number above `MAX_SAFE_INTEGER`. -/
def unsafeCoreGuard (s : List UInt16) : Bool := (full s).any unsafeCore

/-- Rejected. -/
def unsafeCoreBehaviour (_ : List UInt16) : Option Version := none

/-- Rejected. -/
def unsafeCoreValidBehaviour (_ : List UInt16) : Option (List UInt16) := none

/-- `9007199254740992.0.0`. -/
def unsafeCoreWitness : List UInt16 :=
  [57, 48, 48, 55, 49, 57, 57, 50, 53, 52, 55, 52, 48, 57, 57, 50, 46, 48, 46, 48]

/-- `whitespace-trimmed`: `trim` changes the text. -/
def trimmedGuard (s : List UInt16) : Bool := trim s != s

/-- The trimmed text parsed (one leading `v` dropped). -/
def trimmedBehaviour (s : List UInt16) : Option Version := full s

/-- The trimmed text parsed (one leading `v` dropped), rendered without build metadata. -/
def trimmedValidBehaviour (s : List UInt16) : Option (List UInt16) := (full s).map versionText

/-- ` 0.0.0`. -/
def trimmedWitness : List UInt16 := [32, 48, 46, 48, 46, 48]

/-- `leading-v`: the text begins with `v`. -/
def leadingVGuard (s : List UInt16) : Bool := s.head? == some 118

/-- The text after its `v` parsed. -/
def leadingVBehaviour (s : List UInt16) : Option Version := full s

/-- The text after its `v` parsed, rendered without build metadata. -/
def leadingVValidBehaviour (s : List UInt16) : Option (List UInt16) := (full s).map versionText

/-- `v0.0.0`. -/
def leadingVWitness : List UInt16 := [118, 48, 46, 48, 46, 48]

/-- `build-dropped` (valid): the version parses with build metadata. -/
def buildGuard (s : List UInt16) : Bool := (full s).any fun v => !v.build.isEmpty

/-- Rendered without its build metadata. -/
def buildBehaviour (s : List UInt16) : Option (List UInt16) := (full s).map versionText

/-- `0.0.0+0`. -/
def buildWitness : List UInt16 := [48, 46, 48, 46, 48, 43, 48]

/-- Halvings of `m` until 0, under the fuel bound `fuel`. -/
def bitsGo : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, m => if m = 0 then 0 else bitsGo fuel (m / 2) + 1

/-- The number of binary digits of `n`. -/
def bits (n : Nat) : Nat := bitsGo n n

/-- The nearest IEEE double of `n` below 2^1024 (round half to even): V8's `+text` (correctly
rounded). Exact below 2^53. -/
def toDouble (n : Nat) : Nat :=
  if n < 9007199254740992 then n
  else
    let e := bits n - 53
    let q := n / 2 ^ e
    let r := n % 2 ^ e
    let h := 2 ^ (e - 1)
    (if r > h || (r = h && q % 2 = 1) then q + 1 else q) * 2 ^ e

/-- `compareIdentifiers(a, b)` on two unequal identifiers: numeric ones as V8 doubles — equal
doubles `eq`, distinct doubles in the values' order (correct rounding is monotone) —, a numeric one
below an alphanumeric one, alphanumeric ones by their text (code units = code points for the ASCII
of valid identifiers). -/
def compareIdent : Ident → Ident → Ordering
  | .num a, .num b => if toDouble a = toDouble b then .eq else Fvdep.Semver.Compare.V1_0_0.nat a b
  | .num _, .alnum _ => .lt
  | .alnum _, .num _ => .gt
  | .alnum a, .alnum b => Fvdep.Semver.Compare.V1_0_0.chars a b

/-- `comparePre`'s loop: equal identifiers continue; the first unequal pair returns
`compareIdentifiers` at once (`eq` included); the list that ends first is smaller. -/
def preLoop : List Ident → List Ident → Ordering
  | [], [] => .eq
  | _ :: _, [] => .gt
  | [], _ :: _ => .lt
  | a :: as, b :: bs => if a = b then preLoop as bs else compareIdent a b

/-- `comparePre`: a version without pre-release identifiers above one with them, else the loop. -/
def comparePre (a b : List Ident) : Ordering :=
  match a, b with
  | [], [] => .eq
  | _ :: _, [] => .lt
  | [], _ :: _ => .gt
  | _, _ => preLoop a b

/-- `semver.compare(a, b)`: `compareMain` (the core numbers, ≤ MAX_SAFE_INTEGER: exact), then
`comparePre`; build metadata ignored. `compare`'s `.version` equality shortcut agrees: equal texts ⇔
equal core + pre-release identifiers. -/
def compare (a b : Version) : Ordering :=
  (Fvdep.Semver.Compare.V1_0_0.nat a.major b.major).then <|
    (Fvdep.Semver.Compare.V1_0_0.nat a.minor b.minor).then <|
    (Fvdep.Semver.Compare.V1_0_0.nat a.patch b.patch).then (comparePre a.pre b.pre)

/-- A valid identifier (`semver.parse@1.0.0`'s `Valid`, decided). -/
def validIdent : Ident → Bool
  | .num _ => true
  | .alnum s => !s.isEmpty && s.all Fvdep.Semver.Parse.V1_0_0.identChar && s.any fun c => !c.isDigit

/-- Divisions of `m` by 10 until below 10, under the fuel bound `fuel`. -/
def decimalLengthGo : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, m => if m < 10 then 1 else decimalLengthGo fuel (m / 10) + 1

/-- The number of decimal digits of `n` (1 for 0), by division under a fuel bound. -/
def decimalLength (n : Nat) : Nat := decimalLengthGo n n

/-- The length of a version's render: the three numbers + their dots, `-` + the pre-release
identifiers joined by `.`, `+` + the build identifiers joined by `.`. -/
def renderLength (v : Version) : Nat :=
  let ident : Ident → Nat := fun i =>
    match i with
    | .num n => decimalLength n
    | .alnum s => s.length
  decimalLength v.major + decimalLength v.minor + decimalLength v.patch + 2 +
    (if v.pre.isEmpty then 0 else v.pre.length + (v.pre.map ident).sum) +
    (if v.build.isEmpty then 0 else v.build.length + (v.build.map List.length).sum)

/-- An operand `semver.compare` takes as text: valid, each core ≤ MAX_SAFE_INTEGER, its render ≤ 256
code units. -/
def compareOperand (v : Version) : Bool :=
  v.pre.all validIdent &&
    v.build.all (fun b => !b.isEmpty && b.all Fvdep.Semver.Parse.V1_0_0.identChar) &&
    v.major ≤ maxSafe &&
    v.minor ≤ maxSafe &&
    v.patch ≤ maxSafe &&
    renderLength v ≤ 256

/-- Both operands. -/
def compareDomain (p : Version × Version) : Bool := compareOperand p.1 && compareOperand p.2

/-- Both versions in unchanged. -/
def pairIn (p : Version × Version) : Option (Version × Version) := some p

/-- The order out unchanged. -/
def orderOut (o : Ordering) : Ordering := o

/-- The first unequal identifiers at one position, when both lists reach one. -/
def firstDiff : List Ident → List Ident → Option (Ident × Ident)
  | a :: as, b :: bs => if a = b then firstDiff as bs else some (a, b)
  | _, _ => none

/-- `numeric-ids-rounded`: equal cores, the first unequal pre-release identifiers both numeric +
equal as doubles. -/
def roundedGuard (p : Version × Version) : Bool :=
  p.1.major == p.2.major && p.1.minor == p.2.minor && p.1.patch == p.2.patch &&
    match firstDiff p.1.pre p.2.pre with
    | some (.num x, .num y) => toDouble x == toDouble y
    | _ => false

/-- Equal. -/
def roundedBehaviour (_ : Version × Version) : Ordering := .eq

/-- `1.0.0-9007199254740992` vs `1.0.0-9007199254740993` (both round to 2^53). -/
def roundedWitness : Version × Version :=
  ({ major := 1, minor := 0, patch := 0, pre := [.num 9007199254740992], build := [] },
    { major := 1, minor := 0, patch := 0, pre := [.num 9007199254740993], build := [] })

/-- Text as its code units. -/
def unitsOf (t : String) : List UInt16 := utf16 t.toList

/-- Upstream fixtures (valid + invalid), the 256 | 257 boundary, every core position at
MAX_SAFE_INTEGER + 1, big numeric identifiers, each trim character before + after a version,
controls outside the trim set, `v` + whitespace forms, lone surrogates, non-ASCII. -/
def textSamples : List (List UInt16) :=
  (["1.2.3", "1.2.3-4", "1.2.3-pre", "1.2.3+build", "1.2.3-pre+build", "v1.2.3", " 1.2.3 ",
          "1.2.3-a.b.c.10.d.5", "1.2.3-alpha.1", "1.0.0-0.3.7", "1.0.0-x.7.z.92",
          "1.0.0+20130313144700", "1.0.0-beta+exp.sha.5114f85", "0.0.0", "1.0.0-x-y-z.--",
          "1.0.0+21AF26D3----117B344092BD", "", "1", "1.2", "1.2.3.4", "01.2.3", "1.02.3", "1.2.03",
          "1.2.3-01", "1.2.3-", "1.2.3+", "1.2.3-a..b", "=1.2.3", "v 1.2.3", "V1.2.3", "vv1.2.3",
          "1.2.3 abc", "1.2 .3", "9007199254740991.0.0", "9007199254740992.0.0",
          "0.9007199254740992.0", "0.0.9007199254740992", "1.0.0-9007199254740991",
          "1.0.0-9007199254740992", "1.0.0-123456789012345678901234567890", "1.2.3+0", "0.0.0+0",
          "v0.0.0", " 0.0.0", " v1.2.3 ", "1.2.3-0", "1.2.3-00", "1.2.3-0a", "1.2.3+00"].map
      unitsOf) ++
    [unitsOf "0.0.0-" ++ List.replicate 250 97, unitsOf "0.0.0-" ++ List.replicate 251 97,
      unitsOf "0.0.0+" ++ List.replicate 251 98, List.replicate 300 32 ++ unitsOf "1.2.3"] ++
    ([9, 10, 11, 12, 13, 32, 160, 5760, 8192, 8202, 8232, 8233, 8239, 8287, 12288, 65279].flatMap
      fun u => [u :: unitsOf "1.2.3", unitsOf "1.2.3" ++ [u]]) ++
    ([133, 6158, 8203, 0].map fun u => u :: unitsOf "1.2.3") ++
    [55296 :: unitsOf "1.2.3", unitsOf "1.2.3" ++ [56320], [55357, 56832] ++ unitsOf "1.2.3",
      unitsOf "1.2.3-" ++ [233], 118 :: 32 :: unitsOf "1.2.3", 32 :: 118 :: unitsOf "1.2.3+b"]

/-- `parse`'s samples. -/
def parseSamples : List (List UInt16) := textSamples

/-- `valid`'s samples. -/
def validSamples : List (List UInt16) := textSamples

/-- A version text parsed by the contract (`0.0.0` when it is none). -/
def versionOf (t : String) : Version :=
  (Fvdep.Semver.Parse.V1_0_0.parse t.toList).getD
    { major := 0, minor := 0, patch := 0, pre := [], build := [] }

/-- Upstream order + equality pairs, SemVer 2.0.0 §11's example chain, numeric identifiers around
2^53 + 2^54 (rounded collisions + their neighbours, an earlier collision before a later difference,
a different core), each pair in both orders. -/
def compareSamples : List (Version × Version) :=
  ([("0.0.0", "0.0.0-foo"), ("0.0.1", "0.0.0"), ("1.0.0", "0.9.9"), ("0.10.0", "0.9.0"),
        ("0.99.0", "0.10.0"), ("2.0.0", "1.2.3"), ("1.2.3", "1.2.3-asdf"), ("1.2.3", "1.2.3-4"),
        ("1.2.3", "1.2.3-4-foo"), ("1.2.3-5-foo", "1.2.3-5"), ("1.2.3-5", "1.2.3-4"),
        ("1.2.3-5-foo", "1.2.3-5-Foo"), ("3.0.0", "2.7.2+asdf"), ("1.2.3-a.10", "1.2.3-a.5"),
        ("1.2.3-a.b", "1.2.3-a.5"), ("1.2.3-a.b", "1.2.3-a"),
        ("1.2.3-a.b.c.10.d.5", "1.2.3-a.b.c.5.d.100"), ("1.2.3-r2", "1.2.3-r100"),
        ("1.2.3-r100", "1.2.3-R2"), ("1.2.3", "1.2.3+build"), ("1.2.3-beta", "1.2.3-beta+build"),
        ("1.2.3+a", "1.2.3+b"), ("1.0.0-alpha", "1.0.0-alpha.1"),
        ("1.0.0-alpha.1", "1.0.0-alpha.beta"), ("1.0.0-alpha.beta", "1.0.0-beta"),
        ("1.0.0-beta", "1.0.0-beta.2"), ("1.0.0-beta.2", "1.0.0-beta.11"),
        ("1.0.0-beta.11", "1.0.0-rc.1"), ("1.0.0-rc.1", "1.0.0"),
        ("1.0.0-9007199254740992", "1.0.0-9007199254740993"),
        ("1.0.0-9007199254740993.0", "1.0.0-9007199254740992.1"),
        ("1.0.0-9007199254740991", "1.0.0-9007199254740992"),
        ("1.0.0-9007199254740992", "1.0.0-9007199254740994"),
        ("1.0.0-18014398509481984", "1.0.0-18014398509481986"),
        ("1.0.0-18014398509481986", "1.0.0-18014398509481990"),
        ("2.0.0-9007199254740992", "1.0.0-9007199254740993"),
        ("1.0.0-123456789012345678901234567890", "1.0.0-123456789012345678901234567891"),
        ("9007199254740991.0.0", "9007199254740990.0.0")].flatMap
    fun p => [(versionOf p.1, versionOf p.2), (versionOf p.2, versionOf p.1)])

/-- `parse` = `semver.parse@1.0.0` over scalar values, its four deviations applied. -/
def parseExact : Prop :=
  @Exact (List UInt16) (Option Version) (List Char) (Option Version) parse textDomain
    [@Deviation.mk (List UInt16) (Option Version) tooLongGuard tooLongBehaviour,
      @Deviation.mk (List UInt16) (Option Version) unsafeCoreGuard unsafeCoreBehaviour,
      @Deviation.mk (List UInt16) (Option Version) trimmedGuard trimmedBehaviour,
      @Deviation.mk (List UInt16) (Option Version) leadingVGuard leadingVBehaviour]
    scalarsIn versionOut Fvdep.Semver.Parse.V1_0_0.parse

/-- `too-long` (parse). -/
def tooLongClaim : Prop :=
  @Witness (List UInt16) (Option Version) (List Char) (Option Version) textDomain []
    (@Deviation.mk (List UInt16) (Option Version) tooLongGuard tooLongBehaviour) scalarsIn
    versionOut Fvdep.Semver.Parse.V1_0_0.parse tooLongWitness

/-- `unsafe-core` (parse). -/
def unsafeCoreClaim : Prop :=
  @Witness (List UInt16) (Option Version) (List Char) (Option Version) textDomain
    [@Deviation.mk (List UInt16) (Option Version) tooLongGuard tooLongBehaviour]
    (@Deviation.mk (List UInt16) (Option Version) unsafeCoreGuard unsafeCoreBehaviour) scalarsIn
    versionOut Fvdep.Semver.Parse.V1_0_0.parse unsafeCoreWitness

/-- `whitespace-trimmed` (parse). -/
def trimmedClaim : Prop :=
  @Witness (List UInt16) (Option Version) (List Char) (Option Version) textDomain
    [@Deviation.mk (List UInt16) (Option Version) tooLongGuard tooLongBehaviour,
      @Deviation.mk (List UInt16) (Option Version) unsafeCoreGuard unsafeCoreBehaviour]
    (@Deviation.mk (List UInt16) (Option Version) trimmedGuard trimmedBehaviour) scalarsIn
    versionOut Fvdep.Semver.Parse.V1_0_0.parse trimmedWitness

/-- `leading-v` (parse). -/
def leadingVClaim : Prop :=
  @Witness (List UInt16) (Option Version) (List Char) (Option Version) textDomain
    [@Deviation.mk (List UInt16) (Option Version) tooLongGuard tooLongBehaviour,
      @Deviation.mk (List UInt16) (Option Version) unsafeCoreGuard unsafeCoreBehaviour,
      @Deviation.mk (List UInt16) (Option Version) trimmedGuard trimmedBehaviour]
    (@Deviation.mk (List UInt16) (Option Version) leadingVGuard leadingVBehaviour) scalarsIn
    versionOut Fvdep.Semver.Parse.V1_0_0.parse leadingVWitness

/-- `valid` = `semver.parse@1.0.0` rendered as code units, its five deviations applied. -/
def validExact : Prop :=
  @Exact (List UInt16) (Option (List UInt16)) (List Char) (Option Version) valid textDomain
    [@Deviation.mk (List UInt16) (Option (List UInt16)) tooLongGuard tooLongValidBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt16)) unsafeCoreGuard unsafeCoreValidBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt16)) trimmedGuard trimmedValidBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt16)) leadingVGuard leadingVValidBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt16)) buildGuard buildBehaviour]
    scalarsIn renderOut Fvdep.Semver.Parse.V1_0_0.parse

/-- `too-long` (valid). -/
def tooLongValidClaim : Prop :=
  @Witness (List UInt16) (Option (List UInt16)) (List Char) (Option Version) textDomain []
    (@Deviation.mk (List UInt16) (Option (List UInt16)) tooLongGuard tooLongValidBehaviour)
    scalarsIn renderOut Fvdep.Semver.Parse.V1_0_0.parse tooLongWitness

/-- `unsafe-core` (valid). -/
def unsafeCoreValidClaim : Prop :=
  @Witness (List UInt16) (Option (List UInt16)) (List Char) (Option Version) textDomain
    [@Deviation.mk (List UInt16) (Option (List UInt16)) tooLongGuard tooLongValidBehaviour]
    (@Deviation.mk (List UInt16) (Option (List UInt16)) unsafeCoreGuard unsafeCoreValidBehaviour)
    scalarsIn renderOut Fvdep.Semver.Parse.V1_0_0.parse unsafeCoreWitness

/-- `whitespace-trimmed` (valid). -/
def trimmedValidClaim : Prop :=
  @Witness (List UInt16) (Option (List UInt16)) (List Char) (Option Version) textDomain
    [@Deviation.mk (List UInt16) (Option (List UInt16)) tooLongGuard tooLongValidBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt16)) unsafeCoreGuard unsafeCoreValidBehaviour]
    (@Deviation.mk (List UInt16) (Option (List UInt16)) trimmedGuard trimmedValidBehaviour)
    scalarsIn renderOut Fvdep.Semver.Parse.V1_0_0.parse trimmedWitness

/-- `leading-v` (valid). -/
def leadingVValidClaim : Prop :=
  @Witness (List UInt16) (Option (List UInt16)) (List Char) (Option Version) textDomain
    [@Deviation.mk (List UInt16) (Option (List UInt16)) tooLongGuard tooLongValidBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt16)) unsafeCoreGuard unsafeCoreValidBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt16)) trimmedGuard trimmedValidBehaviour]
    (@Deviation.mk (List UInt16) (Option (List UInt16)) leadingVGuard leadingVValidBehaviour)
    scalarsIn renderOut Fvdep.Semver.Parse.V1_0_0.parse leadingVWitness

/-- `build-dropped` (valid). -/
def buildClaim : Prop :=
  @Witness (List UInt16) (Option (List UInt16)) (List Char) (Option Version) textDomain
    [@Deviation.mk (List UInt16) (Option (List UInt16)) tooLongGuard tooLongValidBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt16)) unsafeCoreGuard unsafeCoreValidBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt16)) trimmedGuard trimmedValidBehaviour,
      @Deviation.mk (List UInt16) (Option (List UInt16)) leadingVGuard leadingVValidBehaviour]
    (@Deviation.mk (List UInt16) (Option (List UInt16)) buildGuard buildBehaviour) scalarsIn
    renderOut Fvdep.Semver.Parse.V1_0_0.parse buildWitness

/-- `compare` = `semver.compare@1.0.0` on its domain, `numeric-ids-rounded` applied. -/
def compareExact : Prop :=
  @Exact (Version × Version) Ordering (Version × Version) Ordering
    (@uncurry2 Version Version Ordering compare) compareDomain
    [@Deviation.mk (Version × Version) Ordering roundedGuard roundedBehaviour] pairIn orderOut
    (@uncurry2 Version Version Ordering Fvdep.Semver.Compare.V1_0_0.compare)

/-- `numeric-ids-rounded`. -/
def roundedClaim : Prop :=
  @Witness (Version × Version) Ordering (Version × Version) Ordering compareDomain []
    (@Deviation.mk (Version × Version) Ordering roundedGuard roundedBehaviour) pairIn orderOut
    (@uncurry2 Version Version Ordering Fvdep.Semver.Compare.V1_0_0.compare) roundedWitness

end Fvdep.Profiles.Npm.Semver.V1_0_0

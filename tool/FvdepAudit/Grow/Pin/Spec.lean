import FvdepAudit.Grow.Rank.Spec
import FvdepCore.Grow.Overview

/-! The growth plans' shared literals + small readings, written apart (contract
`docs/contracts/U13-growth.md` S1, S3–S7, A2, G1, G2, G4, I1, I5): the constants + readings the
plans' relations (`CommitRun`, `RankRun`, `NextRun`, …) read by name from the shipped code +
`GrowPinClaims` pins to their values or meanings; another shared helper has its own claim or is
named as data or presentation where it is shared. -/

namespace FvdepAudit.Grow.Pin.Spec

open FvdepCore FvdepCore.Grow

/-- G2: `rev-parse`'s stdout `b` for the commit text `s` — 40 lowercase hexadecimal bytes = `s`'s
characters, then LF, nothing else. -/
def CommitLineS (b : ByteArray) (s : String) : Prop :=
  ∃ hex : List UInt8,
    hex.length = 40 ∧
      (∀ x ∈ hex, 48 ≤ x.toNat ∧ x.toNat ≤ 57 ∨ 97 ≤ x.toNat ∧ x.toNat ≤ 102) ∧
      b.data.toList = hex ++ [10] ∧ s = String.ofList (hex.map fun x => Char.ofNat x.toNat)

/-- I1: the origin a registry request goes to, by ecosystem. -/
def originS : Text.Eco → String
  | .npm => "https://registry.npmjs.org/"
  | .crates => "https://index.crates.io/"
  | .pypi => "https://pypi.org/pypi/"

/-- I3: the origin a package archive comes from, by ecosystem. -/
def archiveOriginS : Text.Eco → String
  | .npm => "https://registry.npmjs.org/"
  | .crates => "https://static.crates.io/crates/"
  | .pypi => "https://files.pythonhosted.org/packages/"

/-- I3: the package archive's stored name, by ecosystem. -/
def fileS : Text.Eco → String
  | .npm => "package.tgz"
  | .crates => "package.crate"
  | .pypi => "package.whl"

/-- crates.io's index file of a lower-case name: one- and two-letter names under their length, three
under `3/` + the first letter, longer ones under their first + second two letters. -/
def indexPathS (cs : List Char) : List Char :=
  match cs.length with
  | 0 => []
  | 1 => ['1', '/'] ++ cs
  | 2 => ['2', '/'] ++ cs
  | 3 => ['3', '/'] ++ cs.take 1 ++ ['/'] ++ cs
  | _ => cs.take 2 ++ ['/'] ++ (cs.drop 2).take 2 ++ ['/'] ++ cs

/-- I1 + I5: a registry request's URL — npm: the package name with every `/` as `%2f`, `/`, then the
pinned version or `latest`; crates.io: the lower-case name's index file; PyPI: the name, `/` + the
version when pinned, `/json`. -/
def urlS (r : Req) : String :=
  originS r.eco ++
    match r.eco, r.ver with
    | .npm, v =>
      String.ofList (r.pkg.toList.flatMap fun c => if c = '/' then ['%', '2', 'f'] else [c]) ++
        "/" ++
        (match v with
        | some v => v
        | none => "latest")
    | .crates, _ => String.ofList (indexPathS (r.pkg.toList.map Char.toLower))
    | .pypi, some v => r.pkg ++ ("/" ++ v) ++ "/json"
    | .pypi, none => r.pkg ++ "/json"

/-- I3 + R2 (5): a package archive's identity — npm's in SHA-512, the others' in SHA-256. -/
def identityS (sha sha512 : ByteArray → String) (e : Text.Eco) (b : ByteArray) : String :=
  if e = .npm then "sha512:" ++ sha512 b else "sha256:" ++ sha b

end FvdepAudit.Grow.Pin.Spec

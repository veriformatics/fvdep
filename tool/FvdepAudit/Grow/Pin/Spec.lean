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

/-- I1 + I5: the version a registry request names — the pinned one, else `latest`. -/
def versionS (r : Req) :
    String := match r.ver with
  | some v => v
  | none => "latest"

/-- I1 + I5: a registry request's URL — the registry's origin, the package name with every `/` as
`%2f`, `/`, then `versionS`. -/
def urlS (r : Req) : String :=
  "https://registry.npmjs.org/" ++
    String.ofList (r.pkg.toList.flatMap fun c => if c = '/' then ['%', '2', 'f'] else [c]) ++
    "/" ++
    versionS r

end FvdepAudit.Grow.Pin.Spec

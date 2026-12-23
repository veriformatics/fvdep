import FvdepAudit.Library.Spec
import FvdepCore.Grow.Refs

/-! Spec for G4's ref listing (contract `docs/contracts/U13-growth.md` G4), written from the
contract apart from `FvdepCore.Grow.Refs`: git's measured `for-each-ref` layout under the format
`%(objectname) %(refname)`. The ascending order of git's lines = measured, no part of the layout; a
number's canonical spelling = the shipped `Ids.decimal` (U2's reference recursion, shared by every
spec). -/

namespace FvdepAudit.Grow.Refs.Spec

open FvdepCore.Grow.Refs FvdepAudit.Library.Spec

/-- G4: one ref as git prints it: its object name, SP, its full name, LF. -/
def lineS (r : Ref) : List UInt8 := r.oid ++ ascii " " ++ r.name ++ ascii "\n"

/-- G4: a whole listing: the refs' lines in order. -/
def layoutS (rs : List Ref) : List UInt8 := (rs.map lineS).flatten

/-- G4: a ref git prints: a 40-digit lowercase hex object name; a name under `refs/heads/` whose
every byte lies above the space + is not DEL (git's ref-name rule: no control character, space or
DEL; any byte ≥ 0x80). -/
def RefWF (r : Ref) : Prop :=
  r.oid.length = 40 ∧
    (∀ b ∈ r.oid, 48 ≤ b ∧ b ≤ 57 ∨ 97 ≤ b ∧ b ≤ 102) ∧
    (∃ rest, r.name = ascii "refs/heads/" ++ rest) ∧ ∀ b ∈ r.name, 32 < b ∧ b ≠ 127

/-- F3 + G4: growth's two ref families' name prefixes. -/
def familyS : Kind → List UInt8
  | .attempt => ascii "refs/heads/attempt/"
  | .admitted => ascii "refs/heads/admitted/"

end FvdepAudit.Grow.Refs.Spec

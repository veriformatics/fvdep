import FvdepCore.Lifecycle.Classify

/-! T2's relation written apart (contract `docs/contracts/U11-updates.md` T2 + O2 + D2): a node
list's proven steps (a version's first row names an older listed version through a `proven`
compat edge), the equivalence they generate (a path of proven steps, either direction), + the three
outcomes. A1 holds on a decoded feed that each compat edge names a listed version below its row's
version; the steps here state both, so `classify` reads any list. -/

namespace FvdepAudit.Lifecycle.Classify.Spec

open FvdepCore.Ids
open FvdepCore.Lifecycle (Node Relation)

/-- `x` = the first node of `ns` listing version `w`. -/
def FirstRow (ns : List Node) (w : EntryVersion) (x : Node) : Prop :=
  x.version = w ∧ ∃ pre post, ns = pre ++ x :: post ∧ ∀ y ∈ pre, y.version ≠ w

/-- T2's proven step `w → c`: `w`'s first row names `c` as its compat version with status
`proven`, `c` lies below `w` (U2's numeric order), `c` is a listed version. -/
def ProvenStep (ns : List Node) (w c : EntryVersion) : Prop :=
  (∃ x, FirstRow ns w x ∧ x.parent = some (c, .proven)) ∧ c.le w ∧ c ≠ w ∧ ∃ y ∈ ns, y.version = c

/-- Two versions joined by a path of proven steps, each step in either direction. -/
inductive Joined (ns : List Node) : EntryVersion → EntryVersion → Prop where
  | refl (u : EntryVersion) : Joined ns u u
  | step {u v : EntryVersion} : ProvenStep ns u v → Joined ns u v
  | symm {u v : EntryVersion} : Joined ns u v → Joined ns v u
  | trans {u v w : EntryVersion} : Joined ns u v → Joined ns v w → Joined ns u w

/-- T2's outcome for `u` + `v`: joined = `same`; else one major version = `notStated`; else
`major`. -/
def ClassS (ns : List Node) (u v : EntryVersion) : Relation → Prop
  | .same => Joined ns u v
  | .notStated => ¬Joined ns u v ∧ u.major = v.major
  | .major => ¬Joined ns u v ∧ u.major ≠ v.major

end FvdepAudit.Lifecycle.Classify.Spec

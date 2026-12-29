import Fvdep.Semver.Compare.V1_1_0
import Steps.Semver.Compare.Fields

namespace StepsProof.Semver.Compare.Fields

open Fvdep.Semver.Version.V1_0_0
open Steps.Semver.Compare.Fields (ident pre)

theorem ident_eq : ident = Fvdep.Semver.Compare.V1_1_0.ident := by
  funext a b
  cases a <;> cases b <;> rfl

theorem pre_eq (p q : List Ident) : pre p q = Fvdep.Semver.Compare.V1_1_0.pre p q := by
  cases p <;> cases q <;> simp only [pre, Fvdep.Semver.Compare.V1_1_0.pre, ident_eq]

/-- The comparison of two lists of three numbers, written out. -/
theorem numbers_eq (a b c x y z : Nat) (last : Ordering) :
    (Ord.compare [a, b, c] [x, y, z]).then last =
      (Ord.compare a x).then ((Ord.compare b y).then ((Ord.compare c z).then last)) := by
  show (List.compareLex Ord.compare [a, b, c] [x, y, z]).then last = _
  simp only [List.compareLex_cons_cons, List.compareLex_nil_nil, Ordering.then_assoc,
    Ordering.eq_then]

theorem compare : Steps.Semver.Compare.Fields.compare = Fvdep.Semver.Compare.V1_1_0.compare := by
  funext a b
  rw [Fvdep.Semver.Compare.V1_1_0.compare, numbers_eq, Steps.Semver.Compare.Fields.compare, pre_eq]
  cases Ord.compare a.major b.major <;> cases Ord.compare a.minor b.minor <;>
    cases Ord.compare a.patch b.patch <;>
    rfl

end StepsProof.Semver.Compare.Fields

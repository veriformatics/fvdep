import Fvdep.Semver.Version.V1_0_0

/-! What a correct comparison of two versions is (SemVer 2.0.0, section 11). -/

namespace Steps.Semver

open Fvdep.Semver.Version.V1_0_0 (Ident Version)

/-- `p` comes before `q`: at the first place where they differ, `p` has the lower element, or `p`
ends there. -/
def Before {α : Type} (Lower : α → α → Prop) (p q : List α) : Prop :=
  ∃ same restP restQ, p = same ++ restP ∧ q = same ++ restQ ∧
    match restP, restQ with
    | x :: _, y :: _ => Lower x y
    | [], _ :: _ => True
    | _, [] => False

/-- Numbers by value, words by character code, and a number before a word. -/
def LowerIdent : Ident → Ident → Prop
  | .num a, .num b => a < b
  | .num _, .alnum _ => True
  | .alnum _, .num _ => False
  | .alnum a, .alnum b => Before (fun x y : Char => x.toNat < y.toNat) a b

/-- The first difference in major, minor, patch decides. Without one, a pre-release comes before
its release, and two pre-releases follow their identifiers. Build metadata does not count. -/
def Precedes (a b : Version) : Prop :=
  Before (· < ·) [a.major, a.minor, a.patch] [b.major, b.minor, b.patch] ∨
    [a.major, a.minor, a.patch] = [b.major, b.minor, b.patch] ∧
      a.pre ≠ [] ∧ (b.pre = [] ∨ Before LowerIdent a.pre b.pre)

/-- A correct comparison: `lt` exactly when `a` precedes `b`, `gt` exactly when `b` precedes `a`. -/
def CorrectCompare (compare : Version → Version → Ordering) : Prop :=
  ∀ a b, (compare a b = .lt ↔ Precedes a b) ∧ (compare a b = .gt ↔ Precedes b a)

end Steps.Semver

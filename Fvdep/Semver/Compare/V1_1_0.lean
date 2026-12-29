import Fvdep.Semver.Version.V1_0_0

/-! `semver.compare@1.1.0`: SemVer 2.0.0 §11, the order of two versions. `Correct` is the statement.
`Precedes`, which it uses, says when one version comes before another. The versions are any values
of the type `Version`, even values that no text represents. -/

namespace Fvdep.Semver.Compare.V1_1_0

open Fvdep.Semver.Version.V1_0_0

/-- §11.4.1 to §11.4.3: when one identifier comes before another. Compare numbers by value. Compare
words character by character, in the order of the code points (for the text of a version, the ASCII
order). When one word ends before a difference, the shorter word comes first. A number comes before
every word. -/
def LowerIdent : Ident → Ident → Prop
  | .num a, .num b => a < b
  | .num _, .alnum _ => True
  | .alnum _, .num _ => False
  | .alnum a, .alnum b => a < b

/-- §11: `a` comes before `b`. The first difference in major, minor and patch decides. Without one,
a pre-release comes before its release. Between two pre-releases, the first different identifier
decides. When one list ends before a difference, the shorter list comes first. Build metadata does
not count. -/
def Precedes (a b : Version) : Prop :=
  [a.major, a.minor, a.patch] < [b.major, b.minor, b.patch] ∨
    [a.major, a.minor, a.patch] = [b.major, b.minor, b.patch] ∧
      a.pre ≠ [] ∧ (b.pre = [] ∨ List.Lex LowerIdent a.pre b.pre)

/-- A correct comparison answers `lt` exactly when `a` comes before `b`, and `gt` exactly when `b`
comes before `a`. So it answers `eq` when neither comes first. -/
def Correct (compare : Version → Version → Ordering) : Prop :=
  ∀ a b, (compare a b = .lt ↔ Precedes a b) ∧ (compare a b = .gt ↔ Precedes b a)

/-! ## The simplest program -/

def ident : Ident → Ident → Ordering
  | .num a, .num b => Ord.compare a b
  | .num _, .alnum _ => .lt
  | .alnum _, .num _ => .gt
  | .alnum a, .alnum b => Ord.compare a b

def pre : List Ident → List Ident → Ordering
  | [], [] => .eq
  | [], _ => .gt
  | _, [] => .lt
  | a, b => List.compareLex ident a b

def compare (a b : Version) : Ordering :=
  (Ord.compare [a.major, a.minor, a.patch] [b.major, b.minor, b.patch]).then (pre a.pre b.pre)

/-- A program is correct exactly when it gives the same result as `compare` for every input. -/
def oneResult : Prop := ∀ f, Correct f ↔ f = compare

end Fvdep.Semver.Compare.V1_1_0

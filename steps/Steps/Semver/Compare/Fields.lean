import Fvdep.Semver.Version.V1_0_0

namespace Steps.Semver.Compare.Fields

open Fvdep.Semver.Version.V1_0_0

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

/-- Compare the three numbers one after the other, without a list for them. -/
def compare (a b : Version) : Ordering :=
  match Ord.compare a.major b.major with
  | .eq =>
    match Ord.compare a.minor b.minor with
    | .eq =>
      match Ord.compare a.patch b.patch with
      | .eq => pre a.pre b.pre
      | answer => answer
    | answer => answer
  | answer => answer

end Steps.Semver.Compare.Fields

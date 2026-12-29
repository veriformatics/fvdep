import Fvdep.Semver.Version.V1_0_0

namespace Steps.Semver.Compare.S1

open Fvdep.Semver.Version.V1_0_0 (Ident Version)

def number (a b : Nat) : Ordering := if a < b then .lt else if a = b then .eq else .gt

/-- The first difference decides. A list that ends first comes first. -/
def lists {α : Type} (compare : α → α → Ordering) : List α → List α → Ordering
  | x :: xs, y :: ys => (compare x y).then (lists compare xs ys)
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | [], [] => .eq

def ident : Ident → Ident → Ordering
  | .num a, .num b => number a b
  | .num _, .alnum _ => .lt
  | .alnum _, .num _ => .gt
  | .alnum a, .alnum b => lists (fun x y : Char => number x.toNat y.toNat) a b

def pre : List Ident → List Ident → Ordering
  | [], [] => .eq
  | [], _ :: _ => .gt
  | _ :: _, [] => .lt
  | a, b => lists ident a b

def compare (a b : Version) : Ordering :=
  (number a.major b.major).then <|
    (number a.minor b.minor).then <| (number a.patch b.patch).then (pre a.pre b.pre)

end Steps.Semver.Compare.S1

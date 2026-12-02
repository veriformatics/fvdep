/-! The constructs `fvdep brief`'s implementation rules name as allowed, each in use (contract U8
R4: brief's rules text, bound to the table by this fixture's acceptance). -/

namespace Witness.Brief

universe u

section
variable (α : Type u)

def same (a : α) : α := a
end

open Nat

abbrev Word := List Char

structure Point where
  x : Nat
  y : Nat
  deriving DecidableEq, Repr, BEq, Hashable, Ord, Inhabited

class Sized (α : Type) where
  size : α → Nat

inductive Shape where
  | dot
  | box (w h : Nat)
  deriving DecidableEq, Repr, BEq, Hashable, Ord, Inhabited

instance : Sized Shape where
  size s :=
    match s with
    | .dot => 0
    | .box w h => w * h

mutual
  def isEven : Nat → Bool
    | 0 => true
    | n + 1 => isOdd n
  def isOdd : Nat → Bool
    | 0 => false
    | n + 1 => isEven n
end

private def hidden : Nat := 1

protected def Point.origin : Point := ⟨hidden, 0⟩

def halve (n : Nat) : Nat :=
  if 1 < n then halve (n - 2) + 1 else 0
termination_by n
decreasing_by
  all_goals (omega)

def third (n : Nat) : Nat :=
  if 2 < n then third (n - 3) + 1 else 0
termination_by n
decreasing_by
  · omega

def countDown : Nat → Nat
  | 0 => 0
  | 1 => countDown 0
  | Nat.succ (Nat.succ n) => n
termination_by n => n
decreasing_by decide

end Witness.Brief

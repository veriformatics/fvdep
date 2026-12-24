import FvdepCore.Index.ByName

/-! Proofs: a name-indexed list answers as the list itself (contract `docs/contracts/U4-library.md`
C8's facts). -/

namespace FvdepAudit.Index.ByName.Proof

open Lean (Name)
open FvdepCore.Index

theorem find_first (α : Type) (key : α → Name) (xs : List α) (i : ByName key xs) (n : Name)
    (p : α → Bool) : i.find? n p = xs.find? fun x => key x == n && p x := i.find?_eq n p

theorem first_first (α : Type) (key : α → Name) (xs : List α) (i : ByName key xs) (n : Name) :
    i.first? n = xs.find? fun x => key x == n := i.first?_eq n

end FvdepAudit.Index.ByName.Proof

import Std.Data.HashMap

/-! A label trie shared by the lock readers' location walks (`docs/contracts/U12-scan.md` F1 N6:
the importer paths a `link:` reference reaches): node 0 = the root; `next` maps each (node,
label) to its child; per node its parent + label. -/

namespace FvdepCore.Scan

/-- A trie over labels `L`: `next` = each (node, label) → its child; per node its parent + label
(the root's own: 0 + a placeholder). -/
structure Trie (L : Type) [BEq L] [Hashable L] where
  next : Std.HashMap (Nat × L) Nat
  par : Array Nat
  lab : Array L

namespace Trie

variable {L : Type} [BEq L] [Hashable L]

/-- The trie of the root alone (`root` = the root's placeholder label). -/
def empty (root : L) : Trie L := ⟨{}, #[0], #[root]⟩

/-- Node `i`'s child by label `l`, created when absent (the fields destructured first: each update
then owns its map or array instead of copying it). -/
def child (t : Trie L) (i : Nat) (l : L) : Trie L × Nat :=
  let ⟨next, par, lab⟩ := t
  match next[(i, l)]? with
  | some j => (⟨next, par, lab⟩, j)
  | none =>
    let n := par.size
    (⟨next.insert (i, l) n, par.push i, lab.push l⟩, n)

/-- One more label down a path. -/
def step (ti : Trie L × Nat) (l : L) : Trie L × Nat :=
  let (t, i) := ti
  t.child i l

/-- A label path's node from node `i`, its nodes created as needed. -/
def insertFrom (t : Trie L) (i : Nat) (p : List L) : Trie L × Nat := p.foldl step (t, i)

end Trie

end FvdepCore.Scan

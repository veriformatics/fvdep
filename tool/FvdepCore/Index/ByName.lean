import Lean.Data.Name
import Std.Data.HashMap.Basic
import Std.Data.HashMap.Lemmas

/-! A list's elements looked up by name in constant time, beside the list the claims state
(contract `docs/contracts/U4-library.md` C8's facts): the map holds, under each name, exactly the
list's elements of that name in the list's order, so a lookup = the list's first match. -/

namespace FvdepCore.Index

open Lean

/-- `xs` by `key`: under each name, its elements in `xs`' order. -/
structure ByName {α : Type} (key : α → Name) (xs : List α) where
  map : Std.HashMap Name (List α)
  exact : ∀ n, map.getD n [] = xs.filter fun x => key x == n

/-- The map of a list, built once from its end. -/
def ByName.build {α : Type} (key : α → Name) (xs : List α) : Std.HashMap Name (List α) :=
  xs.foldr (fun x m => m.insert (key x) (x :: m.getD (key x) [])) ∅

theorem ByName.build_exact {α : Type} (key : α → Name) (xs : List α) (n : Name) :
    (build key xs).getD n [] = xs.filter fun x => key x == n := by
  induction xs with
  | nil => simp [build]
  | cons x xs
    ih =>
    have hs :
      build key (x :: xs) = (build key xs).insert (key x) (x :: (build key xs).getD (key x) []) :=
      rfl
    rw [hs, Std.HashMap.getD_insert]
    by_cases h : key x == n
    · have e : key x = n := by simpa using h
      subst e
      simp [ih]
    · simp [h, ih]

/-- A list, indexed. -/
def ByName.of {α : Type} (key : α → Name) (xs : List α) : ByName key xs :=
  ⟨build key xs, build_exact key xs⟩

/-- The first element named `n` that meets `p`. -/
def ByName.find? {α : Type} {key : α → Name} {xs : List α} (i : ByName key xs) (n : Name)
    (p : α → Bool) : Option α := (i.map.getD n []).find? p

/-- An indexed lookup = the list's first match. -/
theorem ByName.find?_eq {α : Type} {key : α → Name} {xs : List α} (i : ByName key xs) (n : Name)
    (p : α → Bool) : i.find? n p = xs.find? fun x => key x == n && p x := by
  rw [find?, i.exact, List.find?_filter]
  congr 1

/-- The first element named `n`. -/
def ByName.first? {α : Type} {key : α → Name} {xs : List α} (i : ByName key xs) (n : Name) :
    Option α := (i.map.getD n []).head?

/-- An indexed lookup by name alone = the list's first match. -/
theorem ByName.first?_eq {α : Type} {key : α → Name} {xs : List α} (i : ByName key xs) (n : Name) :
    i.first? n = xs.find? fun x => key x == n := by rw [first?, i.exact, List.head?_filter]

end FvdepCore.Index

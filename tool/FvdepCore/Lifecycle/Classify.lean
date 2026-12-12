import FvdepCore.Lifecycle.Feed

/-! U11 T2: the relation between two versions of one operation id (contract
`docs/contracts/U11-updates.md` O2 + D2) — `same` when a path of compat edges joins them with every
step `proven`; else `notStated` for one major version; else `major`. A row names at most one older
version, so the proven steps form a forest: `root` climbs a version's proven steps to the top of
its tree, and two versions are joined exactly when their roots agree (claim `classifyExact`). -/

namespace FvdepCore.Lifecycle

open FvdepCore.Ids
open FvdepCore.Index (Status)

/-- One listed version of an operation id + its compat edge (the older version, C5's status). -/
structure Node where
  version : EntryVersion
  parent : Option (EntryVersion × Status)
  deriving DecidableEq, Repr

/-- T2: `w`'s proven step — the compat edge of `w`'s first row, `proven`, naming a listed version
below `w`. -/
def edge (ns : List Node) (w : EntryVersion) : Option EntryVersion :=
  match (ns.find? (·.version == w)).bind (·.parent) with
  | some (c, .proven) => if c.cmp w == .lt && ns.any (·.version == c) then some c else none
  | _ => none

/-- The listed versions below `w` (the climb's measure). -/
def below (ns : List Node) (w : EntryVersion) : Nat :=
  (ns.filter fun x => x.version.cmp w == .lt).length

theorem cmp_lt_iff (a b : EntryVersion) : a.cmp b = .lt ↔ a.le b ∧ a ≠ b := by
  have h := EntryVersion.cmp_spec a b
  constructor
  · intro hl
    refine
      ⟨h.1.mp
          (by
            rw [hl]; decide),
        fun e => ?_⟩
    rw [h.2.mpr e] at hl
    exact absurd hl (by decide)
  · rintro ⟨hle, hne⟩
    cases hc : a.cmp b with
    | lt => rfl
    | eq => exact absurd (h.2.mp hc) hne
    | gt => exact absurd hc (h.1.mpr hle)

theorem cmp_lt_trans {a b c : EntryVersion} (h₁ : a.cmp b = .lt) (h₂ : b.cmp c = .lt) :
    a.cmp c = .lt := by
  rw [cmp_lt_iff] at h₁ h₂ ⊢
  refine ⟨EntryVersion.le_trans a b c h₁.1 h₂.1, fun e => ?_⟩
  subst e
  exact h₂.2 (EntryVersion.le_antisymm _ _ h₂.1 h₁.1)

theorem cmp_lt_irrefl (a : EntryVersion) : a.cmp a ≠ .lt := fun h => ((cmp_lt_iff a a).mp h).2 rfl

theorem length_filter_mono {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length
  | [], _ => Nat.le_refl _
  | x :: xs, h => by
    have ih := length_filter_mono p q xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    by_cases hp : p x = true
    · have hq : q x = true := h x (by simp) hp
      simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons]
      omega
    · by_cases hq : q x = true
      · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        omega
      · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte]
        omega

theorem length_filter_lt {α : Type} (p q : α → Bool) :
    ∀ l : List α,
      (∀ x ∈ l, p x = true → q x = true) →
        ∀ y ∈ l, q y = true → p y = false → (l.filter p).length < (l.filter q).length
  | [], _, _, hy, _, _ => absurd hy (by simp)
  | x :: xs, h, y, hy, hq, hp => by
    have hm := length_filter_mono p q xs fun z hz => h z (List.mem_cons_of_mem _ hz)
    rw [List.mem_cons] at hy
    rcases hy with rfl | hy
    · simp only [List.filter_cons, hp, hq, ↓reduceIte, Bool.false_eq_true, List.length_cons]
      omega
    · have ih := length_filter_lt p q xs (fun z hz => h z (List.mem_cons_of_mem _ hz)) y hy hq hp
      by_cases hpx : p x = true
      · have hqx : q x = true := h x (by simp) hpx
        simp only [List.filter_cons, hpx, hqx, ↓reduceIte, List.length_cons]
        omega
      · by_cases hqx : q x = true
        · simp only [List.filter_cons, hpx, hqx, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
        · simp only [List.filter_cons, hpx, hqx, Bool.false_eq_true, ↓reduceIte]
          omega

/-- A proven step from `w` lands on a listed version below `w`. -/
theorem edge_some {ns : List Node} {w c : EntryVersion} (h : edge ns w = some c) :
    (ns.find? (·.version == w)).bind (·.parent) = some (c, .proven) ∧
      c.cmp w = .lt ∧ ns.any (·.version == c) = true := by
  unfold edge at h
  split at h
  · rename_i c' hb
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨hb, hc.1, hc.2⟩
    · cases h
  · cases h

/-- The climb's measure drops at a listed version below `w` (any step of the forest). -/
theorem below_lt {ns : List Node} {w c : EntryVersion} (hl : c.cmp w = .lt)
    (ha : ns.any (·.version == c) = true) : below ns c < below ns w := by
  obtain ⟨x, hx, hxc⟩ := List.any_eq_true.mp ha
  have hxc' : x.version = c := by simpa using hxc
  unfold below
  refine length_filter_lt _ _ ns (fun y _ hy => ?_) x hx ?_ ?_
  · simp only [beq_iff_eq] at hy ⊢
    exact cmp_lt_trans hy hl
  · simp only [beq_iff_eq, hxc']
    exact hl
  · simp only [hxc', beq_eq_false_iff_ne, ne_eq]
    exact cmp_lt_irrefl c

/-- The climb's measure drops along a proven step. -/
theorem edge_below {ns : List Node} {w c : EntryVersion} (h : edge ns w = some c) :
    below ns c < below ns w := below_lt (edge_some h).2.1 (edge_some h).2.2

/-- T2: the top of `w`'s proven tree — `w` climbed along proven steps. -/
def root (ns : List Node) (w : EntryVersion) : EntryVersion :=
  match h : edge ns w with
  | some c =>
    have : below ns c < below ns w := edge_below h
    root ns c
  | none => w
termination_by below ns w

/-- T2's relation between two versions of one id. -/
inductive Relation where
  | same
  | notStated
  | major
  deriving DecidableEq, Repr

/-- T2: one proven tree = `same`; else one major version = `notStated`; else `major`. -/
def classify (ns : List Node) (u v : EntryVersion) : Relation :=
  if root ns u == root ns v then .same else if u.major == v.major then .notStated else .major

/-- O3 + D2's words for a relation (interface §3). -/
def Relation.phrase : Relation → String
  | .same => "same behaviour (proven)"
  | .notStated => "compatibility not stated"
  | .major => "major version: prove again"

/-- O2: an id's nodes in a feed — its operation rows in feed order, each version + compat edge. -/
def nodesOf (f : Feed) (m : ModuleId) : List Node :=
  (f.operations.filter (·.id == m)).map fun o =>
    ⟨o.version, o.compat.map fun c => (c.version, c.status)⟩

/-- D2: an id's nodes in an index — its operation rows in index order, each version + compat
edge. -/
def nodesOfIndex (i : FvdepCore.Index.IndexFile) (m : ModuleId) : List Node :=
  (i.operations.filter (·.id == m)).map fun o =>
    ⟨o.version, o.compat.map fun c => (c.version, c.status)⟩

end FvdepCore.Lifecycle

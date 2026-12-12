import FvdepAudit.Lifecycle.Classify.Spec

/-! T2's `classify` = its relation written apart (claim `classifyExact`): a proven step = `edge`;
`root` climbs to a version joined with the start; joined versions share their root. -/

namespace FvdepAudit.Lifecycle.Classify.Proof

open FvdepCore.Ids
open FvdepCore.Lifecycle (Node Relation edge root classify below edge_below edge_some cmp_lt_iff)
open FvdepAudit.Lifecycle.Classify.Spec

theorem find_first (ns : List Node) (w : EntryVersion) (x : Node) :
    ns.find? (·.version == w) = some x ↔ FirstRow ns w x := by
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨h1, pre, post, h2, h3⟩
    exact ⟨by simpa using h1, pre, post, h2, fun y hy => by simpa using h3 y hy⟩
  · rintro ⟨h1, pre, post, h2, h3⟩
    exact ⟨by simpa using h1, pre, post, h2, fun y hy => by simpa using h3 y hy⟩

/-- A proven step = `edge`'s answer. -/
theorem edge_iff (ns : List Node) (w c : EntryVersion) :
    edge ns w = some c ↔ ProvenStep ns w c := by
  constructor
  · intro h
    obtain ⟨hb, hl, ha⟩ := edge_some h
    obtain ⟨x, hx, hp⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨y, hy, hyc⟩ := List.any_eq_true.mp ha
    have hlt := (cmp_lt_iff c w).mp hl
    exact ⟨⟨x, (find_first ns w x).mp hx, hp⟩, hlt.1, hlt.2, y, hy, by simpa using hyc⟩
  · rintro ⟨⟨x, hx, hp⟩, hle, hne, y, hy, hyc⟩
    have hf := (find_first ns w x).mpr hx
    have hl : c.cmp w = .lt := (cmp_lt_iff c w).mpr ⟨hle, hne⟩
    have ha : ns.any (·.version == c) = true := List.any_eq_true.mpr ⟨y, hy, by simpa using hyc⟩
    unfold edge
    simp only [hf, Option.bind_some, hp, hl, ha, Bool.and_self, ↓reduceIte, beq_self_eq_true]

theorem root_some {ns : List Node} {w c : EntryVersion} (h : edge ns w = some c) :
    root ns w = root ns c := by
  rw [root.eq_def]
  split
  · rename_i c' hc
    rw [h] at hc
    cases hc
    rfl
  · rename_i hn
    rw [h] at hn
    cases hn

theorem root_none {ns : List Node} {w : EntryVersion} (h : edge ns w = none) : root ns w = w := by
  rw [root.eq_def]
  split
  · rename_i c' hc
    rw [h] at hc
    cases hc
  · rfl

/-- `root` climbs to a version joined with the start. -/
theorem joined_root (ns : List Node) (w : EntryVersion) : Joined ns w (root ns w) := by
  match h : edge ns w with
  | some c =>
    have := edge_below h
    rw [root_some h]
    exact .trans (.step ((edge_iff ns w c).mp h)) (joined_root ns c)
  | none =>
    rw [root_none h]
    exact .refl w
termination_by below ns w

theorem root_eq_of_joined {ns : List Node} {u v : EntryVersion} (h : Joined ns u v) :
    root ns u = root ns v := by
  induction h with
  | refl => rfl
  | step hs => exact root_some ((edge_iff _ _ _).mpr hs)
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Joined ↔ one root. -/
theorem joined_iff (ns : List Node) (u v : EntryVersion) :
    Joined ns u v ↔ root ns u = root ns v := by
  constructor
  · exact root_eq_of_joined
  · intro h
    have hu := joined_root ns u
    have hv := joined_root ns v
    rw [h] at hu
    exact .trans hu (.symm hv)

/-- U11 T2 `classifyExact`: `classify` = T2's outcome written apart (`ClassS`: a path of proven
steps = `same`; else one major version = `notStated`; else `major`). -/
theorem classify_exact (ns : List Node) (u v : EntryVersion) (r : Relation) :
    classify ns u v = r ↔ ClassS ns u v r := by
  unfold classify
  by_cases hj : root ns u = root ns v
  · have hJ := (joined_iff ns u v).mpr hj
    simp only [hj, beq_self_eq_true, ↓reduceIte]
    cases r <;> simp [ClassS, hJ]
  · have hJ : ¬Joined ns u v := fun h => hj ((joined_iff ns u v).mp h)
    have hb : (root ns u == root ns v) = false := by simpa using hj
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    by_cases hm : u.major = v.major
    · simp only [hm, beq_self_eq_true, ↓reduceIte]
      cases r <;> simp [ClassS, hJ, hm]
    · have hm' : (u.major == v.major) = false := by simpa using hm
      simp only [hm', Bool.false_eq_true, ↓reduceIte]
      cases r <;> simp [ClassS, hJ, hm]

end FvdepAudit.Lifecycle.Classify.Proof

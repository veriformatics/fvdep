import FvdepAudit.Lifecycle.Classify.Proof
import FvdepAudit.Workflow.Outdated.Spec

/-! O2's row = its statement written apart (claim `outdatedRows`): the highest candidate (U2's
order), its classification (T2 through `classifyExact`), P8's retraction of the pinned version. -/

namespace FvdepAudit.Workflow.Outdated.Proof

open FvdepCore FvdepCore.Ids FvdepCore.Status FvdepCore.Lifecycle
open FvdepCore.Workflow.Outdated (Kind Row highest candidates kindOf outdatedRow)
open FvdepAudit.Workflow.Outdated.Spec

theorem le_refl (x : EntryVersion) : x.le x := (EntryVersion.le_total x x).elim id id

theorem highest_none (xs : List EntryVersion) : highest xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [highest]
  | cons x xs =>
    constructor
    · intro h
      exfalso
      simp only [highest] at h
      rcases hh : highest xs with _ | y
      · simp [hh] at h
      · by_cases hc : x.cmp y = .lt <;> simp [hh, hc] at h
    · intro h
      cases h

theorem highest_some {xs : List EntryVersion} {l : EntryVersion} (h : highest xs = some l) :
    l ∈ xs ∧ ∀ x ∈ xs, x.le l := by
  induction xs generalizing l with
  | nil => simp [highest] at h
  | cons x xs ih =>
    simp only [highest] at h
    rcases hh : highest xs with _ | y
    · simp only [hh, Option.some.injEq] at h
      subst h
      rw [(highest_none xs).mp hh]
      refine ⟨List.mem_singleton.mpr rfl, fun z hz => ?_⟩
      rw [List.mem_singleton] at hz
      subst hz
      exact le_refl _
    · obtain ⟨hy, hall⟩ := ih hh
      by_cases hc : x.cmp y = .lt
      · have hl : y = l := by simpa [hh, hc] using h
        subst hl
        refine ⟨List.mem_cons_of_mem _ hy, fun z hz => ?_⟩
        rw [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact ((FvdepCore.Lifecycle.cmp_lt_iff z y).mp hc).1
        · exact hall z hz
      · have hl : x = l := by simpa [hh, hc] using h
        subst hl
        have hyx : y.le x := by
          rcases EntryVersion.le_total x y with hxy | hyx
          · by_cases e : x = y
            · subst e
              exact le_refl _
            · exact absurd ((FvdepCore.Lifecycle.cmp_lt_iff x y).mpr ⟨hxy, e⟩) hc
          · exact hyx
        refine ⟨List.mem_cons_self, fun z hz => ?_⟩
        rw [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact le_refl _
        · exact EntryVersion.le_trans z y x (hall z hz) hyx

theorem mem_candidates (v : Feed) (s : Snapshot) (m : ModuleId) (x : EntryVersion) :
    x ∈ candidates v s m ↔ Candidate v s m x := by
  unfold candidates Candidate
  simp only [List.mem_filter, List.mem_map, beq_iff_eq, Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨⟨o, ⟨ho, hm⟩, rfl⟩, hr⟩
    exact ⟨⟨o, ho, hm, rfl⟩, hr⟩
  · rintro ⟨⟨o, ho, hm, rfl⟩, hr⟩
    exact ⟨⟨o, ⟨ho, hm⟩, rfl⟩, hr⟩

theorem latest_spec (v : Feed) (s : Snapshot) (m : ModuleId) :
    LatestS v s m (highest (candidates v s m)) := by
  rcases h : highest (candidates v s m) with _ | l
  · show ∀ x, ¬Candidate v s m x
    intro x hx
    have hm := (mem_candidates v s m x).mpr hx
    rw [(highest_none _).mp h] at hm
    simp at hm
  · obtain ⟨hl, hall⟩ := highest_some h
    exact ⟨(mem_candidates v s m l).mp hl, fun x hx => hall x ((mem_candidates v s m x).mpr hx)⟩

theorem latest_unique {v : Feed} {s : Snapshot} {m : ModuleId} {a b : Option EntryVersion}
    (ha : LatestS v s m a) (hb : LatestS v s m b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some l =>
      simp only [LatestS] at ha hb
      exact absurd hb.1 (ha l)
  | some k =>
    cases b with
    | none =>
      simp only [LatestS] at ha hb
      exact absurd ha.1 (hb k)
    | some l =>
      simp only [LatestS] at ha hb
      exact congrArg some (EntryVersion.le_antisymm k l (hb.2 k ha.1) (ha.2 l hb.1))

theorem nodesOf_eq (v : Feed) (m : ModuleId) : nodesOf v m = nodesS v m := rfl

theorem kindOf_spec (v : Feed) (m : ModuleId) (fresh : Bool) (p l : EntryVersion) :
    KindS v m fresh p l (kindOf v m fresh p l) := by
  unfold kindOf
  by_cases he : l = p
  · subst he
    cases fresh <;> simp [KindS]
  · have hb : (l == p) = false := by simpa using he
    simp only [hb, Bool.false_eq_true, ↓reduceIte, KindS]
    rw [nodesOf_eq]
    exact ⟨he, (FvdepAudit.Lifecycle.Classify.Proof.classify_exact _ _ _ _).mp rfl⟩

theorem kind_unique {v : Feed} {m : ModuleId} {fresh : Bool} {p l : EntryVersion} {k₁ k₂ : Kind}
    (h₁ : KindS v m fresh p l k₁) (h₂ : KindS v m fresh p l k₂) : k₁ = k₂ := by
  cases k₁ with
  | related r₁ =>
    cases k₂ with
    | related r₂ =>
      simp only [KindS] at h₁ h₂
      have e₁ := (FvdepAudit.Lifecycle.Classify.Proof.classify_exact _ _ _ r₁).mpr h₁.2
      have e₂ := (FvdepAudit.Lifecycle.Classify.Proof.classify_exact _ _ _ r₂).mpr h₂.2
      rw [← e₁, ← e₂]
    | upToDate =>
      simp only [KindS] at h₁ h₂
      exact absurd h₂.1 h₁.1
    | cachedEqual =>
      simp only [KindS] at h₁ h₂
      exact absurd h₂.1 h₁.1
  | upToDate =>
    cases k₂ with
    | related r₂ =>
      simp only [KindS] at h₁ h₂
      exact absurd h₁.1 h₂.1
    | upToDate => rfl
    | cachedEqual =>
      simp only [KindS] at h₁ h₂
      cases h₁.2.symm.trans h₂.2
  | cachedEqual =>
    cases k₂ with
    | related r₂ =>
      simp only [KindS] at h₁ h₂
      exact absurd h₁.1 h₂.1
    | upToDate =>
      simp only [KindS] at h₁ h₂
      cases h₁.2.symm.trans h₂.2
    | cachedEqual => rfl

theorem latest_eq {v : Feed} {s : Snapshot} {m : ModuleId} {fresh : Bool} {p : EntryVersion}
    {a b : Option (EntryVersion × Kind)} (ha : LatestS v s m (a.map (·.1)))
    (hb : LatestS v s m (b.map (·.1))) (ka : ∀ l k, a = some (l, k) → KindS v m fresh p l k)
    (kb : ∀ l k, b = some (l, k) → KindS v m fresh p l k) : a = b := by
  have e := latest_unique ha hb
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some y => simp at e
  | some x =>
    cases b with
    | none => simp at e
    | some y =>
      obtain ⟨l₁, k₁⟩ := x
      obtain ⟨l₂, k₂⟩ := y
      simp only [Option.map_some, Option.some.injEq] at e
      subst e
      rw [kind_unique (ka l₁ k₁ rfl) (kb l₁ k₂ rfl)]

theorem fst_map (o : Option EntryVersion) (f : EntryVersion → Kind) :
    (o.map fun l => (l, f l)).map (·.1) = o := by cases o <;> rfl

theorem row_spec (v : Feed) (s : Snapshot) (fresh : Bool) (m : ModuleId) (p : EntryVersion) :
    RowS v s fresh m p (outdatedRow v s fresh m p) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · show
      LatestS v s m
        (((highest (candidates v s m)).map fun l => (l, kindOf v m fresh p l)).map (·.1))
    rw [fst_map]
    exact latest_spec v s m
  · intro l k h
    simp only [outdatedRow, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨l', -, rfl, rfl⟩ := h
    exact kindOf_spec v m fresh p l'

/-- U11 O2 `outdatedRows`: `outdatedRow` = O2's row written apart — the latest candidate (a
version V lists for the module that P8 leaves unretracted) + its classification, P8's retraction of
the pinned version. -/
theorem outdated_rows (v : Feed) (s : Snapshot) (fresh : Bool) (m : ModuleId) (p : EntryVersion)
    (r : Row) : outdatedRow v s fresh m p = r ↔ RowS v s fresh m p r := by
  constructor
  · rintro rfl
    exact row_spec v s fresh m p
  · intro h
    obtain ⟨rm, rp, rl, rr⟩ := r
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    obtain ⟨-, -, -, g4, g5⟩ := row_spec v s fresh m p
    have hl : (outdatedRow v s fresh m p).latest = rl := latest_eq g4 h4 g5 h5
    simp only at h1 h2 h3
    subst h1 h2 h3 hl
    rfl

end FvdepAudit.Workflow.Outdated.Proof

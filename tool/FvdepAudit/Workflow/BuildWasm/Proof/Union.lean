import FvdepAudit.Wasm.Slice.Proof.Program
import FvdepAudit.Workflow.BuildWasm.Spec

/-! R4 (contract `docs/contracts/U21-wasm.md`): `union` = every path of the modules' files once, by
its text, with the one content that every holder has; else the first path with two contents, its
first holder + the first after it that differs. -/

namespace FvdepAudit.Workflow.BuildWasm.Proof

open FvdepCore.Workflow.BuildWasm (Held content union)
open FvdepAudit.Workflow.BuildWasm.Spec
open FvdepAudit.Wasm.Slice.Proof (mapM_ok mapM_error)

/-- The paths that `union` walks: every one, once, in the order of their texts. -/
def paths (fs : List Held) : List String :=
  (fs.map (·.path)).eraseDups.mergeSort fun a b => decide (a ≤ b)

theorem mem_paths (fs : List Held) (p : String) : p ∈ paths fs ↔ ∃ f ∈ fs, f.path = p := by
  unfold paths
  rw [List.mem_mergeSort, List.mem_eraseDups, List.mem_map]

theorem eraseDups_nodup : ∀ l : List String, l.eraseDups.Nodup
  | [] => by simp
  | a :: l => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, eraseDups_nodup _⟩
    rw [List.mem_eraseDups, List.mem_filter]
    simp
termination_by l => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem paths_nodup (fs : List Held) : (paths fs).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr (eraseDups_nodup _)

theorem paths_sorted (fs : List Held) : (paths fs).Pairwise (· ≤ ·) := by
  have h :=
    List.pairwise_mergeSort (le := fun a b : String => decide (a ≤ b))
      (fun a b c h1 h2 => by
        simp only [decide_eq_true_eq] at h1 h2 ⊢
        exact Std.le_trans h1 h2)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact Std.le_total ..)
      (fs.map (·.path)).eraseDups
  exact h.imp fun h => by simpa using h

theorem content_path {fs : List Held} {p : String} {x : FvdepCore.Wasm.Slice.File}
    (h : content fs p = .ok x) : x.1 = p := by
  unfold content at h
  split at h
  · simp only [Except.ok.injEq] at h
    rw [← h]
  · split at h
    · cases h
    · simp only [Except.ok.injEq] at h
      rw [← h]

/-- A path with one content: every holder has it. -/
theorem content_ok {fs : List Held} {p : String} {b : ByteArray} (h : content fs p = .ok (p, b))
    (hp : ∃ f ∈ fs, f.path = p) :
    (∃ f ∈ fs, f.path = p ∧ f.bytes = b) ∧ ∀ f ∈ fs, f.path = p → f.bytes = b := by
  unfold content at h
  split at h
  · rename_i hf
    obtain ⟨f, hm, rfl⟩ := hp
    exact absurd (List.filter_eq_nil_iff.mp hf f hm) (by simp)
  · rename_i f rest hf
    have hmem : ∀ x, x ∈ f :: rest ↔ x ∈ fs ∧ x.path = p := fun x => by
      rw [← hf, List.mem_filter, beq_iff_eq]
    split at h
    · cases h
    · rename_i hn
      simp only [Except.ok.injEq, Prod.mk.injEq, true_and] at h
      subst h
      have hfirst := (hmem f).mp List.mem_cons_self
      refine ⟨⟨f, hfirst.1, hfirst.2, rfl⟩, fun g hg hgp => ?_⟩
      have := (hmem g).mpr ⟨hg, hgp⟩
      rw [List.mem_cons] at this
      rcases this with rfl | hr
      · rfl
      · have hx := List.find?_eq_none.mp hn g hr
        simpa using hx

/-- U21 R4 `unionExact`. -/
theorem union_exact (fs : List Held) :
    (∀ files, union fs = .ok files → UnionS fs files) ∧
      ∀ path one two, union fs = .error (path, one, two) → DiffersS fs path one two := by
  constructor
  · intro files h
    have hm : (paths fs).map (content fs) = files.map .ok := mapM_ok h
    have hfst : files.map (·.1) = paths fs := by
      have h1 : ∀ x ∈ files, ∃ p ∈ paths fs, content fs p = .ok x := by
        intro x hx
        have : Except.ok x ∈ (paths fs).map (content fs) := by
          rw [hm]
          exact List.mem_map.mpr ⟨x, hx, rfl⟩
        obtain ⟨p, hp, he⟩ := List.mem_map.mp this
        exact ⟨p, hp, he⟩
      have hlen : files.length = (paths fs).length := by
        have := congrArg List.length hm
        simpa using this.symm
      refine List.ext_getElem (by simpa using hlen) fun n h2 h3 => ?_
      have h4 : (content fs (paths fs)[n]) = .ok files[n] := by
        have := congrArg (·[n]?) hm
        simp only [List.getElem?_map] at this
        rw [List.getElem?_eq_getElem h3,
          List.getElem?_eq_getElem (by simpa using h2 : n < files.length)] at this
        simpa using this
      simpa using content_path h4
    have hget : ∀ p b, (p, b) ∈ files → content fs p = .ok (p, b) ∧ p ∈ paths fs := by
      intro p b hx
      have : Except.ok (p, b) ∈ (paths fs).map (content fs) := by
        rw [hm]
        exact List.mem_map.mpr ⟨_, hx, rfl⟩
      obtain ⟨q, hq, he⟩ := List.mem_map.mp this
      have := content_path he
      simp only at this
      subst this
      exact ⟨he, hq⟩
    refine
      ⟨by
        rw [hfst]; exact paths_nodup fs, by
        rw [hfst]; exact paths_sorted fs, ?_, ?_⟩
    · intro p b hx
      obtain ⟨h1, h2⟩ := hget p b hx
      exact (content_ok h1 ((mem_paths fs p).mp h2)).1
    · intro f hf
      have hp : f.path ∈ files.map (·.1) := by
        rw [hfst]
        exact (mem_paths fs _).mpr ⟨f, hf, rfl⟩
      obtain ⟨⟨p, b⟩, hx, he⟩ := List.mem_map.mp hp
      simp only at he
      subst he
      have h1 := (hget _ b hx).1
      rw [(content_ok h1 ⟨f, hf, rfl⟩).2 f hf rfl]
      exact hx
  · intro path one two h
    obtain ⟨a, x, b, hs, ha, hx⟩ := mapM_error h
    change paths fs = _ at hs
    unfold content at hx
    split at hx
    · cases hx
    · rename_i f rest hf
      split at hx
      · rename_i g hg
        simp only [Except.error.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl, rfl⟩ := hx
        obtain ⟨l₁, l₂, rfl, h1, h2, h3⟩ := List.filter_eq_cons_iff.mp hf
        rw [← h3, List.find?_filter] at hg
        obtain ⟨h4, m₁, m₂, rfl, h5⟩ := List.find?_eq_some_iff_append.mp hg
        simp only [beq_iff_eq, bne_iff_ne, ne_eq, decide_eq_true_eq] at h4 h2
        refine ⟨⟨l₁, f, m₁, g, m₂, by simp, h2, h4.1, rfl, rfl, ?_, ?_, h4.2⟩, ?_⟩
        · intro y hy
          simpa using h1 y hy
        · intro y hy hp
          simpa [hp] using h5 y hy
        · intro p hp
          obtain ⟨u, hu, v, hv, rfl, hvp, hne⟩ := hp
          have hmem : u.path ∈ paths (l₁ ++ f :: (m₁ ++ g :: m₂)) :=
            (mem_paths _ _).mpr ⟨u, hu, rfl⟩
          rw [hs, List.mem_append, List.mem_cons] at hmem
          rcases hmem with hm | rfl | hm
          · obtain ⟨w, hw⟩ := ha _ hm
            obtain ⟨p, b⟩ := w
            have := content_path hw
            simp only at this
            subst this
            have h6 := (content_ok hw ⟨u, hu, rfl⟩).2
            exact absurd ((h6 u hu rfl).trans (h6 v hv hvp).symm) hne
          · exact Std.le_refl _
          · have h7 := paths_sorted (l₁ ++ f :: (m₁ ++ g :: m₂))
            rw [hs, List.pairwise_append] at h7
            exact (List.pairwise_cons.mp h7.2.1).1 _ hm
      · cases hx

end FvdepAudit.Workflow.BuildWasm.Proof

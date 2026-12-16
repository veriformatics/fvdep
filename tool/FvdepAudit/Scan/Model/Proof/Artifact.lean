import FvdepAudit.Package.Grammar.Proof
import FvdepAudit.Scan.Model.Spec

/-! `artifactExact`: the shipped artifact fact = K4's (`Spec.ArtifactS`). -/

namespace FvdepAudit.Scan.Model.Proof

open FvdepCore.Scan FvdepAudit.Scan.Model.Spec

theorem digestOf_some {alg : List Char} {a d : String} (hc : ':' ∉ alg) :
    digestOf alg a = some d ↔ a.toList = alg ++ ':' :: d.toList := by
  unfold digestOf
  constructor
  · intro h
    rcases hb : FvdepCore.Package.Grammar.brk ':' a.toList with ⟨x, _ | e⟩
    · simp [hb] at h
    · simp only [hb] at h
      split at h
      · rename_i hx
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨h1, -⟩ := FvdepAudit.Package.Grammar.Proof.brk_some hb
        simp only [beq_iff_eq] at hx
        subst hx
        rw [h1, String.toList_ofList]
      · simp at h
  · intro h
    rw [h, FvdepAudit.Package.Grammar.Proof.brk_append ':' alg _ hc]
    simp

theorem digest_iff {alg : List Char} {pre a d : String} (hc : ':' ∉ alg)
    (hpre : pre.toList = alg ++ [':']) : digestOf alg a = some d ↔ a = pre ++ d := by
  rw [digestOf_some hc, ← String.toList_inj, String.toList_append, hpre, List.append_assoc]
  simp

theorem digest512 {a d : String} :
    digestOf FvdepCore.Package.Grammar.sha512Chars a = some d ↔ a = "sha512:" ++ d :=
  digest_iff (by decide) (by decide)

theorem digest256 {a d : String} :
    digestOf FvdepCore.Package.Grammar.sha256Chars a = some d ↔ a = "sha256:" ++ d :=
  digest_iff (by decide) (by decide)

theorem append_cancel {pre d d' : String} (h : pre ++ d = pre ++ d') : d = d' := by
  rw [← String.toList_inj, String.toList_append, String.toList_append] at h
  exact String.toList_inj.mp (List.append_cancel_left h)

theorem tri_iff (d : String) (ds : List String) (hne : ds ≠ []) (r : Fact) :
    tri d ds = r ↔ (r = .holds ↔ ∀ x ∈ ds, x = d) ∧ (r = .differs ↔ d ∉ ds) := by
  have hex : ∃ x, x ∈ ds := List.exists_mem_of_ne_nil ds hne
  unfold tri
  cases hall : ds.all (· == d)
  · have hn : ¬∀ x ∈ ds, x = d := by
      intro h
      rw [List.all_eq_true.mpr (fun x hx => by simp [h x hx])] at hall
      exact Bool.noConfusion hall
    cases hc : ds.contains d
    · have hd : d ∉ ds := by simpa using hc
      cases r <;> simp [hn, hd]
    · have hd : d ∈ ds := by simpa using hc
      cases r <;> simp [hn, hd]
  · have ha : ∀ x ∈ ds, x = d := by simpa using hall
    obtain ⟨x, hx⟩ := hex
    have hd : d ∈ ds := ha x hx ▸ hx
    cases r <;> simp [hd] <;> exact ha

theorem filterMap_sha512 (toks : List (String × String)) :
    (toks.filterMap fun t => if t.1 == "sha512" then some t.2 else none) =
      (toks.filter fun t => decide (t.1 = "sha512")).map fun t => t.2 := by
  simp only [beq_iff_eq]
  induction toks with
  | nil => rfl
  | cons t ts ih => by_cases h : t.1 = "sha512" <;> simp [h, ih]

theorem mapM_id_some :
    ∀ (hs : List (Option String)) (xs : List String), hs.mapM id = some xs ↔ hs = xs.map some
  | [], xs => by cases xs <;> simp
  | h :: hs, xs => by
    cases h with
    | none => cases xs <;> simp [List.mapM_cons]
    | some y =>
      cases xs with
      | nil => rcases hm : hs.mapM id with _ | zs <;> simp [List.mapM_cons, hm]
      | cons x xs =>
        have ih := mapM_id_some hs xs
        simp only [List.map_cons, List.cons.injEq, Option.some.injEq]
        rw [← ih]
        rcases hm : hs.mapM id with _ | zs <;> simp [List.mapM_cons, hm]

/-- `artifactExact`. -/
theorem artifact_exact (a : String) (f : Facts) (r : Fact) :
    artifactFact a f = r ↔ ArtifactS a f r := by
  cases f with
  | sri comparable toks =>
    simp only [artifactFact, ArtifactS, filterMap_sha512]
    generalize (toks.filter fun t => decide (t.1 = "sha512")).map (fun t => t.2) = ds
    rcases hd : digestOf FvdepCore.Package.Grammar.sha512Chars a with _ | d
    · have hn : ¬∃ d, a = "sha512:" ++ d := fun ⟨d', h'⟩ => by
        rw [digest512.mpr h'] at hd
        simp at hd
      constructor
      · rintro rfl
        exact Or.inr ⟨fun ⟨_, _, h⟩ => hn h, rfl⟩
      · rintro (⟨d', h', -⟩ | ⟨-, rfl⟩)
        · exact absurd ⟨d', h'⟩ hn
        · rfl
    · have ha : a = "sha512:" ++ d := digest512.mp hd
      by_cases hok : comparable = true ∧ ds ≠ []
      · have hc : (!comparable || ds.isEmpty) = false := by simp [hok.1, hok.2]
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        rw [tri_iff d ds hok.2]
        constructor
        · intro h
          exact Or.inl ⟨d, ha, hok.1, hok.2, h⟩
        · rintro (⟨d', h', -, -, h⟩ | ⟨hno, -⟩)
          · rw [ha] at h'
            rw [append_cancel h']
            exact h
          · exact absurd ⟨hok.1, hok.2, d, ha⟩ hno
      · have hc : (!comparable || ds.isEmpty) = true := by cases hcmp : comparable <;> simp_all
        simp only [hc, ↓reduceIte]
        constructor
        · rintro rfl
          exact Or.inr ⟨fun ⟨h1, h2, _⟩ => hok ⟨h1, h2⟩, rfl⟩
        · rintro (⟨_, -, h1, h2, -⟩ | ⟨-, rfl⟩)
          · exact absurd ⟨h1, h2⟩ hok
          · rfl
  | checksum c =>
    simp only [artifactFact, ArtifactS]
    rcases hd : digestOf FvdepCore.Package.Grammar.sha256Chars a with _ | d
    · have hn : ¬∃ d, a = "sha256:" ++ d := fun ⟨d', h'⟩ => by
        rw [digest256.mpr h'] at hd
        simp at hd
      constructor
      · rintro rfl
        exact Or.inr ⟨fun ⟨d', _, h', _⟩ => hn ⟨d', h'⟩, rfl⟩
      · rintro (⟨d', _, h', -⟩ | ⟨-, rfl⟩)
        · exact absurd ⟨d', h'⟩ hn
        · rfl
    · have ha : a = "sha256:" ++ d := digest256.mp hd
      cases c with
      | none =>
        constructor
        · rintro rfl
          exact Or.inr ⟨fun ⟨_, _, _, h⟩ => by simp at h, rfl⟩
        · rintro (⟨_, _, -, h, -⟩ | ⟨-, rfl⟩)
          · simp at h
          · rfl
      | some
        x =>
        have key : ∀ d', a = "sha256:" ++ d' → d' = d := fun d' h' => by
          rw [ha] at h'
          exact (append_cancel h').symm
        constructor
        · intro h
          refine Or.inl ⟨d, x, ha, rfl, ?_⟩
          by_cases hx : x = d <;> cases r <;> simp_all
        · rintro (⟨d', x', h', hx', h1, h2⟩ | ⟨hno, -⟩)
          · rw [key d' h'] at h1 h2
            simp only [Option.some.injEq] at hx'
            subst hx'
            by_cases hx : x = d <;> cases r <;> simp_all
          · exact absurd ⟨d, x, ha, rfl⟩ hno
  | archives hs =>
    simp only [artifactFact, ArtifactS]
    rcases hd : digestOf FvdepCore.Package.Grammar.sha256Chars a with _ | d
    · have hn : ¬∃ d, a = "sha256:" ++ d := fun ⟨d', h'⟩ => by
        rw [digest256.mpr h'] at hd
        simp at hd
      constructor
      · rintro rfl
        exact Or.inr ⟨fun ⟨d', _, h', _⟩ => hn ⟨d', h'⟩, rfl⟩
      · rintro (⟨d', _, h', -⟩ | ⟨-, rfl⟩)
        · exact absurd ⟨d', h'⟩ hn
        · rfl
    · have ha : a = "sha256:" ++ d := digest256.mp hd
      have key : ∀ d', a = "sha256:" ++ d' → d' = d := fun d' h' => by
        rw [ha] at h'
        exact (append_cancel h').symm
      rcases hm : hs.mapM id with _ | xs
      · have hno : ¬∃ xs : List String, hs = xs.map some := fun ⟨xs, h⟩ => by
          rw [(mapM_id_some hs xs).mpr h] at hm
          simp at hm
        constructor
        · rintro rfl
          exact Or.inr ⟨fun ⟨_, xs, _, h, _⟩ => hno ⟨xs, h⟩, rfl⟩
        · rintro (⟨_, xs, -, h, -⟩ | ⟨-, rfl⟩)
          · exact absurd ⟨xs, h⟩ hno
          · rfl
      · have hxs : hs = xs.map some := (mapM_id_some hs xs).mp hm
        have xkey : ∀ ys : List String, hs = ys.map some → ys = xs := fun ys h => by
          rw [hxs] at h
          exact ((List.map_inj_right fun _ _ h => Option.some.inj h).mp h).symm
        by_cases hne : xs = []
        · subst hne
          simp only [List.isEmpty_nil, ↓reduceIte]
          constructor
          · rintro rfl
            exact Or.inr ⟨fun ⟨_, ys, _, h, hy⟩ => hy (xkey ys h), rfl⟩
          · rintro (⟨_, ys, -, h, hy, -⟩ | ⟨-, rfl⟩)
            · exact absurd (xkey ys h) hy
            · rfl
        · have hc : xs.isEmpty = false := by simp [hne]
          simp only [hc, Bool.false_eq_true, ↓reduceIte]
          rw [tri_iff d xs hne]
          constructor
          · intro h
            exact Or.inl ⟨d, xs, ha, hxs, hne, h⟩
          · rintro (⟨d', ys, h', h1, -, h2⟩ | ⟨hno, -⟩)
            · rw [key d' h', xkey ys h1] at h2
              exact h2
            · exact absurd ⟨d, xs, ha, hxs, hne⟩ hno
  | unrecorded => simp [artifactFact, ArtifactS, eq_comm]

end FvdepAudit.Scan.Model.Proof

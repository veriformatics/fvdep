import FvdepAudit.Scan.Model.Proof.Artifact
import FvdepAudit.Workflow.Report.Proof.Profiles

/-! `classifyExact`: over a decoded index, the shipped classification against `cands` over the
current rows = K written apart (`Spec.ClassifyS`). -/

namespace FvdepAudit.Scan.Model.Proof

open FvdepCore.Scan FvdepAudit.Scan.Model.Spec
open FvdepCore.Index (ProfileRow Notice)
open FvdepAudit.Workflow.Report.Spec (CurrentS)
open FvdepAudit.Index.Statuses.Proof (str_lt_irrefl str_lt_asymm str_eq_of_not_lt)

/-! ## Lists -/

theorem pairwise_mem {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R → ∀ {x y : α}, x ∈ l → y ∈ l → x = y ∨ R x y ∨ R y x
  | [], _, _, _, hx, _ => by simp at hx
  | _ :: _, h, x, y, hx, hy => by
    rw [List.pairwise_cons] at h
    rw [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact .inl rfl
    · exact .inr (.inl (h.1 y hy))
    · exact .inr (.inr (h.1 x hx))
    · exact pairwise_mem h.2 hx hy

theorem zip_fun {α β γ : Type} (f : α → β) (R : α → β → Prop) (hR : ∀ a b, R a b ↔ b = f a)
    (g : α → β → γ) :
    ∀ (os : List α) (L : List γ),
      (∃ fo : List β,
          fo.length = os.length ∧
            (∀ p ∈ os.zip fo, R p.1 p.2) ∧ L = (os.zip fo).map fun p => g p.1 p.2) ↔
        L = os.map fun o => g o (f o)
  | [], L => by
    constructor
    · rintro ⟨fo, -, -, rfl⟩
      simp
    · rintro rfl
      exact ⟨[], rfl, by simp, by simp⟩
  | a :: os, L => by
    constructor
    · rintro ⟨_ | ⟨b, fo⟩, hl, hp, rfl⟩
      · simp at hl
      · have hb : b = f a := (hR a b).mp (hp (a, b) (by simp))
        have ih :=
          (zip_fun f R hR g os ((os.zip fo).map fun p => g p.1 p.2)).mp
            ⟨fo, by simpa using hl, fun p hp' => hp p (by simp [hp']), rfl⟩
        simp [hb, ih]
    · rintro rfl
      obtain ⟨fo, hl, hp, he⟩ := (zip_fun f R hR g os (os.map fun o => g o (f o))).mpr rfl
      refine ⟨f a :: fo, by simp [hl], ?_, by simp [he]⟩
      intro p hp'
      simp only [List.zip_cons_cons, List.mem_cons] at hp'
      rcases hp' with rfl | hp'
      · exact (hR a (f a)).mpr rfl
      · exact hp p hp'

theorem sorted_unique :
    ∀ l₁ l₂ : List String,
      l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → (∀ t, t ∈ l₁ ↔ t ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by simpa using (h b).mpr List.mem_cons_self
  | a :: _, [], _, _, h => by simpa using (h a).mp List.mem_cons_self
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      rcases List.mem_cons.mp ((h a).mp List.mem_cons_self) with e | ha
      · exact e
      · rcases List.mem_cons.mp ((h b).mpr List.mem_cons_self) with e | hb
        · exact e.symm
        · exact absurd (h₁.1 b hb) (str_lt_asymm (h₂.1 a ha))
    subst hab
    have ih := sorted_unique l₁ l₂ h₁.2 h₂.2 fun t => ⟨fun ht => ?_, fun ht => ?_⟩
    · rw [ih]
    · rcases List.mem_cons.mp ((h t).mp (List.mem_cons_of_mem _ ht)) with rfl | ht'
      · exact absurd (h₁.1 _ ht) (str_lt_irrefl _)
      · exact ht'
    · rcases List.mem_cons.mp ((h t).mpr (List.mem_cons_of_mem _ ht)) with rfl | ht'
      · exact absurd (h₂.1 _ ht) (str_lt_irrefl _)
      · exact ht'

/-- A fold that drops a text equal to the one after it, over a list ascending with repeats. -/
theorem dedup_gen (F : String → List String → List String) (hnil : ∀ x, F x [] = [x])
    (hcons : ∀ x y ys, F x (y :: ys) = if x == y then y :: ys else x :: y :: ys) :
    ∀ l : List String,
      l.Pairwise (· ≤ ·) → (l.foldr F []).Pairwise (· < ·) ∧ ∀ t, t ∈ l.foldr F [] ↔ t ∈ l
  | [], _ => by simp
  | x :: l, h => by
    rw [List.pairwise_cons] at h
    obtain ⟨ih1, ih2⟩ := dedup_gen F hnil hcons l h.2
    rw [List.foldr_cons]
    generalize l.foldr F [] = r at ih1 ih2 ⊢
    cases r with
    | nil =>
      rw [hnil]
      have hl : l = [] :=
        List.eq_nil_iff_forall_not_mem.mpr fun t ht => by simpa using (ih2 t).mpr ht
      subst hl
      exact ⟨List.pairwise_singleton _ _, fun t => Iff.rfl⟩
    | cons y ys =>
      rw [hcons]
      have hy : y ∈ l := (ih2 y).mp List.mem_cons_self
      have hxy : x ≤ y := h.1 y hy
      by_cases he : x = y
      · subst he
        simp only [beq_self_eq_true, ↓reduceIte]
        refine ⟨ih1, fun t => ⟨fun ht => List.mem_cons_of_mem _ ((ih2 t).mp ht), fun ht => ?_⟩⟩
        rcases List.mem_cons.mp ht with rfl | ht
        · exact List.mem_cons_self
        · exact (ih2 t).mpr ht
      · have hb : (x == y) = false := by simpa using he
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        refine ⟨List.Pairwise.cons (fun z hz => ?_) ih1, fun t => ?_⟩
        · rcases List.mem_cons.mp hz with rfl | hz'
          · grind
          · have hyz : y < z := (List.pairwise_cons.mp ih1).1 z hz'
            grind
        · rw [List.mem_cons, ih2 t, List.mem_cons]

theorem ascending_spec (xs : List String) :
    (ascending xs).Pairwise (· < ·) ∧ ∀ t, t ∈ ascending xs ↔ t ∈ xs := by
  unfold ascending
  have hs : (xs.mergeSort fun a b => decide (a ≤ b)).Pairwise (· ≤ ·) := by
    have :=
      List.pairwise_mergeSort (le := fun a b : String => decide (a ≤ b))
        (fun _ _ _ h1 h2 => by
          simp only [decide_eq_true_eq] at *
          exact Std.le_trans h1 h2)
        (fun a b => by simpa using Std.le_total (a := a) (b := b)) xs
    simpa using this
  have hm : ∀ t, t ∈ xs.mergeSort (fun a b => decide (a ≤ b)) ↔ t ∈ xs := fun _ =>
    List.mem_mergeSort
  generalize xs.mergeSort (fun a b => decide (a ≤ b)) = l at hs hm ⊢
  refine ⟨(dedup_gen _ ?_ ?_ l hs).1, fun t => ((dedup_gen _ ?_ ?_ l hs).2 t).trans (hm t)⟩
  all_goals
    intros
    rfl

/-! ## K1: candidates -/

theorem mem_cur {rs cur : List ProfileRow} (hc : CurrentS true rs cur) (x : ProfileRow) :
    x ∈ cur ↔ CurrentRowS rs x :=
  ⟨fun hx =>
    let h := hc.1 x hx
    ⟨h.1, h.2.1, h.2.2.2⟩,
    fun ⟨h1, h2, h3⟩ => hc.2.1 x h1 h2 (fun _ => rfl) h3⟩

theorem cur_unique {rs cur : List ProfileRow} (hc : CurrentS true rs cur) {x y : ProfileRow}
    (hx : x ∈ cur) (hy : y ∈ cur) (hid : x.id = y.id) (har : x.area = y.area) : x = y := by
  rcases pairwise_mem hc.2.2 hx hy with h | h | h
  · exact h
  · rcases h with h | ⟨-, h1, h2⟩
    · rw [hid] at h
      exact absurd h (str_lt_irrefl _)
    · rw [har, h2] at h1
      cases h1
  · rcases h with h | ⟨-, h1, h2⟩
    · rw [hid] at h
      exact absurd h (str_lt_irrefl _)
    · rw [← har, h2] at h1
      cases h1

theorem retracted_iff (ns : List Notice) (x : ProfileRow) :
    retracted ns x = true ↔ RetractedS ns x := by simp [retracted, RetractedS]

theorem eligible_iff (x : ProfileRow) : eligible x = true ↔ ¬IneligibleS x := by
  unfold eligible IneligibleS
  cases h : x.area <;> simp

theorem idParts_iff (id eco pkg ver : String) :
    idParts id = some (eco, pkg, ver) ↔ IdPartsS id eco pkg ver := by
  constructor
  · intro h
    unfold idParts at h
    rcases h1 : FvdepCore.Package.Grammar.brk ':' id.toList with ⟨e, o⟩
    rw [h1] at h
    rcases o with _ | _ | ⟨c, cs⟩
    · simp at h
    · simp at h
    · simp only at h
      rcases h2 : FvdepCore.Package.Grammar.brk '@' cs with ⟨p, o2⟩
      rw [h2] at h
      rcases o2 with _ | r
      · simp at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hid, hce⟩ := FvdepAudit.Package.Grammar.Proof.brk_some h1
        obtain ⟨hcs, hcp⟩ := FvdepAudit.Package.Grammar.Proof.brk_some h2
        unfold IdPartsS
        simp only [String.toList_ofList]
        rcases h3 : FvdepCore.Package.Grammar.brk '#' r with ⟨v, o3⟩
        rcases o3 with _ | w
        · obtain ⟨hr, hv⟩ := FvdepAudit.Package.Grammar.Proof.brk_none h3
          refine ⟨[], ?_, hce, List.cons_ne_nil _ _, hcp, hv, .inl rfl⟩
          simp [hid, hcs, hr]
        · obtain ⟨hr, hv⟩ := FvdepAudit.Package.Grammar.Proof.brk_some h3
          refine ⟨'#' :: w, ?_, hce, List.cons_ne_nil _ _, hcp, hv, .inr rfl⟩
          simp [hid, hcs, hr]
  · rintro ⟨rest, h, he, hp, hpt, hv, hrest⟩
    obtain ⟨c, p, hcp⟩ : ∃ c p, pkg.toList = c :: p := by
      cases hq : pkg.toList with
      | nil => exact absurd hq hp
      | cons c p => exact ⟨c, p, rfl⟩
    rw [hcp] at h hpt
    simp only [List.tail_cons] at hpt
    have hb : (FvdepCore.Package.Grammar.brk '#' (ver.toList ++ rest)).1 = ver.toList := by
      rcases hrest with rfl | hh
      · rw [List.append_nil, FvdepAudit.Package.Grammar.Proof.brk_free '#' _ hv]
      · obtain ⟨w, rfl⟩ : ∃ w, rest = '#' :: w := by
          cases rest with
          | nil => simp at hh
          | cons a w =>
            simp only [List.head?_cons, Option.some.injEq] at hh
            exact ⟨w, by rw [hh]⟩
        rw [FvdepAudit.Package.Grammar.Proof.brk_append '#' _ _ hv]
    unfold idParts
    rw [h, FvdepAudit.Package.Grammar.Proof.brk_append ':' _ _ he]
    simp only [List.cons_append]
    rw [FvdepAudit.Package.Grammar.Proof.brk_append '@' _ _ hpt]
    simp only [hb, String.ofList_toList, ← hcp]

theorem mem_cands {rs cur : List ProfileRow} (hc : CurrentS true rs cur) (ns : List Notice)
    (c : Cand) :
    c ∈ cands cur ns ↔ CandS rs ns c.row ∧ idParts c.row.id = some (c.eco, c.pkg, c.ver) := by
  unfold cands
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨a, ha, h⟩
    cases hb : (retracted ns a || !eligible a)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
      rcases hp : idParts a.id with _ | ⟨e, pk, v⟩
      · simp [hp] at h
      · simp only [hp, Option.map_some, Option.some.injEq] at h
        subst h
        simp only [Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false] at hb
        refine ⟨⟨(mem_cur hc a).mp ha, fun hr => ?_, (eligible_iff a).mp hb.2⟩, hp⟩
        rw [← retracted_iff, hb.1] at hr
        cases hr
    · simp [hb] at h
  · obtain ⟨row, e, p, v⟩ := c
    rintro ⟨⟨hcur, hr, he⟩, hp⟩
    refine ⟨row, (mem_cur hc _).mpr hcur, ?_⟩
    have h1 : retracted ns row = false := by
      cases h : retracted ns row
      · rfl
      · exact absurd ((retracted_iff ns row).mp h) hr
    have h2 : eligible row = true := (eligible_iff row).mpr he
    simp [h1, h2, hp]

/-! ## K3: facts -/

theorem runtime_iff (r : String) (o : Option String) (f : Fact) :
    runtimeFact r o = f ↔ RuntimeS r o f := by
  cases o with
  | none => cases f <;> simp [runtimeFact, RuntimeS]
  | some t => by_cases h : t = r <;> cases f <;> simp [runtimeFact, RuntimeS, h]

theorem option_iff (os : Option (List String)) (o : String) (f : Fact) :
    optionFact os o = f ↔ OptionS os o f := by
  cases os with
  | none => cases f <;> simp [optionFact, OptionS]
  | some xs => by_cases h : o ∈ xs <;> cases f <;> simp [optionFact, OptionS, h]

theorem text_eq (x : ProfileRow) (f : Facts) : artifactText x f = artifactTextS x.artifact f := by
  cases f <;> rfl

theorem facts_iff (x : ProfileRow) (obs : Obs) (fs : List (Fact × String)) :
    FactsS x obs fs ↔ fs = facts x obs := by
  have hz :=
    zip_fun (optionFact obs.options) (OptionS obs.options)
      (fun o f => by rw [← option_iff, eq_comm]) (fun o f => (f, "option " ++ o)) x.options
  unfold FactsS facts
  rw [text_eq]
  constructor
  · rintro ⟨fa, fr, fo, ha, hr, hl, hp, rfl⟩
    rw [(hz _).mp ⟨fo, hl, hp, rfl⟩, (artifact_exact _ _ _).mpr ha, (runtime_iff _ _ _).mpr hr]
  · rintro rfl
    obtain ⟨fo, hl, hp, he⟩ := (hz _).mpr rfl
    exact
      ⟨_, _, fo, (artifact_exact _ _ _).mp rfl, (runtime_iff _ _ _).mp rfl, hl, hp, by rw [← he]⟩

/-! ## K5: classes + the pick -/

/-- K5's class of a shipped rank. -/
def classOf : Nat → Coverage
  | 0 => .covered
  | 1 => .conditional
  | _ => .preview

theorem rank_cases (x : ProfileRow) (fs : List (Fact × String)) :
    x.area = .preview ∧ rank x fs = 2 ∨
      x.area = .published ∧ (∀ f ∈ fs, f.1 = .holds) ∧ rank x fs = 0 ∨
      x.area = .published ∧ ¬(∀ f ∈ fs, f.1 = .holds) ∧ rank x fs = 1 := by
  unfold rank
  cases ha : x.area
  · by_cases hh : ∀ f ∈ fs, f.1 = .holds
    · have hb : (fs.all fun f => f.1 == .holds) = true :=
        List.all_eq_true.mpr fun f hf => by simp [hh f hf]
      exact .inr (.inl ⟨rfl, hh, by simp [hb]⟩)
    · have hb : (fs.all fun f => f.1 == .holds) = false := by
        cases h : fs.all fun f => f.1 == .holds
        · rfl
        · exact absurd (fun f hf => by simpa using List.all_eq_true.mp h f hf) hh
      exact .inr (.inr ⟨rfl, hh, by simp [hb]⟩)
  · exact .inl ⟨rfl, by simp⟩

theorem rank_le (x : ProfileRow) (fs : List (Fact × String)) : rank x fs ≤ 2 := by
  rcases rank_cases x fs with ⟨-, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> omega

theorem area_of_rank {x y : ProfileRow} {fs gs : List (Fact × String)} (h : rank x fs = rank y gs) :
    x.area = y.area := by
  rcases rank_cases x fs with ⟨ha, hr⟩ | ⟨ha, -, hr⟩ | ⟨ha, -, hr⟩ <;>
    rcases rank_cases y gs with ⟨hb, hr'⟩ | ⟨hb, -, hr'⟩ | ⟨hb, -, hr'⟩ <;>
    first
    | omega
    | rw [ha, hb]

theorem class_iff (x : ProfileRow) (fs : List (Fact × String)) (hnd : ∀ f ∈ fs, f.1 ≠ .differs)
    (c : Coverage) : ClassS x fs c ↔ c = classOf (rank x fs) := by
  unfold ClassS
  rcases rank_cases x fs with ⟨ha, hr⟩ | ⟨ha, hh, hr⟩ | ⟨ha, hh, hr⟩ <;> rw [hr, ha]
  · constructor
    · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩)
      · cases h
      · cases h
      · rfl
    · rintro rfl
      exact .inr (.inr ⟨rfl, rfl⟩)
  · constructor
    · rintro (⟨-, -, rfl⟩ | ⟨-, ⟨f, hf, he⟩, -⟩ | ⟨h, -⟩)
      · rfl
      · rw [hh f hf] at he
        cases he
      · cases h
    · rintro rfl
      exact .inl ⟨rfl, hh, rfl⟩
  · have hno : ∃ f ∈ fs, f.1 = .notObserved :=
      Classical.byContradiction fun hn =>
        hh fun f hf => by
          have h1 := hnd f hf
          cases h2 : f.1
          · rfl
          · exact absurd h2 h1
          · exact absurd ⟨f, hf, h2⟩ hn
    constructor
    · rintro (⟨-, h, -⟩ | ⟨-, -, rfl⟩ | ⟨h, -⟩)
      · exact absurd h hh
      · rfl
      · cases h
    · rintro rfl
      exact .inr (.inl ⟨rfl, hno, rfl⟩)

theorem better_iff {j k : Nat} (hj : j ≤ 2) (hk : k ≤ 2) :
    BetterS (classOf j) (classOf k) ↔ j < k := by
  have h1 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have h2 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> simp [BetterS, classOf]

theorem classOf_inj {j k : Nat} (hj : j ≤ 2) (hk : k ≤ 2) : classOf j = classOf k ↔ j = k := by
  have h1 : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have h2 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> simp [classOf]

theorem before_iff (a b : Nat × Cand) :
    before a b = true ↔ a.1 < b.1 ∨ a.1 = b.1 ∧ a.2.row.id < b.2.row.id := by simp [before]

theorem before_irrefl (a : Nat × Cand) : before a a = false := by
  cases h : before a a
  · rfl
  · rcases (before_iff a a).mp h with h | ⟨-, h⟩
    · omega
    · exact absurd h (str_lt_irrefl _)

theorem before_asymm {a b : Nat × Cand} (h : before a b = true) : before b a = false := by
  cases h' : before b a
  · rfl
  · rw [before_iff] at h h'
    rcases h with h | ⟨e, h⟩ <;> rcases h' with h' | ⟨e', h'⟩
    · omega
    · omega
    · omega
    · exact absurd h' (str_lt_asymm h)

theorem before_split {a b c : Nat × Cand} (h : before a c = true) :
    before a b = true ∨ before b c = true := by
  rw [before_iff] at h
  rw [before_iff, before_iff]
  by_cases hab : a.1 < b.1
  · exact .inl (.inl hab)
  · by_cases hbc : b.1 < c.1
    · exact .inr (.inl hbc)
    · rcases h with h | ⟨h1, h⟩
      · omega
      · have e1 : a.1 = b.1 := by omega
        have e2 : b.1 = c.1 := by omega
        by_cases hs : a.2.row.id < b.2.row.id
        · exact .inl (.inr ⟨e1, hs⟩)
        · exact .inr (.inr ⟨e2, by grind⟩)

theorem pick_none : ∀ l : List (Nat × Cand), pick l = none ↔ l = []
  | [] => by simp [pick]
  | x :: xs => by
    constructor
    · intro h
      simp only [pick] at h
      split at h
      · split at h <;> simp at h
      · simp at h
    · intro h
      simp at h

theorem pick_ne_none {l : List (Nat × Cand)} {q : Nat × Cand} (hq : q ∈ l) : pick l ≠ none := by
  intro h
  rw [(pick_none l).mp h] at hq
  simp at hq

theorem pick_some :
    ∀ (l : List (Nat × Cand)) (p : Nat × Cand),
      pick l = some p → p ∈ l ∧ ∀ q ∈ l, before q p = false
  | [], _, h => by simp [pick] at h
  | x :: xs, p, h => by
    simp only [pick] at h
    split at h
    · rename_i y hy
      obtain ⟨hym, hmin⟩ := pick_some xs y hy
      cases hb : before y x
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons_self, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact before_irrefl _
        · cases hqx : before q x
          · rfl
          · rcases before_split (b := y) hqx with h1 | h1
            · rw [hmin q hq] at h1
              cases h1
            · rw [hb] at h1
              cases h1
      · simp only [hb, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨List.mem_cons_of_mem _ hym, fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq
        · exact before_asymm hb
        · exact hmin q hq
    · rename_i hn
      simp only [Option.some.injEq] at h
      subst h
      have := (pick_none xs).mp hn
      subst this
      simp [before_irrefl]

theorem mem_ok (cs : List Cand) (eco : Eco) (pkg ver : String) (obs : Obs) (p : Nat × Cand) :
    p ∈
        (cs.filter fun c => c.eco == eco.text && c.pkg == pkg && c.ver == ver).filterMap
          (fun c =>
            if (facts c.row obs).any fun f => f.1 == .differs then none
            else some (rank c.row (facts c.row obs), c)) ↔
      p.2 ∈ cs ∧
        p.2.eco = eco.text ∧
        p.2.pkg = pkg ∧
        p.2.ver = ver ∧
        (∀ f ∈ facts p.2.row obs, f.1 ≠ .differs) ∧ p.1 = rank p.2.row (facts p.2.row obs) := by
  obtain ⟨k, c⟩ := p
  simp only [List.mem_filterMap, List.mem_filter]
  constructor
  · rintro ⟨a, ⟨ha, hf⟩, h⟩
    cases hd : (facts a.row obs).any fun f => f.1 == .differs
    · simp only [hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hk, hac⟩ := h
      subst hac hk
      simp only [Bool.and_eq_true, beq_iff_eq] at hf
      refine ⟨ha, hf.1.1, hf.1.2, hf.2, fun f hf' he => ?_, rfl⟩
      have : ((facts a.row obs).any fun f => f.1 == .differs) = true :=
        List.any_eq_true.mpr ⟨f, hf', by simp [he]⟩
      rw [hd] at this
      cases this
    · simp [hd] at h
  · rintro ⟨hc, he, hp, hv, hnd, rfl⟩
    refine ⟨c, ⟨hc, by simp [he, hp, hv]⟩, ?_⟩
    have hd : ((facts c.row obs).any fun f => f.1 == .differs) = false := by
      cases h : (facts c.row obs).any fun f => f.1 == .differs
      · rfl
      · obtain ⟨f, hf, he'⟩ := List.any_eq_true.mp h
        exact absurd (by simpa using he') (hnd f hf)
    simp [hd]

/-! ## K5 + K6: the verdict + the suggestions -/

theorem verdict_spec (cd : Cand) (k : Nat) (hk : k ≤ 2) (obs : Obs) (pkg ver : String) :
    VerdictS cd.row (facts cd.row obs) (classOf k) obs pkg ver (verdict cd k obs pkg ver) := by
  have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  simp only [VerdictS]
  rcases h with rfl | rfl | rfl
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr ⟨rfl, rfl⟩)

theorem verdictS_fun {x : ProfileRow} {fs : List (Fact × String)} {c : Coverage} {obs : Obs}
    {pkg ver : String} {v v' : Verdict} (h : VerdictS x fs c obs pkg ver v)
    (h' : VerdictS x fs c obs pkg ver v') : v = v' := by
  simp only [VerdictS] at h h'
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
    first
    | rfl
    | cases h1

theorem suggest_spec {rs cur : List ProfileRow} (hc : CurrentS true rs cur) (ns : List Notice)
    (eco : Eco) (pkg ver : String) (hl : eco ≠ .lake) :
    SuggestS rs ns eco pkg ver (suggest (cands cur ns) eco pkg ver) := by
  unfold suggest
  refine ⟨(ascending_spec _).1, fun t => ?_⟩
  rw [(ascending_spec _).2 t, List.mem_map]
  constructor
  · rintro ⟨c, hcm, rfl⟩
    rw [List.mem_filter] at hcm
    obtain ⟨hm, hf⟩ := hcm
    obtain ⟨hcand, hp⟩ := (mem_cands hc ns c).mp hm
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at hf
    obtain ⟨⟨⟨ha, he⟩, hpk⟩, hv⟩ := hf
    refine ⟨c.row, c.ver, hcand, ha, ⟨hl, ?_⟩, hv, rfl⟩
    rw [← he, ← hpk]
    exact (idParts_iff _ _ _ _).mp hp
  · rintro ⟨x, w, hcand, ha, ⟨-, hn⟩, hw, rfl⟩
    refine ⟨⟨x, eco.text, pkg, w⟩, ?_, rfl⟩
    rw [List.mem_filter]
    refine ⟨(mem_cands hc ns _).mpr ⟨hcand, (idParts_iff _ _ _ _).mpr hn⟩, ?_⟩
    simp [ha, hw]

/-! ## The claim -/

theorem classify_sound {rs cur : List ProfileRow} (hc : CurrentS true rs cur) (ns : List Notice) :
    ∀ o : Occurrence, ClassifyS rs ns o (classify (cands cur ns) o)
  | .unresolved .. => rfl
  | .resolved _ _ none _ _ _ => rfl
  | .resolved eco pkg (some ver) cls obs _ => by
    simp only [ClassifyS]
    by_cases hreg : cls = .registry
    · subst hreg
      refine .inr ⟨rfl, ?_⟩
      by_cases hlake : eco = .lake
      · subst hlake
        refine .inr ⟨fun _ _ _ h => h.2.1.1 rfl, [], ⟨List.Pairwise.nil, fun t => ?_⟩, ?_⟩
        · simp only [List.not_mem_nil, false_iff]
          rintro ⟨_, _, _, _, ⟨h, -⟩, -⟩
          exact h rfl
        · simp [classify]
      · have hb : (Class.registry != Class.registry || eco == .lake) = false := by simp [hlake]
        simp only [classify, hb, Bool.false_eq_true, ↓reduceIte]
        split
        · next k cd hp =>
            obtain ⟨hmem, hmin⟩ := pick_some _ _ hp
            obtain ⟨hcd, he, hpk, hv, hnd, hk⟩ := (mem_ok _ _ _ _ _ (k, cd)).mp hmem
            dsimp only at hcd he hpk hv hnd hk
            obtain ⟨hcand, hid⟩ := (mem_cands hc ns cd).mp hcd
            have hkle : k ≤ 2 := hk ▸ rank_le _ _
            refine
              .inl
                ⟨cd.row, facts cd.row obs, classOf k,
                  ⟨hcand, ⟨hlake, ?_⟩, (facts_iff _ _ _).mpr rfl, hnd,
                    (class_iff _ _ hnd _).mpr (by rw [hk])⟩,
                  ?_, verdict_spec cd k hkle obs pkg ver⟩
            · rw [← he, ← hpk, ← hv]
              exact (idParts_iff _ _ _ _).mp hid
            · rintro y gs d ⟨hcy, ⟨-, hny⟩, hfy, hndy, hcly⟩
              have hgs := (facts_iff _ _ _).mp hfy
              subst hgs
              have hd := (class_iff _ _ hndy _).mp hcly
              subst hd
              have hq :=
                hmin (rank y (facts y obs), ⟨y, eco.text, pkg, ver⟩)
                  ((mem_ok _ _ _ _ _ _).mpr
                    ⟨(mem_cands hc ns _).mpr ⟨hcy, (idParts_iff _ _ _ _).mpr hny⟩, rfl, rfl, rfl,
                      hndy, rfl⟩)
              rw [better_iff (rank_le _ _) hkle, classOf_inj (rank_le _ _) hkle]
              intro h
              rw [(before_iff _ _).mpr h] at hq
              cases hq
        · next
            hp =>
            refine .inr ⟨fun y gs d hy => ?_, _, suggest_spec hc ns eco pkg ver hlake, rfl⟩
            obtain ⟨hcy, ⟨-, hny⟩, hfy, hndy, -⟩ := hy
            have hgs := (facts_iff _ _ _).mp hfy
            subst hgs
            exact
              pick_ne_none
                ((mem_ok _ _ _ _ _ (rank y (facts y obs), ⟨y, eco.text, pkg, ver⟩)).mpr
                  ⟨(mem_cands hc ns _).mpr ⟨hcy, (idParts_iff _ _ _ _).mpr hny⟩, rfl, rfl, rfl,
                    hndy, rfl⟩)
                hp
    · refine .inl ⟨hreg, ?_⟩
      have hb : (cls != .registry || eco == .lake) = true := by simp [hreg]
      simp only [classify, hb, ↓reduceIte]

theorem classifyS_unique {rs cur : List ProfileRow} (hc : CurrentS true rs cur) (ns : List Notice)
    (o : Occurrence) (v v' : Verdict) (h : ClassifyS rs ns o v) (h' : ClassifyS rs ns o v') :
    v = v' := by
  match o with
  | .unresolved .. =>
    simp only [ClassifyS] at h h'
    rw [h, h']
  | .resolved _ _ none _ _ _ =>
    simp only [ClassifyS] at h h'
    rw [h, h']
  |
  .resolved eco pkg (some ver) cls obs
      _ =>
    simp only [ClassifyS] at h h'
    rcases h with ⟨hr, rfl⟩ | ⟨hr, h⟩
    · rcases h' with ⟨-, rfl⟩ | ⟨hr', -⟩
      · rfl
      · exact absurd hr' hr
    · rcases h' with ⟨hr', -⟩ | ⟨-, h'⟩
      · exact absurd hr hr'
      · rcases h with ⟨x, fs, c, hv, hm, hV⟩ | ⟨hno, ss, hs, rfl⟩ <;>
          rcases h' with ⟨y, gs, d, hv', hm', hV'⟩ | ⟨hno', ss', hs', rfl⟩
        · have hfx := (facts_iff _ _ _).mp hv.2.2.1
          have hfy := (facts_iff _ _ _).mp hv'.2.2.1
          subst hfx hfy
          have hcx := (class_iff _ _ hv.2.2.2.1 _).mp hv.2.2.2.2
          have hcy := (class_iff _ _ hv'.2.2.2.1 _).mp hv'.2.2.2.2
          subst hcx hcy
          have n1 := hm y _ _ hv'
          have n2 := hm' x _ _ hv
          rw [better_iff (rank_le _ _) (rank_le _ _),
            classOf_inj (rank_le _ _) (rank_le _ _)] at n1 n2
          have a1 : ¬rank y (facts y obs) < rank x (facts x obs) := fun h => n1 (.inl h)
          have a2 : ¬rank x (facts x obs) < rank y (facts y obs) := fun h => n2 (.inl h)
          have hr : rank x (facts x obs) = rank y (facts y obs) := by omega
          have s1 : ¬y.id < x.id := fun h => n1 (.inr ⟨hr.symm, h⟩)
          have s2 : ¬x.id < y.id := fun h => n2 (.inr ⟨hr, h⟩)
          have hxy :=
            cur_unique hc ((mem_cur hc x).mpr hv.1.1) ((mem_cur hc y).mpr hv'.1.1)
              (str_eq_of_not_lt s2 s1) (area_of_rank hr)
          subst hxy
          exact verdictS_fun hV hV'
        · exact absurd hv (hno' _ _ _)
        · exact absurd hv' (hno _ _ _)
        · rw [sorted_unique _ _ hs.1 hs'.1 fun t => (hs.2 t).trans (hs'.2 t).symm]

/-- `classifyExact` (contract U12 T, K1–K7): over the index `decodeIndex` returns, the shipped
classification of an occurrence against `cands` over the current rows = K written apart
(`ClassifyS`). -/
theorem classify_exact (b : ByteArray) (i : FvdepCore.Index.IndexFile) (ns : List Notice)
    (o : Occurrence) (v : Verdict) (hd : FvdepCore.Index.decodeIndex b = .ok i) :
    classify (cands (FvdepCore.Workflow.Report.currentRows true (i.profiles.getD [])) ns) o = v ↔
      ClassifyS (i.profiles.getD []) ns o v := by
  have hc := FvdepAudit.Workflow.Report.Proof.current_rows_exact b i true hd
  constructor
  · rintro rfl
    exact classify_sound hc ns o
  · intro h
    exact classifyS_unique hc ns o _ _ (classify_sound hc ns o) h

end FvdepAudit.Scan.Model.Proof

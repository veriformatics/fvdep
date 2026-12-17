import FvdepAudit.Scan.Npm.Spec

/-! F2's keys + names (P2, P5): the shipped readers (`FvdepCore.Scan.Npm.kind`, `nameOk`) decide the
spec's grammars (`KindS`, `NameS`). -/

namespace FvdepAudit.Scan.Npm.Proof

open FvdepCore.Scan.Npm FvdepAudit.Scan.Npm.Spec

/-! ## Splitting at `/` -/

theorem prepend_free (p : Char → Bool) :
    ∀ (l acc : List Char),
      (∀ a ∈ acc, p a = false) → ∀ c ∈ List.splitOnPPrepend p l acc, ∀ a ∈ c, p a = false
  | [], acc, h => by
    intro c hc a ha
    rw [List.splitOnPPrepend_nil, List.mem_singleton] at hc
    subst hc
    exact h a (List.mem_reverse.mp ha)
  | x :: l, acc, h => by
    intro c hc a ha
    cases hx : p x with
    | true =>
      rw [List.splitOnPPrepend_cons_pos hx] at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h a (List.mem_reverse.mp ha)
      · rw [List.splitOnP_eq_splitOnPPrepend] at hc
        exact prepend_free p l [] (by simp) c hc a ha
    | false =>
      rw [List.splitOnPPrepend_cons_neg hx] at hc
      refine prepend_free p l (x :: acc) ?_ c hc a ha
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hx
      · exact h b hb

/-- The components of a split hold no separator. -/
theorem split_free (l : List Char) : ∀ c ∈ l.splitOn '/', '/' ∉ c := by
  intro c hc ha
  rw [List.splitOn_eq_splitOnP, List.splitOnP_eq_splitOnPPrepend] at hc
  have := prepend_free (· == '/') l [] (by simp) c hc '/' ha
  simp at this

/-- A text = its components joined by `/`. -/
theorem split_join (l : List Char) : ['/'].intercalate (l.splitOn '/') = l :=
  List.intercalate_splitOn '/'

/-- Separator-free components = the split of their join. -/
theorem join_split {cs : List (List Char)} (hf : ∀ c ∈ cs, '/' ∉ c) (hn : cs ≠ []) :
    (['/'].intercalate cs).splitOn '/' = cs := List.splitOn_intercalate '/' hf hn

/-! ## Characters -/

theorem compOk_iff (c : List Char) (hf : '/' ∉ c) : compOk c = true ↔ CompS c := by
  simp only [compOk, CompS, nmS, Bool.not_eq_true', Bool.or_eq_false_iff, List.isEmpty_eq_false_iff,
    beq_eq_false_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨hf, h1, h2, h3, h4⟩
  · rintro ⟨-, h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

theorem compS_free {c : List Char} (h : CompS c) : '/' ∉ c := h.1

theorem compS_ne_nm {c : List Char} (h : CompS c) : c ≠ nm := h.2.2.2.2

theorem nm_free : '/' ∉ nmS := by decide

theorem nm_ne_at (s : List Char) : nmS ≠ '@' :: s := by simp [nmS]

theorem compOk_nm : compOk nm = false := by decide

theorem compOk_at (s : List Char) : compOk ('@' :: s) = true := by simp [compOk, nm]

/-! ## Install hops -/

theorem hops_iff :
    ∀ (cs : List (List Char)) (ns : List String),
      (∀ c ∈ cs, '/' ∉ c) → (hops cs = some ns ↔ HopsS cs ns)
  | [], ns, _ => by
    simp only [hops, Option.some.injEq]
    constructor
    · rintro rfl
      exact .nil
    · intro h
      cases h
      rfl
  | [m], ns, _ => by
    simp only [hops, reduceCtorEq, false_iff]
    intro h
    cases h
  | m :: c :: rest, ns, hf => by
    by_cases hm : m = nm
    · subst hm
      rw [hops.eq_def]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i s n rest'
        have hs : '/' ∉ s := fun h => hf ('@' :: s) (by simp) (List.mem_cons_of_mem _ h)
        have hn : '/' ∉ n := hf n (by simp)
        have hr : ∀ c ∈ rest', '/' ∉ c := fun c hc => hf c (by simp [hc])
        constructor
        · intro h
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, bne_iff_ne,
              ne_eq] at hc
            obtain ⟨⟨hs0, hnc⟩, hnh⟩ := hc
            obtain ⟨ns', h', rfl⟩ := Option.map_eq_some_iff.mp h
            exact HopsS.scope hs0 hs ((compOk_iff n hn).mp hnc) hnh ((hops_iff rest' ns' hr).mp h')
          · cases h
        · intro h
          cases h with
          | plain hc hh _ => simp at hh
          | scope hs0 _ hn' hnh
            hrest =>
            have hc : (!s.isEmpty && compOk n && n.head? != some '@') = true := by
              simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, bne_iff_ne,
                ne_eq]
              exact ⟨⟨hs0, (compOk_iff n hn).mpr hn'⟩, hnh⟩
            simp only [hc, ↓reduceIte, Option.map_eq_some_iff]
            exact ⟨_, (hops_iff rest' _ hr).mpr hrest, rfl⟩
      · simp only [reduceCtorEq, false_iff]
        intro h
        cases h
        simp_all
      · rename_i h1 h2
        have hc : '/' ∉ c := hf c (by simp)
        have hr : ∀ c ∈ rest, '/' ∉ c := fun c' hc' => hf c' (by simp [hc'])
        constructor
        · intro h
          split at h
          · rename_i hcond
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hcond
            obtain ⟨ns', h', rfl⟩ := Option.map_eq_some_iff.mp h
            exact HopsS.plain ((compOk_iff c hc).mp hcond.1) hcond.2 ((hops_iff rest ns' hr).mp h')
          · cases h
        · intro h
          cases h with
          | plain hc' hh
            hrest =>
            have hcond : (compOk c && c.head? != some '@') = true := by
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
              exact ⟨(compOk_iff c hc).mpr hc', hh⟩
            simp only [hcond, ↓reduceIte, Option.map_eq_some_iff]
            exact ⟨_, (hops_iff rest _ hr).mpr hrest, rfl⟩
          | scope _ _ _ _ _ => exact (h1 _ _ _ rfl rfl).elim
    · have hm' : (m != nm) = true := by simpa using hm
      rw [hops.eq_def]
      simp only [hm', ↓reduceIte, reduceCtorEq, false_iff]
      intro h
      cases h <;> exact hm rfl

theorem hops_ne :
    ∀ {cs : List (List Char)} {ns : List String}, cs ≠ [] → hops cs = some ns → ns ≠ []
  | [], _, h, _ => absurd rfl h
  | [_], _, _, h => by simp [hops] at h
  | _ :: _ :: _, ns, _, h => by
    intro hn
    subst hn
    rw [hops.eq_def] at h
    simp only at h
    split at h
    · cases h
    · split at h
      · split at h
        · obtain ⟨_, _, h'⟩ := Option.map_eq_some_iff.mp h
          cases h'
        · cases h
      · cases h
      · split at h
        · obtain ⟨_, _, h'⟩ := Option.map_eq_some_iff.mp h
          cases h'
        · cases h

theorem hopsS_free {cs : List (List Char)} {ns : List String} (h : HopsS cs ns) :
    ∀ c ∈ cs, '/' ∉ c := by
  induction h with
  | nil => simp
  | plain hc _ _ ih =>
    intro c hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | rfl | hm
    · exact nm_free
    · exact hc.1
    · exact ih c hm
  | scope _ hs hn _ _ ih =>
    intro c hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | rfl | rfl | hm
    · exact nm_free
    · simpa using hs
    · exact hn.1
    · exact ih c hm

theorem hopsS_nonempty {cs : List (List Char)} {ns : List String} (h : HopsS cs ns) :
    ∀ c ∈ cs, c ≠ [] := by
  induction h with
  | nil => simp
  | plain hc _ _ ih =>
    intro c hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | rfl | hm
    · simp [nmS]
    · exact hc.2.1
    · exact ih c hm
  | scope _ _ hn _ _ ih =>
    intro c hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | rfl | rfl | hm
    · simp [nmS]
    · simp
    · exact hn.2.1
    · exact ih c hm

theorem hopsS_head {cs : List (List Char)} {ns : List String} (h : HopsS cs ns) (hn : ns ≠ []) :
    ∃ rest, cs = nmS :: rest := by
  cases h with
  | nil => exact absurd rfl hn
  | plain => exact ⟨_, rfl⟩
  | scope => exact ⟨_, rfl⟩

/-! ## Keys (P2) -/

theorem ofList_toList (s : String) : String.ofList s.toList = s := by
  rw [← String.toList_inj, String.toList_ofList]

theorem key_join (key : String) :
    String.ofList (['/'].intercalate (key.toList.splitOn '/')) = key := by
  rw [split_join, ofList_toList]

theorem splitOn_ne (l : List Char) : l.splitOn '/' ≠ [] := by
  intro h
  have := split_join l
  rw [h] at this
  simp at this
  subst this
  simp [List.splitOn] at h

theorem takeWhile_pre {pre hs : List (List Char)} (hpre : ∀ c ∈ pre, CompS c)
    (hh : ∃ r, hs = nmS :: r) :
    (pre ++ hs).takeWhile (· != nm) = pre ∧ (pre ++ hs).dropWhile (· != nm) = hs := by
  obtain ⟨r, rfl⟩ := hh
  induction pre with
  | nil => simp [nm, nmS]
  | cons c cs
    ih =>
    have hc : (c != nm) = true := by simpa using compS_ne_nm (hpre c (by simp))
    have := ih (fun x hx => hpre x (by simp [hx]))
    simp only [List.cons_append, List.takeWhile_cons, hc, ↓reduceIte, List.dropWhile_cons]
    exact ⟨by rw [this.1], this.2⟩

theorem takeWhile_all {cs : List (List Char)} (h : ∀ c ∈ cs, CompS c) :
    cs.takeWhile (· != nm) = cs ∧ cs.dropWhile (· != nm) = [] := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc : (c != nm) = true := by simpa using compS_ne_nm (h c (by simp))
    have := ih (fun x hx => h x (by simp [hx]))
    simp only [List.takeWhile_cons, hc, ↓reduceIte, List.dropWhile_cons]
    exact ⟨by rw [this.1], this.2⟩

theorem intercalate_ne {cs : List (List Char)} (hne : cs ≠ []) (h : ∀ c ∈ cs, c ≠ []) :
    String.ofList (['/'].intercalate cs) ≠ "" := by
  intro he
  have := congrArg String.toList he
  rw [String.toList_ofList] at this
  obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hne
  have hc := h c (by simp)
  cases cs' with
  | nil => simp_all
  | cons d ds => simp_all [List.intercalate_cons_cons]

theorem kind_iff (key : String) (k : Kind) : kind key = some k ↔ KindS key k := by
  by_cases he : key.isEmpty
  · have hk : key = "" := by simpa using he
    simp only [kind, he, ↓reduceIte, Option.some.injEq]
    constructor
    · rintro rfl
      rw [hk]
      exact .root
    · intro h
      cases h with
      | root => rfl
      | @loc cs hne hall => exact absurd hk (intercalate_ne hne fun c hc => (hall c hc).2.1)
      | @install pre hs ns hpre hh
        hn =>
        have hne : pre ++ hs ≠ [] := by
          obtain ⟨r, rfl⟩ := hopsS_head hh hn
          simp
        refine absurd hk (intercalate_ne hne fun c hc => ?_)
        rcases List.mem_append.mp hc with hc | hc
        · exact (hpre c hc).2.1
        · exact hopsS_nonempty hh c hc
  · simp only [kind, he, Bool.false_eq_true, ↓reduceIte]
    have hf := split_free key.toList
    constructor
    · intro h
      split at h
      · cases h
      · rename_i hall
        simp only [Bool.not_eq_true', Bool.not_eq_false] at hall
        split at h
        · rename_i hrest
          cases h
          have hcs := List.takeWhile_append_dropWhile (p := (· != nm)) (l := key.toList.splitOn '/')
          rw [List.isEmpty_iff.mp hrest, List.append_nil] at hcs
          rw [← key_join key, ← hcs]
          refine .loc ?_ ?_
          · rw [hcs]
            exact splitOn_ne _
          · intro c hc
            have hc' : c ∈ key.toList.splitOn '/' := hcs ▸ hc
            exact (compOk_iff c (hf c hc')).mp (List.all_eq_true.mp hall c hc)
        · rename_i hrest
          obtain ⟨ns, hh, rfl⟩ := Option.map_eq_some_iff.mp h
          have hcs := List.takeWhile_append_dropWhile (p := (· != nm)) (l := key.toList.splitOn '/')
          have hfr : ∀ c ∈ (key.toList.splitOn '/').dropWhile (· != nm), '/' ∉ c := fun c hc =>
            hf c (hcs ▸ List.mem_append_right _ hc)
          rw [← key_join key, ← hcs]
          refine .install ?_ ((hops_iff _ _ hfr).mp hh) (hops_ne (by simpa using hrest) hh)
          intro c hc
          exact
            (compOk_iff c (hf c (hcs ▸ List.mem_append_left _ hc))).mp
              (List.all_eq_true.mp hall c hc)
    · intro h
      cases h with
      | root => simp at he
      | @loc cs hne hall =>
        have hfree : ∀ c ∈ cs, '/' ∉ c := fun c hc => (hall c hc).1
        rw [String.toList_ofList, join_split hfree hne]
        obtain ⟨h1, h2⟩ := takeWhile_all hall
        have ha : (cs.all compOk) = true :=
          List.all_eq_true.mpr fun c hc => (compOk_iff c (hfree c hc)).mpr (hall c hc)
        simp [h1, h2, ha]
      | @install pre hs ns hpre hh hn =>
        have hhd := hopsS_head hh hn
        have hfree : ∀ c ∈ pre ++ hs, '/' ∉ c := by
          intro c hc
          rcases List.mem_append.mp hc with hc | hc
          · exact (hpre c hc).1
          · exact hopsS_free hh c hc
        have hne : pre ++ hs ≠ [] := by
          obtain ⟨r, rfl⟩ := hhd
          simp
        rw [String.toList_ofList, join_split hfree hne]
        obtain ⟨h1, h2⟩ := takeWhile_pre hpre hhd
        have ha : (pre.all compOk) = true :=
          List.all_eq_true.mpr fun c hc => (compOk_iff c (hpre c hc).1).mpr (hpre c hc)
        have hr : hs.isEmpty = false := by
          obtain ⟨r, rfl⟩ := hhd
          rfl
        simp only [h1, h2, ha, hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [(hops_iff hs ns (hopsS_free hh)).mpr hh]
        rfl

/-! ## Names (P5) -/

theorem nameOk_iff (n : String) : nameOk n = true ↔ NameS n := by
  have hf := split_free n.toList
  have hj := split_join n.toList
  unfold nameOk NameS
  constructor
  · intro h
    split at h
    · rename_i s r hsp
      simp only [Bool.and_eq_true] at h
      rw [hsp] at hf hj
      have hs : '/' ∉ s := fun hm => hf ('@' :: s) (by simp) (List.mem_cons_of_mem _ hm)
      have hr : '/' ∉ r := hf r (by simp)
      refine Or.inr ⟨s, r, ?_, (compOk_iff s hs).mp h.1, (compOk_iff r hr).mp h.2⟩
      rw [← hj]
      simp [List.intercalate_cons_cons]
    · rename_i c hsp
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rw [hsp] at hf hj
      simp only [List.intercalate_singleton] at hj
      subst hj
      exact Or.inl ⟨(compOk_iff _ (hf _ (by simp))).mp h.2, h.1⟩
    · cases h
  · rintro (⟨hc, hh⟩ | ⟨s, r, hl, hs, hr⟩)
    · have : n.toList.splitOn '/' = [n.toList] := by
        have := join_split (cs := [n.toList]) (by simpa using hc.1) (by simp)
        simpa using this
      rw [this]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨hh, (compOk_iff _ hc.1).mpr hc⟩
    · have hfree : ∀ c ∈ [('@' :: s), r], '/' ∉ c := by
        intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · simpa using hs.1
        · exact hr.1
      have : n.toList.splitOn '/' = [('@' :: s), r] := by
        have := join_split hfree (by simp)
        rw [hl]
        simpa [List.intercalate_cons_cons] using this
      rw [this]
      simp only [Bool.and_eq_true]
      exact ⟨(compOk_iff s hs.1).mpr hs, (compOk_iff r hr.1).mpr hr⟩

end FvdepAudit.Scan.Npm.Proof

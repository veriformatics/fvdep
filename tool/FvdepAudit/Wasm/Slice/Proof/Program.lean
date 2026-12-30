import FvdepAudit.Wasm.Slice.Proof.Reach

/-! One program of the slice: what `program` accepts holds what the contract asks of it (contract
`docs/contracts/U21-wasm.md` S2 a, b, d, e, f). -/

namespace FvdepAudit.Wasm.Slice.Proof

open Std
open FvdepAudit.CLib.Spec (utf8S)
open FvdepAudit.Wasm.CText.Spec FvdepAudit.Wasm.Slice.Spec
open FvdepCore.Wasm.CText (Bytes Item Kind)
open FvdepCore.Wasm.Slice

/-! ## The first of each key -/

theorem mem_firstsFrom {α : Type} (key : α → Bytes) {x : α} :
    ∀ (l : List α) (seen : HashSet Bytes),
      x ∈ firstsFrom key l seen → x ∈ l ∧ seen.contains (key x) = false := by
  intro l
  induction l with
  | nil =>
    intro seen h; simp [firstsFrom] at h
  | cons a t ih =>
    intro seen h
    unfold firstsFrom at h
    split at h
    · obtain ⟨h1, h2⟩ := ih seen h
      exact ⟨by simp [h1], h2⟩
    next hn =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨by simp, by simpa using hn⟩
      · obtain ⟨h1, h2⟩ := ih _ h
        rw [HashSet.contains_insert, Bool.or_eq_false_iff] at h2
        exact ⟨by simp [h1], h2.2⟩

theorem firstsFrom_nodup {α : Type} (key : α → Bytes) :
    ∀ (l : List α) (seen : HashSet Bytes), ((firstsFrom key l seen).map key).Nodup := by
  intro l
  induction l with
  | nil =>
    intro seen; simp [firstsFrom]
  | cons a t ih =>
    intro seen
    unfold firstsFrom
    split
    · exact ih seen
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun h => ?_, ih _⟩
      obtain ⟨y, hy, e⟩ := List.mem_map.mp h
      have := (mem_firstsFrom key t _ hy).2
      rw [e, HashSet.contains_insert] at this
      simp at this

theorem firstsFrom_cover {α : Type} (key : α → Bytes) {x : α} :
    ∀ (l : List α) (seen : HashSet Bytes),
      x ∈ l → seen.contains (key x) = true ∨ ∃ y ∈ firstsFrom key l seen, key y = key x := by
  intro l
  induction l with
  | nil =>
    intro seen h; simp at h
  | cons a t ih =>
    intro seen h
    unfold firstsFrom
    split
    next hs =>
      rcases List.mem_cons.mp h with rfl | h
      · exact .inl hs
      · exact ih seen h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr ⟨x, by simp, rfl⟩
      · rcases ih (seen.insert (key a)) h with h | ⟨y, hy, e⟩
        · rw [HashSet.contains_insert, Bool.or_eq_true] at h
          rcases h with h | h
          · exact .inr ⟨a, by simp, by simpa using h⟩
          · exact .inl h
        · exact .inr ⟨y, by simp [hy], e⟩

theorem firstsFrom_split {α : Type} (key : α → Bytes) {c : α} :
    ∀ (l : List α) (seen : HashSet Bytes) (a b : List α),
      firstsFrom key l seen = a ++ c :: b →
        ∃ l₁ l₂,
          l = l₁ ++ c :: l₂ ∧ ∀ x ∈ l₁, seen.contains (key x) = true ∨ ∃ y ∈ a, key y = key x := by
  intro l
  induction l with
  | nil =>
    intro seen a b h; simp [firstsFrom] at h
  | cons x t ih =>
    intro seen a b h
    unfold firstsFrom at h
    split at h
    next hs =>
      obtain ⟨l₁, l₂, rfl, h2⟩ := ih seen a b h
      refine ⟨x :: l₁, l₂, by simp, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact .inl hs
      · exact h2 y hy
    · cases a with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        exact ⟨[], t, by simp [h.1], by simp⟩
      | cons z a =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, h⟩ := h
        obtain ⟨l₁, l₂, rfl, h2⟩ := ih _ a b h
        refine ⟨x :: l₁, l₂, by simp, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact .inr ⟨y, by simp, rfl⟩
        · rcases h2 y hy with h3 | ⟨w, hw, e⟩
          · rw [HashSet.contains_insert, Bool.or_eq_true] at h3
            rcases h3 with h3 | h3
            · exact .inr ⟨x, by simp, by simpa using h3⟩
            · exact .inl h3
          · exact .inr ⟨w, by simp [hw], e⟩

theorem mem_firsts {α : Type} {key : α → Bytes} {l : List α} {x : α} (h : x ∈ firsts key l) :
    x ∈ l := (mem_firstsFrom key l ∅ h).1

theorem firsts_nodup {α : Type} (key : α → Bytes) (l : List α) :
    ((firsts key l).map key).Nodup := firstsFrom_nodup key l ∅

theorem firsts_cover {α : Type} (key : α → Bytes) {l : List α} {x : α} (h : x ∈ l) :
    ∃ y ∈ firsts key l, key y = key x := (firstsFrom_cover key l ∅ h).resolve_left (by simp)

theorem firsts_split {α : Type} {key : α → Bytes} {l a b : List α} {c : α}
    (h : firsts key l = a ++ c :: b) :
    ∃ l₁ l₂, l = l₁ ++ c :: l₂ ∧ ∀ x ∈ l₁, ∃ y ∈ a, key y = key x := by
  simpa using firstsFrom_split key l ∅ a b h

theorem mem_firsts_id {l : List Bytes} {x : Bytes} : x ∈ firsts id l ↔ x ∈ l := by
  refine ⟨mem_firsts, fun h => ?_⟩
  obtain ⟨y, hy, e⟩ := firsts_cover id h
  exact (show y = x from e) ▸ hy

/-! ## Counts -/

theorem counts_eq (ds : List Def) (n : Bytes) :
    (counts ds).getD n 0 = (ds.filter fun d => d.name == n).length := by
  induction ds with
  | nil => simp [counts]
  | cons d ds
    ih =>
    have e : counts (d :: ds) = (counts ds).insert d.name ((counts ds).getD d.name 0 + 1) := rfl
    rw [e, HashMap.getD_insert, List.filter_cons]
    by_cases h : d.name = n
    · subst h
      simp only [beq_self_eq_true, ↓reduceIte, List.length_cons, ih]
    · simp only [beq_iff_eq, h, ↓reduceIte, ih]

/-! ## The order of the constants -/

theorem mapM_ok {ε α β : Type} {f : α → Except ε β} :
    ∀ {l : List α} {r : List β}, l.mapM f = .ok r → l.map f = r.map .ok := by
  intro l
  induction l with
  | nil =>
    intro r h
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    simp [← h]
  | cons a t ih =>
    intro r h
    rw [List.mapM_cons] at h
    cases ha : f a with
    | error e => simp [ha, bind, Except.bind] at h
    | ok b =>
      cases ht : t.mapM f with
      | error e => simp [ha, ht, bind, Except.bind] at h
      | ok bs =>
        simp only [ha, ht, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
        simp [← h, ha, ih ht]

theorem mapM_error {ε α β : Type} {f : α → Except ε β} {e : ε} :
    ∀ {l : List α},
      l.mapM f = .error e →
        ∃ a x b, l = a ++ x :: b ∧ (∀ y ∈ a, ∃ v, f y = .ok v) ∧ f x = .error e := by
  intro l
  induction l with
  | nil =>
    intro h; simp [pure, Except.pure] at h
  | cons a t ih =>
    intro h
    rw [List.mapM_cons] at h
    cases ha : f a with
    | error x =>
      simp only [ha, bind, Except.bind, Except.error.injEq] at h
      exact ⟨[], a, t, rfl, by simp, by rw [ha, h]⟩
    | ok b =>
      cases ht : t.mapM f with
      | error x =>
        simp only [ha, ht, bind, Except.bind, Except.error.injEq] at h
        obtain ⟨p, c, q, rfl, hp, hf⟩ := ih (by rw [ht, h])
        refine ⟨a :: p, c, q, rfl, fun y hy => ?_, hf⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact ⟨b, ha⟩
        · exact hp y hy
      | ok bs => simp [ha, ht, bind, Except.bind, pure, Except.pure] at h

theorem rank_exact {g : Graph} {cs : List (Bytes × Bool)} {c : Bytes × Bool}
    {x : Nat × Bytes × Bool} (h : rank g cs c = .ok x) :
    x.2 = c ∧
      ∃ r : HashSet Bytes,
        (∀ y, r.contains y = true ↔ PathG g (maker c.1) y) ∧
          r.contains c.1 = false ∧ x.1 = (cs.filter fun k => r.contains k.1).length := by
  unfold rank at h
  split at h
  · simp at h
  next r hr =>
    split at h
    · simp at h
    next hc =>
      simp only [Except.ok.injEq] at h
      subst h
      exact ⟨rfl, r, reach_exact hr, by simpa using hc, rfl⟩

theorem filter_le {α : Type} {p q : α → Bool} :
    ∀ {l : List α},
      (∀ x ∈ l, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    intro h
    have := ih fun x hx => h x (by simp [hx])
    have ha := h a (by simp)
    simp only [List.filter_cons]
    cases hp : p a with
    | false => cases q a <;> simp <;> omega
    | true =>
      simp [ha hp]; omega

theorem filter_lt {α : Type} {p q : α → Bool} {b : α} :
    ∀ {l : List α},
      (∀ x ∈ l, p x = true → q x = true) →
        b ∈ l → q b = true → p b = false → (l.filter p).length < (l.filter q).length := by
  intro l
  induction l with
  | nil => simp
  | cons a t ih =>
    intro h hb hq hp
    have ht : ∀ x ∈ t, p x = true → q x = true := fun x hx => h x (by simp [hx])
    simp only [List.filter_cons]
    rcases List.mem_cons.mp hb with rfl | hb
    · have := filter_le ht
      simp [hq, hp]
      omega
    · have := ih ht hb hq hp
      have ha := h a (by simp)
      cases hpa : p a with
      | false => cases q a <;> simp <;> omega
      | true =>
        simp [ha hpa]; omega

theorem order_exact {g : Graph} {cs start : List (Bytes × Bool)} (h : order g cs = .ok start)
    (hk : ∀ c ∈ cs, maker c.1 ∈ g.getD c.1 []) :
    start.Perm cs ∧ ∀ a c b, start = a ++ c :: b → ∀ k ∈ c :: b, ¬PathG g (maker c.1) k.1 := by
  unfold order at h
  split at h
  · simp at h
  next ranked hr =>
    simp only [Except.ok.injEq] at h
    have hm := mapM_ok hr
    have hof : ∀ x ∈ ranked, x.2 ∈ cs ∧ rank g cs x.2 = .ok x := by
      intro x hx
      have : Except.ok x ∈ cs.map (rank g cs) := by
        rw [hm]; exact List.mem_map.mpr ⟨x, hx, rfl⟩
      obtain ⟨c, hc, e⟩ := List.mem_map.mp this
      have := (rank_exact e).1
      subst this
      exact ⟨hc, e⟩
    have hsnd : ranked.map (·.2) = cs := by
      have key :
        ∀ (l : List (Bytes × Bool)) (r : List (Nat × Bytes × Bool)),
          l.map (rank g cs) = r.map .ok → r.map (·.2) = l := by
        intro l
        induction l with
        | nil =>
          intro r e; cases r <;> simp_all
        | cons c t ih =>
          intro r e
          cases r with
          | nil => simp at e
          | cons x r =>
            simp only [List.map_cons, List.cons.injEq] at e
            simp only [List.map_cons, (rank_exact e.1).1, ih r e.2]
      exact key cs ranked hm
    have hp : (ranked.mergeSort fun a b => decide (a.1 ≤ b.1)).Perm ranked :=
      List.mergeSort_perm _ _
    refine ⟨?_, ?_⟩
    · rw [← h]
      exact (hp.map _).trans (hsnd ▸ List.Perm.refl _)
    · intro a c b e k hkb hpath
      rw [← h] at e
      obtain ⟨l₁, l₂, es, rfl, e2⟩ := List.map_eq_append_iff.mp e
      obtain ⟨y, l₃, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp e2
      have hs :=
        List.pairwise_mergeSort (le := fun a b : Nat × Bytes × Bool => decide (a.1 ≤ b.1))
          (by
            simp only [decide_eq_true_eq]; omega)
          (by
            simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
          ranked
      rw [es, List.pairwise_append, List.pairwise_cons] at hs
      have hy : y ∈ ranked := hp.mem_iff.mp (by simp [es])
      obtain ⟨-, r, hr1, hr2, hr3⟩ := rank_exact (hof y hy).2
      rcases List.mem_cons.mp hkb with rfl | hkb
      · rw [(hr1 _).mpr hpath] at hr2
        simp at hr2
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hkb
        have hle := hs.2.1.1 z hz
        have hz' : z ∈ ranked := hp.mem_iff.mp (by simp [es, hz])
        obtain ⟨hzc, hzr⟩ := hof z hz'
        obtain ⟨-, q, hq1, hq2, hq3⟩ := rank_exact hzr
        have : z.1 < y.1 := by
          rw [hq3, hr3]
          refine filter_lt (b := z.2) ?_ hzc ((hr1 _).mpr hpath) hq2
          intro x _ hx
          exact (hr1 _).mpr ((PathG.step hpath (hk _ hzc)).trans ((hq1 _).mp hx))
        simp only [decide_eq_true_eq] at hle
        omega

/-! ## A program -/

/-- What an accepted program holds. -/
structure ProgramS (sources : List Source) (r : Row) (p : Program) : Prop where
  row : p.row = r
  symbol : ∃ d ∈ defsS sources r, d.item.name = r.symbol
  kept : ∀ d, d ∈ p.kept ↔ ReachedS sources r d
  once : ∀ d ∈ p.kept, (defsS sources r).filter (fun e => e.item.name == d.item.name) = [d]
  values : ∀ d ∈ p.kept, ValueS (· ∈ p.kept) d
  start : ∀ c, c ∈ p.start ↔ ∃ d ∈ p.kept, d.item.name = c.1 ∧ d.sets = some c.2
  order : ∀ a c b, p.start = a ++ c :: b → ∀ k ∈ c :: b, ¬ReachS (defsS sources r) (makerS c.1) k.1
  outside : ∀ m, m ∈ p.outside ↔ OutsideS sources r m

theorem ProgramS.ready {sources : List Source} {r : Row} {p : Program} (h : ProgramS sources r p) :
    ReadyS sources r := by
  refine ⟨h.symbol, fun d hd => h.once d ((h.kept d).mpr hd), fun d hd => ?_, fun d hd hs hr => ?_⟩
  · have hv := h.values d ((h.kept d).mpr hd)
    refine ⟨hv.plain, fun hs => ?_, fun hs hk => ?_⟩
    · obtain ⟨m, hm, h1⟩ := hv.set hs
      exact ⟨m, (h.kept m).mp hm, h1⟩
    · obtain ⟨⟨m, hm, h1⟩, c, hc, h2⟩ := hv.once hs hk
      exact ⟨⟨m, (h.kept m).mp hm, h1⟩, c, (h.kept c).mp hc, h2⟩
  · obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hs
    have hc : (d.item.name, m) ∈ p.start := (h.start _).mpr ⟨d, (h.kept d).mpr hd, rfl, hm⟩
    obtain ⟨a, b, e⟩ := List.append_of_mem hc
    exact h.order a (d.item.name, m) b e (d.item.name, m) (by simp) hr

theorem forms_get (kept : List Def) (n : Bytes) :
    (forms kept)[n]? = (kept.find? fun d => d.name == n).map Def.form := by
  unfold forms
  induction kept with
  | nil => simp
  | cons d ds ih =>
    rw [List.foldr_cons, HashMap.getElem?_insert, List.find?_cons]
    by_cases h : d.name = n
    · subst h; simp
    · have hb : (d.name == n) = false := by simpa using h
      simp [hb, ih]

theorem forms_any {kept : List Def} {n : Bytes} {p : Form → Bool}
    (h : (forms kept)[n]?.any p = true) : ∃ d ∈ kept, d.item.name = n ∧ p d.form = true := by
  rw [forms_get] at h
  cases hf : kept.find? fun d => d.name == n with
  | none => simp [hf] at h
  | some d =>
    exact
      ⟨d, List.mem_of_find?_eq_some hf, show d.name = n by simpa using List.find?_some hf, by
        simpa [hf] using h⟩

theorem maker_there {kept : List Def} {n : Bytes} (h : hasMaker (forms kept) n = true) :
    ∃ m ∈ kept, m.item.kind = .function ∧ m.item.name = makerS n := by
  obtain ⟨m, hm, hn, hk⟩ := forms_any h
  exact ⟨m, hm, by simpa [Def.form] using hk, hn⟩

theorem lazy_there {kept : List Def} {n : Bytes} (h : isLazy (forms kept) n = true) :
    (∃ m ∈ kept, m.item.kind = .function ∧ m.item.name = makerS n) ∧
      ∃ c ∈ kept, c.item.name = n ++ utf8S "_once" ∧ c.item.text.data.toList = cellTextS n := by
  simp only [isLazy, Bool.and_eq_true] at h
  obtain ⟨c, hc, hn, ht⟩ := forms_any h.2
  exact ⟨maker_there h.1, c, hc, hn, beq_iff_eq.mp ht⟩

theorem fault_none {known : HashMap Bytes Form} {count : HashMap Bytes Nat} {d : Def}
    (h : fault known count d = none) :
    count.getD d.name 0 = 1 ∧
      d.plain = true ∧
      (d.sets.isSome = true → hasMaker known d.name = true) ∧
      (d.sets = none → d.item.kind = .variable → isLazy known d.name = true) := by
  unfold fault at h
  split at h
  · simp at h
  next h1 =>
    split at h
    · simp at h
    next h2 =>
      split at h
      · simp at h
      next h3 =>
        split at h
        · simp at h
        next h4 =>
          refine ⟨by simpa using h1, by simpa using h2, fun hs => ?_, fun hs hk => ?_⟩
          · simpa [hs] using h3
          · simpa [hs, hk] using h4

theorem constants_iff (kept : List Def) (c : Bytes × Bool) :
    c ∈ constantsOf kept ↔ ∃ d ∈ kept, d.item.name = c.1 ∧ d.sets = some c.2 := by
  simp only [constantsOf, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨d, hd, m, hm, rfl⟩
    exact ⟨d, hd, rfl, hm⟩
  · rintro ⟨d, hd, hn, hm⟩
    exact ⟨d, hd, c.2, hm, by rw [show d.name = c.1 from hn]⟩

theorem unknown_iff (ds kept : List Def) (m : Bytes) :
    m ∈ unknown ds kept ↔ (∃ d ∈ kept, UsesS d m) ∧ ∀ e ∈ ds, e.item.name ≠ m := by
  simp only [unknown, mem_firsts_id, List.mem_filter, List.mem_flatMap, uses_iff, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, mem_ofList, List.mem_map, not_exists, not_and]
  rfl

theorem program_exact {sources : List Source} {r : Row} {p : Program}
    (h : program sources r = .ok p) : ProgramS sources r p := by
  unfold program at h
  simp only [rowDefs_eq] at h
  generalize hds : defsS sources r = ds at h
  split at h
  · simp at h
  next hsym =>
    have hsym : ∃ d ∈ ds, d.name = r.symbol := by simpa using hsym
    split at h
    · simp at h
    next mine
      hmine =>
      have hr : ∀ x, mine.contains x = true ↔ ReachS ds r.symbol x := fun x =>
        (reach_exact hmine x).trans (path_iff ds _ x)
      split at h
      · simp at h
      next
        hf =>
        have hf :
          ∀ d ∈ ds.filter fun d => mine.contains d.name,
            fault (forms (ds.filter fun d => mine.contains d.name)) (counts ds) d = none := by
          simpa [firstFault, List.findSome?_eq_none_iff] using hf
        split at h
        · simp at h
        next start ho =>
          simp only [Except.ok.injEq] at h
          subst h
          generalize hkd : (ds.filter fun d => mine.contains d.name) = kept at hf ho
          have hk : ∀ d, d ∈ kept ↔ d ∈ ds ∧ ReachS ds r.symbol d.item.name := by
            intro d
            rw [← hkd, List.mem_filter, hr]
            rfl
          have hneed : ∀ c ∈ constantsOf kept, maker c.1 ∈ (graph ds).getD c.1 [] := by
            intro c hc
            obtain ⟨d, hd, hn, hs⟩ := (constants_iff kept c).mp hc
            obtain ⟨m, hm, -, e⟩ := maker_there ((fault_none (hf d hd)).2.2.1 (by simp [hs]))
            refine
              (graph_iff ds _ _).mpr
                ⟨d, ((hk d).mp hd).1, hn,
                  .inr
                    ⟨by simp [hs], by
                      rw [hn]; rfl⟩,
                  m, ((hk m).mp hm).1, ?_⟩
            rw [← hn]
            exact e
          obtain ⟨hperm, hord⟩ := order_exact ho hneed
          refine
            ⟨rfl, by
              rw [hds]; exact hsym, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro d
            unfold ReachedS
            rw [hds]
            exact hk d
          · intro d hd
            rw [hds]
            have h1 := (fault_none (hf d hd)).1
            rw [counts_eq] at h1
            obtain ⟨e, he⟩ := List.length_eq_one_iff.mp h1
            have : d ∈ ds.filter fun x => x.name == d.name :=
              List.mem_filter.mpr ⟨((hk d).mp hd).1, by simp⟩
            rw [he, List.mem_singleton] at this
            subst this
            exact he
          · intro d hd
            obtain ⟨-, h2, h3, h4⟩ := fault_none (hf d hd)
            exact ⟨h2, fun hs => maker_there (h3 hs), fun hs hv => lazy_there (h4 hs hv)⟩
          · intro c
            rw [hperm.mem_iff]
            exact constants_iff kept c
          · intro a c b e k hkm hreach
            rw [hds] at hreach
            exact hord a c b e k hkm ((path_iff ds _ _).mpr hreach)
          · intro m
            rw [unknown_iff]
            unfold OutsideS ReachedS
            simp only [hds, hk]

theorem program_error {sources : List Source} {r : Row} {e : Stop}
    (h : program sources r = .error e) :
    (∃ p w, e = .form p w) ∨
      e = .missed r.symbol ∧ ∀ d ∈ defsS sources r, d.item.name ≠ r.symbol := by
  unfold program at h
  simp only [rowDefs_eq] at h
  split at h
  next hsym =>
    simp only [Except.error.injEq] at h
    refine .inr ⟨h.symm, fun d hd hn => ?_⟩
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hsym
    exact hsym d hd hn
  · split at h
    · simp only [Except.error.injEq] at h
      exact .inl ⟨_, _, h.symm⟩
    · split at h
      · simp only [Except.error.injEq] at h
        exact .inl ⟨_, _, h.symm⟩
      · split at h
        · simp only [Except.error.injEq] at h
          exact .inl ⟨_, _, h.symm⟩
        · simp at h

end FvdepAudit.Wasm.Slice.Proof

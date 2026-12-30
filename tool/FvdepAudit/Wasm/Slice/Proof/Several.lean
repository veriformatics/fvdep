import FvdepAudit.Wasm.Slice.Proof.Program

/-! Several programs side by side: one meaning of a name (R5), the runtime's functions (S5)
(contract `docs/contracts/U21-wasm.md` R5, S5). -/

namespace FvdepAudit.Wasm.Slice.Proof

open Std
open FvdepAudit.Wasm.CText.Spec FvdepAudit.Wasm.Slice.Spec
open FvdepCore.Wasm.CText (Bytes Item Kind)
open FvdepCore.Wasm.Slice

/-! ## The first text -/

theorem least_none {l : List Bytes} (h : least l = none) : l = [] := by
  cases l with
  | nil => rfl
  | cons a t =>
    unfold least at h
    split at h
    · simp at h
    · split at h <;> simp at h

theorem least_some {l : List Bytes} {n : Bytes} (h : least l = some n) :
    n ∈ l ∧ ∀ m ∈ l, ¬m < n := by
  induction l generalizing n with
  | nil => simp [least] at h
  | cons a t ih =>
    unfold least at h
    split at h
    next ht =>
      simp only [Option.some.injEq] at h
      subst h
      rw [least_none ht]
      simp
    next b hb =>
      obtain ⟨h1, h2⟩ := ih hb
      split at h
      next hlt =>
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨by simp, fun m hm hma => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hm
        · exact List.lt_irrefl m hma
        · exact h2 m hm (List.lt_trans hma hlt)
      next hlt =>
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨by simp [h1], fun m hm => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hlt
        · exact h2 m hm

/-! ## Meanings -/

theorem kept_unique {sources : List Source} {r : Row} {p : Program} (hp : ProgramS sources r p)
    {d e : Def} (hd : d ∈ p.kept) (he : e ∈ p.kept) (h : e.item.name = d.item.name) : e = d := by
  have := hp.once d hd
  have hm : e ∈ (defsS sources r).filter fun x => x.item.name == d.item.name :=
    List.mem_filter.mpr ⟨((hp.kept e).mp he).1, by simp [h]⟩
  rw [this, List.mem_singleton] at hm
  exact hm

theorem means_iff {sources : List Source} {r : Row} {p : Program} (hp : ProgramS sources r p)
    (n : Bytes) (f : Item × Option Bool) : (meanings p)[n]? = some f ↔ MeansS sources r n f := by
  rw [meanings, forms_get, Option.map_eq_some_iff]
  constructor
  · rintro ⟨d, hd, rfl⟩
    have hn : d.name = n := by simpa using List.find?_some hd
    exact ⟨d, (hp.kept d).mp (List.mem_of_find?_eq_some hd), hn, rfl⟩
  · rintro ⟨d, hd, rfl, rfl⟩
    have hd := (hp.kept d).mpr hd
    cases hf : p.kept.find? fun x => x.name == d.item.name with
    | none =>
      have hn : ¬d.name = d.item.name := by simpa using List.find?_eq_none.mp hf d hd
      exact absurd rfl hn
    | some e =>
      have he := List.mem_of_find?_eq_some hf
      have hn : e.name = d.item.name := by simpa using List.find?_some hf
      exact
        ⟨e, rfl, by
          rw [kept_unique hp hd he hn]; rfl⟩

/-! ## R5 for one name -/

abbrev Meanings := String × HashMap Bytes Form

theorem clashOf_none {ms : List Meanings} {n : Bytes} (h : clashOf ms n = none) :
    ∀ p ∈ ms, ∀ q ∈ ms, ∀ f g, p.2[n]? = some f → q.2[n]? = some g → f = g := by
  unfold clashOf at h
  split at h
  next e =>
    intro p hp q _ f g hf
    have := List.filterMap_eq_nil_iff.mp e p hp
    simp [hf] at this
  next first m rest
    e =>
    have all : ∀ p ∈ ms, ∀ f, p.2[n]? = some f → f = m := by
      intro p hp f hf
      have : (p.1, f) ∈ ms.filterMap fun p : Meanings => p.2[n]?.map fun m => (p.1, m) :=
        List.mem_filterMap.mpr ⟨p, hp, by simp [hf]⟩
      rw [e] at this
      rcases List.mem_cons.mp this with e2 | hr
      · exact (Prod.mk.inj e2).2
      · simp only [Option.map_eq_none_iff, List.find?_eq_none, bne_iff_ne, ne_eq,
          Decidable.not_not] at h
        exact h _ hr
    intro p hp q hq f g hf hg
    rw [all p hp f hf, all q hq g hg]

theorem clashOf_some {ms : List Meanings} {n : Bytes} {id other : String}
    (h : clashOf ms n = some (id, other)) :
    ∃ a p b q c f g,
      ms = a ++ p :: b ++ q :: c ∧
        p.1 = other ∧
        q.1 = id ∧
        (∀ r ∈ a, r.2[n]? = none) ∧
        p.2[n]? = some f ∧ (∀ r ∈ b, ∀ k, r.2[n]? = some k → k = f) ∧ q.2[n]? = some g ∧ g ≠ f := by
  unfold clashOf at h
  split at h
  · simp at h
  next first m rest
    e =>
    obtain ⟨a, p, l, rfl, ha, hp, hl⟩ := List.filterMap_eq_cons_iff.mp e
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h hp
    obtain ⟨x, hx, rfl, rfl⟩ := h
    obtain ⟨f, hf, rfl, rfl⟩ := hp
    obtain ⟨hne, as, bs, rfl, has⟩ := List.find?_eq_some_iff_append.mp hx
    obtain ⟨b1, l2, rfl, hb1, hl2⟩ := List.filterMap_eq_append_iff.mp hl
    obtain ⟨b2, q, c, rfl, hb2, hq, -⟩ := List.filterMap_eq_cons_iff.mp hl2
    simp only [Option.map_eq_some_iff] at hq
    obtain ⟨g, hg, rfl⟩ := hq
    refine ⟨a, p, b1 ++ b2, q, c, f, g, by simp, rfl, rfl, ?_, hf, ?_, hg, by simpa using hne⟩
    · intro r hr
      simpa using ha r hr
    · intro r hr k hk
      rcases List.mem_append.mp hr with hr | hr
      · have hm : (r.1, k) ∈ as := by
          rw [← hb1]
          exact List.mem_filterMap.mpr ⟨r, hr, by simp [hk]⟩
        simpa using has _ hm
      · have := hb2 r hr
        simp [hk] at this

/-! ## R5 for the programs of a slice -/

/-- The programs that `cut` made, one for each row in order. -/
structure AllS (sources : List Source) (rows : List Row) (ps : List Program) : Prop where
  rows : ps.map (·.row) = rows
  each : ∀ p ∈ ps, ProgramS sources p.row p

theorem all_exact {sources : List Source} {rows : List Row} {ps : List Program}
    (h : rows.mapM (program sources) = .ok ps) : AllS sources rows ps := by
  have hm := mapM_ok h
  clear h
  induction rows generalizing ps with
  | nil =>
    cases ps with
    | nil => exact ⟨rfl, by simp⟩
    | cons p ps => simp at hm
  | cons r rows ih =>
    cases ps with
    | nil => simp at hm
    | cons p ps =>
      simp only [List.map_cons, List.cons.injEq] at hm
      have hp := program_exact hm.1
      obtain ⟨h1, h2⟩ := ih hm.2
      refine ⟨by rw [List.map_cons, h1, hp.row], fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [hp.row]; exact hp
      · exact h2 q hq

theorem AllS.row_mem {sources : List Source} {rows : List Row} {ps : List Program}
    (h : AllS sources rows ps) {p : Program} (hp : p ∈ ps) : p.row ∈ rows := by
  rw [← h.rows]; exact List.mem_map.mpr ⟨p, hp, rfl⟩

theorem AllS.of_row {sources : List Source} {rows : List Row} {ps : List Program}
    (h : AllS sources rows ps) {r : Row} (hr : r ∈ rows) :
    ∃ p ∈ ps, p.row = r ∧ ProgramS sources r p := by
  rw [← h.rows] at hr
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
  exact ⟨p, hp, rfl, h.each p hp⟩

def table (ps : List Program) : List Meanings := ps.map fun p => (p.row.id, meanings p)

theorem clash_unfold (ps : List Program) :
    clash ps =
      match
        least
          (ps.flatMap fun p =>
            (p.kept.map Def.name).filter fun n => (clashOf (table ps) n).isSome) with
      | none => none
      | some n => (clashOf (table ps) n).map fun c => (c.1, c.2, n) := rfl

/-- A name that two programs define in two ways is found. -/
theorem clash_names {sources : List Source} {rows : List Row} {ps : List Program}
    (h : AllS sources rows ps) {id other : String} {n : Bytes}
    (hc : ClashS sources rows id other n) :
    n ∈
      ps.flatMap fun p => (p.kept.map Def.name).filter fun n => (clashOf (table ps) n).isSome := by
  obtain ⟨a, p, b, q, c, f, g, hrows, -, -, -, hp, -, hq, hne⟩ := hc
  obtain ⟨x, hx, hxr, hxs⟩ := h.of_row (r := p) (by simp [hrows])
  obtain ⟨y, hy, hyr, hys⟩ := h.of_row (r := q) (by simp [hrows])
  have h1 := (means_iff hxs n f).mpr hp
  have h2 := (means_iff hys n g).mpr hq
  obtain ⟨d, hd, hn, -⟩ := hp
  refine
    List.mem_flatMap.mpr
      ⟨x, hx, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨d, (hxs.kept d).mpr hd, hn⟩, ?_⟩⟩
  cases hcl : clashOf (table ps) n with
  | some _ => rfl
  | none =>
    have :=
      clashOf_none hcl _ (List.mem_map.mpr ⟨x, hx, rfl⟩) _ (List.mem_map.mpr ⟨y, hy, rfl⟩) f g h1 h2
    exact absurd this.symm hne

theorem clash_none {sources : List Source} {rows : List Row} {ps : List Program}
    (h : AllS sources rows ps) (hc : clash ps = none) :
    (∀ id other n, ¬ClashS sources rows id other n) ∧
      ∀ p ∈ ps,
        ∀ q ∈ ps,
          ∀ d ∈ p.kept,
            ∀ e ∈ q.kept, d.item.name = e.item.name → d.item = e.item ∧ d.sets = e.sets := by
  have hl :
    (ps.flatMap fun p => (p.kept.map Def.name).filter fun n => (clashOf (table ps) n).isSome) =
      [] := by
    rw [clash_unfold] at hc
    split at hc
    next hl => exact least_none hl
    next n hl =>
      obtain ⟨p, -, hn⟩ := List.mem_flatMap.mp (least_some hl).1
      have := (List.mem_filter.mp hn).2
      simp only [Option.map_eq_none_iff] at hc
      rw [hc] at this
      simp at this
  refine ⟨fun id other n hn => ?_, fun p hp q hq d hd e he hde => ?_⟩
  · have := clash_names h hn
    rw [hl] at this
    simp at this
  · have hno : clashOf (table ps) d.item.name = none := by
      cases hcl : clashOf (table ps) d.item.name with
      | none => rfl
      | some
        c =>
        have :
          d.item.name ∈
            ps.flatMap fun p =>
              (p.kept.map Def.name).filter fun n => (clashOf (table ps) n).isSome :=
          List.mem_flatMap.mpr
            ⟨p, hp, List.mem_filter.mpr ⟨List.mem_map.mpr ⟨d, hd, rfl⟩, by simp [hcl]⟩⟩
        rw [hl] at this
        simp at this
    have h1 :=
      (means_iff (h.each p hp) d.item.name (d.item, d.sets)).mpr
        ⟨d, ((h.each p hp).kept d).mp hd, rfl, rfl⟩
    have h2 :=
      (means_iff (h.each q hq) d.item.name (e.item, e.sets)).mpr
        ⟨e, ((h.each q hq).kept e).mp he, hde.symm, rfl⟩
    have :=
      clashOf_none hno _ (List.mem_map.mpr ⟨p, hp, rfl⟩) _ (List.mem_map.mpr ⟨q, hq, rfl⟩) _ _ h1 h2
    exact ⟨(Prod.mk.inj this).1, (Prod.mk.inj this).2⟩

theorem clash_some {sources : List Source} {rows : List Row} {ps : List Program}
    (h : AllS sources rows ps) {id other : String} {n : Bytes}
    (hc : clash ps = some (id, other, n)) :
    ClashS sources rows id other n ∧ ∀ m i o, ClashS sources rows i o m → ¬m < n := by
  rw [clash_unfold] at hc
  split at hc
  · simp at hc
  next k hl =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at hc
    obtain ⟨i, o, hcl, rfl, rfl, rfl⟩ := hc
    refine ⟨?_, fun m i o hm => (least_some hl).2 m (clash_names h hm)⟩
    obtain ⟨a, p, b, q, c, f, g, e, h1, h2, h3, h4, h5, h6, h7⟩ := clashOf_some hcl
    unfold table at e
    obtain ⟨l1, l2, rfl, e1, e2⟩ := List.map_eq_append_iff.mp e
    obtain ⟨y, c', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp e2
    obtain ⟨a', l3, rfl, rfl, e3⟩ := List.map_eq_append_iff.mp e1
    obtain ⟨x, b', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp e3
    have each := h.each
    refine
      ⟨a'.map (·.row), x.row, b'.map (·.row), y.row, c'.map (·.row), f, g, ?_, h1, h2, ?_,
        (means_iff (each x (by simp)) k f).mp h4, ?_, (means_iff (each y (by simp)) k g).mp h6, h7⟩
    · rw [← h.rows]; simp
    · intro r hr s hs
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
      have := (means_iff (each z (by simp [hz])) k s).mpr hs
      rw [h3 _ (List.mem_map.mpr ⟨z, hz, rfl⟩)] at this
      simp at this
    · intro r hr s hs
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
      exact h5 _ (List.mem_map.mpr ⟨z, hz, rfl⟩) s ((means_iff (each z (by simp [hz])) k s).mpr hs)

end FvdepAudit.Wasm.Slice.Proof

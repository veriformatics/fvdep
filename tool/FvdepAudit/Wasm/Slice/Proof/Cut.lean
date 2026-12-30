import FvdepAudit.Wasm.Slice.Proof.Several

/-! The slicer whole: an accepted slice, its order, its refusals, its text, the names asked of the
toolchain (contract `docs/contracts/U21-wasm.md` S1, S2, S5, R5, T1, T3). -/

namespace FvdepAudit.Wasm.Slice.Proof

open Std
open FvdepAudit.Wasm.CText.Spec FvdepAudit.Wasm.Slice.Spec
open FvdepCore.Wasm.CText (Bytes Item Kind)
open FvdepCore.Wasm.Slice

/-! ## The files -/

theorem source_exact {file : File} {s : Source} (h : readSource file = .ok s) : SourceS file s := by
  unfold readSource at h
  split at h
  · simp at h
  next is hr =>
    simp only [Except.ok.injEq] at h
    subst h
    refine ⟨rfl, FvdepAudit.Wasm.CText.Proof.read_exact _ _ hr, fun sets hs => ?_⟩
    simp only [Option.map_eq_some_iff] at hs
    obtain ⟨i, hi, rfl⟩ := hs
    unfold startOf at hi
    simp only at hi
    split at hi
    next _ _ f hf => exact ⟨f, .inl hf, FvdepAudit.Wasm.CText.Proof.init_exact hi⟩
    next _ _ f hf hg => exact ⟨f, .inr ⟨hf, hg⟩, FvdepAudit.Wasm.CText.Proof.init_exact hi⟩
    · simp at hi

theorem sources_exact {files : List File} {sources : List Source}
    (h : files.mapM readSource = .ok sources) : SourcesS files sources := by
  have hm := mapM_ok h
  clear h
  induction files generalizing sources with
  | nil =>
    cases sources with
    | nil => exact ⟨rfl, by simp⟩
    | cons s ss => simp at hm
  | cons f fs ih =>
    cases sources with
    | nil => simp at hm
    | cons s ss =>
      simp only [List.map_cons, List.cons.injEq] at hm
      obtain ⟨h1, h2⟩ := ih hm.2
      refine ⟨by simp [h1], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact source_exact hm.1
      · exact h2 x hx

theorem declared_iff (sources : List Source) (r : Row) (n : Bytes) :
    n ∈ rowDeclared sources r ↔ DeclaredS sources r n := by
  unfold rowDeclared DeclaredS
  rw [mine_eq]
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, Bool.or_eq_true, beq_iff_eq,
    and_assoc]

/-! ## The runtime's functions (S5) -/

theorem missing_iff (table : Table) (sources : List Source) (r : Row) (n m : Bytes) :
    missing table (HashSet.ofList (rowDeclared sources r)) n = some m ↔
      MissingS table sources r n m := by
  unfold missing MissingS
  split
  next h => simp [h]
  next k hk h =>
    simp only [h, Option.some.injEq, reduceCtorEq, false_and, or_false]
    constructor
    · rintro rfl
      exact ⟨rfl, fun e => hk (by rw [e])⟩
    · exact fun h => h.1
  next
    h =>
    simp only [h, reduceCtorEq, false_and, false_or, true_and, mem_ofList, declared_iff,
      Option.ite_none_right_eq_some, Option.some.injEq]
    exact ⟨fun h => ⟨h.1, h.2.symm⟩, fun h => ⟨h.1, h.2.symm⟩⟩

theorem lacks_some {table : Table} {sources : List Source} {p : Program}
    (hp : ProgramS sources p.row p) {n : Bytes} (h : lacks table sources p = some n) :
    LacksS table sources p.row n := by
  obtain ⟨h1, h2⟩ := least_some h
  simp only [List.mem_filterMap, missing_iff, hp.outside] at h1 h2
  exact ⟨h1, fun m k hm hk => h2 k ⟨m, hm, hk⟩⟩

theorem lacks_none {table : Table} {sources : List Source} {p : Program}
    (hp : ProgramS sources p.row p) (h : lacks table sources p = none) (m n : Bytes)
    (hm : OutsideS sources p.row m) : ¬MissingS table sources p.row m n := by
  have := least_none h
  rw [List.filterMap_eq_nil_iff] at this
  intro hn
  have := this m ((hp.outside m).mpr hm)
  rw [(missing_iff table sources p.row m n).mpr hn] at this
  simp at this

/-! ## An accepted slice -/

/-- What `cut` found out before it put the programs together. -/
structure JoinS (table : Table) (found : List Bytes) (sources : List Source) (rows : List Row)
    (ps : List Program) : Prop where
  found : ∀ n ∈ found, DefinedS sources n
  all : AllS sources rows ps
  agree :
    ∀ p ∈ ps,
      ∀ q ∈ ps,
        ∀ d ∈ p.kept, ∀ e ∈ q.kept, d.item.name = e.item.name → d.item = e.item ∧ d.sets = e.sets
  runs : ∀ p ∈ ps, ∀ m n, OutsideS sources p.row m → ¬MissingS table sources p.row m n
  apart :
    ∀ p ∈ ps, ∀ m, OutsideS sources p.row m → ∀ k ∈ (joined sources rows ps).kept, k.item.name ≠ m

section

variable {tb : Table} {found : List Bytes} {sources : List Source} {rows : List Row}
  {ps : List Program}

theorem kept_of (h : JoinS tb found sources rows ps) {k : Def}
    (hk : k ∈ (joined sources rows ps).kept) : ∃ p ∈ ps, k ∈ p.kept := by
  have := h.all
  simpa [List.mem_flatMap] using mem_firsts hk

theorem kept_rep (h : JoinS tb found sources rows ps) {p : Program} (hp : p ∈ ps) {d : Def}
    (hd : d ∈ p.kept) : ∃ k ∈ (joined sources rows ps).kept, k.item = d.item ∧ k.sets = d.sets := by
  obtain ⟨k, hk, e⟩ := firsts_cover Def.name (List.mem_flatMap.mpr ⟨p, hp, hd⟩)
  obtain ⟨q, hq, hkq⟩ := kept_of h hk
  exact ⟨k, hk, h.agree q hq p hp k hkq d hd e⟩

theorem start_iff (h : JoinS tb found sources rows ps) (c : Bytes × Bool) :
    c ∈ (joined sources rows ps).start ↔
      ∃ d ∈ (joined sources rows ps).kept, d.item.name = c.1 ∧ d.sets = some c.2 := by
  constructor
  · intro hc
    obtain ⟨p, hp, hcp⟩ := List.mem_flatMap.mp (mem_firsts hc)
    obtain ⟨d, hd, hn, hs⟩ := ((h.all.each p hp).start c).mp hcp
    obtain ⟨k, hk, h1, h3⟩ := kept_rep h hp hd
    exact
      ⟨k, hk, by
        rw [h1]; exact hn, h3.trans hs⟩
  · rintro ⟨d, hd, hn, hs⟩
    obtain ⟨p, hp, hdp⟩ := kept_of h hd
    have hc := ((h.all.each p hp).start c).mpr ⟨d, hdp, hn, hs⟩
    obtain ⟨y, hy, e⟩ :=
      firsts_cover (fun x : Bytes × Bool => x.1) (List.mem_flatMap.mpr ⟨p, hp, hc⟩)
    obtain ⟨q, hq, hyq⟩ := List.mem_flatMap.mp (mem_firsts hy)
    obtain ⟨d', hd', hn', hs'⟩ := ((h.all.each q hq).start y).mp hyq
    have := (h.agree q hq p hp d' hd' d hdp (by rw [hn', hn, e])).2
    rw [hs', hs, Option.some.injEq] at this
    have : y = c := Prod.ext e this
    exact this ▸ hy

theorem AllS.ready (h : AllS sources rows ps) : ∀ r ∈ rows, ReadyS sources r := by
  intro r hr
  obtain ⟨p, -, -, hp⟩ := h.of_row hr
  exact hp.ready

theorem joined_exact (h : JoinS tb found sources rows ps) :
    SliceS tb found sources rows (joined sources rows ps) := by
  refine ⟨h.found, h.all.ready, rfl, firsts_nodup Def.name _, ?_, ?_, ?_, ?_, ?_, start_iff h⟩
  · intro d hd
    obtain ⟨p, hp, hdp⟩ := kept_of h hd
    exact ⟨p.row, h.all.row_mem hp, ((h.all.each p hp).kept d).mp hdp⟩
  · intro r hr d hd
    obtain ⟨p, hp, rfl, hs⟩ := h.all.of_row hr
    exact kept_rep h hp ((hs.kept d).mpr hd)
  · intro r hr m hm
    obtain ⟨p, hp, rfl, -⟩ := h.all.of_row hr
    exact ⟨h.apart p hp m hm, fun n => h.runs p hp m n hm⟩
  · intro d hd
    obtain ⟨p, hp, hdp⟩ := kept_of h hd
    have hv := (h.all.each p hp).values d hdp
    have rep :
      ∀ n,
        (∃ m, m ∈ p.kept ∧ m.item.kind = .function ∧ m.item.name = n) →
          ∃ m, m ∈ (joined sources rows ps).kept ∧ m.item.kind = .function ∧ m.item.name = n := by
      rintro n ⟨m, hm, h1, rfl⟩
      obtain ⟨k, hk, e, -⟩ := kept_rep h hp hm
      exact
        ⟨k, hk, by
          rw [e]; exact h1, by rw [e]⟩
    refine ⟨hv.plain, fun hs => rep _ (hv.set hs), fun hs hk => ?_⟩
    obtain ⟨h1, c, hc, h2, h3⟩ := hv.once hs hk
    obtain ⟨k, hk, e, -⟩ := kept_rep h hp hc
    exact
      ⟨rep _ h1, k, hk, by
        rw [e]; exact h2, by
        rw [e]; exact h3⟩
  · exact firsts_nodup (fun x : Bytes × Bool => x.1) _

theorem flatMap_split {α β : Type} {f : α → List β} {c : β} :
    ∀ {l : List α} {a b : List β},
      l.flatMap f = a ++ c :: b → ∃ x ∈ l, ∃ a' b', f x = a' ++ c :: b' ∧ ∀ y ∈ a', y ∈ a := by
  intro l
  induction l with
  | nil =>
    intro a b h; simp at h
  | cons x t ih =>
    intro a b h
    rw [List.flatMap_cons] at h
    rcases List.append_eq_append_iff.mp h with ⟨a2, rfl, h2⟩ | ⟨c2, h1, h2⟩
    · obtain ⟨y, hy, a', b', h3, h4⟩ := ih h2
      exact ⟨y, by simp [hy], a', b', h3, fun z hz => by simp [h4 z hz]⟩
    · cases c2 with
      | nil =>
        simp only [List.nil_append] at h2
        obtain ⟨y, hy, a', b', h3, h4⟩ := ih (a := []) (b := b) (by simp [← h2])
        exact ⟨y, by simp [hy], a', b', h3, fun z hz => by simpa using h4 z hz⟩
      | cons z c2 =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, -⟩ := h2
        exact ⟨x, by simp, a, c2, h1, fun y hy => hy⟩

theorem joined_order (h : JoinS tb found sources rows ps) : OrderS (joined sources rows ps) := by
  intro a c b hs k hk hreach
  obtain ⟨l₁, l₂, hl, hbefore⟩ := firsts_split hs
  obtain ⟨p, hp, a', b', hps, ha'⟩ := flatMap_split hl
  have hpS := h.all.each p hp
  obtain ⟨d, hd, hdn, hds⟩ := (hpS.start c).mp (by simp [hps])
  have hreached :
    ∀ x,
      ReachS (joined sources rows ps).kept (makerS c.1) x →
        ReachS (defsS sources p.row) (makerS c.1) x ∧ ∃ e ∈ p.kept, e.item.name = x := by
    intro x hx
    induction hx with
    | start =>
      obtain ⟨m, hm, -, e⟩ := (hpS.values d hd).set (by simp [hds])
      exact ⟨.start, m, hm, by rw [e, hdn]⟩
    | @step u e _ hu huse he ih =>
      obtain ⟨h1, u', hu', hn⟩ := ih
      obtain ⟨q, hq, huq⟩ := kept_of h hu
      obtain ⟨ht, hset⟩ := h.agree p hp q hq u' hu' u huq hn
      have huse' : UsesS u' e.item.name := by
        rcases huse with ho | ⟨h2, h3⟩
        · exact
            .inl
              (by
                rw [ht]; exact ho)
        · exact
            .inr
              ⟨by
                rw [hset]; exact h2, by
                rw [hn]; exact h3⟩
      have hu2 := (hpS.kept u').mp hu'
      by_cases hdef : ∃ e' ∈ defsS sources p.row, e'.item.name = e.item.name
      · obtain ⟨e', he', hn'⟩ := hdef
        rw [← hn'] at huse' ⊢
        exact
          ⟨.step (hn ▸ h1) hu2.1 huse' he', e',
            (hpS.kept e').mpr ⟨he', .step hu2.2 hu2.1 huse' he'⟩, rfl⟩
      · refine absurd rfl (h.apart p hp e.item.name ⟨⟨u', hu2, huse'⟩, ?_⟩ e he)
        intro x hx hxn
        exact hdef ⟨x, hx, hxn⟩
  obtain ⟨hr, e, he, hen⟩ := hreached k.1 hreach
  have hkS : k ∈ (joined sources rows ps).start := by
    rw [hs]; simp [hk]
  obtain ⟨dk, hdk, hdkn, hdks⟩ := (start_iff h k).mp hkS
  obtain ⟨q, hq, hdkq⟩ := kept_of h hdk
  have hes := (h.agree p hp q hq e he dk hdkq (by rw [hen, hdkn])).2
  have hkp : k ∈ p.start := (hpS.start k).mpr ⟨e, he, hen, by rw [hes, hdks]⟩
  have hnot : k ∉ c :: b' := fun hkb => hpS.order a' c b' hps k hkb hr
  have hka : k ∈ a' := by
    rw [hps, List.mem_append] at hkp
    exact hkp.resolve_right hnot
  obtain ⟨y, hy, hyk⟩ := hbefore k (ha' k hka)
  have hnd : ((joined sources rows ps).start.map fun x => x.1).Nodup :=
    firsts_nodup (fun x : Bytes × Bool => x.1) _
  rw [hs, List.map_append, List.nodup_append] at hnd
  exact hnd.2.2 y.1 (List.mem_map.mpr ⟨y, hy, rfl⟩) k.1 (List.mem_map.mpr ⟨k, hk, rfl⟩) hyk

theorem joined_declared (h : JoinS tb found sources rows ps) :
    DeclarationsS sources rows (joined sources rows ps) := by
  intro t ht
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
  obtain ⟨s, hs, hi⟩ := List.mem_flatMap.mp (mem_firsts hi)
  simp only [List.mem_filter, Bool.and_eq_true, beq_iff_eq, mem_ofList, List.mem_flatMap] at hi
  obtain ⟨hi, hk, p, hp, hm⟩ := hi
  exact ⟨s, hs, i, hi, hk, rfl, p.row, h.all.row_mem hp, ((h.all.each p hp).outside _).mp hm⟩

end

/-! ## `cut` -/

theorem defined_iff (sources : List Source) (n : Bytes) :
    (HashSet.ofList ((sources.flatMap Source.defs).map Def.name)).contains n = true ↔
      DefinedS sources n := by
  rw [mem_ofList]
  simp only [List.mem_map, List.mem_flatMap, defs_eq, DefinedS]
  constructor
  · rintro ⟨d, ⟨s, hs, hd⟩, hn⟩
    exact ⟨s, hs, d, hd, hn⟩
  · rintro ⟨s, hs, d, hd, hn⟩
    exact ⟨d, ⟨s, hs, hd⟩, hn⟩

theorem undefined_some {found : List Bytes} {sources : List Source} {n : Bytes}
    (h : undefined found sources = some n) :
    ∃ a b, found = a ++ n :: b ∧ (∀ m ∈ a, DefinedS sources m) ∧ ¬DefinedS sources n := by
  unfold undefined at h
  obtain ⟨hn, a, b, rfl, ha⟩ := List.find?_eq_some_iff_append.mp h
  refine ⟨a, b, rfl, fun m hm => (defined_iff sources m).mp (by simpa using ha m hm), fun hd => ?_⟩
  rw [(defined_iff sources n).mpr hd] at hn
  simp at hn

theorem undefined_none {found : List Bytes} {sources : List Source}
    (h : undefined found sources = none) : ∀ n ∈ found, DefinedS sources n := by
  intro n hn
  unfold undefined at h
  refine (defined_iff sources n).mp ?_
  have := List.find?_eq_none.mp h n hn
  cases hc : (HashSet.ofList ((sources.flatMap Source.defs).map Def.name)).contains n with
  | true => rfl
  | false =>
    exact
      absurd
        (by
          rw [hc]; rfl)
        this

theorem stray_none {s : Cut} {ps : List Program} (h : stray s ps = none) :
    ∀ p ∈ ps, ∀ m ∈ p.outside, ∀ k ∈ s.kept, k.item.name ≠ m := by
  intro p hp m hm k hk hn
  have := List.findSome?_eq_none_iff.mp h p hp
  have := List.find?_eq_none.mp this m hm
  rw [mem_ofList] at this
  exact this (List.mem_map.mpr ⟨k, hk, hn⟩)

theorem cut_exact {table : Table} {found : List Bytes} {files : List File} {rows : List Row}
    {s : Cut} (h : cut table found files rows = .ok s) :
    ∃ sources ps,
      SourcesS files sources ∧ JoinS table found sources rows ps ∧ s = joined sources rows ps := by
  unfold cut at h
  split at h
  · simp at h
  next sources hs =>
    split at h
    · simp at h
    next hu =>
      split at h
      · simp at h
      next ps hps =>
        have hall := all_exact hps
        split at h
        · simp at h
        next hc =>
          split at h
          · simp at h
          next hl =>
            simp only at h
            split at h
            · simp at h
            next hst =>
              simp only [Except.ok.injEq] at h
              refine
                ⟨sources, ps, sources_exact hs,
                  ⟨undefined_none hu, hall, (clash_none hall hc).2, ?_, ?_⟩, h.symm⟩
              · intro p hp m n hm
                have := List.findSome?_eq_none_iff.mp hl p hp
                exact lacks_none (hall.each p hp) (by simpa using this) m n hm
              · intro p hp m hm
                exact stray_none hst p hp m (((hall.each p hp).outside m).mpr hm)

/-! ## The claims -/

theorem slice_exact (table : Table) (found : List Bytes) (files : List File) (rows : List Row)
    (s : Cut) (h : cut table found files rows = .ok s) :
    ∃ sources,
      SourcesS files sources ∧
        SliceS table found sources rows s ∧ DeclarationsS sources rows s := by
  obtain ⟨sources, ps, h1, h2, rfl⟩ := cut_exact h
  exact ⟨sources, h1, joined_exact h2, joined_declared h2⟩

theorem slice_order (table : Table) (found : List Bytes) (files : List File) (rows : List Row)
    (s : Cut) (h : cut table found files rows = .ok s) : OrderS s := by
  obtain ⟨sources, ps, -, h2, rfl⟩ := cut_exact h
  exact joined_order h2

theorem slice_stops (table : Table) (found : List Bytes) (files : List File) (rows : List Row)
    (e : Stop) (h : cut table found files rows = .error e) :
    (∃ p w, e = .form p w) ∨
      ∃ sources, SourcesS files sources ∧ StopS table found sources rows e := by
  unfold cut at h
  split at h
  next x hx =>
    simp only [Except.error.injEq] at h
    subst h
    obtain ⟨-, f, -, -, -, hf⟩ := mapM_error hx
    unfold readSource at hf
    split at hf
    · simp only [Except.error.injEq] at hf
      exact .inl ⟨_, _, hf.symm⟩
    · simp at hf
  next sources hs =>
    have hs := sources_exact hs
    split at h
    next n hn =>
      simp only [Except.error.injEq] at h
      subst h
      exact .inr ⟨sources, hs, .inl (undefined_some hn)⟩
    next hu =>
      have hu := undefined_none hu
      split at h
      next x hx =>
        simp only [Except.error.injEq] at h
        subst h
        obtain ⟨a, r, b, rfl, ha, hp⟩ := mapM_error hx
        rcases program_error hp with hf | ⟨rfl, hd⟩
        · exact .inl hf
        · refine .inr ⟨sources, hs, .inr ⟨hu, a, r, b, rfl, fun q hq => ?_, rfl, hd⟩⟩
          obtain ⟨p, hp⟩ := ha q hq
          exact (program_exact hp).ready
      next ps hps =>
        have hall := all_exact hps
        split at h
        next id other n hc =>
          simp only [Except.error.injEq] at h
          subst h
          exact .inr ⟨sources, hs, hu, hall.ready, clash_some hall hc⟩
        next hc =>
          split at h
          next id n hl =>
            simp only [Except.error.injEq] at h
            subst h
            refine .inr ⟨sources, hs, hu, hall.ready, fun m i o => (clash_none hall hc).1 i o m, ?_⟩
            obtain ⟨a, p, b, rfl, hp, ha⟩ := List.findSome?_eq_some_iff.mp hl
            simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hp
            obtain ⟨k, hk, rfl, rfl⟩ := hp
            refine
              ⟨a.map (·.row), p.row, b.map (·.row), by
                rw [← hall.rows]; simp, rfl, lacks_some (hall.each p (by simp)) hk, fun q hq m hm =>
                ?_⟩
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hq
            obtain ⟨⟨x, hx1, hx2⟩, -⟩ := hm
            exact lacks_none (hall.each z (by simp [hz])) (by simpa using ha z hz) x m hx1 hx2
          · simp only at h
            split at h
            · simp only [Except.error.injEq] at h
              exact .inl ⟨_, _, h.symm⟩
            · simp at h

theorem slice_text (s : Cut) : s.text = textS s ∧ s.entries = entriesS s := ⟨rfl, rfl⟩

theorem wanted_exact {sources : List Source} {r : Row} {l : List Bytes}
    (h : wanted sources r = .ok l) (n : Bytes) :
    n ∈ l ↔ OutsideS sources r n ∧ DeclaredS sources r n := by
  simp only [wanted, rowDefs_eq] at h
  split at h
  · simp at h
  next mine hmine =>
    simp only [Except.ok.injEq] at h
    subst h
    have hr : ∀ x, mine.contains x = true ↔ ReachS (defsS sources r) r.symbol x := fun x =>
      (reach_exact hmine x).trans (path_iff _ _ x)
    rw [List.mem_filter, unknown_iff, mem_ofList, declared_iff]
    refine and_congr_left fun _ => and_congr_left fun _ => ⟨?_, ?_⟩
    · rintro ⟨d, hd, hu⟩
      rw [List.mem_filter] at hd
      exact ⟨d, ⟨hd.1, (hr _).mp hd.2⟩, hu⟩
    · rintro ⟨d, ⟨hd, hx⟩, hu⟩
      exact ⟨d, List.mem_filter.mpr ⟨hd, (hr _).mpr hx⟩, hu⟩

theorem read_form {f : File} {e : Stop} (h : readSource f = .error e) :
    ∃ path what, e = .form path what := by
  unfold readSource at h
  split at h
  · simp only [Except.error.injEq] at h
    exact ⟨_, _, h.symm⟩
  · simp at h

theorem wanted_form {sources : List Source} {r : Row} {e : Stop} (h : wanted sources r = .error e) :
    ∃ path what, e = .form path what := by
  unfold wanted at h
  simp only at h
  split at h
  · simp only [Except.error.injEq] at h
    exact ⟨_, _, h.symm⟩
  · simp at h

theorem request_ok {files : List File} {rows : List Row} {ns : List Bytes}
    (h : request files rows = .ok ns) :
    ∃ sources,
      files.mapM readSource = .ok sources ∧ SourcesS files sources ∧ RequestS sources rows ns := by
  unfold request at h
  split at h
  · simp at h
  next sources hs =>
    split at h
    · simp at h
    next names hn =>
      simp only [Except.ok.injEq] at h
      subst h
      have hm := mapM_ok hn
      refine ⟨sources, hs, sources_exact hs, ?_, fun n => ?_⟩
      · simpa using firsts_nodup id _
      · rw [mem_firsts_id, List.mem_flatten]
        constructor
        · rintro ⟨l, hl, hx⟩
          have there : Except.ok l ∈ rows.map (wanted sources) := by
            rw [hm]
            exact List.mem_map.mpr ⟨l, hl, rfl⟩
          obtain ⟨r, hr, he⟩ := List.mem_map.mp there
          exact ⟨r, hr, (wanted_exact he n).mp hx⟩
        · rintro ⟨r, hr, hx⟩
          have there : wanted sources r ∈ names.map Except.ok := by
            rw [← hm]
            exact List.mem_map.mpr ⟨r, hr, rfl⟩
          obtain ⟨l, hl, he⟩ := List.mem_map.mp there
          exact ⟨l, hl, (wanted_exact he.symm n).mpr hx⟩

theorem request_exact (files : List File) (rows : List Row) :
    (∀ ns,
        request files rows = .ok ns →
          ∃ sources,
            files.mapM readSource = .ok sources ∧
              SourcesS files sources ∧ RequestS sources rows ns) ∧
      ∀ e, request files rows = .error e → ∃ path what, e = .form path what := by
  refine ⟨fun ns h => request_ok h, fun e h => ?_⟩
  unfold request at h
  split at h
  next hs =>
    simp only [Except.error.injEq] at h
    subst h
    obtain ⟨-, _, -, -, -, hf⟩ := mapM_error hs
    exact read_form hf
  next =>
    split at h
    next hn =>
      simp only [Except.error.injEq] at h
      subst h
      obtain ⟨-, _, -, -, -, hf⟩ := mapM_error hn
      exact wanted_form hf
    next => simp at h

end FvdepAudit.Wasm.Slice.Proof

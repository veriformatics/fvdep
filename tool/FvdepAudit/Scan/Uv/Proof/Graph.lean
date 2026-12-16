import FvdepAudit.Scan.Uv.Proof.Layout

/-! F4's graph rules (U5, U6, B3's identities + edges): the shipped registration, lookup tables,
resolution + project check (`FvdepCore.Scan.Uv`) decide `FvdepAudit.Scan.Uv.Spec`'s relations. -/

namespace FvdepAudit.Scan.Uv.Proof

open FvdepCore.Scan FvdepCore.Scan.Layout FvdepCore.Scan.Uv
open FvdepAudit.Scan.Layout.Spec FvdepAudit.Scan.Layout.Proof FvdepAudit.Scan.Uv.Spec
open FvdepCore.Scan.Toml (Value)

/-! ## B3 + U5: registration -/

theorem keyOf_eq (p : Pkg) : FvdepCore.Scan.Uv.keyOf p = FvdepAudit.Scan.Uv.Spec.keyOf p := rfl

theorem repeated_ok :
    ∀ (seen : Std.HashSet (String × Option String × Source)) (i : Nat) (ps : List Pkg),
      repeated seen i ps = .ok () ↔
        (ps.map FvdepAudit.Scan.Uv.Spec.keyOf).Nodup ∧
          ∀ p ∈ ps, seen.contains (FvdepAudit.Scan.Uv.Spec.keyOf p) = false
  | _, _, [] => by simp [repeated]
  | seen, i, p :: ps => by
    have ih := repeated_ok (seen.insert (FvdepAudit.Scan.Uv.Spec.keyOf p)) (i + 1) ps
    unfold repeated
    rw [keyOf_eq]
    by_cases hc : seen.contains (FvdepAudit.Scan.Uv.Spec.keyOf p) = true
    · simp only [hc, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro _ hall
      rw [hall p List.mem_cons_self] at hc
      cases hc
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and,
        List.forall_mem_cons, Std.HashSet.contains_insert, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne]
      constructor
      · rintro ⟨hnd, hall⟩
        exact ⟨⟨fun q hq he => (hall q hq).1 he.symm, hnd⟩, hc, fun q hq => (hall q hq).2⟩
      · rintro ⟨⟨hnot, hnd⟩, -, hall⟩
        exact ⟨hnd, fun q hq => ⟨fun he => hnot q hq he.symm, hall q hq⟩⟩

theorem edgeCount_eq (ps : List Pkg) :
    FvdepCore.Scan.Uv.edgeCount ps = (ps.map fun p => (allEdgesS p).length).sum := rfl

theorem register_ok (ps : List Pkg) :
    register ps = .ok () ↔
      ps.length ≤ 2 ^ 18 ∧
        (ps.map FvdepAudit.Scan.Uv.Spec.keyOf).Nodup ∧
        (ps.map fun p => (allEdgesS p).length).sum ≤ 2 ^ 20 := by
  have h1 : maxIds = 2 ^ 18 := rfl
  have h2 : maxEdges = 2 ^ 20 := rfl
  simp only [register, bind_ok, check_ok, decide_eq_true_eq, h1, h2, edgeCount_eq]
  constructor
  · rintro ⟨u, hi, u', hr, he⟩
    exact
      ⟨hi,
        ((repeated_ok {} 0 ps).mp
            (by
              cases u'; exact hr)).1,
        he⟩
  · rintro ⟨hi, hnd, he⟩
    exact ⟨(), hi, (), (repeated_ok {} 0 ps).mpr ⟨hnd, fun _ _ => by simp⟩, he⟩

/-! ## U5: resolution -/

theorem byName_one (ps : List Pkg) (n : String) (j : Nat) :
    (maps ps).byName[n]? = some (.one j) ↔ ∀ i, (∃ x, ps[i]? = some x ∧ x.name = n) ↔ i = j := by
  rw [show (maps ps).byName = cands (keyed (fun p => some p.name) 0 ps) from rfl, cands_one]
  simp

theorem byName_many (ps : List Pkg) (n : String) :
    (maps ps).byName[n]? = some .many ↔
      ∃ (i i' : Nat),
        i ≠ i' ∧ (∃ x, ps[i]? = some x ∧ x.name = n) ∧ ∃ x, ps[i']? = some x ∧ x.name = n := by
  rw [show (maps ps).byName = cands (keyed (fun p => some p.name) 0 ps) from rfl, cands_many]
  simp

theorem byName_none (ps : List Pkg) (n : String) :
    (maps ps).byName[n]? = none ↔ ∀ (j : Nat) (x : Pkg), ps[j]? = some x → x.name ≠ n := by
  rw [show (maps ps).byName = cands (keyed (fun p => some p.name) 0 ps) from rfl, cands_none]
  simp

theorem byKey_one (ps : List Pkg) (k : String × Option String × Source) (j : Nat) :
    (maps ps).byKey[k]? = some (.one j) ↔
      ∀ i, (∃ x, ps[i]? = some x ∧ FvdepAudit.Scan.Uv.Spec.keyOf x = k) ↔ i = j := by
  rw [show (maps ps).byKey = cands (keyed (fun p => some (FvdepCore.Scan.Uv.keyOf p)) 0 ps) from
      rfl,
    cands_one]
  simp [keyOf_eq]

theorem resolve_ok (ps : List Pkg) (owner : String) (e : Edge) (j : Nat) :
    resolve ps.toArray (maps ps) owner e = .ok j ↔ TargetS ps e j := by
  unfold resolve TargetS
  rcases hn : (maps ps).byName[e.name]? with _ | _ | _
  · have hno := (byName_none ps e.name).mp hn
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro p hp hpn
    exact absurd hpn (hno j p hp)
  · rename_i j'
    have h1 := (byName_one ps e.name j').mp hn
    simp only [List.getElem?_toArray]
    cases hj' : ps[j']? with
    | none =>
      obtain ⟨x, hx, -⟩ := (h1 j').mpr rfl
      rw [hj'] at hx
      cases hx
    | some
      p =>
      have hpn : p.name = e.name := by
        obtain ⟨x, hx, hxn⟩ := (h1 j').mpr rfl
        rw [hj'] at hx
        cases hx
        exact hxn
      simp only
      constructor
      · intro h
        by_cases hc :
          ((e.version.isNone || e.version == p.version) &&
              (e.source.isNone || e.source == some p.source)) =
            true
        · simp only [hc, ↓reduceIte, Except.ok.injEq] at h
          subst h
          simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none, beq_iff_eq] at hc
          exact ⟨p, hj', hpn, Or.inl ⟨fun k q hk hq => (h1 k).mp ⟨q, hk, hq⟩, hc.1, hc.2⟩⟩
        · simp [hc] at h
      · rintro ⟨p', hp', hpn', h | ⟨⟨k, q, hk, hq, hkj⟩, -⟩⟩
        · have hjj : j = j' := (h1 j).mp ⟨p', hp', hpn'⟩
          subst hjj
          rw [hj'] at hp'
          cases hp'
          have hc :
            ((e.version.isNone || e.version == p.version) &&
                (e.source.isNone || e.source == some p.source)) =
              true := by
            simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none, beq_iff_eq]
            exact ⟨h.2.1, h.2.2⟩
          simp [hc]
        · have e1 := (h1 k).mp ⟨q, hk, hq⟩
          have e2 := (h1 j).mp ⟨p', hp', hpn'⟩
          exact absurd (e1.trans e2.symm) hkj
  · obtain ⟨i, i', hne, hi, hi'⟩ := (byName_many ps e.name).mp hn
    cases hs : e.source with
    | none =>
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      intro p hp hpn h
      rcases h with ⟨huniq, -, -⟩ | ⟨-, hsrc, -⟩
      · obtain ⟨x, hx, hxn⟩ := hi
        obtain ⟨x', hx', hxn'⟩ := hi'
        exact hne ((huniq i x hx hxn).trans (huniq i' x' hx' hxn').symm)
      · cases hsrc
    | some s =>
      simp only
      constructor
      · intro h
        rcases hk : (maps ps).byKey[(e.name, e.version, s)]? with _ | _ | _
        · simp [hk] at h
        · rename_i jj
          simp only [hk, Except.ok.injEq] at h
          subst h
          have h2 := (byKey_one ps _ jj).mp hk
          obtain ⟨p, hp, hpk⟩ := (h2 jj).mpr rfl
          simp only [FvdepAudit.Scan.Uv.Spec.keyOf, Prod.mk.injEq] at hpk
          refine ⟨p, hp, hpk.1, Or.inr ⟨?_, by rw [hpk.2.2], hpk.2.1.symm, fun k q hq hqk => ?_⟩⟩
          · by_cases hij : i = jj
            · obtain ⟨x, hx, hxn⟩ := hi'
              exact ⟨i', x, hx, hxn, fun e' => hne (hij.trans e'.symm)⟩
            · obtain ⟨x, hx, hxn⟩ := hi
              exact ⟨i, x, hx, hxn, hij⟩
          · refine (h2 k).mp ⟨q, hq, ?_⟩
            rw [hqk]
            simp [FvdepAudit.Scan.Uv.Spec.keyOf, hpk.1, hpk.2.1, hpk.2.2]
        · simp [hk] at h
      · rintro ⟨p, hp, hpn, h | ⟨-, hsrc, hver, huniq⟩⟩
        · obtain ⟨huniq, -, -⟩ := h
          obtain ⟨x, hx, hxn⟩ := hi
          obtain ⟨x', hx', hxn'⟩ := hi'
          exact absurd ((huniq i x hx hxn).trans (huniq i' x' hx' hxn').symm) hne
        · have hk : (maps ps).byKey[(e.name, e.version, s)]? = some (.one j) := by
            apply (byKey_one ps _ j).mpr
            intro k
            constructor
            · rintro ⟨q, hq, hqk⟩
              apply huniq k q hq
              rw [hqk]
              simp only [Option.some.injEq] at hsrc
              simp [FvdepAudit.Scan.Uv.Spec.keyOf, hpn, hver, hsrc]
            · rintro rfl
              refine ⟨p, hp, ?_⟩
              simp only [Option.some.injEq] at hsrc
              simp [FvdepAudit.Scan.Uv.Spec.keyOf, hpn, hver, hsrc]
          simp [hk]

/-! ## U5: every edge resolved -/

/-- Resolved edges = the edges' targets + extras, in order. -/
def EdgesRes (ps : List Pkg) (es : List Edge) (rs : List (Nat × List String)) : Prop :=
  es.length = rs.length ∧ ∀ q ∈ es.zip rs, TargetS ps q.1 q.2.1 ∧ q.2.2 = q.1.extras

/-- Resolved groups = each group's name + resolved edges, in order. -/
def GroupsRes (ps : List Pkg) (gs : List (String × List Edge))
    (rg : List (String × List (Nat × List String))) : Prop :=
  gs.length = rg.length ∧ ∀ q ∈ gs.zip rg, q.1.1 = q.2.1 ∧ EdgesRes ps q.1.2 q.2.2

/-- A package's resolved edges. -/
def ResOf (ps : List Pkg) (p : Pkg) (r : Resolved) : Prop :=
  EdgesRes ps p.base r.base ∧ GroupsRes ps p.opt r.opt ∧ GroupsRes ps p.dev r.dev

theorem resolveEdge_ok (ps : List Pkg) (owner : String) (e : Edge) (r : Nat × List String) :
    resolveEdge ps.toArray (maps ps) owner e = .ok r ↔ TargetS ps e r.1 ∧ r.2 = e.extras := by
  unfold resolveEdge
  rw [map_ok]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(resolve_ok ps owner e j).mp hj, rfl⟩
  · rintro ⟨ht, he⟩
    exact ⟨r.1, (resolve_ok ps owner e r.1).mpr ht, by rw [← he]⟩

theorem edges_res (ps : List Pkg) (owner : String) (es : List Edge)
    (rs : List (Nat × List String)) :
    mapAt (resolveEdge ps.toArray (maps ps) owner) 0 es = .ok rs ↔ EdgesRes ps es rs := by
  rw [mapAt_ok]
  exact and_congr_right fun _ => forall₂_congr fun q _ => resolveEdge_ok ps owner q.1 q.2

theorem resolveGroup_ok (ps : List Pkg) (owner : String) (g : String × List Edge)
    (r : String × List (Nat × List String)) :
    resolveGroup ps.toArray (maps ps) owner g = .ok r ↔ g.1 = r.1 ∧ EdgesRes ps g.2 r.2 := by
  unfold resolveGroup
  rw [map_ok]
  simp only [under_ok]
  constructor
  · rintro ⟨rs, hrs, rfl⟩
    exact ⟨rfl, (edges_res ps owner g.2 rs).mp hrs⟩
  · rintro ⟨h1, h2⟩
    exact ⟨r.2, (edges_res ps owner g.2 r.2).mpr h2, by rw [h1]⟩

theorem groups_res (ps : List Pkg) (owner : String) (gs : List (String × List Edge))
    (rg : List (String × List (Nat × List String))) :
    mapAll (resolveGroup ps.toArray (maps ps) owner) gs = .ok rg ↔ GroupsRes ps gs rg := by
  rw [mapAll_ok]
  exact and_congr_right fun _ => forall₂_congr fun q _ => resolveGroup_ok ps owner q.1 q.2

theorem resolvePkg_ok (ps : List Pkg) (p : Pkg) (r : Resolved) :
    resolvePkg ps.toArray (maps ps) p = .ok r ↔ ResOf ps p r := by
  simp only [resolvePkg, bind_ok, mapError_ok, edges_res, groups_res, pure, Except.pure,
    Except.ok.injEq, ResOf]
  constructor
  · rintro ⟨b, hb, o, ho, d, hd, rfl⟩
    exact ⟨hb, ho, hd⟩
  · rintro ⟨hb, ho, hd⟩
    exact ⟨r.base, hb, r.opt, ho, r.dev, hd, rfl⟩

theorem resolveAll_ok (ps : List Pkg) (rs : List Resolved) :
    resolveAll ps = .ok rs ↔ ps.length = rs.length ∧ ∀ q ∈ ps.zip rs, ResOf ps q.1 q.2 := by
  unfold resolveAll
  rw [mapError_ok, mapAt_ok]
  exact and_congr_right fun _ => forall₂_congr fun q _ => resolvePkg_ok ps q.1 q.2

theorem edge_exists (ps : List Pkg) (owner : String) (es : List Edge)
    (h : ∀ e ∈ es, ∃ j, TargetS ps e j) :
    ∃ rs, mapAt (resolveEdge ps.toArray (maps ps) owner) 0 es = .ok rs :=
  (mapAt_exists _ 0 es).mpr fun e he => by
    obtain ⟨j, hj⟩ := h e he
    exact ⟨(j, e.extras), (resolveEdge_ok ps owner e _).mpr ⟨hj, rfl⟩⟩

theorem resolveAll_some (ps : List Pkg)
    (h : ∀ (i : Nat) (p : Pkg), ps[i]? = some p → ∀ e ∈ allEdgesS p, ∃ j, TargetS ps e j) :
    ∃ rs, resolveAll ps = .ok rs := by
  unfold resolveAll
  have : ∃ rs, mapAt (resolvePkg ps.toArray (maps ps)) 0 ps = .ok rs := by
    apply (mapAt_exists _ 0 ps).mpr
    intro p hp
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    have he := h i p hi
    obtain ⟨b, hb⟩ := edge_exists ps p.name p.base fun e he' => he e (by simp [allEdgesS, he'])
    have hg :
      ∀ gs : List (String × List Edge),
        (∀ g ∈ gs, ∀ e ∈ g.2, ∃ j, TargetS ps e j) →
          ∃ rg, mapAll (resolveGroup ps.toArray (maps ps) p.name) gs = .ok rg :=
      fun gs hgs =>
      (mapAll_exists _ gs).mpr fun g hg' => by
        obtain ⟨rs, hrs⟩ := edge_exists ps p.name g.2 (hgs g hg')
        exact
          ⟨(g.1, rs), by
            unfold resolveGroup; rw [hrs]; rfl⟩
    obtain ⟨o, ho⟩ :=
      hg p.opt fun g hg' e he' =>
        he e
          (by
            simp only [allEdgesS, List.mem_append, List.mem_flatMap];
            exact Or.inl (Or.inr ⟨g, hg', he'⟩))
    obtain ⟨d, hd⟩ :=
      hg p.dev fun g hg' e he' =>
        he e
          (by
            simp only [allEdgesS, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨g, hg', he'⟩)
    exact
      ⟨⟨b, o, d⟩, by
        simp [resolvePkg, bind, Except.bind, Except.mapError, hb, ho, hd, pure, Except.pure]⟩
  obtain ⟨rs, hrs⟩ := this
  exact
    ⟨rs, by
      rw [mapError_ok]; exact hrs⟩

theorem edgesRes_mem {ps : List Pkg} {es : List Edge} {rs : List (Nat × List String)}
    (h : EdgesRes ps es rs) : ∀ e ∈ es, ∃ t, TargetS ps e t ∧ (t, e.extras) ∈ rs := by
  intro e he
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  have hk' : k < rs.length := h.1 ▸ hk
  have hm : (es[k], rs[k]) ∈ es.zip rs :=
    List.mem_iff_getElem.mpr ⟨k, by simp [List.length_zip, h.1, hk'], by simp⟩
  obtain ⟨ht, hx⟩ := h.2 _ hm
  refine ⟨rs[k].1, ht, ?_⟩
  rw [← hx]
  exact List.getElem_mem hk'

theorem edgesRes_back {ps : List Pkg} {es : List Edge} {rs : List (Nat × List String)}
    (h : EdgesRes ps es rs) : ∀ r ∈ rs, ∃ e ∈ es, TargetS ps e r.1 ∧ r.2 = e.extras := by
  intro r hr
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  have hk' : k < es.length := h.1 ▸ hk
  have hm : (es[k], rs[k]) ∈ es.zip rs :=
    List.mem_iff_getElem.mpr ⟨k, by simp [List.length_zip, h.1, hk], by simp⟩
  obtain ⟨ht, hx⟩ := h.2 _ hm
  exact ⟨es[k], List.getElem_mem hk', ht, hx⟩

theorem resolveAll_targets {ps : List Pkg} {rs : List Resolved} (h : resolveAll ps = .ok rs) :
    ∀ (i : Nat) (p : Pkg), ps[i]? = some p → ∀ e ∈ allEdgesS p, ∃ j, TargetS ps e j := by
  obtain ⟨hl, hq⟩ := (resolveAll_ok ps rs).mp h
  intro i p hp e he
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hp
  have hi' : i < rs.length := hl ▸ hi
  have hm : (ps[i], rs[i]) ∈ ps.zip rs :=
    List.mem_iff_getElem.mpr ⟨i, by simp [List.length_zip, hl, hi'], by simp⟩
  obtain ⟨hb, ho, hd⟩ := hq _ hm
  simp only [allEdgesS, List.mem_append, List.mem_flatMap] at he
  rcases he with (he | ⟨g, hg, he⟩) | ⟨g, hg, he⟩
  · obtain ⟨t, ht, -⟩ := edgesRes_mem hb e he
    exact ⟨t, ht⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
    have hk' : k < rs[i].opt.length := ho.1 ▸ hk
    have hm2 : (ps[i].opt[k], rs[i].opt[k]'hk') ∈ ps[i].opt.zip rs[i].opt :=
      List.mem_iff_getElem.mpr
        ⟨k, by
          rw [List.length_zip]; omega, by simp⟩
    obtain ⟨-, hres⟩ := ho.2 _ hm2
    obtain ⟨t, ht, -⟩ := edgesRes_mem hres e he
    exact ⟨t, ht⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
    have hk' : k < rs[i].dev.length := hd.1 ▸ hk
    have hm2 : (ps[i].dev[k], rs[i].dev[k]'hk') ∈ ps[i].dev.zip rs[i].dev :=
      List.mem_iff_getElem.mpr
        ⟨k, by
          rw [List.length_zip]; omega, by simp⟩
    obtain ⟨-, hres⟩ := hd.2 _ hm2
    obtain ⟨t, ht, -⟩ := edgesRes_mem hres e he
    exact ⟨t, ht⟩

/-! ## U6: the project record -/

theorem filter_one {α : Type} (f : α → Bool) :
    ∀ l : List α,
      (∃ x, l.filter f = [x]) ↔
        ∃ (j : Nat) (x : α),
          l[j]? = some x ∧ f x = true ∧ ∀ (k : Nat) (y : α), l[k]? = some y → f y = true → k = j
  | [] => by simp
  | a :: l => by
    have ih := filter_one f l
    by_cases ha : f a = true
    · simp only [List.filter_cons, ha, ↓reduceIte, List.cons.injEq]
      constructor
      · rintro ⟨x, rfl, hl⟩
        refine ⟨0, a, rfl, ha, fun k y hk hy => ?_⟩
        cases k with
        | zero => rfl
        | succ k =>
          simp only [List.getElem?_cons_succ] at hk
          have : y ∈ l.filter f := List.mem_filter.mpr ⟨List.mem_of_getElem? hk, hy⟩
          rw [hl] at this
          cases this
      · rintro ⟨j, x, hj, hx, huniq⟩
        have hj0 : j = 0 := (huniq 0 a rfl ha).symm
        subst hj0
        refine ⟨a, rfl, List.filter_eq_nil_iff.mpr fun y hy hfy => ?_⟩
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hy
        have := huniq (k + 1) y (by simpa using hk) hfy
        omega
    · simp only [List.filter_cons, ha, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      constructor
      · rintro ⟨j, x, hj, hx, huniq⟩
        refine ⟨j + 1, x, by simpa using hj, hx, fun k y hk hy => ?_⟩
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          exact absurd hy ha
        | succ k => rw [huniq k y (by simpa using hk) hy]
      · rintro ⟨j, x, hj, hx, huniq⟩
        cases j with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
          subst hj
          exact absurd hx ha
        | succ j =>
          refine ⟨j, x, by simpa using hj, hx, fun k y hk hy => ?_⟩
          have := huniq (k + 1) y (by simpa using hk) hy
          omega

theorem single_ok {α : Type} (l : List α) (e0 e2 : String) :
    single l e0 e2 = .ok () ↔ ∃ x, l = [x] := by
  match l with
  | [] => simp [single]
  | [x] => simp [single]
  | _ :: _ :: _ => simp [single]

theorem dot_iff (p : Pkg) :
    (p.source == ⟨.editable, ".", none⟩ || p.source == ⟨.virtual, ".", none⟩) = true ↔ DotS p := by
  simp [DotS]

theorem member_iff (p : Pkg) (n : String) :
    (p.name == n && p.source.kind.isLocal) = true ↔ p.name = n ∧ LocalS p := by
  simp only [Bool.and_eq_true, beq_iff_eq, isLocal_iff, LocalS]

theorem project_ok (ps : List Pkg) (man : Manifest) :
    project ps man = .ok () ↔ ProjectS ps man := by
  unfold project ProjectS
  by_cases hm : man.members = []
  · simp only [hm, List.isEmpty_nil, ↓reduceIte, ne_eq, not_true_eq_false, false_implies, true_and,
      forall_const]
    rw [single_ok, filter_one]
    simp only [dot_iff]
  · have hm' : man.members.isEmpty = false := by simpa using hm
    simp only [hm', Bool.false_eq_true, ↓reduceIte, hm, false_implies, and_true]
    rw [allOk_iff]
    have key :
      ∀ n,
        single (ps.filter fun p => p.name == n && p.source.kind.isLocal)
              ("member " ++ n ++ ": no single local package")
              ("member " ++ n ++ ": no single local package") =
            .ok () ↔
          ∃ (j : Nat) (p : Pkg),
            ps[j]? = some p ∧
              p.name = n ∧
              LocalS p ∧
              ∀ (k : Nat) (q : Pkg), ps[k]? = some q → q.name = n → LocalS q → k = j := by
      intro n
      rw [single_ok, filter_one]
      simp only [member_iff]
      constructor
      · rintro ⟨j, x, hj, ⟨hn, hl⟩, huniq⟩
        exact ⟨j, x, hj, hn, hl, fun k q hk hqn hql => huniq k q hk ⟨hqn, hql⟩⟩
      · rintro ⟨j, x, hj, hn, hl, huniq⟩
        exact ⟨j, x, hj, ⟨hn, hl⟩, fun k q hk hq => huniq k q hk hq.1 hq.2⟩
    constructor
    · intro h _ n hn
      exact (key n).mp (h n hn)
    · intro h n hn
      exact (key n).mpr (h hm n hn)

end FvdepAudit.Scan.Uv.Proof

import FvdepAudit.Scan.Model.Proof.Graph
import FvdepAudit.Scan.Uv.Proof.Graph

/-! F4's walk (U7) + occurrences (L5, L7, U8): the expanded lock graph over (identity, extra) states
(`FvdepCore.Scan.Uv.expanded`), walked by the proven `Lock.reach`, reaches exactly
`FvdepAudit.Scan.Uv.Spec.StateS`'s states; the shipped occurrences = `OccsS`. -/

namespace FvdepAudit.Scan.Uv.Proof

open FvdepCore.Scan FvdepCore.Scan.Layout FvdepCore.Scan.Uv
open FvdepAudit.Scan.Layout.Spec FvdepAudit.Scan.Layout.Proof FvdepAudit.Scan.Uv.Spec

/-! ## The pairs' numbering -/

/-- `number`'s invariant: each indexed pair sits at its index, each slot's pair holds that index,
the indexed pairs = the seen ones. -/
def NumInv (seen : List (Nat × String)) (idx : Std.HashMap (Nat × String) Nat)
    (pairs : Array (Nat × String)) : Prop :=
  (∀ (q : Nat × String) (k : Nat), idx[q]? = some k → pairs[k]? = some q) ∧
    (∀ (k : Nat) (q : Nat × String), pairs[k]? = some q → idx[q]? = some k) ∧
    ∀ q : Nat × String, idx.contains q = true ↔ q ∈ seen

/-- `number`'s step. -/
def numStep (acc : Std.HashMap (Nat × String) Nat × Array (Nat × String)) (q : Nat × String) :
    Std.HashMap (Nat × String) Nat × Array (Nat × String) :=
  if acc.1.contains q then acc else (acc.1.insert q acc.2.size, acc.2.push q)

theorem numStep_inv {seen : List (Nat × String)}
    {acc : Std.HashMap (Nat × String) Nat × Array (Nat × String)} (h : NumInv seen acc.1 acc.2)
    (q : Nat × String) : NumInv (seen ++ [q]) (numStep acc q).1 (numStep acc q).2 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold numStep
  by_cases hc : acc.1.contains q = true
  · simp only [hc, ↓reduceIte]
    refine ⟨h1, h2, fun q' => ?_⟩
    rw [h3, List.mem_append, List.mem_singleton]
    constructor
    · exact Or.inl
    · rintro (h | rfl)
      · exact h
      · exact (h3 q').mp hc
  · simp only [Bool.not_eq_true] at hc
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun q' k hk => ?_, fun k q' hk => ?_, fun q' => ?_⟩
    · rw [Std.HashMap.getElem?_insert] at hk
      by_cases he : q = q'
      · subst he
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hk
        subst hk
        simp
      · have hb : (q == q') = false := by simpa using he
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at hk
        have := h1 q' k hk
        have hlt : k < acc.2.size := (Array.getElem?_eq_some_iff.mp this).1
        rw [Array.getElem?_push]
        simp only [Nat.ne_of_lt hlt, ↓reduceIte]
        exact this
    · rw [Array.getElem?_push] at hk
      split at hk
      · rename_i hks
        simp only [Option.some.injEq] at hk
        subst hk hks
        simp
      · have := h2 k q' hk
        have hne : q ≠ q' := by
          intro he
          subst he
          have hn : acc.1[q]? = none :=
            Std.HashMap.getElem?_eq_none
              (by
                rw [Std.HashMap.mem_iff_contains, hc]; simp)
          rw [hn] at this
          cases this
        rw [Std.HashMap.getElem?_insert]
        simp [hne, this]
    · rw [Std.HashMap.contains_insert, List.mem_append, List.mem_singleton, Bool.or_eq_true,
        beq_iff_eq, h3]
      constructor
      · rintro (rfl | h)
        · exact Or.inr rfl
        · exact Or.inl h
      · rintro (h | rfl)
        · exact Or.inr h
        · exact Or.inl rfl

theorem numFold_inv :
    ∀ (L seen : List (Nat × String)) (acc : Std.HashMap (Nat × String) Nat × Array (Nat × String)),
      NumInv seen acc.1 acc.2 → NumInv (seen ++ L) (L.foldl numStep acc).1 (L.foldl numStep acc).2
  | [], seen, acc, h => by simpa using h
  | q :: L, seen, acc, h => by
    have := numFold_inv L (seen ++ [q]) (numStep acc q) (numStep_inv h q)
    simpa using this

theorem number_inv (L : List (Nat × String)) : NumInv L (number L).1 (number L).2 := by
  have e : number L = L.foldl numStep ({}, #[]) := rfl
  rw [e]
  have := numFold_inv L [] ({}, #[]) ⟨by simp, by simp, by simp⟩
  rw [List.nil_append] at this
  exact this

/-! ## The expanded graph's nodes -/

/-- A package's followed resolved edges (a root: every group). -/
def follow (p : Pkg) (r : Resolved) : List (Nat × List String) :=
  if p.source.kind.isLocal then r.base ++ r.opt.flatMap (·.2) ++ r.dev.flatMap (·.2) else r.base

theorem mem_expand (n : Nat) (idx : Std.HashMap (Nat × String) Nat) (es : List (Nat × List String))
    (b : Nat) :
    b ∈ expand n idx es ↔ ∃ e ∈ es, b = e.1 ∨ ∃ x ∈ e.2, b = n + idx.getD (e.1, x) 0 := by
  simp only [expand, List.mem_flatMap, List.mem_cons, List.mem_map]
  constructor
  · rintro ⟨e, he, h | ⟨x, hx, rfl⟩⟩
    · exact ⟨e, he, Or.inl h⟩
    · exact ⟨e, he, Or.inr ⟨x, hx, rfl⟩⟩
  · rintro ⟨e, he, h | ⟨x, hx, rfl⟩⟩
    · exact ⟨e, he, Or.inl h⟩
    · exact ⟨e, he, Or.inr ⟨x, hx, rfl⟩⟩

theorem expanded_size (ps : List Pkg) (rs : List Resolved) (idx : Std.HashMap (Nat × String) Nat)
    (pairs : Array (Nat × String)) (hl : ps.length = rs.length) :
    (expandedWith ps rs idx pairs).ids.size = ps.length + pairs.size := by
  simp [expandedWith, List.length_zip, hl]

theorem expanded_pkg (ps : List Pkg) (rs : List Resolved) (idx : Std.HashMap (Nat × String) Nat)
    (pairs : Array (Nat × String)) (hl : ps.length = rs.length) {i : Nat} (hi : i < ps.length) :
    (expandedWith ps rs idx pairs).ids[i]? =
      some
        { package := ps[i].name
          version := ps[i].version
          cls := if ps[i].source.kind.isLocal then .localTree else .registry
          deps := expand ps.length idx (follow ps[i] (rs[i]'(hl ▸ hi))) } := by
  have hz : (ps.zip rs)[i]? = some (ps[i], rs[i]'(hl ▸ hi)) := by
    rw [List.getElem?_eq_getElem
        (by
          rw [List.length_zip]; omega)]
    simp
  have hzl : (ps.zip rs).length = ps.length := by simp [List.length_zip, hl]
  simp only [expandedWith, Array.getElem?_append, List.size_toArray, List.length_map, hzl]
  simp only [hi, ↓reduceIte]
  simp [hz, follow]

theorem expanded_pair (ps : List Pkg) (rs : List Resolved) (idx : Std.HashMap (Nat × String) Nat)
    (pairs : Array (Nat × String)) (hl : ps.length = rs.length) {k : Nat} {q : Nat × String}
    (hq : pairs[k]? = some q) :
    (expandedWith ps rs idx pairs).ids[ps.length + k]? =
      some
        { package := ""
          version := none
          cls := .registry
          deps := expand ps.length idx (optGroup rs.toArray q.1 q.2) } := by
  have hzl : (ps.zip rs).length = ps.length := by simp [List.length_zip, hl]
  simp only [expandedWith, Array.getElem?_append, List.size_toArray, List.length_map, hzl]
  have hn : ¬(ps.length + k < ps.length) := by omega
  simp only [hn, ↓reduceIte, Nat.add_sub_cancel_left]
  simp [hq]

/-! ## The resolved edges ↔ the followed edges -/

theorem targetS_unique {ps : List Pkg} {e : Edge} {j j' : Nat} (h : TargetS ps e j)
    (h' : TargetS ps e j') : j = j' := by
  have a := (resolve_ok ps "" e j).mpr h
  have b := (resolve_ok ps "" e j').mpr h'
  rw [a] at b
  cases b
  rfl

theorem targetS_lt {ps : List Pkg} {e : Edge} {j : Nat} (h : TargetS ps e j) : j < ps.length := by
  obtain ⟨p, hj, -⟩ := h
  exact (List.getElem?_eq_some_iff.mp hj).1

theorem zip_get {α β : Type} {xs : List α} {ys : List β} (hl : xs.length = ys.length) {k : Nat}
    (hk : k < xs.length) : (xs[k], ys[k]'(hl ▸ hk)) ∈ xs.zip ys :=
  List.mem_iff_getElem.mpr
    ⟨k, by
      rw [List.length_zip]; omega, by simp⟩

theorem groupsRes_mem {ps : List Pkg} {gs : List (String × List Edge)}
    {rg : List (String × List (Nat × List String))} (h : GroupsRes ps gs rg)
    {g : String × List Edge} (hg : g ∈ gs) {e : Edge} (he : e ∈ g.2) :
    ∃ t, TargetS ps e t ∧ ∃ rgg ∈ rg, rgg.1 = g.1 ∧ (t, e.extras) ∈ rgg.2 := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
  obtain ⟨h1, h2⟩ := h.2 _ (zip_get h.1 hk)
  obtain ⟨t, ht, hm⟩ := edgesRes_mem h2 e he
  exact ⟨t, ht, rg[k]'(h.1 ▸ hk), List.getElem_mem _, h1.symm, hm⟩

theorem groupsRes_back {ps : List Pkg} {gs : List (String × List Edge)}
    {rg : List (String × List (Nat × List String))} (h : GroupsRes ps gs rg)
    {rgg : String × List (Nat × List String)} (hr : rgg ∈ rg) {r : Nat × List String}
    (hrr : r ∈ rgg.2) : ∃ g ∈ gs, g.1 = rgg.1 ∧ ∃ e ∈ g.2, TargetS ps e r.1 ∧ r.2 = e.extras := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
  have hk' : k < gs.length := h.1 ▸ hk
  have hm : (gs[k], rg[k]) ∈ gs.zip rg :=
    List.mem_iff_getElem.mpr
      ⟨k, by
        rw [List.length_zip]; omega, by simp⟩
  obtain ⟨h1, h2⟩ := h.2 _ hm
  obtain ⟨e, he, ht, hx⟩ := edgesRes_back h2 r hrr
  exact ⟨gs[k], List.getElem_mem hk', h1, e, he, ht, hx⟩

theorem follow_back {ps : List Pkg} {p : Pkg} {r : Resolved} (hr : ResOf ps p r) {t : Nat}
    {xs : List String} (h : (t, xs) ∈ follow p r) :
    ∃ e, (e ∈ p.base ∨ LocalS p ∧ e ∈ allEdgesS p) ∧ TargetS ps e t ∧ xs = e.extras := by
  obtain ⟨hb, ho, hd⟩ := hr
  unfold follow at h
  split at h
  · rename_i hloc
    have hl : LocalS p := (isLocal_iff _).mp hloc
    simp only [List.mem_append, List.mem_flatMap] at h
    rcases h with (h | ⟨rgg, hrg, h⟩) | ⟨rgg, hrg, h⟩
    · obtain ⟨e, he, ht, hx⟩ := edgesRes_back hb _ h
      exact ⟨e, Or.inl he, ht, hx⟩
    · obtain ⟨g, hg, -, e, he, ht, hx⟩ := groupsRes_back ho hrg h
      refine ⟨e, Or.inr ⟨hl, ?_⟩, ht, hx⟩
      simp only [allEdgesS, List.mem_append, List.mem_flatMap]
      exact Or.inl (Or.inr ⟨g, hg, he⟩)
    · obtain ⟨g, hg, -, e, he, ht, hx⟩ := groupsRes_back hd hrg h
      refine ⟨e, Or.inr ⟨hl, ?_⟩, ht, hx⟩
      simp only [allEdgesS, List.mem_append, List.mem_flatMap]
      exact Or.inr ⟨g, hg, he⟩
  · obtain ⟨e, he, ht, hx⟩ := edgesRes_back hb _ h
    exact ⟨e, Or.inl he, ht, hx⟩

theorem follow_mem {ps : List Pkg} {p : Pkg} {r : Resolved} (hr : ResOf ps p r) {e : Edge} {t : Nat}
    (he : e ∈ p.base ∨ LocalS p ∧ e ∈ allEdgesS p) (ht : TargetS ps e t) :
    (t, e.extras) ∈ follow p r := by
  obtain ⟨hb, ho, hd⟩ := hr
  have base_mem : e ∈ p.base → (t, e.extras) ∈ r.base := fun h => by
    obtain ⟨t', ht', hm⟩ := edgesRes_mem hb e h
    rw [targetS_unique ht ht']
    exact hm
  unfold follow
  split
  · rename_i hloc
    simp only [List.mem_append, List.mem_flatMap]
    have hall : e ∈ allEdgesS p := by
      rcases he with he | ⟨-, he⟩
      · simp [allEdgesS, he]
      · exact he
    simp only [allEdgesS, List.mem_append, List.mem_flatMap] at hall
    rcases hall with (h | ⟨g, hg, h⟩) | ⟨g, hg, h⟩
    · exact Or.inl (Or.inl (base_mem h))
    · obtain ⟨t', ht', rgg, hrg, -, hm⟩ := groupsRes_mem ho hg h
      rw [targetS_unique ht ht']
      exact Or.inl (Or.inr ⟨rgg, hrg, hm⟩)
    · obtain ⟨t', ht', rgg, hrg, -, hm⟩ := groupsRes_mem hd hg h
      rw [targetS_unique ht ht']
      exact Or.inr ⟨rgg, hrg, hm⟩
  · rename_i hloc
    rcases he with he | ⟨hl, -⟩
    · exact base_mem he
    · exact absurd ((isLocal_iff _).mpr hl) hloc

/-- The resolution's per-package relation at every index. -/
def AllRes (ps : List Pkg) (rs : List Resolved) : Prop :=
  ps.length = rs.length ∧ ∀ q ∈ ps.zip rs, ResOf ps q.1 q.2

theorem allRes_at {ps : List Pkg} {rs : List Resolved} (h : AllRes ps rs) {i : Nat}
    (hi : i < ps.length) : ResOf ps ps[i] (rs[i]'(h.1 ▸ hi)) := h.2 _ (zip_get h.1 hi)

theorem opt_back {ps : List Pkg} {rs : List Resolved} (h : AllRes ps rs) {t : Nat} {x : String}
    {r : Nat × List String} (hm : r ∈ optGroup rs.toArray t x) :
    ∃ p, ps[t]? = some p ∧ ∃ g ∈ p.opt, g.1 = x ∧ ∃ e ∈ g.2, TargetS ps e r.1 ∧ r.2 = e.extras := by
  unfold optGroup at hm
  cases hrt : rs.toArray[t]? with
  | none => simp [hrt] at hm
  | some rt =>
    simp only [hrt, List.mem_flatMap, List.mem_filter, beq_iff_eq] at hm
    obtain ⟨rgg, ⟨hrg, hx⟩, hrr⟩ := hm
    simp only [List.getElem?_toArray] at hrt
    have ht : t < rs.length := (List.getElem?_eq_some_iff.mp hrt).1
    have ht' : t < ps.length := h.1 ▸ ht
    have hres := allRes_at h ht'
    have hrt' : rs[t] = rt := by
      have := List.getElem?_eq_some_iff.mp hrt
      exact this.2
    rw [hrt'] at hres
    obtain ⟨g, hg, hgn, e, he, hte, hxe⟩ := groupsRes_back hres.2.1 hrg hrr
    exact ⟨ps[t], by simp [ht'], g, hg, hgn.trans hx, e, he, hte, hxe⟩

theorem opt_mem {ps : List Pkg} {rs : List Resolved} (h : AllRes ps rs) {t : Nat} {p : Pkg}
    (hp : ps[t]? = some p) {g : String × List Edge} (hg : g ∈ p.opt) {e : Edge} (he : e ∈ g.2)
    {t' : Nat} (ht : TargetS ps e t') : (t', e.extras) ∈ optGroup rs.toArray t g.1 := by
  obtain ⟨hti, rfl⟩ := List.getElem?_eq_some_iff.mp hp
  have hres := allRes_at h hti
  obtain ⟨t'', ht'', rgg, hrg, hgn, hm⟩ := groupsRes_mem hres.2.1 hg he
  rw [targetS_unique ht ht'']
  have hrs : rs.toArray[t]? = some (rs[t]'(h.1 ▸ hti)) := by simp
  unfold optGroup
  simp only [hrs, List.mem_flatMap, List.mem_filter, beq_iff_eq]
  exact ⟨rgg, ⟨hrg, hgn⟩, hm⟩

/-! ## U7: the expanded graph's reach = `StateS` -/

theorem pair_of_follow {ps : List Pkg} {rs : List Resolved} (h : AllRes ps rs) {i : Nat}
    (hi : i < ps.length) {t : Nat} {xs : List String}
    (hm : (t, xs) ∈ follow ps[i] (rs[i]'(h.1 ▸ hi))) {x : String} (hx : x ∈ xs) :
    (t, x) ∈ pairsOf rs := by
  simp only [pairsOf, List.mem_flatMap, List.mem_map]
  refine ⟨rs[i]'(h.1 ▸ hi), List.getElem_mem _, (t, xs), ?_, x, hx, rfl⟩
  unfold follow at hm
  split at hm
  · exact hm
  · simp [hm]

theorem pair_of_opt {rs : List Resolved} {t : Nat} {y : String} {t' : Nat} {xs : List String}
    (hm : (t', xs) ∈ optGroup rs.toArray t y) {x : String} (hx : x ∈ xs) :
    (t', x) ∈ pairsOf rs := by
  unfold optGroup at hm
  cases hrt : rs.toArray[t]? with
  | none => simp [hrt] at hm
  | some rt =>
    simp only [hrt, List.mem_flatMap, List.mem_filter] at hm
    obtain ⟨rgg, ⟨hrg, -⟩, hrr⟩ := hm
    simp only [List.getElem?_toArray] at hrt
    simp only [pairsOf, List.mem_flatMap, List.mem_map]
    refine ⟨rt, List.mem_of_getElem? hrt, (t', xs), ?_, x, hx, rfl⟩
    simp only [List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inr ⟨rgg, hrg, hrr⟩)

/-- A state index's (identity, extra?): a package below `n`, else the numbered pair. -/
def stateOf (n : Nat) (pairs : Array (Nat × String)) (i : Nat) : Nat × Option String :=
  if i < n then (i, none)
  else
    match pairs[i - n]? with
    | some q => (q.1, some q.2)
    | none => (i, none)

theorem num_pair {L : List (Nat × String)} {idx : Std.HashMap (Nat × String) Nat}
    {pairs : Array (Nat × String)} (hn : NumInv L idx pairs) {q : Nat × String} (hq : q ∈ L) :
    ∃ k, idx.getD q 0 = k ∧ pairs[k]? = some q := by
  have hc := (hn.2.2 q).mpr hq
  cases hk : idx[q]? with
  | none =>
    have : idx[q]? ≠ none := by
      rw [← Option.isSome_iff_ne_none, ← Std.HashMap.contains_eq_isSome_getElem?]
      exact hc
    exact absurd hk this
  | some k =>
    refine ⟨k, ?_, hn.1 q k hk⟩
    rw [Std.HashMap.getD_eq_getD_getElem?, hk]
    rfl

theorem stateOf_pair {n : Nat} {pairs : Array (Nat × String)} {k : Nat} {q : Nat × String}
    (hq : pairs[k]? = some q) : stateOf n pairs (n + k) = (q.1, some q.2) := by
  unfold stateOf
  have : ¬(n + k < n) := by omega
  simp [this, hq]

theorem stateOf_pkg {n : Nat} {pairs : Array (Nat × String)} {i : Nat} (hi : i < n) :
    stateOf n pairs i = (i, none) := by simp [stateOf, hi]

/-- A node's out-edges lead to followed edges' targets + their requested extras' states. -/
theorem node_out {ps : List Pkg} {rs : List Resolved} (h : AllRes ps rs)
    {idx : Std.HashMap (Nat × String) Nat} {pairs : Array (Nat × String)} {i : Nat} {x : Ident}
    (hx : (expandedWith ps rs idx pairs).ids[i]? = some x) {b : Nat} (hb : b ∈ x.deps) :
    ∃ (e : Edge) (t : Nat),
      FollowsS ps (stateOf ps.length pairs i) e ∧
        TargetS ps e t ∧
        (b = t ∨ ∃ y ∈ e.extras, (t, y) ∈ pairsOf rs ∧ b = ps.length + idx.getD (t, y) 0) := by
  have hsz := expanded_size ps rs idx pairs h.1
  have hi : i < ps.length + pairs.size := by
    rw [← hsz]
    exact (Array.getElem?_eq_some_iff.mp hx).1
  by_cases hin : i < ps.length
  · rw [expanded_pkg ps rs idx pairs h.1 hin] at hx
    simp only [Option.some.injEq] at hx
    subst hx
    rw [mem_expand] at hb
    obtain ⟨⟨t, xs⟩, hm, hb⟩ := hb
    obtain ⟨e, hfol, ht, hxs⟩ := follow_back (allRes_at h hin) hm
    refine ⟨e, t, ?_, ht, ?_⟩
    · rw [stateOf_pkg hin]
      exact ⟨ps[i], by simp [hin], hfol⟩
    · rcases hb with hb | ⟨y, hy, hb⟩
      · exact Or.inl hb
      · subst hxs
        exact Or.inr ⟨y, hy, pair_of_follow h hin hm hy, hb⟩
  · obtain ⟨k, rfl⟩ : ∃ k, i = ps.length + k := ⟨i - ps.length, by omega⟩
    have hk : k < pairs.size := by omega
    obtain ⟨q, hq⟩ : ∃ q, pairs[k]? = some q := ⟨pairs[k], by simp [hk]⟩
    rw [expanded_pair ps rs idx pairs h.1 hq] at hx
    simp only [Option.some.injEq] at hx
    subst hx
    rw [mem_expand] at hb
    obtain ⟨⟨t, xs⟩, hm, hb⟩ := hb
    obtain ⟨p, hp, g, hg, hgx, e, he, ht, hxs⟩ := opt_back h hm
    refine ⟨e, t, ?_, ht, ?_⟩
    · rw [stateOf_pair hq]
      exact ⟨p, hp, g, hg, hgx, he⟩
    · rcases hb with hb | ⟨y, hy, hb⟩
      · exact Or.inl hb
      · simp only at hxs
        subst hxs
        exact Or.inr ⟨y, hy, pair_of_opt hm hy, hb⟩

theorem reach_state {ps : List Pkg} {rs : List Resolved} (h : AllRes ps rs)
    {idx : Std.HashMap (Nat × String) Nat} {pairs : Array (Nat × String)}
    (hn : NumInv (pairsOf rs) idx pairs) {i : Nat}
    (hr : FvdepAudit.Scan.Model.Spec.Reach (expandedWith ps rs idx pairs) i) :
    StateS ps (stateOf ps.length pairs i) := by
  induction hr with
  | root hroot =>
    rename_i j
    obtain ⟨x, hx, hcls⟩ := hroot
    by_cases hj : j < ps.length
    · rw [expanded_pkg ps rs idx pairs h.1 hj] at hx
      simp only [Option.some.injEq] at hx
      subst hx
      simp only at hcls
      rw [stateOf_pkg hj]
      split at hcls
      · rename_i hloc
        exact StateS.root (p := ps[j]) (by simp [hj]) ((isLocal_iff _).mp hloc)
      · cases hcls
    · have hsz := expanded_size ps rs idx pairs h.1
      have hjs : j < ps.length + pairs.size := by
        rw [← hsz]
        exact (Array.getElem?_eq_some_iff.mp hx).1
      obtain ⟨k, rfl⟩ : ∃ k, j = ps.length + k := ⟨j - ps.length, by omega⟩
      obtain ⟨q, hq⟩ : ∃ q, pairs[k]? = some q :=
        ⟨pairs[k]'(by omega), Array.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩
      rw [expanded_pair ps rs idx pairs h.1 hq] at hx
      simp only [Option.some.injEq] at hx
      subst hx
      cases hcls
  | step _ hedge ih =>
    rename_i a b
    obtain ⟨x, hx, hb, -⟩ := hedge
    obtain ⟨e, t, hf, ht, hbt⟩ := node_out h hx hb
    rcases hbt with rfl | ⟨y, hy, hpy, rfl⟩
    · rw [stateOf_pkg (targetS_lt ht)]
      exact StateS.edge ih hf ht
    · obtain ⟨k, hk, hqk⟩ := num_pair hn hpy
      rw [hk, stateOf_pair hqk]
      exact StateS.extra ih hf ht hy

/-- A state index's node holds each followed edge's target (+ its extras' pairs). -/
theorem node_in {ps : List Pkg} {rs : List Resolved} (h : AllRes ps rs)
    {idx : Std.HashMap (Nat × String) Nat} {pairs : Array (Nat × String)} {i : Nat}
    (hi : i < (expandedWith ps rs idx pairs).ids.size) {e : Edge} {t : Nat}
    (hf : FollowsS ps (stateOf ps.length pairs i) e) (ht : TargetS ps e t) :
    ∃ x,
      (expandedWith ps rs idx pairs).ids[i]? = some x ∧
        ∃ es,
          x.deps = expand ps.length idx es ∧
            (t, e.extras) ∈ es ∧ ∀ y ∈ e.extras, (t, y) ∈ pairsOf rs := by
  rw [expanded_size ps rs idx pairs h.1] at hi
  by_cases hin : i < ps.length
  · rw [stateOf_pkg hin] at hf
    simp only [FollowsS] at hf
    obtain ⟨p, hp, hfol⟩ := hf
    obtain ⟨hpi, rfl⟩ := List.getElem?_eq_some_iff.mp hp
    have hm := follow_mem (allRes_at h hin) hfol ht
    exact
      ⟨_, expanded_pkg ps rs idx pairs h.1 hin, _, rfl, hm, fun y hy => pair_of_follow h hin hm hy⟩
  · obtain ⟨k, rfl⟩ : ∃ k, i = ps.length + k := ⟨i - ps.length, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, pairs[k]? = some q :=
      ⟨pairs[k]'(by omega), Array.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩
    rw [stateOf_pair hq] at hf
    simp only [FollowsS] at hf
    obtain ⟨p, hp, g, hg, hgx, he⟩ := hf
    have hm := opt_mem h hp hg he ht
    rw [hgx] at hm
    exact ⟨_, expanded_pair ps rs idx pairs h.1 hq, _, rfl, hm, fun y hy => pair_of_opt hm hy⟩

theorem state_reach {ps : List Pkg} {rs : List Resolved} (h : AllRes ps rs)
    {idx : Std.HashMap (Nat × String) Nat} {pairs : Array (Nat × String)}
    (hn : NumInv (pairsOf rs) idx pairs) {s : Nat × Option String} (hs : StateS ps s) :
    ∃ i,
      i < (expandedWith ps rs idx pairs).ids.size ∧
        FvdepAudit.Scan.Model.Spec.Reach (expandedWith ps rs idx pairs) i ∧
        stateOf ps.length pairs i = s := by
  have hsz := expanded_size ps rs idx pairs h.1
  induction hs with
  | @root r p hp hl =>
    have hr : r < ps.length := (List.getElem?_eq_some_iff.mp hp).1
    refine
      ⟨r, by omega,
        FvdepAudit.Scan.Model.Spec.Reach.root ⟨_, expanded_pkg ps rs idx pairs h.1 hr, ?_⟩,
        stateOf_pkg hr⟩
    obtain ⟨hpr, rfl⟩ := List.getElem?_eq_some_iff.mp hp
    simp [(isLocal_iff _).mpr hl]
  | @edge s0 e t _ hf ht ih =>
    obtain ⟨i, hi, hri, hsi⟩ := ih
    rw [← hsi] at hf
    obtain ⟨x, hx, es, hdeps, hm, -⟩ := node_in h hi hf ht
    have htl := targetS_lt ht
    refine
      ⟨t, by omega, FvdepAudit.Scan.Model.Spec.Reach.step hri ⟨x, hx, ?_, by omega⟩,
        stateOf_pkg htl⟩
    rw [hdeps, mem_expand]
    exact ⟨_, hm, Or.inl rfl⟩
  | @extra s0 e t y _ hf ht hy ih =>
    obtain ⟨i, hi, hri, hsi⟩ := ih
    rw [← hsi] at hf
    obtain ⟨x, hx, es, hdeps, hm, hpairs⟩ := node_in h hi hf ht
    obtain ⟨k, hk, hqk⟩ := num_pair hn (hpairs y hy)
    have hks : k < pairs.size := (Array.getElem?_eq_some_iff.mp hqk).1
    refine
      ⟨ps.length + k, by omega, FvdepAudit.Scan.Model.Spec.Reach.step hri ⟨x, hx, ?_, by omega⟩,
        stateOf_pair hqk⟩
    rw [hdeps, mem_expand]
    exact ⟨_, hm, Or.inr ⟨y, hy, by rw [hk]⟩⟩

/-! ## B3: the walk's states, counted -/

theorem stateOf_eq_none {n : Nat} {pairs : Array (Nat × String)} {i j : Nat}
    (hi : i < n + pairs.size) (h : stateOf n pairs i = (j, none)) : i = j := by
  by_cases hin : i < n
  · rw [stateOf_pkg hin] at h
    simp only [Prod.mk.injEq] at h
    exact h.1
  · obtain ⟨k, rfl⟩ : ∃ k, i = n + k := ⟨i - n, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, pairs[k]? = some q :=
      ⟨pairs[k]'(by omega), Array.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩
    rw [stateOf_pair hq] at h
    simp at h

theorem stateOf_inj {L : List (Nat × String)} {idx : Std.HashMap (Nat × String) Nat}
    {pairs : Array (Nat × String)} (hn : NumInv L idx pairs) {n i i' : Nat}
    (hi : i < n + pairs.size) (hi' : i' < n + pairs.size)
    (h : stateOf n pairs i = stateOf n pairs i') : i = i' := by
  by_cases hin : i < n
  · rw [stateOf_pkg hin] at h
    exact (stateOf_eq_none hi' h.symm).symm
  · obtain ⟨k, rfl⟩ : ∃ k, i = n + k := ⟨i - n, by omega⟩
    obtain ⟨q, hq⟩ : ∃ q, pairs[k]? = some q :=
      ⟨pairs[k]'(by omega), Array.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩
    rw [stateOf_pair hq] at h
    by_cases hin' : i' < n
    · rw [stateOf_pkg hin'] at h
      simp at h
    · obtain ⟨k', rfl⟩ : ∃ k', i' = n + k' := ⟨i' - n, by omega⟩
      obtain ⟨q', hq'⟩ : ∃ q', pairs[k']? = some q' :=
        ⟨pairs[k']'(by omega), Array.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩⟩
      rw [stateOf_pair hq'] at h
      simp only [Prod.mk.injEq, Option.some.injEq] at h
      have he : q = q' := Prod.ext h.1 h.2
      subst he
      have h1 := hn.2.1 k q hq
      have h2 := hn.2.1 k' q hq'
      rw [h1] at h2
      simp only [Option.some.injEq] at h2
      rw [h2]

theorem reach_lt {g : Lock} {i : Nat} (h : FvdepAudit.Scan.Model.Spec.Reach g i) :
    i < g.ids.size := by
  cases h with
  | root hr => exact FvdepAudit.Scan.Model.Proof.root_lt hr
  | step _ he =>
    obtain ⟨_, _, _, hlt⟩ := he
    exact hlt

theorem count_true_list :
    ∀ l : List Bool,
      (l.filter id).length = ((List.range l.length).filter fun i => l[i]?.getD false).length
  | [] => rfl
  | b :: l => by
    have ih := count_true_list l
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_cons,
      List.filter_map]
    cases b <;> simp [Function.comp_def, ih]

theorem count_true (a : Array Bool) :
    (a.toList.filter id).length =
      ((List.range a.size).filter (FvdepAudit.Scan.Model.Proof.bit a)).length := by
  have hb : FvdepAudit.Scan.Model.Proof.bit a = fun i => a.toList[i]?.getD false := by
    funext i
    simp [FvdepAudit.Scan.Model.Proof.bit]
  rw [hb, ← Array.length_toList]
  exact count_true_list a.toList

/-- The reached states: one per reached index of the expanded graph (`stateOf`'s images). -/
theorem states_list {ps : List Pkg} {rs : List Resolved} (h : AllRes ps rs)
    {idx : Std.HashMap (Nat × String) Nat} {pairs : Array (Nat × String)}
    (hn : NumInv (pairsOf rs) idx pairs) :
    ∃ ss : List (Nat × Option String),
      ss.Nodup ∧
        (∀ s, s ∈ ss ↔ StateS ps s) ∧ ss.length = stateCount (expandedWith ps rs idx pairs) := by
  have hsz := expanded_size ps rs idx pairs h.1
  refine
    ⟨((List.range (expandedWith ps rs idx pairs).reach.size).filter
            (FvdepAudit.Scan.Model.Proof.bit (expandedWith ps rs idx pairs).reach)).map
        (stateOf ps.length pairs),
      ?_, ?_, ?_⟩
  · rw [List.Nodup, List.pairwise_map]
    refine (List.Pairwise.filter _ List.nodup_range).imp_of_mem fun ha hb hne he => hne ?_
    rw [List.mem_filter] at ha hb
    have la := reach_lt ((FvdepAudit.Scan.Model.Proof.reach_iff _ _).mp ha.2)
    have lb := reach_lt ((FvdepAudit.Scan.Model.Proof.reach_iff _ _).mp hb.2)
    rw [hsz] at la lb
    exact stateOf_inj hn la lb he
  · intro s
    rw [List.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [List.mem_filter] at hi
      exact reach_state h hn ((FvdepAudit.Scan.Model.Proof.reach_iff _ _).mp hi.2)
    · intro hs
      obtain ⟨i, -, hri, hsi⟩ := state_reach h hn hs
      have hb := (FvdepAudit.Scan.Model.Proof.reach_iff _ _).mpr hri
      exact
        ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr (FvdepAudit.Scan.Model.Proof.bit_lt hb), hb⟩,
          hsi⟩
  · rw [List.length_map, stateCount, count_true]

/-- B3's state bound: the shipped count ≤ 2^20 iff the spec's states enumerate within 2^20. -/
theorem states_iff {ps : List Pkg} {rs : List Resolved} (h : AllRes ps rs)
    {idx : Std.HashMap (Nat × String) Nat} {pairs : Array (Nat × String)}
    (hn : NumInv (pairsOf rs) idx pairs) :
    stateCount (expandedWith ps rs idx pairs) ≤ maxStates ↔
      ∃ ss : List (Nat × Option String),
        ss.Nodup ∧ (∀ s, s ∈ ss ↔ StateS ps s) ∧ ss.length ≤ 2 ^ 20 := by
  obtain ⟨ss, hnd, hmem, hlen⟩ := states_list h hn
  have hm : maxStates = 2 ^ 20 := rfl
  rw [hm, ← hlen]
  constructor
  · intro hle
    exact ⟨ss, hnd, hmem, hle⟩
  · rintro ⟨ss', hnd', hmem', hle'⟩
    have hp := (List.perm_ext_iff_of_nodup hnd hnd').mpr fun s => (hmem s).trans (hmem' s).symm
    rw [hp.length_eq]
    exact hle'

/-! ## L5: a package's reach + scope -/

theorem reach_pkg {ps : List Pkg} {rs : List Resolved} (h : AllRes ps rs)
    {idx : Std.HashMap (Nat × String) Nat} {pairs : Array (Nat × String)}
    (hn : NumInv (pairsOf rs) idx pairs) {j : Nat} (hj : j < ps.length) :
    FvdepAudit.Scan.Model.Proof.bit (expandedWith ps rs idx pairs).reach j = true ↔
      StateS ps (j, none) := by
  rw [FvdepAudit.Scan.Model.Proof.reach_iff]
  constructor
  · intro hr
    have hs := reach_state h hn hr
    rwa [stateOf_pkg hj] at hs
  · intro hs
    obtain ⟨i, hi, hri, hsi⟩ := state_reach h hn hs
    rw [expanded_size ps rs idx pairs h.1] at hi
    obtain rfl := stateOf_eq_none hi hsi
    exact hri

theorem root_exp {ps : List Pkg} {rs : List Resolved} (h : AllRes ps rs)
    {idx : Std.HashMap (Nat × String) Nat} {pairs : Array (Nat × String)} (i : Nat) :
    FvdepAudit.Scan.Model.Spec.Root (expandedWith ps rs idx pairs) i ↔
      ∃ p, ps[i]? = some p ∧ LocalS p := by
  unfold FvdepAudit.Scan.Model.Spec.Root
  by_cases hi : i < ps.length
  · rw [expanded_pkg ps rs idx pairs h.1 hi]
    have hp : ps[i]? = some ps[i] := List.getElem?_eq_getElem hi
    constructor
    · rintro ⟨x, hx, hc⟩
      simp only [Option.some.injEq] at hx
      subst hx
      refine ⟨ps[i], hp, ?_⟩
      simp only at hc
      split at hc
      · rename_i hl
        exact (isLocal_iff _).mp hl
      · cases hc
    · rintro ⟨p, hp', hl⟩
      rw [hp] at hp'
      obtain rfl := Option.some.inj hp'
      refine ⟨_, rfl, ?_⟩
      simp [(isLocal_iff _).mpr hl]
  · have hp : ps[i]? = none := List.getElem?_eq_none_iff.mpr (by omega)
    constructor
    · rintro ⟨x, hx, hc⟩
      exfalso
      obtain ⟨k, rfl⟩ : ∃ k, i = ps.length + k := ⟨i - ps.length, by omega⟩
      have hsz := expanded_size ps rs idx pairs h.1
      have hk : k < pairs.size := by
        have := (Array.getElem?_eq_some_iff.mp hx).1
        omega
      rw [expanded_pair ps rs idx pairs h.1 (Array.getElem?_eq_some_iff.mpr ⟨hk, rfl⟩)] at hx
      simp only [Option.some.injEq] at hx
      subst hx
      cases hc
    · rintro ⟨p, hp', -⟩
      rw [hp] at hp'
      cases hp'

theorem direct_pkg {ps : List Pkg} {rs : List Resolved} (h : AllRes ps rs)
    {idx : Std.HashMap (Nat × String) Nat} {pairs : Array (Nat × String)} {j : Nat}
    (hj : j < ps.length) :
    FvdepAudit.Scan.Model.Spec.Direct (expandedWith ps rs idx pairs) j ↔ DirectS ps j := by
  unfold FvdepAudit.Scan.Model.Spec.Direct DirectS
  have hpj : ps[j]? = some ps[j] := List.getElem?_eq_getElem hj
  have hsz := expanded_size ps rs idx pairs h.1
  constructor
  · rintro ⟨hnr, r, hr, he⟩
    refine ⟨⟨ps[j], hpj, fun hl => hnr ((root_exp h j).mpr ⟨ps[j], hpj, hl⟩)⟩, ?_⟩
    obtain ⟨p, hp, hl⟩ := (root_exp h r).mp hr
    obtain ⟨hr0, rfl⟩ := List.getElem?_eq_some_iff.mp hp
    obtain ⟨x, hx, hjx, -⟩ := he
    rw [expanded_pkg ps rs idx pairs h.1 hr0] at hx
    simp only [Option.some.injEq] at hx
    subst hx
    rw [mem_expand] at hjx
    obtain ⟨⟨t, xs⟩, hm, hb⟩ := hjx
    rcases hb with hb | ⟨y, -, hb⟩
    · have hjt : j = t := hb
      subst hjt
      obtain ⟨e, hfol, ht, -⟩ := follow_back (allRes_at h hr0) hm
      refine ⟨r, ps[r], e, hp, hl, ?_, ht⟩
      rcases hfol with hb' | ⟨-, ha⟩
      · simp [allEdgesS, hb']
      · exact ha
    · omega
  · rintro ⟨⟨p, hp, hnl⟩, r, pr, e, hpr, hl, he, ht⟩
    refine ⟨fun hroot => ?_, r, (root_exp h r).mpr ⟨pr, hpr, hl⟩, ?_⟩
    · obtain ⟨p', hp', hl'⟩ := (root_exp h j).mp hroot
      rw [hp] at hp'
      obtain rfl := Option.some.inj hp'
      exact hnl hl'
    · obtain ⟨hr0, rfl⟩ := List.getElem?_eq_some_iff.mp hpr
      refine ⟨_, expanded_pkg ps rs idx pairs h.1 hr0, ?_, by omega⟩
      rw [mem_expand]
      exact ⟨_, follow_mem (allRes_at h hr0) (Or.inr ⟨hl, he⟩) ht, Or.inl rfl⟩

theorem directs_pkg {ps : List Pkg} {rs : List Resolved} (h : AllRes ps rs)
    {idx : Std.HashMap (Nat × String) Nat} {pairs : Array (Nat × String)} {j : Nat}
    (hj : j < ps.length) :
    FvdepAudit.Scan.Model.Proof.bit (expandedWith ps rs idx pairs).directs j = true ↔
      DirectS ps j := by
  rw [FvdepAudit.Scan.Model.Proof.directs_iff]
  exact direct_pkg h hj

/-! ## U8: alternatives -/

/-- `alternatives`' key: a reached non-local package's name. -/
def altKey (r : Array Bool) (ip : Pkg × Nat) : Option String :=
  if (r[ip.2]?.getD false) && !ip.1.source.kind.isLocal then some ip.1.name else none

theorem altKey_some (r : Array Bool) (x : Pkg × Nat) (nm : String) :
    altKey r x = some nm ↔
      FvdepAudit.Scan.Model.Proof.bit r x.2 = true ∧ ¬LocalS x.1 ∧ x.1.name = nm := by
  unfold altKey FvdepAudit.Scan.Model.Proof.bit LocalS
  rw [← isLocal_iff]
  cases h1 : r[x.2]?.getD false <;> cases h2 : x.1.source.kind.isLocal <;> simp

theorem zipIdx_key (ps : List Pkg) (r : Array Bool) (i : Nat) (nm : String) :
    (∃ x, ps.zipIdx[i]? = some x ∧ altKey r x = some nm) ↔
      ∃ p,
        ps[i]? = some p ∧ FvdepAudit.Scan.Model.Proof.bit r i = true ∧ ¬LocalS p ∧ p.name = nm := by
  simp only [altKey_some, List.getElem?_zipIdx]
  cases ps[i]? with
  | none => simp
  | some p => simp

theorem alt_iff {ps : List Pkg} {rs : List Resolved} (h : AllRes ps rs)
    {idx : Std.HashMap (Nat × String) Nat} {pairs : Array (Nat × String)}
    (hn : NumInv (pairsOf rs) idx pairs) (nm : String) :
    (alternatives ps (expandedWith ps rs idx pairs).reach)[nm]? = some .many ↔ AltS ps nm := by
  show
    (cands (keyed (altKey (expandedWith ps rs idx pairs).reach) 0 ps.zipIdx))[nm]? = some .many ↔ _
  rw [cands_many]
  simp only [zipIdx_key]
  unfold AltS ReachedS
  constructor
  · rintro ⟨i, i', hne, ⟨p, hp, hb, hl, hnm⟩, p', hp', hb', hl', hnm'⟩
    have hi := (List.getElem?_eq_some_iff.mp hp).1
    have hi' := (List.getElem?_eq_some_iff.mp hp').1
    exact
      ⟨i, i', hne, ⟨p, hp, hnm, (reach_pkg h hn hi).mp hb, p, hp, hl⟩, p', hp', hnm',
        (reach_pkg h hn hi').mp hb', p', hp', hl'⟩
  · rintro ⟨i, i', hne, ⟨p, hp, hnm, hs, q, hq, hl⟩, p', hp', hnm', hs', q', hq', hl'⟩
    rw [hp] at hq
    obtain rfl := Option.some.inj hq
    rw [hp'] at hq'
    obtain rfl := Option.some.inj hq'
    have hi := (List.getElem?_eq_some_iff.mp hp).1
    have hi' := (List.getElem?_eq_some_iff.mp hp').1
    exact
      ⟨i, i', hne, ⟨p, hp, (reach_pkg h hn hi).mpr hs, hl, hnm⟩, p', hp',
        (reach_pkg h hn hi').mpr hs', hl', hnm'⟩

/-! ## L7: the occurrences -/

theorem cls_eq (k : SrcKind) : k.cls = classS k := by cases k <;> rfl

open Classical in
theorem occurrences_eq {ps : List Pkg} {rs : List Resolved} (h : AllRes ps rs)
    {idx : Std.HashMap (Nat × String) Nat} {pairs : Array (Nat × String)}
    (hn : NumInv (pairsOf rs) idx pairs) :
    occurrences ps (expandedWith ps rs idx pairs) = OccsS ps := by
  simp only [occurrences, OccsS]
  congr 1
  funext j
  cases hp : ps[j]? with
  | none => rfl
  | some p =>
    have hj : j < ps.length := (List.getElem?_eq_some_iff.mp hp).1
    have hr := reach_pkg h hn hj
    have hd := directs_pkg (idx := idx) (pairs := pairs) h hj
    unfold FvdepAudit.Scan.Model.Proof.bit at hr hd
    have hc :
      (!p.source.kind.isLocal && (expandedWith ps rs idx pairs).reach[j]?.getD false) = true ↔
        ¬LocalS p ∧ StateS ps (j, none) := by
      rw [Bool.and_eq_true, hr]
      unfold LocalS
      rw [← isLocal_iff]
      cases p.source.kind.isLocal <;> simp
    have halt :
      ((alternatives ps (expandedWith ps rs idx pairs).reach)[p.name]? == some Hits.many) =
        decide (AltS ps p.name) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
      exact alt_iff h hn p.name
    have hdir : (expandedWith ps rs idx pairs).directs[j]?.getD false = decide (DirectS ps j) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact hd
    by_cases hR : ¬LocalS p ∧ StateS ps (j, none)
    · simp only [eq_true (hc.mpr hR), eq_true hR, ↓reduceIte]
      rw [cls_eq, halt, hdir]
    · simp only [eq_false (fun h1 => hR (hc.mp h1)), eq_false hR, ↓reduceIte]

/-- U7 + B3 + L7 over the shipped expansion: the state bound + the occurrences. -/
theorem walk_exact {ps : List Pkg} {rs : List Resolved} (h : AllRes ps rs) :
    (stateCount (expanded ps rs) ≤ maxStates ↔
        ∃ ss : List (Nat × Option String),
          ss.Nodup ∧ (∀ s, s ∈ ss ↔ StateS ps s) ∧ ss.length ≤ 2 ^ 20) ∧
      occurrences ps (expanded ps rs) = OccsS ps :=
  ⟨states_iff h (number_inv (pairsOf rs)), occurrences_eq h (number_inv (pairsOf rs))⟩

end FvdepAudit.Scan.Uv.Proof

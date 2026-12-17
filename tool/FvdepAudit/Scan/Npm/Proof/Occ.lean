import FvdepAudit.Scan.Model.Proof.Graph
import FvdepAudit.Scan.Npm.Proof.Graph

/-! F2's occurrences (L1, L3–L7): the lock graph `lockOf` builds over the non-link entries (each
key → its identity's index: `idxOf`), its roots, edges, reach + direct = the spec's, so U12-K's
`Lock.occurrences` = `OccsS`'s resolved part; each root's misses = `UnresS`. -/

namespace FvdepAudit.Scan.Npm.Proof

open FvdepCore.Scan FvdepCore.Scan.Npm FvdepAudit.Scan.Npm.Spec

/-! ## The key → index map -/

theorem idx_absent (k : String) :
    ∀ (zs : List ((Entry × List String) × Nat)) (m : Std.HashMap String Nat),
      k ∉ zs.map (·.1.1.key) → (zs.foldl idxStep m)[k]? = m[k]?
  | [], _, _ => rfl
  | z :: zs, m, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, idx_absent k zs _ h.2, idxStep]
    have : (z.1.1.key == k) = false := by simpa using Ne.symm h.1
    simp [Std.HashMap.getElem?_insert, this]

theorem idx_sound (k : String) (j : Nat) :
    ∀ (zs : List ((Entry × List String) × Nat)) (m : Std.HashMap String Nat),
      (zs.foldl idxStep m)[k]? = some j → (∃ z ∈ zs, z.1.1.key = k ∧ z.2 = j) ∨ m[k]? = some j
  | [], _, h => Or.inr h
  | z :: zs, m, h => by
    rw [List.foldl_cons] at h
    rcases idx_sound k j zs _ h with ⟨y, hy, hk, hj⟩ | h'
    · exact Or.inl ⟨y, List.mem_cons_of_mem _ hy, hk, hj⟩
    · unfold idxStep at h'
      rw [Std.HashMap.getElem?_insert] at h'
      by_cases he : z.1.1.key = k
      · have : (z.1.1.key == k) = true := by simpa using he
        simp only [this, ↓reduceIte, Option.some.injEq] at h'
        exact Or.inl ⟨z, List.mem_cons_self, he, h'⟩
      · have : (z.1.1.key == k) = false := by simpa using he
        simp only [this, Bool.false_eq_true, ↓reduceIte] at h'
        exact Or.inr h'

theorem idx_complete (k : String) :
    ∀ (zs : List ((Entry × List String) × Nat)) (m : Std.HashMap String Nat),
      (zs.map (·.1.1.key)).Nodup → ∀ z ∈ zs, z.1.1.key = k → (zs.foldl idxStep m)[k]? = some z.2
  | [], _, _, _, hz, _ => absurd hz List.not_mem_nil
  | y :: zs, m, hn, z, hz, hk => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.foldl_cons]
    rw [List.mem_cons] at hz
    rcases hz with rfl | hz
    · rw [idx_absent k zs _ (hk ▸ hn.1), idxStep]
      simp [hk]
    · exact idx_complete k zs _ hn.2 z hz hk

theorem zipIdx_fst {α : Type} : ∀ (l : List α) (n : Nat), (List.zipIdx l n).map (·.1) = l
  | [], _ => rfl
  | a :: l, n => by simp [List.zipIdx_cons, zipIdx_fst l (n + 1)]

theorem mem_zipIdx {α : Type} :
    ∀ (l : List α) (n : Nat) (z : α × Nat), z ∈ List.zipIdx l n ↔ n ≤ z.2 ∧ l[z.2 - n]? = some z.1
  | [], n, z => by simp
  | a :: l, n, z => by
    rw [List.zipIdx_cons, List.mem_cons, mem_zipIdx l (n + 1) z]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · simp
      · refine ⟨by omega, ?_⟩
        have e : z.2 - n = z.2 - (n + 1) + 1 := by omega
        rw [e]
        simpa using h2
    · rintro ⟨h1, h2⟩
      by_cases hz : z.2 = n
      · left
        rw [hz, Nat.sub_self] at h2
        simp only [List.getElem?_cons_zero, Option.some.injEq] at h2
        rcases z with ⟨x, i⟩
        simp only at hz h2
        rw [hz, h2]
      · right
        refine ⟨by omega, ?_⟩
        have e : z.2 - n = z.2 - (n + 1) + 1 := by omega
        rw [e] at h2
        simpa using h2

theorem idx_get (ids : List (Entry × List String)) (hn : (ids.map (·.1.key)).Nodup) (k : String)
    (j : Nat) : (idxOf ids)[k]? = some j ↔ ∃ et, ids[j]? = some et ∧ et.1.key = k := by
  have hz : ((List.zipIdx ids).map (·.1.1.key)).Nodup := by
    have : (List.zipIdx ids).map (·.1.1.key) = ids.map (·.1.key) := by
      calc
        (List.zipIdx ids).map (·.1.1.key) = ((List.zipIdx ids 0).map (·.1)).map (·.1.key) := by
          rw [List.map_map]
          rfl
        _ = ids.map (·.1.key) := by rw [zipIdx_fst ids 0]
    rw [this]
    exact hn
  constructor
  · intro h
    rcases idx_sound k j (List.zipIdx ids) {} h with ⟨z, hz', hk, rfl⟩ | h
    · obtain ⟨-, h2⟩ := (mem_zipIdx ids 0 z).mp hz'
      exact ⟨z.1, by simpa using h2, hk⟩
    · simp at h
  · rintro ⟨et, het, hk⟩
    exact
      idx_complete k (List.zipIdx ids) {} hz (et, j)
        ((mem_zipIdx ids 0 _).mpr ⟨Nat.zero_le _, by simpa using het⟩) hk

/-! ## The lock graph -/

theorem targets_mem {pk : List (String × FvdepCore.Json.Value)} {es : List Entry} (hl : Laid pk es)
    (hn : (es.map (·.key)).Nodup) (e : Entry) (hm1 : (e.deps.map (·.1)).Nodup)
    (hm2 : (e.dev.map (·.1)).Nodup) (r : List String × List (String × String))
    (h : edgesOf (tgtOf (kindsOf pk) (linksOf es)) e = .ok r) (t : String) :
    t ∈ r.1 ↔
      (∃ d ∈ prodS e ++ e.opt ++ e.peer, TargetS es e d.1 t) ∨
        IsRootS e ∧ ∃ d ∈ e.dev, TargetS es e d.1 t := by
  have key :
    ∀ L : List (String × String),
      t ∈ L.filterMap (fun d => tgtOf (kindsOf pk) (linksOf es) (locOf e.key) d.1) ↔
        ∃ d ∈ L, TargetS es e d.1 t := by
    intro L
    rw [List.mem_filterMap]
    simp only [tgt_some hl hn]
  cases hr : isRoot e with
  | false =>
    obtain ⟨-, rfl⟩ := (edges_nonroot _ e hr r).mp h
    have hR : ¬IsRootS e := fun h' => by
      rw [(isRoot_iff e).mpr h'] at hr
      cases hr
    simp only [hR, false_and, or_false, List.mem_append, key]
    constructor
    · rintro ((h1 | h1) | h1) <;> obtain ⟨d, hd, ht⟩ := h1
      · exact ⟨d, Or.inl (Or.inl hd), ht⟩
      · exact ⟨d, Or.inl (Or.inr hd), ht⟩
      · exact ⟨d, Or.inr hd, ht⟩
    · rintro ⟨d, (hd | hd) | hd, ht⟩
      · exact Or.inl (Or.inl ⟨d, hd, ht⟩)
      · exact Or.inl (Or.inr ⟨d, hd, ht⟩)
      · exact Or.inr ⟨d, hd, ht⟩
  | true =>
    obtain ⟨-, -, rfl⟩ := (edges_root _ e hr (prod_nodup hm1) hm2 r).mp h
    have hR : IsRootS e := (isRoot_iff e).mp hr
    simp only [hR, true_and, List.mem_append, key]
    constructor
    · rintro (((h1 | h1) | h1) | h1)
      · obtain ⟨d, hd, ht⟩ := h1
        exact Or.inl ⟨d, Or.inl (Or.inl hd), ht⟩
      · obtain ⟨d, hd, ht⟩ := h1
        exact Or.inl ⟨d, Or.inl (Or.inr hd), ht⟩
      · obtain ⟨d, hd, ht⟩ := h1
        exact Or.inl ⟨d, Or.inr hd, ht⟩
      · exact Or.inr h1
    · rintro (⟨d, (hd | hd) | hd, ht⟩ | h1)
      · exact Or.inl (Or.inl (Or.inl ⟨d, hd, ht⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨d, hd, ht⟩))
      · exact Or.inl (Or.inr ⟨d, hd, ht⟩)
      · exact Or.inr h1

/-- The lock graph over the entries: identity i = the i-th non-link entry (its fields +
observation), its edges = `EdgeS`. -/
def Built (es : List Entry) (g : Lock) : Prop :=
  g.eco = .npm ∧
    g.ids.size = (idsS es).length ∧
    ∀ (i : Nat) (e : Entry),
      (idsS es)[i]? = some e →
        ∃ d,
          g.ids[i]? =
              some
                { package := e.pkg
                  version := e.version
                  cls := e.cls
                  obs := obsOf e
                  deps := d } ∧
            ∀ j, j ∈ d ↔ EdgeS es i j

theorem zip_filter_fst :
    ∀ (es : List Entry) (ts : List (List String)),
      es.length = ts.length → ((es.zip ts).filter fun et => et.1.link.isNone).map (·.1) = idsS es
  | [], [], _ => rfl
  | e :: es, t :: ts, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := zip_filter_fst es ts h
    unfold idsS at ih ⊢
    cases hk : e.link with
    | none => simp [List.zip_cons_cons, hk, ih]
    | some x => simp [List.zip_cons_cons, hk, ih]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem idsS_nodup {es : List Entry} (hn : (es.map (·.key)).Nodup) :
    ((idsS es).map (·.key)).Nodup := ((List.filter_sublist).map _).nodup hn

theorem idsS_mem {es : List Entry} {e : Entry} (h : e ∈ idsS es) : e ∈ es ∧ e.link = none := by
  unfold idsS at h
  rw [List.mem_filter] at h
  exact ⟨h.1, by simpa using h.2⟩

theorem lockOf_built {pk : List (String × FvdepCore.Json.Value)} {es : List Entry} (hl : Laid pk es)
    (hn : (es.map (·.key)).Nodup) (hm : MapsNodup es)
    (rs : List (List String × List (String × String))) (hlen : es.length = rs.length)
    (hr : ∀ q ∈ es.zip rs, edgesOf (tgtOf (kindsOf pk) (linksOf es)) q.1 = .ok q.2) :
    Built es (lockOf es (rs.map (·.1))) := by
  have hlen' : es.length = (rs.map (·.1)).length := by simp [hlen]
  have hfst := zip_filter_fst es (rs.map (·.1)) hlen'
  have hids :
    (((es.zip (rs.map (·.1))).filter fun et => et.1.link.isNone).map (·.1.key)).Nodup := by
    have :
      (((es.zip (rs.map (·.1))).filter fun et => et.1.link.isNone).map (·.1.key)) =
        (idsS es).map (·.key) := by
      rw [← hfst, List.map_map]
      rfl
    rw [this]
    exact idsS_nodup hn
  refine ⟨rfl, ?_, fun i e he => ?_⟩
  · simp only [lockOf, List.size_toArray, List.length_map]
    rw [← hfst, List.length_map]
  · have hi :
      (((es.zip (rs.map (·.1))).filter fun et => et.1.link.isNone).map (·.1))[i]? = some e := by
      rw [hfst]
      exact he
    rw [List.getElem?_map] at hi
    obtain ⟨et, het, rfl⟩ := Option.map_eq_some_iff.mp hi
    have hmem : et ∈ es.zip (rs.map (·.1)) := (List.mem_filter.mp (List.mem_of_getElem? het)).1
    rw [List.zip_map_right, List.mem_map] at hmem
    obtain ⟨⟨e', r⟩, hq, he'⟩ := hmem
    simp only [Prod.map, id] at he'
    subst he'
    have hedge := hr _ hq
    simp only at hedge
    have he'' : e' ∈ es := (List.of_mem_zip hq).1
    have hg :
      (lockOf es (rs.map (·.1))).ids[i]? =
        some
          { package := e'.pkg
            version := e'.version
            cls := e'.cls
            obs := obsOf e'
            deps :=
              r.1.filterMap
                ((idxOf ((es.zip (rs.map (·.1))).filter fun et => et.1.link.isNone))[·]?) } := by
      simp only [lockOf, List.getElem?_toArray, List.getElem?_map, het, Option.map_some]
    refine ⟨_, hg, fun j => ?_⟩
    · rw [List.mem_filterMap]
      constructor
      · rintro ⟨t, ht, hj⟩
        obtain ⟨et', hj', hk⟩ := (idx_get _ hids t j).mp hj
        have hx : (idsS es)[j]? = some et'.1 := by
          rw [← hfst, List.getElem?_map, hj']
          rfl
        refine ⟨e', et'.1, he, hx, ?_⟩
        rw [hk]
        exact (targets_mem hl hn e' (hm e' he'').1 (hm e' he'').2 r hedge t).mp ht
      · rintro ⟨e₁, x, h1, h2, h3⟩
        rw [he] at h1
        cases h1
        refine
          ⟨x.key, (targets_mem hl hn e' (hm e' he'').1 (hm e' he'').2 r hedge x.key).mpr h3, ?_⟩
        rw [← hfst, List.getElem?_map] at h2
        obtain ⟨et', hj', hx⟩ := Option.map_eq_some_iff.mp h2
        exact (idx_get _ hids x.key j).mpr ⟨et', hj', by rw [hx]⟩

/-! ## Scope + occurrences (L3–L5, L7) -/

/-- An identity is a root exactly when its class is `local` (P4: a non-link install entry gets an
archive class). -/
def ClsOk (es : List Entry) : Prop := ∀ e ∈ es, e.link = none → (e.cls = .localTree ↔ IsRootS e)

/-- Each recorded integrity is an SRI text (P3's layout). -/
def SriOk (es : List Entry) : Prop :=
  ∀ e ∈ es, ∀ s, e.integrity = some s → ∃ outs, FvdepAudit.Scan.Model.Spec.SriS s outs

theorem ids_none {es : List Entry} {g : Lock} (hb : Built es g) {i : Nat}
    (hp : (idsS es)[i]? = none) : g.ids[i]? = none := by
  have : (idsS es).length ≤ i := List.getElem?_eq_none_iff.mp hp
  rw [Array.getElem?_eq_none]
  rw [hb.2.1]
  exact this

theorem ids_get {es : List Entry} {i : Nat} {e : Entry} (h : (idsS es)[i]? = some e) :
    e ∈ es ∧ e.link = none := idsS_mem (List.mem_of_getElem? h)

theorem root_iff_s {es : List Entry} {g : Lock} (hb : Built es g) (hc : ClsOk es) (i : Nat) :
    FvdepAudit.Scan.Model.Spec.Root g i ↔ RootS es i := by
  unfold FvdepAudit.Scan.Model.Spec.Root RootS
  cases hp : (idsS es)[i]? with
  | none => simp [ids_none hb hp]
  | some e =>
    obtain ⟨d, hd, -⟩ := hb.2.2 i e hp
    obtain ⟨he, hl⟩ := ids_get hp
    simp only [hd, Option.some.injEq, exists_eq_left']
    exact hc e he hl

theorem edge_iff_s {es : List Entry} {g : Lock} (hb : Built es g) (a b : Nat) :
    FvdepAudit.Scan.Model.Spec.Edge g a b ↔ EdgeS es a b := by
  unfold FvdepAudit.Scan.Model.Spec.Edge
  cases hp : (idsS es)[a]? with
  | none =>
    simp only [ids_none hb hp, reduceCtorEq, false_and, exists_false, false_iff]
    rintro ⟨e, x, h1, -⟩
    rw [hp] at h1
    cases h1
  | some e =>
    obtain ⟨d, hd, hdeps⟩ := hb.2.2 a e hp
    simp only [hd, Option.some.injEq, exists_eq_left', hdeps, hb.2.1]
    constructor
    · rintro ⟨h, -⟩
      exact h
    · intro h
      refine ⟨h, ?_⟩
      obtain ⟨e', x, -, hx, -⟩ := h
      exact (List.getElem?_eq_some_iff.mp hx).1

theorem reach_iff_s {es : List Entry} {g : Lock} (hb : Built es g) (hc : ClsOk es) (i : Nat) :
    FvdepAudit.Scan.Model.Spec.Reach g i ↔ ReachS es i := by
  constructor
  · intro h
    induction h with
    | root hr => exact ReachS.root ((root_iff_s hb hc _).mp hr)
    | step _ he ih => exact ReachS.step ih ((edge_iff_s hb _ _).mp he)
  · intro h
    induction h with
    | root hr => exact FvdepAudit.Scan.Model.Spec.Reach.root ((root_iff_s hb hc _).mpr hr)
    | step _ he ih => exact FvdepAudit.Scan.Model.Spec.Reach.step ih ((edge_iff_s hb _ _).mpr he)

theorem direct_iff_s {es : List Entry} {g : Lock} (hb : Built es g) (hc : ClsOk es) (i : Nat) :
    FvdepAudit.Scan.Model.Spec.Direct g i ↔ DirectS es i := by
  unfold FvdepAudit.Scan.Model.Spec.Direct DirectS
  simp only [root_iff_s hb hc, edge_iff_s hb]

open Classical in
theorem toks_eq {e : Entry}
    (hs : ∀ s, e.integrity = some s → ∃ outs, FvdepAudit.Scan.Model.Spec.SriS s outs) :
    (e.integrity.bind Sri.parse).getD [] = toksS e := by
  unfold toksS
  cases hi : e.integrity with
  | none => rfl
  | some s =>
    obtain ⟨outs, ho⟩ := hs s hi
    have hp := (FvdepAudit.Scan.Model.Proof.parse_iff s outs).mpr ho
    have h : ∃ outs, FvdepAudit.Scan.Model.Spec.SriS s outs := ⟨outs, ho⟩
    have hp' := (FvdepAudit.Scan.Model.Proof.parse_iff s _).mpr (Classical.choose_spec h)
    rw [hp] at hp'
    simp only [Option.bind_some, hp, Option.getD_some, h, ↓reduceDIte]
    exact Option.some.inj hp'

open Classical in
theorem occs_eq {es : List Entry} {g : Lock} (hb : Built es g) (hc : ClsOk es) (hs : SriOk es)
    (U : List Occurrence)
    (hU :
      U =
        (es.filter fun e => decide (IsRootS e)).flatMap fun e =>
          (UnresS es e).map fun d => .unresolved .npm d.1 d.2) :
    g.occurrences ++ U = OccsS es := by
  subst hU
  unfold OccsS
  congr 1
  simp only [Lock.occurrences]
  rw [hb.2.1]
  congr 1
  funext i
  cases hp : (idsS es)[i]? with
  | none => simp [ids_none hb hp]
  | some e =>
    obtain ⟨d, hd, -⟩ := hb.2.2 i e hp
    obtain ⟨he, hl⟩ := ids_get hp
    simp only [hd]
    by_cases hR : IsRootS e
    · have hcls : e.cls = .localTree := (hc e he hl).mpr hR
      simp [hcls, hR]
    · have hcls : e.cls ≠ .localTree := fun h => hR ((hc e he hl).mp h)
      have hne : (e.cls != Class.localTree) = true := by simpa using hcls
      have hobs : obsOf e = { artifact := .sri true (toksS e) } := by
        have hb' : (e.cls == Class.localTree) = false := by simpa using hcls
        simp only [obsOf, hb', Bool.false_eq_true, ↓reduceIte, toks_eq (hs e he)]
      have hr : FvdepAudit.Scan.Model.Proof.bit g.reach i = true ↔ ReachS es i := by
        rw [FvdepAudit.Scan.Model.Proof.reach_iff, reach_iff_s hb hc]
      have hd' : FvdepAudit.Scan.Model.Proof.bit g.directs i = true ↔ DirectS es i := by
        rw [FvdepAudit.Scan.Model.Proof.directs_iff, direct_iff_s hb hc]
      simp only [FvdepAudit.Scan.Model.Proof.bit] at hr hd'
      simp only [hne, Bool.true_and, hR, not_false_eq_true, true_and, hobs, hb.1]
      by_cases hRe : ReachS es i
      · have h1 : g.reach[i]?.getD false = true := hr.mpr hRe
        simp only [h1, ↓reduceIte, hRe]
        cases hD : g.directs[i]?.getD false with
        | true => simp [hd'.mp hD]
        | false =>
          have : ¬DirectS es i := fun h => by
            rw [hd'.mpr h] at hD
            cases hD
          simp [this]
      · have h1 : g.reach[i]?.getD false = false := by
          cases h : g.reach[i]?.getD false
          · rfl
          · exact absurd (hr.mp h) hRe
        simp [h1, hRe]

/-! ## L6: the roots' unresolved declarations -/

open Classical in
theorem isNone_tgt {pk : List (String × FvdepCore.Json.Value)} {es : List Entry} (hl : Laid pk es)
    (e : Entry) (n : String) :
    (tgtOf (kindsOf pk) (linksOf es) (locOf e.key) n).isNone = decide (MissedS es e n) := by
  by_cases h : MissedS es e n
  · rw [(tgt_none hl e n).mpr h]
    simp [h]
  · have : tgtOf (kindsOf pk) (linksOf es) (locOf e.key) n ≠ none := fun h' =>
      h ((tgt_none hl e n).mp h')
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp this
    rw [ht]
    simp [h]

open Classical in
theorem unres_root {pk : List (String × FvdepCore.Json.Value)} {es : List Entry} (hl : Laid pk es)
    (e : Entry) (hr : isRoot e = true) (hm1 : (e.deps.map (·.1)).Nodup)
    (hm2 : (e.dev.map (·.1)).Nodup) (r : List String × List (String × String))
    (h : edgesOf (tgtOf (kindsOf pk) (linksOf es)) e = .ok r) : r.2 = UnresS es e := by
  obtain ⟨-, -, rfl⟩ := (edges_root _ e hr (prod_nodup hm1) hm2 r).mp h
  unfold UnresS
  have hpm :
    ((prodS e).filter fun d =>
        (tgtOf (kindsOf pk) (linksOf es) (locOf e.key) d.1).isNone &&
          (([] : List (String × String)).lookup d.1).isNone) =
      (prodS e).filter fun d => decide (MissedS es e d.1) := by
    apply List.filter_congr
    intro d _
    rw [isNone_tgt hl]
    simp
  simp only
  rw [hpm]
  congr 1
  apply List.filter_congr
  intro d _
  rw [isNone_tgt hl]
  have :
    (((prodS e).filter fun d => decide (MissedS es e d.1)).lookup d.1).isNone =
      decide (d.1 ∉ ((prodS e).filter fun d => decide (MissedS es e d.1)).map (·.1)) := by
    by_cases hm : d.1 ∈ ((prodS e).filter fun d => decide (MissedS es e d.1)).map (·.1)
    · have hne := mt lookup_none.mp (not_not.mpr hm)
      obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hne
      simp [hs, hm]
    · simp [lookup_none.mpr hm, hm]
  rw [this]
  simp only [Bool.decide_and]

open Classical in
theorem unres_go {pk : List (String × FvdepCore.Json.Value)} {es : List Entry} (hl : Laid pk es) :
    ∀ (xs : List Entry) (rs : List (List String × List (String × String))),
      xs.length = rs.length →
        (∀ e ∈ xs, (e.deps.map (·.1)).Nodup ∧ (e.dev.map (·.1)).Nodup) →
        (∀ q ∈ xs.zip rs, edgesOf (tgtOf (kindsOf pk) (linksOf es)) q.1 = .ok q.2) →
        (((xs.zip rs).filter (isRoot ·.1)).flatMap fun er =>
            er.2.2.map fun d => Occurrence.unresolved .npm d.1 d.2) =
          (xs.filter fun e => decide (IsRootS e)).flatMap fun e =>
            (UnresS es e).map fun d => .unresolved .npm d.1 d.2
  | [], [], _, _, _ => rfl
  | e :: xs, r :: rs, hlen, hm, hr => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have ih :=
      unres_go hl xs rs hlen (fun x hx => hm x (List.mem_cons_of_mem _ hx))
        (fun q hq => hr q (by simp [hq]))
    have he : edgesOf (tgtOf (kindsOf pk) (linksOf es)) e = .ok r := hr (e, r) (by simp)
    cases hroot : isRoot e with
    | false =>
      have hR : ¬IsRootS e := fun h' => by
        rw [(isRoot_iff e).mpr h'] at hroot
        cases hroot
      simp [List.zip_cons_cons, hroot, hR, ih]
    | true =>
      have hR : IsRootS e := (isRoot_iff e).mp hroot
      have hu := unres_root hl e hroot (hm e (by simp)).1 (hm e (by simp)).2 r he
      simp [List.zip_cons_cons, hroot, hR, ih, hu]
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen

end FvdepAudit.Scan.Npm.Proof

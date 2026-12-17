import FvdepAudit.Scan.Model.Proof.Graph
import FvdepAudit.Scan.Pnpm.Proof.Link

/-! F1's occurrences (L1, L3–L5, L7): the lock graph `lockOf` builds over a document's records — the
importers (roots), then the snapshots (each its base package's fields + class) — its roots, edges,
reach + direct = the spec's, so U12-K's `Lock.occurrences` = `OccsS` (`occs_eq`). -/

namespace FvdepAudit.Scan.Pnpm.Proof

open FvdepCore.Scan FvdepCore.Scan.Layout FvdepCore.Scan.Pnpm FvdepAudit.Scan.Pnpm.Spec
open FvdepAudit.Scan.Layout.Proof

/-! ## Classes + bases -/

/-- A snapshot identity's class: `patched` for a patch group over a non-local package. -/
def clsOf (p : Pkg) (pt : Bool) : Class := if pt && p.cls != .localTree then .patched else p.cls

theorem snapCls_iff (p : Pkg) (gs : List String) (c : Class) :
    SnapClsS p gs c ↔ c = clsOf p (gs.any isPatch) := by
  have ha : gs.any isPatch = true ↔ ∃ g ∈ gs, PatchS g := by
    rw [List.any_eq_true]
    simp only [isPatch_iff]
  unfold SnapClsS clsOf
  rw [← ha]
  cases gs.any isPatch <;> by_cases hl : p.cls = .localTree <;> simp [hl]

theorem clsOf_local (p : Pkg) (pt : Bool) : clsOf p pt = .localTree ↔ p.cls = .localTree := by
  unfold clsOf
  cases pt <;> by_cases hl : p.cls = .localTree <;> simp [hl]

theorem base_det {d : DocR} (hn : (d.pkgs.map (·.key)).Nodup) {s : Snap} {p p' : Pkg}
    {gs gs' : List String} (h : BaseS d s p gs) (h' : BaseS d s p' gs') : p = p' ∧ gs = gs' := by
  obtain ⟨hk, hg⟩ := groups_det h.2 h'.2
  exact ⟨nodup_map_inj hn h.1 h'.1 hk, hg⟩

/-! ## Indices -/

theorem zip_get {α β : Type} :
    ∀ (xs : List α) (ys : List β) (i : Nat) (x : α) (y : β),
      xs[i]? = some x → ys[i]? = some y → (xs.zip ys)[i]? = some (x, y)
  | _ :: _, _ :: _, 0, x, y, hx, hy => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
    simp [hx, hy]
  | _ :: xs, _ :: ys, i + 1, x, y, hx, hy => by
    simpa using zip_get xs ys i x y (by simpa using hx) (by simpa using hy)
  | [], _, _, _, _, hx, _ => by simp at hx
  | _ :: _, [], _, _, _, _, hy => by simp at hy

theorem mapAll_at {α β : Type} {f : α → Except String β} {xs : List α} {ys : List β}
    (h : mapAll f xs = .ok ys) {k : Nat} {x : α} (hx : xs[k]? = some x) :
    ∃ y, ys[k]? = some y ∧ f x = .ok y := by
  obtain ⟨hl, hq⟩ := (mapAll_ok f xs ys).mp h
  have hk : k < xs.length := (List.getElem?_eq_some_iff.mp hx).1
  have hxk : xs[k] = x := (List.getElem?_eq_some_iff.mp hx).2
  refine ⟨ys[k]'(hl ▸ hk), by simp, ?_⟩
  have := hq _ (zip_mem hl hk)
  simpa [hxk] using this

theorem imp_none {d : DocR} {i : Nat} (h : d.imps.length ≤ i) : d.imps[i]? = none :=
  List.getElem?_eq_none_iff.mpr h

/-! ## Targets against `EdgeS` -/

theorem snapTargets_mem (d : DocR) (hsn : (d.snaps.map (·.key)).Nodup) (owner : String)
    (ds : List (String × String × String)) (ts : List Nat)
    (h : targets (indexOf (d.snaps.map (·.key))) d.imps.length (fun _ => none) owner ds = .ok ts)
    (j : Nat) : j ∈ ts ↔ ∃ x ∈ ds, ∃ s', SnapAt d j s' ∧ RefKeyS x.2.1 x.2.2 s'.key := by
  rw [targets_mem _ _ _ _ ds ts h j]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  constructor
  · rintro (⟨-, h1⟩ | ⟨k, j', h1, h2, rfl⟩)
    · cases h1
    · obtain ⟨s', hs', rfl⟩ := (sidx_iff _ hsn _ _).mp h2
      exact ⟨s', ⟨Nat.le_add_right _ _, by simpa using hs'⟩, (refKey_some _ _ _).mp h1⟩
  · rintro ⟨s', ⟨hle, hs'⟩, hk⟩
    refine
      Or.inr
        ⟨s'.key, j - d.imps.length, (refKey_some _ _ _).mpr hk,
          (sidx_iff _ hsn _ _).mpr ⟨s', hs', rfl⟩, by omega⟩

theorem impTargets_mem (d : DocR) (hsn : (d.snaps.map (·.key)).Nodup)
    (hin : (d.imps.map (·.id)).Nodup) (im : Imp) (ts : List Nat)
    (h :
      impTargets (indexOf (d.snaps.map (·.key))) d.imps.length (trieOf d.imps).1 (trieOf d.imps).2
          im =
        .ok ts)
    (j : Nat) :
    j ∈ ts ↔
      ∃ x ∈ im.deps,
        (∃ s', SnapAt d j s' ∧ RefKeyS x.2.1 x.2.2 s'.key) ∨
          ∃ J p, ImpAt d j J ∧ LinkS x.2.2 p ∧ LinkToS im.id p J.id := by
  unfold impTargets at h
  rw [targets_mem _ _ _ _ _ ts h j]
  apply exists_congr
  intro x
  apply and_congr_right
  intro _
  constructor
  · rintro (⟨h1, h2⟩ | ⟨k, j', h1, h2, rfl⟩)
    · rw [linkTarget_iff _ hin] at h2
      obtain ⟨J, hJ, hl⟩ := h2
      exact Or.inr ⟨J, _, hJ, (link_iff _ _).mpr ⟨(refKey_none _ _).mp h1, rfl⟩, hl⟩
    · obtain ⟨s', hs', rfl⟩ := (sidx_iff _ hsn _ _).mp h2
      exact Or.inl ⟨s', ⟨Nat.le_add_right _ _, by simpa using hs'⟩, (refKey_some _ _ _).mp h1⟩
  · rintro (⟨s', ⟨hle, hs'⟩, hk⟩ | ⟨J, p, hJ, hp, hl⟩)
    · exact
        Or.inr
          ⟨s'.key, j - d.imps.length, (refKey_some _ _ _).mpr hk,
            (sidx_iff _ hsn _ _).mpr ⟨s', hs', rfl⟩, by omega⟩
    · obtain ⟨hpre, rfl⟩ := (link_iff _ _).mp hp
      exact Or.inl ⟨(refKey_none _ _).mpr hpre, (linkTarget_iff _ hin _ _ _).mpr ⟨J, hJ, hl⟩⟩

/-! ## The lock graph -/

/-- The lock graph over a document's records: identity i < |imps| = importer i, then snapshot k =
identity |imps| + k (its base package's fields + class), each identity's edges = `EdgeS`'s. -/
structure Built (d : DocR) (g : Lock) : Prop where
  eco : g.eco = .npm
  size : g.ids.size = d.imps.length + d.snaps.length
  imp :
    ∀ i im,
      d.imps[i]? = some im →
        ∃ ds,
          g.ids[i]? = some { package := im.id, version := none, cls := .localTree, deps := ds } ∧
            ∀ j, j ∈ ds ↔ EdgeS d i j
  snap :
    ∀ k s,
      d.snaps[k]? = some s →
        ∃ p gs ds,
          BaseS d s p gs ∧
            g.ids[d.imps.length + k]? =
              some
                { package := p.name
                  version := some p.version
                  cls := clsOf p (gs.any isPatch)
                  obs := { artifact := .sri d.comparable p.toks }
                  deps := ds } ∧
            ∀ j, j ∈ ds ↔ EdgeS d (d.imps.length + k) j

theorem lockOf_built (d : DocR) (hpn : (d.pkgs.map (·.key)).Nodup)
    (hsn : (d.snaps.map (·.key)).Nodup) (hin : (d.imps.map (·.id)).Nodup) (bs : List (Nat × Bool))
    (its sts : List (List Nat))
    (hb : mapAll (baseOf (indexOf (d.pkgs.map (·.key)))) d.snaps = .ok bs)
    (hs :
      mapAll
          (fun s =>
            targets (indexOf (d.snaps.map (·.key))) d.imps.length (fun _ => none)
              ("/snapshots/" ++ s.key) s.deps)
          d.snaps =
        .ok sts)
    (hi :
      mapAll
          (impTargets (indexOf (d.snaps.map (·.key))) d.imps.length (trieOf d.imps).1
            (trieOf d.imps).2)
          d.imps =
        .ok its) :
    Built d (lockOf d.comparable d.imps d.pkgs.toArray bs its sts) := by
  obtain ⟨hbl, hbq⟩ := (bases_iff d.pkgs hpn d.snaps bs).mp hb
  have hsl := ((mapAll_ok _ _ _).mp hs).1
  have hil := ((mapAll_ok _ _ _).mp hi).1
  have hl1 : ((d.imps.zip its).map impIdent).length = d.imps.length := by simp [hil]
  have hl2 :
    ((bs.zip sts).map (snapIdent d.comparable d.pkgs.toArray)).length = d.snaps.length := by
    rw [List.length_map, List.length_zip, ← hbl, ← hsl, Nat.min_self]
  refine ⟨rfl, ?_, fun i im him => ?_, fun k s hsk => ?_⟩
  · simp only [lockOf, List.size_toArray, List.length_append, hl1, hl2]
  · obtain ⟨ts, hts, hti⟩ := mapAll_at hi him
    have hlt : i < d.imps.length := (List.getElem?_eq_some_iff.mp him).1
    refine ⟨ts, ?_, fun j => ?_⟩
    · simp only [lockOf, List.getElem?_toArray]
      rw [List.getElem?_append_left
          (by
            rw [hl1]; exact hlt),
        List.getElem?_map, zip_get _ _ _ _ _ him hts]
      rfl
    · rw [impTargets_mem d hsn hin im ts hti j]
      unfold EdgeS ImpAt SnapAt
      constructor
      · rintro ⟨x, hx, hxt⟩
        exact Or.inl ⟨im, x, him, hx, hxt⟩
      · rintro (⟨im', x, him', hx, hxt⟩ | ⟨s, -, -, ⟨hle, -⟩, -⟩)
        · rw [him, Option.some.injEq] at him'
          subst him'
          exact ⟨x, hx, hxt⟩
        · omega
  · obtain ⟨b, hbk, hbase⟩ := mapAll_at hb hsk
    obtain ⟨ts, hts, hst⟩ := mapAll_at hs hsk
    have hkl : k < d.snaps.length := (List.getElem?_eq_some_iff.mp hsk).1
    have hq := hbq _ (zip_get _ _ _ _ _ hsk hbk |> List.mem_of_getElem?)
    obtain ⟨gs, p, hg, hp, hpt⟩ := hq
    refine ⟨p, gs, ts, ⟨List.mem_of_getElem? hp, hg⟩, ?_, fun j => ?_⟩
    · simp only [lockOf, List.getElem?_toArray]
      rw [List.getElem?_append_right
          (by
            rw [hl1]; omega),
        List.getElem?_map, hl1, Nat.add_sub_cancel_left, zip_get _ _ _ _ _ hbk hts]
      simp only [Option.map_some, snapIdent, Option.some.injEq]
      have hgd : d.pkgs.toArray.getD b.1 default = p := by
        rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, hp]
        rfl
      rw [hgd, ← hpt]
      rfl
    · rw [snapTargets_mem d hsn _ s.deps ts hst j]
      unfold EdgeS ImpAt SnapAt
      constructor
      · rintro ⟨x, hx, s', hs', hk⟩
        exact Or.inr ⟨s, x, s', ⟨Nat.le_add_right _ _, by simpa using hsk⟩, hx, hs', hk⟩
      · rintro (⟨im', x, him', -⟩ | ⟨s0, x, s', ⟨-, hs0⟩, hx, hs', hk⟩)
        · rw [imp_none (Nat.le_add_right _ _)] at him'
          cases him'
        · simp only [Nat.add_sub_cancel_left] at hs0
          rw [hsk, Option.some.injEq] at hs0
          subst hs0
          exact ⟨x, hx, s', hs', hk⟩

/-! ## Scope + occurrences (L3–L5, L7) -/

theorem idx_cases (d : DocR) (i : Nat) :
    (∃ im, d.imps[i]? = some im) ∨
      (∃ k s, i = d.imps.length + k ∧ d.snaps[k]? = some s) ∨
      d.imps.length + d.snaps.length ≤ i := by
  by_cases h1 : i < d.imps.length
  · exact Or.inl ⟨d.imps[i], by simp [h1]⟩
  · by_cases h2 : i < d.imps.length + d.snaps.length
    · have hk : i - d.imps.length < d.snaps.length := by omega
      exact Or.inr (Or.inl ⟨i - d.imps.length, d.snaps[i - d.imps.length], by omega, by simp [hk]⟩)
    · exact Or.inr (Or.inr (by omega))

theorem ids_none {d : DocR} {g : Lock} (hb : Built d g) {i : Nat}
    (h : d.imps.length + d.snaps.length ≤ i) : g.ids[i]? = none := by
  rw [Array.getElem?_eq_none]
  rw [hb.size]
  exact h

theorem edge_bounds {d : DocR} {a b : Nat} (h : EdgeS d a b) :
    a < d.imps.length + d.snaps.length ∧ b < d.imps.length + d.snaps.length := by
  have himp : ∀ i im, ImpAt d i im → i < d.imps.length + d.snaps.length := fun i im hi => by
    have := (List.getElem?_eq_some_iff.mp hi).1
    omega
  have hsnap : ∀ i s, SnapAt d i s → i < d.imps.length + d.snaps.length := fun i s ⟨hle, hs⟩ => by
    have := (List.getElem?_eq_some_iff.mp hs).1
    omega
  rcases h with ⟨im, x, hi, -, ⟨s, hs, -⟩ | ⟨J, p, hJ, -, -⟩⟩ | ⟨s, x, s', hs, -, hs', -⟩
  · exact ⟨himp _ _ hi, hsnap _ _ hs⟩
  · exact ⟨himp _ _ hi, himp _ _ hJ⟩
  · exact ⟨hsnap _ _ hs, hsnap _ _ hs'⟩

theorem root_iff_s {d : DocR} {g : Lock} (hb : Built d g) (hpn : (d.pkgs.map (·.key)).Nodup)
    (i : Nat) : FvdepAudit.Scan.Model.Spec.Root g i ↔ RootS d i := by
  have hsc : ∀ p' gs', SnapClsS p' gs' .localTree ↔ p'.cls = .localTree := fun p' gs' => by
    rw [snapCls_iff, eq_comm, clsOf_local]
  unfold FvdepAudit.Scan.Model.Spec.Root RootS ImpAt SnapAt
  rcases idx_cases d i with ⟨im, him⟩ | ⟨k, s, rfl, hsk⟩ | hge
  · obtain ⟨ds, hds, -⟩ := hb.imp i im him
    simp only [hds, Option.some.injEq, exists_eq_left']
    exact ⟨fun _ => Or.inl ⟨im, him⟩, fun _ => trivial⟩
  · obtain ⟨p, gs, ds, hbase, hds, -⟩ := hb.snap k s hsk
    simp only [hds, Option.some.injEq, exists_eq_left', clsOf_local]
    constructor
    · intro hl
      exact Or.inr ⟨s, p, gs, ⟨Nat.le_add_right _ _, by simpa using hsk⟩, hbase, (hsc p gs).mpr hl⟩
    · rintro (⟨im', him'⟩ | ⟨s', p', gs', ⟨-, hs'⟩, hbase', hc⟩)
      · rw [imp_none (Nat.le_add_right _ _)] at him'
        cases him'
      · simp only [Nat.add_sub_cancel_left] at hs'
        rw [hsk, Option.some.injEq] at hs'
        subst hs'
        obtain ⟨rfl, -⟩ := base_det hpn hbase hbase'
        exact (hsc p gs').mp hc
  · simp only [ids_none hb hge, reduceCtorEq, false_and, exists_false, false_iff, not_or,
      not_exists, not_and]
    refine ⟨fun im him => ?_, fun s p gs hle hs => ?_⟩
    · rw [imp_none (by omega)] at him
      cases him
    · intro _
      have := hle.2
      rw [List.getElem?_eq_none_iff.mpr (by omega)] at this
      cases this

theorem edge_iff_s {d : DocR} {g : Lock} (hb : Built d g) (a b : Nat) :
    FvdepAudit.Scan.Model.Spec.Edge g a b ↔ EdgeS d a b := by
  unfold FvdepAudit.Scan.Model.Spec.Edge
  rcases idx_cases d a with ⟨im, him⟩ | ⟨k, s, rfl, hsk⟩ | hge
  · obtain ⟨ds, hds, hdeps⟩ := hb.imp a im him
    simp only [hds, Option.some.injEq, exists_eq_left', hdeps, hb.size]
    exact ⟨fun h => h.1, fun h => ⟨h, (edge_bounds h).2⟩⟩
  · obtain ⟨p, gs, ds, -, hds, hdeps⟩ := hb.snap k s hsk
    simp only [hds, Option.some.injEq, exists_eq_left', hdeps, hb.size]
    exact ⟨fun h => h.1, fun h => ⟨h, (edge_bounds h).2⟩⟩
  · simp only [ids_none hb hge, reduceCtorEq, false_and, exists_false, false_iff]
    intro h
    have := (edge_bounds h).1
    omega

theorem reach_iff_s {d : DocR} {g : Lock} (hb : Built d g) (hpn : (d.pkgs.map (·.key)).Nodup)
    (i : Nat) : FvdepAudit.Scan.Model.Spec.Reach g i ↔ ReachS d i := by
  constructor
  · intro h
    induction h with
    | root hr => exact ReachS.root ((root_iff_s hb hpn _).mp hr)
    | step _ he ih => exact ReachS.step ih ((edge_iff_s hb _ _).mp he)
  · intro h
    induction h with
    | root hr => exact FvdepAudit.Scan.Model.Spec.Reach.root ((root_iff_s hb hpn _).mpr hr)
    | step _ he ih => exact FvdepAudit.Scan.Model.Spec.Reach.step ih ((edge_iff_s hb _ _).mpr he)

theorem direct_iff_s {d : DocR} {g : Lock} (hb : Built d g) (hpn : (d.pkgs.map (·.key)).Nodup)
    (i : Nat) : FvdepAudit.Scan.Model.Spec.Direct g i ↔ DirectS d i := by
  unfold FvdepAudit.Scan.Model.Spec.Direct DirectS
  simp only [root_iff_s hb hpn, edge_iff_s hb]

theorem filterMap_congr' {α β : Type} {f g : α → Option β} :
    ∀ l : List α, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h x List.mem_cons_self,
      filterMap_congr' l (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem filterMap_split {α : Type} (F G : Nat → Option α) (n m : Nat) (h1 : ∀ i, i < n → F i = none)
    (h2 : ∀ k, k < m → F (n + k) = G k) :
    (List.range (n + m)).filterMap F = (List.range m).filterMap G := by
  rw [List.range_add, List.filterMap_append, List.filterMap_map,
    List.filterMap_eq_nil_iff.mpr (fun i hi => h1 i (List.mem_range.mp hi)), List.nil_append]
  exact filterMap_congr' _ (fun k hk => h2 k (List.mem_range.mp hk))

open Classical in
/-- L7: the lock graph's occurrences = the spec's. -/
theorem occs_eq {d : DocR} {g : Lock} (hb : Built d g) (hpn : (d.pkgs.map (·.key)).Nodup) :
    g.occurrences = OccsS d := by
  unfold OccsS
  simp only [Lock.occurrences]
  rw [hb.size]
  apply filterMap_split
  · intro i hi
    obtain ⟨ds, hds, -⟩ := hb.imp i d.imps[i] (by simp [hi])
    simp [hds]
  · intro k hk
    have hsk : d.snaps[k]? = some d.snaps[k] := by simp [hk]
    obtain ⟨p, gs, ds, hbase, hds, -⟩ := hb.snap k _ hsk
    simp only [hds]
    have hr :
      FvdepAudit.Scan.Model.Proof.bit g.reach (d.imps.length + k) = true ↔
        ReachS d (d.imps.length + k) := by
      rw [FvdepAudit.Scan.Model.Proof.reach_iff, reach_iff_s hb hpn]
    have hdr :
      FvdepAudit.Scan.Model.Proof.bit g.directs (d.imps.length + k) = true ↔
        DirectS d (d.imps.length + k) := by
      rw [FvdepAudit.Scan.Model.Proof.directs_iff, direct_iff_s hb hpn]
    simp only [FvdepAudit.Scan.Model.Proof.bit] at hr hdr
    have hq :
      ∀ q : Snap × Pkg × List String × Class,
        SnapAt d (d.imps.length + k) q.1 ∧
            BaseS d q.1 q.2.1 q.2.2.1 ∧ SnapClsS q.2.1 q.2.2.1 q.2.2.2 →
          q.1 = d.snaps[k] ∧ q.2.1 = p ∧ q.2.2.1 = gs ∧ q.2.2.2 = clsOf p (gs.any isPatch) := by
      rintro ⟨s', p', gs', c'⟩ ⟨⟨-, hs'⟩, hb', hc'⟩
      simp only [Nat.add_sub_cancel_left] at hs'
      rw [hsk, Option.some.injEq] at hs'
      subst hs'
      obtain ⟨rfl, rfl⟩ := base_det hpn hbase hb'
      exact ⟨rfl, rfl, rfl, (snapCls_iff _ _ _).mp hc'⟩
    have hsnap : SnapAt d (d.imps.length + k) d.snaps[k] := ⟨Nat.le_add_right _ _, by simp⟩
    by_cases hcl : clsOf p (gs.any isPatch) = .localTree
    · have hne : (clsOf p (gs.any isPatch) != Class.localTree) = false := by simpa using hcl
      have hnex :
        ¬∃ q : Snap × Pkg × List String × Class,
            SnapAt d (d.imps.length + k) q.1 ∧
              BaseS d q.1 q.2.1 q.2.2.1 ∧
              SnapClsS q.2.1 q.2.2.1 q.2.2.2 ∧
              q.2.2.2 ≠ .localTree ∧ ReachS d (d.imps.length + k) := by
        rintro ⟨q, h1, h2, h3, h4, -⟩
        obtain ⟨-, -, -, hc⟩ := hq q ⟨h1, h2, h3⟩
        exact h4 (hc.trans hcl)
      simp only [hne, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hnex, ↓reduceDIte]
    · have hne : (clsOf p (gs.any isPatch) != Class.localTree) = true := by simpa using hcl
      simp only [hne, Bool.true_and]
      by_cases hR : ReachS d (d.imps.length + k)
      · have h1 : g.reach[d.imps.length + k]?.getD false = true := hr.mpr hR
        have hex :
          ∃ q : Snap × Pkg × List String × Class,
            SnapAt d (d.imps.length + k) q.1 ∧
              BaseS d q.1 q.2.1 q.2.2.1 ∧
              SnapClsS q.2.1 q.2.2.1 q.2.2.2 ∧
              q.2.2.2 ≠ .localTree ∧ ReachS d (d.imps.length + k) :=
          ⟨(d.snaps[k], p, gs, clsOf p (gs.any isPatch)), hsnap, hbase, (snapCls_iff _ _ _).mpr rfl,
            hcl, hR⟩
        rw [dite_eq_left hex, h1]
        simp only [↓reduceIte, Option.some.injEq]
        have hc := Classical.choose_spec hex
        obtain ⟨-, e2, -, e4⟩ := hq _ ⟨hc.1, hc.2.1, hc.2.2.1⟩
        rw [e2, e4, hb.eco]
        congr 1
        cases hD : g.directs[d.imps.length + k]?.getD false with
        | true => simp [hdr.mp hD]
        | false =>
          have : ¬DirectS d (d.imps.length + k) := fun h => by
            rw [hdr.mpr h] at hD
            cases hD
          simp [this]
      · have h1 : g.reach[d.imps.length + k]?.getD false = false := by
          cases h : g.reach[d.imps.length + k]?.getD false
          · rfl
          · exact absurd (hr.mp h) hR
        have hnex :
          ¬∃ q : Snap × Pkg × List String × Class,
              SnapAt d (d.imps.length + k) q.1 ∧
                BaseS d q.1 q.2.1 q.2.2.1 ∧
                SnapClsS q.2.1 q.2.2.1 q.2.2.2 ∧
                q.2.2.2 ≠ .localTree ∧ ReachS d (d.imps.length + k) := by
          rintro ⟨q, -, -, -, -, h5⟩
          exact hR h5
        simp only [h1, Bool.false_eq_true, ↓reduceIte, hnex, ↓reduceDIte]

end FvdepAudit.Scan.Pnpm.Proof

import FvdepAudit.Scan.Pnpm.Proof.Layout

/-! F1's graph rules (N5, N6): the key → index maps over unique keys (`idx_get`), each snapshot's
base package (`bases_iff`), every package snapshotted (`unsnapped_none`), each recorded reference's
target (`targets_iff`, `targets_mem`). -/

namespace FvdepAudit.Scan.Pnpm.Proof

open FvdepCore.Scan FvdepCore.Scan.Layout FvdepCore.Scan.Pnpm
open FvdepAudit.Scan.Layout.Spec FvdepAudit.Scan.Layout.Proof FvdepAudit.Scan.Pnpm.Spec

/-! ## Key → index maps -/

theorem idx_absent (k : String) :
    ∀ (zs : List (String × Nat)) (m : Std.HashMap String Nat),
      k ∉ zs.map (·.1) → (zs.foldl idxStep m)[k]? = m[k]?
  | [], _, _ => rfl
  | z :: zs, m, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, idx_absent k zs _ h.2, idxStep]
    have : (z.1 == k) = false := by simpa using Ne.symm h.1
    simp [Std.HashMap.getElem?_insert, this]

theorem idx_sound (k : String) (j : Nat) :
    ∀ (zs : List (String × Nat)) (m : Std.HashMap String Nat),
      (zs.foldl idxStep m)[k]? = some j → (∃ z ∈ zs, z.1 = k ∧ z.2 = j) ∨ m[k]? = some j
  | [], _, h => Or.inr h
  | z :: zs, m, h => by
    rw [List.foldl_cons] at h
    rcases idx_sound k j zs _ h with ⟨y, hy, hk, hj⟩ | h'
    · exact Or.inl ⟨y, List.mem_cons_of_mem _ hy, hk, hj⟩
    · unfold idxStep at h'
      rw [Std.HashMap.getElem?_insert] at h'
      by_cases he : z.1 = k
      · have : (z.1 == k) = true := by simpa using he
        simp only [this, ↓reduceIte, Option.some.injEq] at h'
        exact Or.inl ⟨z, List.mem_cons_self, he, h'⟩
      · have : (z.1 == k) = false := by simpa using he
        simp only [this, Bool.false_eq_true, ↓reduceIte] at h'
        exact Or.inr h'

theorem idx_complete (k : String) :
    ∀ (zs : List (String × Nat)) (m : Std.HashMap String Nat),
      (zs.map (·.1)).Nodup → ∀ z ∈ zs, z.1 = k → (zs.foldl idxStep m)[k]? = some z.2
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

/-- Each key → its index, over unique keys. -/
theorem idx_get (ks : List String) (hn : ks.Nodup) (k : String) (j : Nat) :
    (indexOf ks)[k]? = some j ↔ ks[j]? = some k := by
  have hz : ((List.zipIdx ks).map (·.1)).Nodup := by
    rw [zipIdx_fst ks 0]
    exact hn
  constructor
  · intro h
    rcases idx_sound k j (List.zipIdx ks) {} h with ⟨z, hz', hk, rfl⟩ | h
    · obtain ⟨-, h2⟩ := (mem_zipIdx ks 0 z).mp hz'
      rw [← hk]
      simpa using h2
    · simp at h
  · intro het
    exact
      idx_complete k (List.zipIdx ks) {} hz (k, j)
        ((mem_zipIdx ks 0 _).mpr ⟨Nat.zero_le _, by simpa using het⟩) rfl

theorem idx_map {α : Type} (f : α → String) (xs : List α) (hn : (xs.map f).Nodup) (k : String)
    (j : Nat) : (indexOf (xs.map f))[k]? = some j ↔ ∃ x, xs[j]? = some x ∧ f x = k := by
  rw [idx_get _ hn, List.getElem?_map, Option.map_eq_some_iff]

theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α} (hn : (l.map f).Nodup) {x y : α}
    (hx : x ∈ l) (hy : y ∈ l) (h : f x = f y) : x = y := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hy
  have hil : i < (l.map f).length := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    simpa using this
  have e : (l.map f)[i]? = (l.map f)[j]? := by simp [List.getElem?_map, hi, hj, h]
  have := (hn.getElem?_inj hil).mp e
  subst this
  rw [hi] at hj
  exact Option.some.inj hj

theorem nodup_index {α : Type} {l : List α} (hn : l.Nodup) {i j : Nat} {x : α} (hi : l[i]? = some x)
    (hj : l[j]? = some x) : i = j := by
  have hil : i < l.length := (List.getElem?_eq_some_iff.mp hi).1
  exact (hn.getElem?_inj hil).mp (by rw [hi, hj])

/-! ## N5: bases -/

theorem groups_det {key b b' : String} {gs gs' : List String} (h : GroupsS key b gs)
    (h' : GroupsS key b' gs') : b = b' ∧ gs = gs' := by
  have e := (stripGroups_iff key b gs).mpr h
  rw [(stripGroups_iff key b' gs').mpr h', Option.some.injEq, Prod.mk.injEq] at e
  exact ⟨e.1.symm, e.2.symm⟩

theorem baseOf_ok (pidx : Std.HashMap String Nat) (s : Snap) (i : Nat) (pt : Bool) :
    baseOf pidx s = .ok (i, pt) ↔
      ∃ b gs, stripGroups s.key = some (b, gs) ∧ pidx[b]? = some i ∧ pt = gs.any isPatch := by
  unfold baseOf
  cases hs : stripGroups s.key with
  | none => simp
  | some bg =>
    obtain ⟨b, gs⟩ := bg
    cases hp : pidx[b]? with
    | none =>
      simp only [hp, reduceCtorEq, false_iff, not_exists, not_and, Option.some.injEq, Prod.mk.injEq]
      rintro b' gs' ⟨rfl, rfl⟩ h
      rw [hp] at h
      cases h
    | some j =>
      simp only [hp, Except.ok.injEq, Prod.mk.injEq, Option.some.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨b, gs, ⟨rfl, rfl⟩, hp, rfl⟩
      · rintro ⟨b', gs', ⟨rfl, rfl⟩, h1, h2⟩
        rw [hp, Option.some.injEq] at h1
        exact ⟨h1, h2.symm⟩

/-- N5: each snapshot's base package + patch mark, under unique package keys. -/
theorem bases_iff (ps : List Pkg) (hn : (ps.map (·.key)).Nodup) (ss : List Snap)
    (bs : List (Nat × Bool)) :
    mapAll (baseOf (indexOf (ps.map (·.key)))) ss = .ok bs ↔
      ss.length = bs.length ∧
        ∀ q ∈ ss.zip bs,
          ∃ gs p, GroupsS q.1.key p.key gs ∧ ps[q.2.1]? = some p ∧ q.2.2 = gs.any isPatch := by
  rw [mapAll_ok]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro q
  apply imp_congr_right
  intro _
  obtain ⟨s, i, pt⟩ := q
  rw [baseOf_ok]
  constructor
  · rintro ⟨b, gs, h1, h2, h3⟩
    obtain ⟨p, hp, rfl⟩ := (idx_map _ _ hn _ _).mp h2
    exact ⟨gs, p, (stripGroups_iff _ _ _).mp h1, hp, h3⟩
  · rintro ⟨gs, p, h1, h2, h3⟩
    exact ⟨p.key, gs, (stripGroups_iff _ _ _).mpr h1, (idx_map _ _ hn _ _).mpr ⟨p, h2, rfl⟩, h3⟩

/-- N5: every snapshot's base is a package. -/
theorem bases_exist (ps : List Pkg) (hn : (ps.map (·.key)).Nodup) (ss : List Snap) :
    (∃ bs, mapAll (baseOf (indexOf (ps.map (·.key)))) ss = .ok bs) ↔
      ∀ s ∈ ss, ∃ p gs, p ∈ ps ∧ GroupsS s.key p.key gs := by
  rw [mapAll_exists]
  apply forall_congr'
  intro s
  apply imp_congr_right
  intro _
  constructor
  · rintro ⟨⟨i, pt⟩, h⟩
    obtain ⟨b, gs, h1, h2, -⟩ := (baseOf_ok _ s i pt).mp h
    obtain ⟨p, hp, rfl⟩ := (idx_map _ _ hn _ _).mp h2
    exact ⟨p, gs, List.mem_of_getElem? hp, (stripGroups_iff _ _ _).mp h1⟩
  · rintro ⟨p, gs, hp, hg⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    exact
      ⟨(i, gs.any isPatch),
        (baseOf_ok _ s i _).mpr
          ⟨p.key, gs, (stripGroups_iff _ _ _).mpr hg, (idx_map _ _ hn _ _).mpr ⟨p, hi, rfl⟩, rfl⟩⟩

/-- N5: no package lacks a snapshot. -/
theorem unsnapped_none (ps : List Pkg) (bs : List (Nat × Bool)) :
    unsnapped ps bs = none ↔ ∀ i p, ps[i]? = some p → i ∈ bs.map (·.1) := by
  unfold unsnapped
  simp only [Option.map_eq_none_iff, List.find?_eq_none, Bool.not_eq_true', Bool.not_eq_false,
    Std.HashSet.contains_ofList, List.contains_iff_mem]
  constructor
  · intro h i p hp
    exact h (p, i) ((mem_zipIdx ps 0 (p, i)).mpr ⟨Nat.zero_le _, by simpa using hp⟩)
  · intro h z hz
    obtain ⟨-, hz2⟩ := (mem_zipIdx ps 0 z).mp hz
    exact h z.2 z.1 (by simpa using hz2)

/-- N5: every package has a snapshot, read through the bases. -/
theorem snapped_iff (ps : List Pkg) (hn : (ps.map (·.key)).Nodup) (ss : List Snap)
    (bs : List (Nat × Bool)) (hb : mapAll (baseOf (indexOf (ps.map (·.key)))) ss = .ok bs) :
    unsnapped ps bs = none ↔ ∀ p ∈ ps, ∃ s ∈ ss, ∃ gs, GroupsS s.key p.key gs := by
  obtain ⟨hl, hq⟩ := (bases_iff ps hn ss bs).mp hb
  rw [unsnapped_none]
  constructor
  · intro h p hp
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    have hm := h i p hi
    rw [List.mem_map] at hm
    obtain ⟨b, hb', rfl⟩ := hm
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hb'
    have hkl : k < bs.length := (List.getElem?_eq_some_iff.mp hk).1
    have hks : k < ss.length := hl ▸ hkl
    have hz := zip_mem hl hks
    obtain ⟨gs, p', h1, h2, -⟩ := hq _ hz
    have hbk : bs[k] = b := by
      have := (List.getElem?_eq_some_iff.mp hk).2
      exact this
    simp only [hbk] at h2
    rw [hi, Option.some.injEq] at h2
    subst h2
    exact ⟨ss[k], List.getElem_mem hks, gs, h1⟩
  · intro h i p hi
    obtain ⟨s, hs, gs, hg⟩ := h p (List.mem_of_getElem? hi)
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hs
    have hks : k < ss.length := (List.getElem?_eq_some_iff.mp hk).1
    have hz := zip_mem hl hks
    obtain ⟨gs', p', h1, h2, -⟩ := hq _ hz
    have hsk : ss[k] = s := (List.getElem?_eq_some_iff.mp hk).2
    simp only [hsk] at h1
    have hpp : p.key = p'.key := (groups_det hg h1).1
    have e : p = p' := nodup_map_inj hn (List.mem_of_getElem? hi) (List.mem_of_getElem? h2) hpp
    subst e
    have :=
      nodup_index hn (i := i) (j := bs[k].1) (x := p.key) (by simp [List.getElem?_map, hi])
        (by simp [List.getElem?_map, h2])
    subst this
    exact List.mem_map.mpr ⟨bs[k], List.getElem_mem _, rfl⟩

/-! ## N6: targets -/

theorem target_ok (sidx : Std.HashMap String Nat) (n : Nat) (lnk : String → Option Nat)
    (owner : String) (x : String × String × String) (r : Option Nat) :
    target sidx n lnk owner x = .ok r ↔
      refKey x.2.1 x.2.2 = none ∧ lnk (String.ofList (x.2.2.toList.drop 5)) = r ∨
        ∃ k j, refKey x.2.1 x.2.2 = some k ∧ sidx[k]? = some j ∧ some (n + j) = r := by
  unfold target
  cases hk : refKey x.2.1 x.2.2 with
  | none => simp
  | some k =>
    cases hj : sidx[k]? with
    | none => simp [hj]
    | some j => simp [hj]

theorem targets_ok (sidx : Std.HashMap String Nat) (n : Nat) (lnk : String → Option Nat)
    (owner : String) (ds : List (String × String × String)) (ts : List Nat) :
    targets sidx n lnk owner ds = .ok ts ↔
      ∃ rs, mapAll (target sidx n lnk owner) ds = .ok rs ∧ ts = rs.reduceOption := by
  unfold targets
  rw [bind_ok]
  simp only [pure, Except.pure, Except.ok.injEq, eq_comm (a := ts)]

/-- N6: the targets of an owner's references (links through `lnk`). -/
theorem targets_mem (sidx : Std.HashMap String Nat) (n : Nat) (lnk : String → Option Nat)
    (owner : String) (ds : List (String × String × String)) (ts : List Nat)
    (h : targets sidx n lnk owner ds = .ok ts) (j : Nat) :
    j ∈ ts ↔
      ∃ x ∈ ds,
        refKey x.2.1 x.2.2 = none ∧ lnk (String.ofList (x.2.2.toList.drop 5)) = some j ∨
          ∃ k j', refKey x.2.1 x.2.2 = some k ∧ sidx[k]? = some j' ∧ n + j' = j := by
  obtain ⟨rs, hrs, rfl⟩ := (targets_ok sidx n lnk owner ds ts).mp h
  obtain ⟨hl, hq⟩ := (mapAll_ok _ ds rs).mp hrs
  unfold List.reduceOption
  rw [List.mem_filterMap]
  simp only [id]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hr
    have hkl : k < rs.length := (List.getElem?_eq_some_iff.mp hk).1
    have hkd : k < ds.length := hl ▸ hkl
    have hz := zip_mem hl hkd
    have ht := (target_ok sidx n lnk owner _ _).mp (hq _ hz)
    have hrk : rs[k] = some j := (List.getElem?_eq_some_iff.mp hk).2
    simp only [hrk] at ht
    refine ⟨ds[k], List.getElem_mem hkd, ?_⟩
    rcases ht with ⟨h1, h2⟩ | ⟨k', j', h1, h2, h3⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨k', j', h1, h2, Option.some.inj h3⟩
  · rintro ⟨x, hx, hxt⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
    have hkd : k < ds.length := (List.getElem?_eq_some_iff.mp hk).1
    have hz := zip_mem hl hkd
    have ht := (target_ok sidx n lnk owner _ _).mp (hq _ hz)
    have hxk : ds[k] = x := (List.getElem?_eq_some_iff.mp hk).2
    simp only [hxk] at ht
    refine ⟨rs[k]'(hl ▸ hkd), List.getElem_mem _, ?_⟩
    rcases hxt with ⟨h1, h2⟩ | ⟨k', j', h1, h2, h3⟩
    · rcases ht with ⟨-, h2'⟩ | ⟨k'', -, h1', -⟩
      · rw [← h2', h2]
      · rw [h1] at h1'
        cases h1'
    · rcases ht with ⟨h1', -⟩ | ⟨k'', j'', h1', h2', h3'⟩
      · rw [h1] at h1'
        cases h1'
      · rw [h1, Option.some.injEq] at h1'
        subst h1'
        rw [h2, Option.some.injEq] at h2'
        subst h2'
        rw [← h3', h3]

/-- N6: an owner's references all resolve. -/
theorem targets_exist (sidx : Std.HashMap String Nat) (n : Nat) (lnk : String → Option Nat)
    (owner : String) (ds : List (String × String × String)) :
    (∃ ts, targets sidx n lnk owner ds = .ok ts) ↔
      ∀ x ∈ ds,
        refKey x.2.1 x.2.2 = none ∨ ∃ k j, refKey x.2.1 x.2.2 = some k ∧ sidx[k]? = some j := by
  constructor
  · rintro ⟨ts, h⟩
    obtain ⟨rs, hrs, -⟩ := (targets_ok sidx n lnk owner ds ts).mp h
    have he := (mapAll_exists (target sidx n lnk owner) ds).mp ⟨rs, hrs⟩
    intro x hx
    obtain ⟨r, hr⟩ := he x hx
    rcases (target_ok sidx n lnk owner x r).mp hr with ⟨h1, -⟩ | ⟨k, j, h1, h2, -⟩
    · exact Or.inl h1
    · exact Or.inr ⟨k, j, h1, h2⟩
  · intro h
    obtain ⟨rs, hrs⟩ :=
      (mapAll_exists (target sidx n lnk owner) ds).mpr fun x hx => by
        rcases h x hx with h1 | ⟨k, j, h1, h2⟩
        · exact ⟨_, (target_ok sidx n lnk owner x _).mpr (Or.inl ⟨h1, rfl⟩)⟩
        · exact ⟨_, (target_ok sidx n lnk owner x _).mpr (Or.inr ⟨k, j, h1, h2, rfl⟩)⟩
    exact ⟨rs.reduceOption, (targets_ok sidx n lnk owner ds _).mpr ⟨rs, hrs, rfl⟩⟩

/-! ## N6 against the spec: a reference to a snapshot key -/

/-- A snapshot key's index among the document's snapshots. -/
theorem sidx_iff (ss : List Snap) (hn : (ss.map (·.key)).Nodup) (k : String) (j : Nat) :
    (indexOf (ss.map (·.key)))[k]? = some j ↔ ∃ s, ss[j]? = some s ∧ s.key = k := idx_map _ _ hn k j

/-- N6: a recorded reference resolves (`ResolvesS`) iff the reader finds its target. -/
theorem resolves_iff (d : DocR) (hn : (d.snaps.map (·.key)).Nodup) (x : String × String × String) :
    ResolvesS d x ↔
      refKey x.2.1 x.2.2 = none ∨
        ∃ k j, refKey x.2.1 x.2.2 = some k ∧ (indexOf (d.snaps.map (·.key)))[k]? = some j := by
  unfold ResolvesS
  constructor
  · rintro (⟨p, hp⟩ | ⟨k, hk, s, hs, rfl⟩)
    · exact Or.inl ((refKey_none _ _).mpr ((link_iff _ _).mp hp).1)
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hs
      exact Or.inr ⟨s.key, j, (refKey_some _ _ _).mpr hk, (sidx_iff _ hn _ _).mpr ⟨s, hj, rfl⟩⟩
  · rintro (h | ⟨k, j, h1, h2⟩)
    · have hp := (refKey_none _ _).mp h
      exact Or.inl ⟨_, (link_iff _ _).mpr ⟨hp, rfl⟩⟩
    · obtain ⟨s, hs, rfl⟩ := (sidx_iff _ hn _ _).mp h2
      exact Or.inr ⟨s.key, (refKey_some _ _ _).mp h1, s, List.mem_of_getElem? hs, rfl⟩

end FvdepAudit.Scan.Pnpm.Proof

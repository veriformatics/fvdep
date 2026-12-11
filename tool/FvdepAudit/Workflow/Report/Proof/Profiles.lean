import FvdepAudit.Workflow.Report.Proof.Rows

/-! U10 C2 + C3's selections (contract `docs/contracts/U10-profiles.md` C2, C3): over the decoded
index's profile rows — strictly ascending by (id, version) (`RowsAscend`, which `decodeIndex`
guarantees) — `currentRows` = `CurrentS` (claim `listProfiles`) + `profileShown` = `ShownS` (claim
`showProfiles`); U11 B7: `profileFind` = `FoundS` + `profileNotices` = `NoticesS` (claim
`showProfilesRemoved`). -/

namespace FvdepAudit.Workflow.Report.Proof

open FvdepCore FvdepCore.Ids FvdepCore.Index
open FvdepAudit.Workflow.Report.Spec
open FvdepAudit.Index.Spec (RowsAscend)
open FvdepAudit.Doc.Spec (IdVersionBefore VersionBefore)
open FvdepAudit.Index.Statuses.Proof (str_lt_irrefl str_lt_trans)
open FvdepCore.Workflow.Report (currentIn idsOf currentRows profileShown profileFind profileNotices
  latestStep latestRemoved newer)

/-- Two rows in (id, version) order. -/
def Before (x y : ProfileRow) : Prop :=
  x.id < y.id ∨ x.id = y.id ∧ VersionBefore x.version y.version

theorem before_of {x y : ProfileRow}
    (h : IdVersionBefore x.id (toString x.version) y.id (toString y.version)) : Before x y := by
  unfold IdVersionBefore at h
  rw [EntryVersion.parse_toString, EntryVersion.parse_toString] at h
  exact h

theorem vb_trans {a b c : EntryVersion} (h1 : VersionBefore a b) (h2 : VersionBefore b c) :
    VersionBefore a c := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  obtain ⟨c1, c2, c3⟩ := c
  unfold VersionBefore at *
  simp only at *
  omega

theorem vb_not_le {a b : EntryVersion} (h : VersionBefore a b) : ¬b.le a := by
  obtain ⟨a1, a2, a3⟩ := a
  obtain ⟨b1, b2, b3⟩ := b
  unfold VersionBefore at h
  unfold EntryVersion.le
  simp only at *
  omega

theorem before_trans {x y z : ProfileRow} (h1 : Before x y) (h2 : Before y z) : Before x z := by
  rcases h1 with h1 | ⟨e1, v1⟩ <;> rcases h2 with h2 | ⟨e2, v2⟩
  · exact .inl (str_lt_trans h1 h2)
  · exact
      .inl
        (by
          rw [← e2]
          exact h1)
  · exact
      .inl
        (by
          rw [e1]
          exact h2)
  · exact .inr ⟨e1.trans e2, vb_trans v1 v2⟩

theorem ascend_pairwise : ∀ {rs : List ProfileRow}, RowsAscend rs → rs.Pairwise Before
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    obtain ⟨hab, hrest⟩ := h
    have ih := ascend_pairwise hrest
    refine List.Pairwise.cons ?_ ih
    intro y hy
    rw [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact before_of hab
    · exact before_trans (before_of hab) (List.rel_of_pairwise_cons ih hy)

theorem before_same {x y : ProfileRow} (h : Before x y) (e : x.id = y.id) :
    VersionBefore x.version y.version := by
  rcases h with h | ⟨_, v⟩
  · rw [e] at h
    exact absurd h (str_lt_irrefl _)
  · exact v

theorem last_max {R : ProfileRow → ProfileRow → Prop} {l : List ProfileRow} {z : ProfileRow}
    (hp : l.Pairwise R) (hz : l.getLast? = some z) : z ∈ l ∧ ∀ y ∈ l, y = z ∨ R y z := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hz
  refine ⟨by simp, fun y hy => ?_⟩
  rw [List.mem_append, List.mem_singleton] at hy
  rcases hy with hy | rfl
  · exact .inr ((List.pairwise_append.mp hp).2.2 y hy z (List.mem_singleton_self z))
  · exact .inl rfl

/-! ## `currentIn` -/

theorem currentIn_some {a : Area} {g : List ProfileRow} {x : ProfileRow}
    (h : currentIn a g = some x) :
    (g.filter fun y => y.area == a).getLast? = some x ∧ x.operations ≠ [] := by
  unfold currentIn at h
  split at h
  · rename_i r hr
    split at h
    · cases h
    · rename_i hne
      cases h
      exact ⟨hr, by simpa using hne⟩
  · cases h

theorem currentIn_mem {a : Area} {g : List ProfileRow} {x : ProfileRow}
    (h : currentIn a g = some x) : x ∈ g ∧ x.area = a ∧ x.operations ≠ [] := by
  obtain ⟨hl, hne⟩ := currentIn_some h
  obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl
  have hm : x ∈ g.filter fun y => y.area == a := by
    rw [hys]
    simp
  rw [List.mem_filter] at hm
  exact ⟨hm.1, by simpa using hm.2, hne⟩

theorem currentIn_id {a : Area} {rs : List ProfileRow} {s : String} {x : ProfileRow}
    (h : currentIn a (rs.filter fun y => y.id == s) = some x) : x ∈ rs ∧ x.id = s ∧ x.area = a := by
  obtain ⟨hm, harea, -⟩ := currentIn_mem h
  rw [List.mem_filter] at hm
  exact ⟨hm.1, by simpa using hm.2, harea⟩

/-! ## `idsOf` -/

theorem idsOf_same {a b : ProfileRow} {rest : List ProfileRow} (h : a.id = b.id) :
    idsOf (a :: b :: rest) = idsOf (b :: rest) := by simp [idsOf, h]

theorem idsOf_new {a b : ProfileRow} {rest : List ProfileRow} (h : ¬a.id = b.id) :
    idsOf (a :: b :: rest) = a.id :: idsOf (b :: rest) := by simp [idsOf, h]

theorem idsOf_mem : ∀ (rs : List ProfileRow), ∀ x ∈ rs, x.id ∈ idsOf rs
  | [], x, h => by simp at h
  | [a], x, h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    simp [idsOf]
  | a :: b :: rest, x, h => by
    rw [List.mem_cons] at h
    by_cases hab : a.id = b.id
    · rw [idsOf_same hab]
      rcases h with rfl | h
      · rw [hab]
        exact idsOf_mem (b :: rest) b List.mem_cons_self
      · exact idsOf_mem (b :: rest) x h
    · rw [idsOf_new hab]
      rcases h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (idsOf_mem (b :: rest) x h)

theorem idsOf_sub : ∀ (rs : List ProfileRow), ∀ s ∈ idsOf rs, ∃ x ∈ rs, x.id = s
  | [], s, h => by simp [idsOf] at h
  | [a], s, h => by
    simp only [idsOf, List.mem_cons, List.not_mem_nil, or_false] at h
    exact ⟨a, List.mem_cons_self, h.symm⟩
  | a :: b :: rest, s, h => by
    by_cases hab : a.id = b.id
    · rw [idsOf_same hab] at h
      obtain ⟨x, hx, e⟩ := idsOf_sub (b :: rest) s h
      exact ⟨x, List.mem_cons_of_mem _ hx, e⟩
    · rw [idsOf_new hab, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨a, List.mem_cons_self, rfl⟩
      · obtain ⟨x, hx, e⟩ := idsOf_sub (b :: rest) s h
        exact ⟨x, List.mem_cons_of_mem _ hx, e⟩

theorem idsOf_sorted : ∀ (rs : List ProfileRow), rs.Pairwise Before → (idsOf rs).Pairwise (· < ·)
  | [], _ => by simp [idsOf]
  | [a], _ => by simp [idsOf]
  | a :: b :: rest, h => by
    have hrest : (b :: rest).Pairwise Before := h.of_cons
    by_cases hab : a.id = b.id
    · rw [idsOf_same hab]
      exact idsOf_sorted _ hrest
    · rw [idsOf_new hab, List.pairwise_cons]
      refine ⟨?_, idsOf_sorted _ hrest⟩
      intro s hs
      obtain ⟨x, hx, rfl⟩ := idsOf_sub (b :: rest) s hs
      have hab' : a.id < b.id := by
        rcases List.rel_of_pairwise_cons h List.mem_cons_self with h1 | ⟨h1, _⟩
        · exact h1
        · exact absurd h1 hab
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hab'
      · rcases List.rel_of_pairwise_cons hrest hx with h2 | ⟨h2, _⟩
        · exact str_lt_trans hab' h2
        · rw [← h2]
          exact hab'

/-! ## `CurrentS` -/

theorem toList_pairwise {R : ProfileRow → ProfileRow → Prop} (o : Option ProfileRow) :
    o.toList.Pairwise R := by cases o <;> simp

/-- U10 P4 + C2: over rows in (id, version) order, `currentRows` = `CurrentS`. -/
theorem current_exact (previews : Bool) (rs : List ProfileRow) (h : rs.Pairwise Before) :
    CurrentS previews rs (currentRows previews rs) := by
  have hpw :
    ∀ (s : String) (a : Area),
      ((rs.filter fun y => y.id == s).filter fun y => y.area == a).Pairwise Before :=
    fun _ _ => (h.filter _).filter _
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    unfold currentRows at hx
    rw [List.mem_flatMap] at hx
    obtain ⟨s, -, hx⟩ := hx
    have key :
      ∀ a : Area,
        currentIn a (rs.filter fun y => y.id == s) = some x →
          (a = .preview → previews = true) →
          x ∈ rs ∧
            x.operations ≠ [] ∧
            (x.area = .preview → previews = true) ∧
            ∀ y ∈ rs, y.id = x.id → y.area = x.area → y.version.le x.version := by
      intro a ha hp
      obtain ⟨hl, hne⟩ := currentIn_some ha
      obtain ⟨hxr, hxid, harea⟩ := currentIn_id ha
      refine ⟨hxr, hne, fun e => hp (harea ▸ e), ?_⟩
      intro y hy hyid hyarea
      have hy' : y ∈ (rs.filter fun y => y.id == s).filter fun y => y.area == a := by
        simp [List.mem_filter, hy, hyid, hxid, hyarea, harea]
      rcases (last_max (hpw s a) hl).2 y hy' with rfl | hb
      · exact le_refl' _
      · exact le_of_before (before_same hb hyid)
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · rw [Option.mem_toList] at hx
      exact key .published hx (fun e => by cases e)
    · split at hx
      · rename_i hpv
        rw [Option.mem_toList] at hx
        exact key .preview hx (fun _ => hpv)
      · simp at hx
  · intro x hx hne hpv hmax
    unfold currentRows
    rw [List.mem_flatMap]
    refine ⟨x.id, idsOf_mem rs x hx, ?_⟩
    have hin : x ∈ (rs.filter fun y => y.id == x.id).filter fun y => y.area == x.area := by
      simp [List.mem_filter, hx]
    have hcur : currentIn x.area (rs.filter fun y => y.id == x.id) = some x := by
      obtain ⟨z, hz⟩ :
        ∃ z,
          ((rs.filter fun y => y.id == x.id).filter fun y => y.area == x.area).getLast? = some z :=
        by
        cases hl :
          ((rs.filter fun y => y.id == x.id).filter fun y => y.area == x.area).getLast? with
        | none =>
          rw [List.getLast?_eq_none_iff] at hl
          rw [hl] at hin
          simp at hin
        | some z => exact ⟨z, rfl⟩
      obtain ⟨hzm, hzmax⟩ := last_max (hpw x.id x.area) hz
      rcases hzmax x hin with rfl | hb
      · unfold currentIn
        rw [hz]
        simp [hne]
      · exfalso
        simp only [List.mem_filter, beq_iff_eq] at hzm
        obtain ⟨⟨hzr, hzid⟩, hzarea⟩ := hzm
        exact vb_not_le (before_same hb hzid.symm) (hmax z hzr hzid hzarea)
    rw [List.mem_append]
    cases harea : x.area with
    | published =>
      left
      rw [← harea, hcur]
      simp
    | preview =>
      right
      rw [hpv harea]
      simp only [↓reduceIte]
      rw [← harea, hcur]
      simp
  · unfold currentRows
    rw [List.pairwise_flatMap]
    refine ⟨fun s _ => ?_, ?_⟩
    · rw [List.pairwise_append]
      refine ⟨toList_pairwise _, ?_, ?_⟩
      · split
        · exact toList_pairwise _
        · exact List.Pairwise.nil
      · intro x hx y hy
        rw [Option.mem_toList] at hx
        obtain ⟨-, hxid, hxa⟩ := currentIn_id hx
        split at hy
        · rw [Option.mem_toList] at hy
          obtain ⟨-, hyid, hya⟩ := currentIn_id hy
          exact .inr ⟨hxid.trans hyid.symm, hxa, hya⟩
        · simp at hy
    · refine (idsOf_sorted rs h).imp ?_
      intro s t hst x hx y hy
      have hxs : x.id = s := by
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · rw [Option.mem_toList] at hx
          exact (currentIn_id hx).2.1
        · split at hx
          · rw [Option.mem_toList] at hx
            exact (currentIn_id hx).2.1
          · simp at hx
      have hyt : y.id = t := by
        rw [List.mem_append] at hy
        rcases hy with hy | hy
        · rw [Option.mem_toList] at hy
          exact (currentIn_id hy).2.1
        · split at hy
          · rw [Option.mem_toList] at hy
            exact (currentIn_id hy).2.1
          · simp at hy
      left
      rw [hxs, hyt]
      exact hst

/-- The decoded index's profile rows are in (id, version) order. -/
theorem profiles_before (b : ByteArray) (i : IndexFile)
    (hd : FvdepCore.Index.decodeIndex b = .ok i) : (i.profiles.getD []).Pairwise Before := by
  have hwf := ((FvdepAudit.Index.Proof.index_bytes_ok b i).mp hd).2.1.2.2.2.2.2
  cases hp : i.profiles with
  | none => exact List.Pairwise.nil
  | some ps => exact ascend_pairwise (hwf.1 ps hp).2

/-- U10 C2 `listProfiles`: over the index `decodeIndex` returns, `currentRows` = U10 P4 + C2
written apart (`CurrentS`). -/
theorem current_rows_exact (b : ByteArray) (i : IndexFile) (previews : Bool)
    (hd : FvdepCore.Index.decodeIndex b = .ok i) :
    CurrentS previews (i.profiles.getD []) (currentRows previews (i.profiles.getD [])) :=
  current_exact previews _ (profiles_before b i hd)

/-- U10 C3 `showProfiles`: over the index `decodeIndex` returns, `profileShown` = C3 written apart
(`ShownS`). -/
theorem shown_exact (b : ByteArray) (i : IndexFile) (r : FvdepCore.Package.ProfileRef)
    (hd : FvdepCore.Index.decodeIndex b = .ok i) :
    ShownS (i.profiles.getD []) r (profileShown (i.profiles.getD []) r) := by
  have hpw := profiles_before b i hd
  obtain ⟨id, v⟩ := r
  cases v with
  | some v =>
    unfold ShownS profileShown
    simp only
    congr 1
  | none =>
    unfold ShownS profileShown
    simp only
    have hf :
      ((i.profiles.getD []).filter fun x => x.id == id) =
        (i.profiles.getD []).filter fun x => decide (x.id = id) := by
      congr 1
    rw [hf]
    exact current_exact true _ (hpw.filter _)

/-! ## U11 B7: a profile target's lookup over rows + removed records, its notices -/

theorem le_of_not_before {x y : EntryVersion} (h : ¬VersionBefore x y) : y.le x := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨d, e, f⟩ := y
  unfold VersionBefore at h
  unfold EntryVersion.le
  simp only at *
  omega

theorem newer_true {a b : EntryVersion} (h : newer a b = true) : a.le b := by
  unfold newer at h
  cases hc : EntryVersion.cmp a b with
  | lt => exact le_of_before ((FvdepAudit.Doc.Proof.cmp_lt_iff a b).mp hc)
  | eq =>
    rw [hc] at h
    exact absurd h (by decide)
  | gt =>
    rw [hc] at h
    exact absurd h (by decide)

theorem newer_false {a b : EntryVersion} (h : newer a b = false) : b.le a := by
  unfold newer at h
  cases hc : EntryVersion.cmp a b with
  | lt =>
    rw [hc] at h
    exact absurd h (by decide)
  | eq
  | gt =>
    exact
      le_of_not_before fun hb => by
        rw [(FvdepAudit.Doc.Proof.cmp_lt_iff a b).mpr hb] at hc
        cases hc

theorem latestStep_none {m : EntryId} {acc : Option Removed} {r : Removed}
    (h : latestStep m acc r = none) : acc = none ∧ r.id ≠ m := by
  unfold latestStep at h
  split at h
  · cases acc with
    | none =>
      simp only at h
      cases h
    | some a =>
      simp only at h
      split at h <;> cases h
  · rename_i hb
    exact ⟨h, fun e => hb (by simp [e])⟩

theorem latestStep_some {m : EntryId} {acc : Option Removed} {r y : Removed}
    (h : latestStep m acc r = some y) : y = r ∧ r.id = m ∨ acc = some y := by
  unfold latestStep at h
  split at h
  · rename_i hb
    have hr : r.id = m := by simpa using hb
    cases acc with
    | none =>
      simp only at h
      cases h
      exact .inl ⟨rfl, hr⟩
    | some a =>
      simp only at h
      split at h
      · cases h
        exact .inl ⟨rfl, hr⟩
      · cases h
        exact .inr rfl
  · exact .inr h

theorem latestStep_ge (m : EntryId) (a r : Removed) :
    ∃ b, latestStep m (some a) r = some b ∧ a.version.le b.version := by
  unfold latestStep
  split
  · simp only
    split
    · rename_i hn
      exact ⟨r, rfl, newer_true hn⟩
    · exact ⟨a, rfl, le_refl' _⟩
  · exact ⟨a, rfl, le_refl' _⟩

theorem latestStep_self {m : EntryId} (acc : Option Removed) {r : Removed} (hr : r.id = m) :
    ∃ b, latestStep m acc r = some b ∧ r.version.le b.version := by
  unfold latestStep
  split
  · cases acc with
    | none => exact ⟨r, rfl, le_refl' _⟩
    | some a =>
      simp only
      split
      · exact ⟨r, rfl, le_refl' _⟩
      · rename_i hn
        exact ⟨a, rfl, newer_false (by simpa using hn)⟩
  · rename_i hb
    exact (hb (by simp [hr])).elim

/-- `latestRemoved`'s fold: from an accumulator holding a record of `m` (or none), the result is
`none` only when the accumulator is + no record of `rs` is `m`'s; a result is `m`'s, the
accumulator's or a record of `rs`, at least as new as the accumulator + every record of `m` in
`rs`. -/
theorem latest_fold (m : EntryId) :
    ∀ (rs : List Removed) (acc : Option Removed),
      (∀ a, acc = some a → a.id = m) →
        (rs.foldl (latestStep m) acc = none → acc = none ∧ ∀ z ∈ rs, z.id ≠ m) ∧
          ∀ y,
            rs.foldl (latestStep m) acc = some y →
              y.id = m ∧
                (acc = some y ∨ y ∈ rs) ∧
                (∀ a, acc = some a → a.version.le y.version) ∧
                ∀ z ∈ rs, z.id = m → z.version.le y.version
  | [], acc, h => by
    refine ⟨fun hn => ⟨hn, by simp⟩, fun y hy => ?_⟩
    simp only [List.foldl_nil] at hy
    subst hy
    refine ⟨h y rfl, .inl rfl, fun a ha => ?_, by simp⟩
    cases ha
    exact le_refl' _
  | r :: rs, acc, h => by
    simp only [List.foldl_cons]
    have hs : ∀ a, latestStep m acc r = some a → a.id = m := by
      intro a ha
      rcases latestStep_some ha with ⟨rfl, hr⟩ | ha
      · exact hr
      · exact h a ha
    obtain ⟨ih1, ih2⟩ := latest_fold m rs (latestStep m acc r) hs
    refine ⟨fun hn => ?_, fun y hy => ?_⟩
    · obtain ⟨hn1, hn2⟩ := ih1 hn
      have hst := latestStep_none hn1
      refine ⟨hst.1, fun z hz => ?_⟩
      rw [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hst.2
      · exact hn2 z hz
    · obtain ⟨hy1, hy2, hy3, hy4⟩ := ih2 y hy
      refine ⟨hy1, ?_, ?_, ?_⟩
      · rcases hy2 with hy2 | hy2
        · rcases latestStep_some hy2 with ⟨rfl, _⟩ | hy2
          · exact .inr (List.mem_cons_self ..)
          · exact .inl hy2
        · exact .inr (List.mem_cons_of_mem _ hy2)
      · intro a ha
        subst ha
        obtain ⟨b, hb, hab⟩ := latestStep_ge m a r
        exact EntryVersion.le_trans _ _ _ hab (hy3 b hb)
      · intro z hz hzm
        rw [List.mem_cons] at hz
        rcases hz with rfl | hz
        · obtain ⟨b, hb, hzb⟩ := latestStep_self acc hzm
          exact EntryVersion.le_trans _ _ _ hzb (hy3 b hb)
        · exact hy4 z hz hzm

theorem latestRemoved_some {m : EntryId} {rs : List Removed} {y : Removed}
    (h : latestRemoved m rs = some y) :
    y.id = m ∧ y ∈ rs ∧ ∀ z ∈ rs, z.id = m → z.version.le y.version := by
  obtain ⟨-, h2⟩ := latest_fold m rs none fun _ ha => by cases ha
  obtain ⟨hid, hmem, -, hmax⟩ := h2 y h
  exact ⟨hid, hmem.resolve_left (by simp), hmax⟩

theorem latestRemoved_none {m : EntryId} {rs : List Removed} (h : latestRemoved m rs = none) :
    ∀ z ∈ rs, z.id ≠ m := ((latest_fold m rs none fun _ ha => by cases ha).1 h).2

/-- U11 B7 `showProfilesRemoved`: over the index `decodeIndex` returns, `profileFind` = B7 written
apart (`FoundS`) + each entry's notices = `NoticesS`. -/
theorem found_exact (b : ByteArray) (i : IndexFile) (r : FvdepCore.Package.ProfileRef)
    (hd : FvdepCore.Index.decodeIndex b = .ok i) :
    FoundS i r (profileFind i r) ∧
      ∀ (id : String) (v : EntryVersion), NoticesS i id v (profileNotices i id v) := by
  refine ⟨?_, fun id v => ?_⟩
  · have hs := shown_exact b i r hd
    unfold profileFind
    cases hx : profileShown (i.profiles.getD []) r with
    | cons x xs =>
      rw [hx] at hs
      show (x :: xs) ≠ [] ∧ ShownS (i.profiles.getD []) r (x :: xs)
      exact ⟨List.cons_ne_nil x xs, hs⟩
    | nil =>
      rw [hx] at hs
      obtain ⟨id, v⟩ := r
      cases v with
      | some v =>
        simp only
        split
        · rename_i y hf
          have hp := List.find?_some hf
          simp only [Bool.and_eq_true, beq_iff_eq] at hp
          show
            ShownS (i.profiles.getD []) ⟨id, some v⟩ [] ∧
              y ∈ i.removed ∧ y.id = .profile id ∧ y.version = v
          exact ⟨hs, List.mem_of_find?_eq_some hf, hp.1, hp.2⟩
        · rename_i hf
          show
            ShownS (i.profiles.getD []) ⟨id, some v⟩ [] ∧
              ∀ y ∈ i.removed, y.id = .profile id → y.version ≠ v
          refine ⟨hs, fun y hy hid hv => ?_⟩
          have := List.find?_eq_none.mp hf y hy
          simp [hid, hv] at this
      | none =>
        simp only
        split
        · rename_i y hl
          obtain ⟨hid, hmem, hmax⟩ := latestRemoved_some hl
          show
            ShownS (i.profiles.getD []) ⟨id, none⟩ [] ∧
              y ∈ i.removed ∧
              y.id = .profile id ∧ ∀ z ∈ i.removed, z.id = .profile id → z.version.le y.version
          exact ⟨hs, hmem, hid, hmax⟩
        · rename_i hl
          show
            ShownS (i.profiles.getD []) ⟨id, none⟩ [] ∧ ∀ z ∈ i.removed, z.id = .profile id → False
          exact ⟨hs, fun z hz hid => latestRemoved_none hl z hz hid⟩
  · unfold NoticesS profileNotices
    congr 1

end FvdepAudit.Workflow.Report.Proof

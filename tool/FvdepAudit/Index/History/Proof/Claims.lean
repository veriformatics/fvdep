import FvdepAudit.Index.History.Spec

/-! `history` against the checks written apart (`HistorySpec`): each Bool test equals its
proposition (first match, membership, list prefix, divergence), then each layer — the witness (over
any listing predicate), one operation's line, one profile row's line, one baseline's lines, the
removals without a witness, the whole list. Header = the ledger statement. -/

namespace FvdepAudit.Index.History.Proof

open Classical FvdepCore.Ids FvdepCore.Index FvdepCore.Index.History FvdepAudit.Index.History.Spec

/-! ## Bool tests = their propositions -/

theorem find_first {α : Type} (xs : List α) (p : α → Bool) (P : α → Prop)
    (hp : ∀ x, p x = true ↔ P x) (x : α) : xs.find? p = some x ↔ FirstIn xs P x := by
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨h, pre, post, e, hpre⟩
    refine ⟨pre, post, e, (hp x).mp h, fun y hy hP => ?_⟩
    have := hpre y hy
    rw [(hp y).mpr hP] at this
    simp at this
  · rintro ⟨pre, post, e, h, hpre⟩
    refine ⟨(hp x).mpr h, pre, post, e, fun y hy => ?_⟩
    cases hpy : p y
    · rfl
    · exact absurd ((hp y).mp hpy) (hpre y hy)

theorem firstIn_unique {α : Type} {xs : List α} {P : α → Prop} {x y : α} (hx : FirstIn xs P x)
    (hy : FirstIn xs P y) : x = y := by
  have e₁ := (find_first xs (fun z => decide (P z)) P (by simp) x).mpr hx
  have e₂ := (find_first xs (fun z => decide (P z)) P (by simp) y).mpr hy
  rw [e₁] at e₂
  exact Option.some.inj e₂

theorem find_none_iff {α : Type} (xs : List α) (p : α → Bool) (P : α → Prop)
    (hp : ∀ x, p x = true ↔ P x) : xs.find? p = none ↔ ¬∃ x, FirstIn xs P x := by
  constructor
  · rintro h ⟨x, hx⟩
    rw [(find_first xs p P hp x).mpr hx] at h
    cases h
  · intro h
    cases hf : xs.find? p with
    | none => rfl
    | some x => exact absurd ⟨x, (find_first xs p P hp x).mp hf⟩ h

theorem decoded_eq (b : Baseline) :
    b.decoded =
      match b.index with
      | some (.ok i) => some i
      | _ => none := by
  unfold Baseline.decoded
  rcases b with ⟨_, _ | _ | _⟩ <;> rfl

theorem listsOp_iff (b : Baseline) (id : ModuleId) (v : EntryVersion) :
    ((b.decoded.map fun i => listsOp i id v) == some true) = true ↔ ListsOp b id v := by
  unfold ListsOp listsOp
  rw [decoded_eq]
  rcases b with ⟨c, _ | ⟨_ | i⟩⟩ <;> simp

theorem listsOp_false (b : Baseline) (id : ModuleId) (v : EntryVersion) (h : ¬ListsOp b id v) :
    ((b.decoded.map fun i => listsOp i id v) == some true) = false :=
  Bool.eq_false_iff.mpr fun h' => h ((listsOp_iff b id v).mp h')

theorem listsRow_iff (b : Baseline) (a : Area) (id : String) (v : EntryVersion) :
    ((b.decoded.map fun i => listsRow i a id v) == some true) = true ↔ ListsRow b a id v := by
  unfold ListsRow listsRow
  rw [decoded_eq]
  rcases b with ⟨c, _ | ⟨_ | i⟩⟩ <;> simp [and_assoc]

theorem holds_iff (b : Baseline) (id : EntryId) (v : EntryVersion) :
    ((b.decoded.map fun i => holdsRemoved i id v) == some true) = true ↔ HoldsRemoved b id v := by
  unfold HoldsRemoved holdsRemoved
  rw [decoded_eq]
  rcases b with ⟨c, _ | ⟨_ | i⟩⟩ <;> simp

theorem diverge_iff {α : Type} [DecidableEq α] (xs : List (List α)) :
    diverge xs = true ↔ Diverge xs := by
  unfold diverge Diverge
  simp [Bool.eq_false_iff, List.isPrefixOf_iff_prefix]

theorem holding_eq (parents : List Baseline) (lc : IndexFile → Bool) (L : Baseline → Prop)
    (hL : ∀ b, ((b.decoded.map lc) == some true) = true ↔ L b) :
    (parents.filter fun p => (p.decoded.map lc) == some true) =
      parents.filter fun p => decide (L p) := by
  apply List.filter_congr
  intro p _
  exact Bool.eq_iff_iff.mpr (by rw [hL, decide_eq_true_iff])

theorem listedIn_iff (i : IndexFile) (id : EntryId) (v : EntryVersion) :
    listedIn i id v = true ↔
      match id with
      | .operation m => ∃ x ∈ i.operations, x.id = m ∧ x.version = v
      | .profile p => ∃ x ∈ i.profiles.getD [], x.id = p ∧ x.version = v := by
  cases id <;> simp [listedIn]

/-- A removed record no decoded baseline lists or holds (the Bool test = its proposition). -/
theorem unwitnessed_iff (bs : List Baseline) (r : Removed) :
    (!(bs.filterMap Baseline.decoded).any fun i =>
            listedIn i r.id r.version || holdsRemoved i r.id r.version) =
        true ↔
      ∀ b ∈ bs, ¬ListsEntry b r.id r.version ∧ ¬HoldsRemoved b r.id r.version := by
  simp only [Bool.not_eq_true', List.any_eq_false, List.mem_filterMap, Bool.or_eq_true, not_or]
  constructor
  · intro h b hb
    have hb' := fun i (hi : b.index = some (.ok i)) => h i ⟨b, hb, by rw [decoded_eq, hi]⟩
    constructor
    · rintro ⟨i, hi, hl⟩
      exact (hb' i hi).1 ((listedIn_iff i r.id r.version).mpr hl)
    · rintro ⟨i, hi, x, hx, hxid, hxv⟩
      apply (hb' i hi).2
      simp only [holdsRemoved, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨x, hx, hxid, hxv⟩
  · rintro h i ⟨b, hb, hdec⟩
    rw [decoded_eq] at hdec
    obtain ⟨h1, h2⟩ := h b hb
    rcases b with ⟨c, _ | ⟨_ | j⟩⟩
    · simp at hdec
    · simp at hdec
    · simp only [Option.some.injEq] at hdec
      subst hdec
      constructor
      · intro hl
        exact h1 ⟨j, rfl, (listedIn_iff j r.id r.version).mp hl⟩
      · intro hh
        simp only [holdsRemoved, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hh
        obtain ⟨x, hx, hxid, hxv⟩ := hh
        exact h2 ⟨j, rfl, x, hx, hxid, hxv⟩

/-! ## Each layer -/

theorem witness_eq (head : Baseline) (parents : List Baseline) (b : Baseline) (ib : IndexFile)
    (lc : IndexFile → Bool) (L : Baseline → Prop)
    (hL : ∀ b, ((b.decoded.map lc) == some true) = true ↔ L b) (r : Removed)
    (last tc : String → String → Line) :
    witness head parents b ib lc r last tc = WitnessSpec head parents b ib L r last tc := by
  unfold witness WitnessSpec
  rw [holding_eq parents lc L hL]
  by_cases h₁ : L head
  · simp only [(hL head).mpr h₁, h₁, ↓reduceIte]
  · have h₁' : ((head.decoded.map lc) == some true) = false :=
      Bool.eq_false_iff.mpr fun h' => h₁ ((hL head).mp h')
    simp only [h₁', h₁, Bool.false_eq_true, ↓reduceIte]
    by_cases h₂ : ∃ p ∈ parents, HoldsRemoved p r.id r.version
    · have h₂' :
        (parents.any fun p => (p.decoded.map fun i => holdsRemoved i r.id r.version) == some true) =
          true := by
        rw [List.any_eq_true]
        obtain ⟨p, hp, hh⟩ := h₂
        exact ⟨p, hp, (holds_iff p r.id r.version).mpr hh⟩
      simp only [h₂, h₂', ↓reduceIte]
    · have h₂' :
        (parents.any fun p => (p.decoded.map fun i => holdsRemoved i r.id r.version) == some true) =
          false := by
        rw [← Bool.not_eq_true, List.any_eq_true]
        rintro ⟨p, hp, hh⟩
        exact h₂ ⟨p, hp, (holds_iff p r.id r.version).mp hh⟩
      simp only [h₂, h₂', Bool.false_eq_true, ↓reduceIte]
      have hfirst :=
        find_first (parents.filter fun p => decide (L p))
          (fun p => p.commit == toString r.lastCommit) (fun p => p.commit = toString r.lastCommit)
          (by simp)
      cases hf :
        (parents.filter fun p => decide (L p)).find?
          (fun p => p.commit == toString r.lastCommit) with
      | some p =>
        have hp := (hfirst p).mp hf
        have hex :
          ∃ q,
            FirstIn (parents.filter fun p => decide (L p))
              (fun p => p.commit = toString r.lastCommit) q :=
          ⟨p, hp⟩
        by_cases hb : p.commit = b.commit
        · have hq :
            ∃ q,
              FirstIn (parents.filter fun p => decide (L p))
                  (fun p => p.commit = toString r.lastCommit) q ∧
                q.commit = b.commit :=
            ⟨p, hp, hb⟩
          simp only [hex, hq, hb, ↓reduceIte]
        · have hq :
            ¬∃ q,
                FirstIn (parents.filter fun p => decide (L p))
                    (fun p => p.commit = toString r.lastCommit) q ∧
                  q.commit = b.commit := by
            rintro ⟨q, hq, hqb⟩
            exact hb (firstIn_unique hp hq ▸ hqb)
          simp only [hex, hq, hb, ↓reduceIte]
      | none =>
        have hn :=
          (find_none_iff (parents.filter fun p => decide (L p))
                (fun p => p.commit == toString r.lastCommit)
                (fun p => p.commit = toString r.lastCommit) (by simp)).mp
            hf
        simp only [hn, ↓reduceIte]
        cases hh : (parents.filter fun p => decide (L p)).head? with
        | none => simp
        | some p =>
          by_cases hb : p.commit = b.commit
          · simp [hb]
          · simp [hb]

theorem opLine_eq (w : IndexFile) (head : Baseline) (parents : List Baseline) (b : Baseline)
    (ib : IndexFile) (o : Operation) :
    opLine w head parents b ib o = OpLineSpec w head parents b ib o := by
  unfold opLine OpLineSpec
  have hops :=
    find_first w.operations (fun x => x.id == o.id && x.version == o.version)
      (fun x => x.id = o.id ∧ x.version = o.version) (by simp)
  have hrem :=
    find_first w.removed (fun x => x.id == .operation o.id && x.version == o.version)
      (fun x => x.id = .operation o.id ∧ x.version = o.version) (by simp)
  cases hx : w.operations.find? (fun x => x.id == o.id && x.version == o.version) with
  | some x =>
    have hxf := (hops x).mp hx
    have hex : ∃ y, FirstIn w.operations (fun x => x.id = o.id ∧ x.version = o.version) y :=
      ⟨x, hxf⟩
    by_cases hd : x.digest = o.digest
    · have hy :
        ∃ y,
          FirstIn w.operations (fun x => x.id = o.id ∧ x.version = o.version) y ∧
            y.digest = o.digest :=
        ⟨x, hxf, hd⟩
      simp only [hex, hy, hd, ↓reduceIte]
    · have hy :
        ¬∃ y,
            FirstIn w.operations (fun x => x.id = o.id ∧ x.version = o.version) y ∧
              y.digest = o.digest := by
        rintro ⟨y, hy, hyd⟩
        exact hd (firstIn_unique hxf hy ▸ hyd)
      simp only [hex, hy, hd, ↓reduceIte]
  | none =>
    have hn :=
      (find_none_iff w.operations (fun x => x.id == o.id && x.version == o.version)
            (fun x => x.id = o.id ∧ x.version = o.version) (by simp)).mp
        hx
    simp only [hn, ↓reduceIte]
    cases hr : w.removed.find? (fun x => x.id == .operation o.id && x.version == o.version) with
    | some r =>
      have hrf := (hrem r).mp hr
      have hex :
        ∃ y, FirstIn w.removed (fun r => r.id = .operation o.id ∧ r.version = o.version) y :=
        ⟨r, hrf⟩
      by_cases hd : r.digest = o.digest
      · have hnd :
          ¬∃ y,
              FirstIn w.removed (fun r => r.id = .operation o.id ∧ r.version = o.version) y ∧
                y.digest ≠ o.digest := by
          rintro ⟨y, hy, hyd⟩
          exact hyd (firstIn_unique hrf hy ▸ hd)
        simp only [hex, hnd, hd, ne_eq, not_true_eq_false, ↓reduceIte, ↓reduceDIte]
        by_cases ht : w.toolchain = ib.toolchain
        · simp only [ht, ↓reduceIte]
        · simp only [ht, ↓reduceIte]
          rw [firstIn_unique (Classical.choose_spec hex) hrf]
          exact
            witness_eq head parents b ib _ (fun q => ListsOp q o.id o.version)
              (fun q => listsOp_iff q o.id o.version) r _ _
      · have hy :
          ∃ y,
            FirstIn w.removed (fun r => r.id = .operation o.id ∧ r.version = o.version) y ∧
              y.digest ≠ o.digest :=
          ⟨r, hrf, hd⟩
        simp only [hex, hy, hd, ne_eq, not_false_eq_true, ↓reduceIte]
    | none =>
      have hn' :=
        (find_none_iff w.removed (fun x => x.id == .operation o.id && x.version == o.version)
              (fun x => x.id = .operation o.id ∧ x.version = o.version) (by simp)).mp
          hr
      simp only [hn', ↓reduceIte]

theorem profileLine_eq (w : IndexFile) (head : Baseline) (parents : List Baseline) (b : Baseline)
    (ib : IndexFile) (p : ProfileRow) :
    profileLine w head parents b ib p = ProfileLineSpec w head parents b ib p := by
  unfold profileLine ProfileLineSpec
  have hrows :=
    find_first (w.profiles.getD [])
      (fun x => x.area == p.area && x.id == p.id && x.version == p.version)
      (fun x => x.area = p.area ∧ x.id = p.id ∧ x.version = p.version) (by simp [and_assoc])
  have hrem :=
    find_first w.removed (fun x => x.id == .profile p.id && x.version == p.version)
      (fun x => x.id = .profile p.id ∧ x.version = p.version) (by simp)
  cases hx :
    (w.profiles.getD []).find? fun x =>
      x.area == p.area && x.id == p.id && x.version == p.version with
  | some x =>
    have hxf := (hrows x).mp hx
    have hex :
      ∃ y,
        FirstIn (w.profiles.getD [])
          (fun x => x.area = p.area ∧ x.id = p.id ∧ x.version = p.version) y :=
      ⟨x, hxf⟩
    by_cases hd : x.digest = p.digest
    · have hy :
        ∃ y,
          FirstIn (w.profiles.getD [])
              (fun x => x.area = p.area ∧ x.id = p.id ∧ x.version = p.version) y ∧
            y.digest = p.digest :=
        ⟨x, hxf, hd⟩
      simp only [hex, hy, hd, ↓reduceIte]
    · have hy :
        ¬∃ y,
            FirstIn (w.profiles.getD [])
                (fun x => x.area = p.area ∧ x.id = p.id ∧ x.version = p.version) y ∧
              y.digest = p.digest := by
        rintro ⟨y, hy, hyd⟩
        exact hd (firstIn_unique hxf hy ▸ hyd)
      simp only [hex, hy, hd, ↓reduceIte]
  | none =>
    have hn :=
      (find_none_iff (w.profiles.getD [])
            (fun x => x.area == p.area && x.id == p.id && x.version == p.version)
            (fun x => x.area = p.area ∧ x.id = p.id ∧ x.version = p.version)
            (by simp [and_assoc])).mp
        hx
    simp only [hn, ↓reduceIte]
    cases hr : w.removed.find? (fun x => x.id == .profile p.id && x.version == p.version) with
    | some r =>
      have hrf := (hrem r).mp hr
      have hex : ∃ y, FirstIn w.removed (fun r => r.id = .profile p.id ∧ r.version = p.version) y :=
        ⟨r, hrf⟩
      by_cases hd : r.digest = p.digest
      · have hnd :
          ¬∃ y,
              FirstIn w.removed (fun r => r.id = .profile p.id ∧ r.version = p.version) y ∧
                y.digest ≠ p.digest := by
          rintro ⟨y, hy, hyd⟩
          exact hyd (firstIn_unique hrf hy ▸ hd)
        simp only [hex, hnd, hd, ne_eq, not_true_eq_false, ↓reduceIte, ↓reduceDIte]
        by_cases ht : w.toolchain = ib.toolchain
        · simp only [ht, ↓reduceIte]
        · simp only [ht, ↓reduceIte]
          rw [firstIn_unique (Classical.choose_spec hex) hrf]
          exact
            witness_eq head parents b ib _ (fun q => ListsRow q p.area p.id p.version)
              (fun q => listsRow_iff q p.area p.id p.version) r _ _
      · have hy :
          ∃ y,
            FirstIn w.removed (fun r => r.id = .profile p.id ∧ r.version = p.version) y ∧
              y.digest ≠ p.digest :=
          ⟨r, hrf, hd⟩
        simp only [hex, hy, hd, ne_eq, not_false_eq_true, ↓reduceIte]
    | none =>
      have hn' :=
        (find_none_iff w.removed (fun x => x.id == .profile p.id && x.version == p.version)
              (fun x => x.id = .profile p.id ∧ x.version = p.version) (by simp)).mp
          hr
      simp only [hn', ↓reduceIte]

theorem baseline_eq (w : IndexFile) (head : Baseline) (parents : List Baseline) (b : Baseline) :
    baselineLines w head parents b = BaselineSpec w head parents b := by
  unfold baselineLines BaselineSpec
  rcases b with ⟨c, _ | ⟨reason | ib⟩⟩
  · rfl
  · rfl
  · have hf :
      (opLine w head parents ⟨c, some (.ok ib)⟩ ib) =
        OpLineSpec w head parents ⟨c, some (.ok ib)⟩ ib :=
      funext fun o => opLine_eq _ _ _ _ _ o
    have hp :
      profileLine w head parents ⟨c, some (.ok ib)⟩ ib =
        ProfileLineSpec w head parents ⟨c, some (.ok ib)⟩ ib :=
      funext fun p => profileLine_eq _ _ _ _ _ p
    simp only [hf, hp, List.isPrefixOf_iff_prefix]

theorem ite_diverge {α β : Type} [DecidableEq α] (xs : List (List α)) (a b : β) :
    (if diverge xs = true then a else b) = if Diverge xs then a else b := by
  by_cases h : Diverge xs
  · simp only [(diverge_iff xs).mpr h, h, ↓reduceIte]
  · simp only [Bool.eq_false_iff.mpr fun h' => h ((diverge_iff xs).mp h'), h, Bool.false_eq_true,
      ↓reduceIte]

theorem noWitness_eq (w : IndexFile) (head : Baseline) (parents : List Baseline) :
    noWitnessLines w head parents = NoWitnessSpec w head parents := by
  unfold noWitnessLines NoWitnessSpec
  have hlogs :
    ∀ i,
      i ∈ (head :: parents).filterMap Baseline.decoded ↔
        ∃ b ∈ head :: parents, b.index = some (.ok i) := by
    intro i
    simp only [List.mem_filterMap]
    constructor
    · rintro ⟨b, hb, he⟩
      rw [decoded_eq] at he
      refine ⟨b, hb, ?_⟩
      rcases b with ⟨c, _ | ⟨_ | j⟩⟩ <;> simp_all
    · rintro ⟨b, hb, he⟩
      exact ⟨b, hb, by rw [decoded_eq, he]⟩
  have hlabel :
    ((parents.head?.map (·.commit)).getD head.commit) =
      match parents with
      | p :: _ => p.commit
      | [] => head.commit := by
    cases parents <;> rfl
  by_cases hd : ∃ b ∈ head :: parents, ∃ i, b.index = some (.ok i)
  · have hne : ((head :: parents).filterMap Baseline.decoded).isEmpty = false := by
      obtain ⟨b, hb, i, hi⟩ := hd
      cases hl : (head :: parents).filterMap Baseline.decoded with
      | nil =>
        have := (hlogs i).mpr ⟨b, hb, hi⟩
        rw [hl] at this
        cases this
      | cons _ _ => rfl
    simp only [hne, hd, Bool.false_eq_true, ↓reduceIte, hlabel]
    congr 1
    · funext r
      cases parents <;> rfl
    apply List.filter_congr
    intro r _
    exact Bool.eq_iff_iff.mpr (by rw [unwitnessed_iff, decide_eq_true_iff])
  · have he : ((head :: parents).filterMap Baseline.decoded).isEmpty = true := by
      cases hl : (head :: parents).filterMap Baseline.decoded with
      | nil => rfl
      | cons i
        _ =>
        have :=
          (hlogs i).mp
            (by
              rw [hl]; exact List.mem_cons_self)
        obtain ⟨b, hb, hi⟩ := this
        exact absurd ⟨b, hb, i, hi⟩ hd
    simp only [he, hd, ↓reduceIte]

/-- U4 C7 + C9 + C8 `HistoryExact`: `history` = the violations written apart, in C9's order. -/
theorem history_exact (work : Except String (Option IndexFile)) (head : Baseline)
    (parents : List Baseline) : history work head parents = HistorySpec work head parents := by
  unfold history HistorySpec
  cases work with
  | error reason => rfl
  | ok
    wo =>
    have hdec :
      (Baseline.decoded) = fun p =>
        match p.index with
        | some (.ok i) => some i
        | _ => none :=
      funext decoded_eq
    have hbase :
      baselineLines (wo.getD emptyIndex) head parents =
        BaselineSpec (wo.getD ⟨"", [], [], [], none⟩) head parents :=
      funext (baseline_eq _ head parents)
    simp only [hdec, hbase, ite_diverge, noWitness_eq]
    congr

end FvdepAudit.Index.History.Proof

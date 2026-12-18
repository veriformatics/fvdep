import FvdepAudit.Grow.Move.Proof.Inv

/-! A9 I4: a committed step from an S4-valid state, at a clock no earlier than any start + within
S4's `<t>` (B6), with its payload in S4's forms, leaves an S4-valid state (`stays_valid`). -/

namespace FvdepAudit.Grow.Move.Proof

open FvdepCore.Grow FvdepAudit.Doc.Spec FvdepAudit.Grow.Text.Spec FvdepAudit.Grow.State.Spec
  FvdepAudit.Grow.Budget.Spec FvdepAudit.Grow.Move.Spec

theorem eq_of_key {α β : Type} (key : α → β) {as : List α} (h : (as.map key).Nodup) {a b : α}
    (ha : a ∈ as) (hb : b ∈ as) (he : key a = key b) : a = b := by
  induction as with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.mem_cons] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [ha, hb]
    · have hx : key x ∈ xs.map key := by
        rw [← ha, he]
        exact List.mem_map.mpr ⟨b, hb, rfl⟩
      exact absurd hx h.1
    · have hx : key x ∈ xs.map key := by
        rw [← hb, ← he]
        exact List.mem_map.mpr ⟨a, ha, rfl⟩
      exact absurd hx h.1
    · exact ih h.2 ha hb

theorem nodup_snoc {l : List String} {x : String} (h : l.Nodup) (hx : x ∉ l) :
    (l ++ [x]).Nodup := by
  rw [List.nodup_append]
  refine ⟨h, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun a ha b hb hab => ?_⟩
  rw [List.mem_singleton] at hb
  exact hx (hb ▸ hab ▸ ha)

theorem nodup_fresh {l l' : List String} (h : l.Nodup) (hf : FreshS l l') : (l ++ l').Nodup := by
  rw [List.nodup_append]
  exact ⟨h, hf.2, fun a ha b hb hab => hf.1 b hb (hab ▸ ha)⟩

/-! ## The queue moves -/

theorem wf_sub {st : State} {q : List QEntry} (hw : StateWF st) (hsub : List.Sublist q st.queue) :
    StateWF { st with queue := q } := by
  obtain
    ⟨⟨hnodes, hn1, hn2, hq1, hq2, hqn, hrk⟩, hasc, hlt, hop, hrels, hqasc, hqlt, hqnod, hqd,
      hmatch⟩ :=
    hw
  exact
    ⟨⟨hnodes, hn1, hn2, hq1, hq2, fun e he => hqn e (hsub.subset he), hrk⟩, hasc, hlt, hop, hrels,
      asc_sub (hsub.map _) hqasc, fun e he => hqlt e (hsub.subset he), hqnod.sublist (hsub.map _),
      hqd, fun b hb hbo qq hbq e he hei => hmatch b hb hbo qq hbq e (hsub.subset he) hei⟩

theorem wf_enqueue {st : State} {now : Nat} {t : String} (hw : StateWF st) (hc : ClockS st now)
    (ht : TargetText t) (hnq : ¬∃ e ∈ st.queue, e.target = t) (hlt : st.qnext < 2147483648) :
    StateWF
      { st with
        queue := st.queue ++ [{ added := now, id := st.qnext, target := t }]
        qnext := st.qnext + 1 } := by
  obtain
    ⟨⟨hnodes, hn1, hn2, hq1, hq2, hqn, hrk⟩, hasc, hlt', hop, hrels, hqasc, hqlt, hqnod, hqd,
      hmatch⟩ :=
    hw
  refine
    ⟨⟨hnodes, hn1, hn2,
        (by
          show 1 ≤ st.qnext + 1; omega),
        (by
          show st.qnext + 1 ≤ 2147483648; omega),
        (fun e he => ?_), hrk⟩,
      hasc, hlt', hop, hrels, ?_, (fun e he => ?_), ?_,
      (fun b hb qq hqq => Nat.lt_succ_of_lt (hqd b hb qq hqq)),
      (fun b hb hbo qq hbq e he hei => ?_)⟩
  · rcases List.mem_append.mp he with he | he
    · exact hqn e he
    · rw [List.mem_singleton] at he
      subst he
      exact
        ⟨hc.2,
          ⟨hq1,
            (by
              show st.qnext ≤ 2147483647; omega)⟩,
          ht⟩
  · show
      Ascending
        ((st.queue ++ [({ added := now, id := st.qnext, target := t } : QEntry)]).map (·.id))
    rw [List.map_append]
    exact
      asc_snoc hqasc fun y hy => by
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
        exact hqlt e he
  · rcases List.mem_append.mp he with he | he
    · exact Nat.lt_succ_of_lt (hqlt e he)
    · rw [List.mem_singleton] at he
      subst he
      exact Nat.lt_succ_self _
  · show
      ((st.queue ++ [({ added := now, id := st.qnext, target := t } : QEntry)]).map
          (·.target)).Nodup
    rw [List.map_append]
    refine nodup_snoc hqnod fun hm => ?_
    obtain ⟨e, he, het⟩ := List.mem_map.mp hm
    exact hnq ⟨e, he, het⟩
  · rcases List.mem_append.mp he with he | he
    · exact hmatch b hb hbo qq hbq e he hei
    · rw [List.mem_singleton] at he
      subst he
      have := hqd b hb qq hbq
      simp only at hei
      omega

theorem wf_rank {st : State} {d : String} (hw : StateWF st) (hd : DigestText d) :
    StateWF { st with ranking := some d } := by
  obtain ⟨⟨hnodes, hn1, hn2, hq1, hq2, hqn, _⟩, rest⟩ := hw
  exact ⟨⟨hnodes, hn1, hn2, hq1, hq2, hqn, fun r hr => Option.some.inj hr ▸ hd⟩, rest⟩

/-! ## `start` -/

/-- B2: a reservation is at most a day's minutes. -/
theorem reserved_le (c : Config) (now : Nat) : reservedS c now ≤ 1440 := by
  unfold reservedS
  generalize (253402300799 : Nat) = M
  have h2 : 86400 * (now / 86400) ≤ now := Nat.mul_div_le now 86400
  have h1 : min (86400 * (now / 86400 + 1)) M ≤ 86400 * (now / 86400 + 1) := Nat.min_le_left _ _
  generalize min (86400 * (now / 86400 + 1)) M = X at h1 ⊢
  have h3 : (X - now) / 60 ≤ 1440 := Nat.div_le_of_le_mul (by omega)
  exact Nat.le_trans (Nat.min_le_right _ _) h3

/-- B2: a lease at `now` stays within S4's `<t>`. -/
theorem lease_le (c : Config) {now : Nat} (hM : now ≤ 253402300799) :
    now + reservedS c now * 60 ≤ 253402300799 := by
  unfold reservedS
  generalize (253402300799 : Nat) = M at hM ⊢
  have h1 : min (86400 * (now / 86400 + 1)) M ≤ M := Nat.min_le_right _ _
  generalize min (86400 * (now / 86400 + 1)) M = X at h1 ⊢
  have h2 : (X - now) / 60 * 60 ≤ X - now := Nat.div_mul_le_self _ _
  have h3 : min c.attempt ((X - now) / 60) ≤ (X - now) / 60 := Nat.min_le_right _ _
  generalize (X - now) / 60 = Y at h2 h3 ⊢
  generalize min c.attempt Y = R at h3 ⊢
  have : R * 60 ≤ Y * 60 := Nat.mul_le_mul_right 60 h3
  omega

theorem settled_node {now : Nat} {a : Attempt} (h : AttemptNodeWF a) :
    AttemptNodeWF (settledS now a) := by
  unfold settledS
  split
  · obtain ⟨_, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
    refine ⟨(fun e he => ?_), h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    cases Option.some.inj he
    exact ⟨(fun r hr => by simp [superS] at hr), h4, h8, (fun s hs => by simp [superS] at hs)⟩
  · exact h

theorem settled_rel {now : Nat} {a : Attempt} (h : AttemptRelS a) :
    AttemptRelS (settledS now a) := by
  unfold settledS
  split
  · obtain ⟨h1, _, h3, h4, _, h6, h7, h8, h9, h10⟩ := h
    refine ⟨h1, (fun e he => ?_), h3, h4, (fun e he => ?_), h6, h7, h8, h9, h10⟩
    · cases Option.some.inj he
      exact ⟨⟨(fun _ => rfl), (fun hs => absurd rfl hs)⟩, (fun _ => rfl), Nat.le_refl _⟩
    · cases Option.some.inj he
      simp [EndFieldsS, superS, JudgedS, ReasonedS]
  · exact h

theorem wf_start {c : Config} {st : State} {now r : Nat} {p : Pick} {base : FvdepCore.Ids.Commit}
    {ins : List Input} (hw : StateWF st) (hc : ClockS st now)
    (hins : (∀ i ∈ ins, InputNodeWF i) ∧ ins.length ≤ 16 ∧ (ins.map inputNameS).Nodup)
    (hnext : st.next < 2147483648)
    (hl : (st.attempts.filter fun a => a.ended = none ∧ now < a.lease) = [])
    (hb : budgetS c st.attempts now = .ok r) (hp : PickS st p) :
    StateWF
      { st with
        attempts := st.attempts.map (settledS now) ++ [openedS st now r p base ins]
        next := st.next + 1 } := by
  obtain
    ⟨⟨hnodes, hn1, hn2, hq1, hq2, hqn, hrk⟩, hasc, hlt, hop, hrels, hqasc, hqlt, hqnod, hqd,
      hmatch⟩ :=
    hw
  obtain ⟨hr, _⟩ := budget_ok hb
  have hlease : now + r * 60 ≤ 253402300799 := by
    rw [hr]
    exact lease_le c hc.2
  have hres : r ≤ 1440 := by
    rw [hr]
    exact reserved_le c now
  obtain ⟨key, src⟩ := p
  have hnew : AttemptNodeWF (openedS st now r ⟨key, src⟩ base ins) := by
    refine
      ⟨(fun e he => by cases he), (fun x hx => by cases hx), hins.1, hlease,
        ⟨hn1,
          (by
            show st.next ≤ 2147483647; omega)⟩,
        (fun q hq => ?_), (fun d hd => ?_), hres, hc.2, (fun s hs => by cases hs), hp.1⟩
    · cases src with
      | queued q0 =>
        cases Option.some.inj hq
        obtain ⟨e, he, hei, _⟩ := hp.2
        exact hei ▸ (hqn e he).2.1
      | ranked => cases hq
    · cases src with
      | queued q0 => cases hd
      | ranked => exact hrk d hd
  have hnewrel : AttemptRelS (openedS st now r ⟨key, src⟩ base ins) := by
    refine
      ⟨rfl, (fun e he => by cases he), ?_, ?_, (fun e he => by cases he), hins.2.1,
        (by simp [openedS]), (by simp [openedS]), hins.2.2, (by simp [openedS])⟩
    · cases src <;> simp [openedS]
    · cases src with
      | queued q0 => simp [openedS]
      | ranked => simpa [openedS] using hp.2
  have hzero := settled_closed hl
  refine
    ⟨⟨(fun b hb => ?_),
        (by
          show 1 ≤ st.next + 1; omega),
        (by
          show st.next + 1 ≤ 2147483648; omega),
        hq1, hq2, hqn, hrk⟩,
      ?_, (fun b hb => ?_), ?_, (fun b hb => ?_), hqasc, hqlt, hqnod, (fun b hb => ?_),
      (fun b hb hbo qq hbq e he hei => ?_)⟩
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
      exact settled_node (hnodes b0 hb0)
    · rw [List.mem_singleton] at hb
      exact hb ▸ hnew
  · show
      Ascending
        ((st.attempts.map (settledS now) ++ [openedS st now r ⟨key, src⟩ base ins]).map (·.n))
    have hm : (st.attempts.map (settledS now)).map (·.n) = st.attempts.map (·.n) := by
      rw [List.map_map]
      exact List.map_congr_left fun a _ => settled_n now a
    rw [List.map_append, hm]
    exact
      asc_snoc hasc fun y hy => by
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
        exact hlt b hb
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
      rw [settled_n]
      exact Nat.lt_succ_of_lt (hlt b0 hb0)
    · rw [List.mem_singleton] at hb
      rw [hb]
      exact Nat.lt_succ_self _
  · show openCount (st.attempts.map (settledS now) ++ [openedS st now r ⟨key, src⟩ base ins]) ≤ 1
    rw [openCount_append, hzero]
    simp [openCount, openedS]
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
      exact settled_rel (hrels b0 hb0)
    · rw [List.mem_singleton] at hb
      exact hb ▸ hnewrel
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
      intro qq hqq
      have hq' : b0.queued = some qq := by
        unfold settledS at hqq
        split at hqq <;> exact hqq
      exact hqd b0 hb0 qq hq'
    · rw [List.mem_singleton] at hb
      subst hb
      intro qq hqq
      cases src with
      | queued q0 =>
        cases Option.some.inj hqq
        obtain ⟨e, he, hei, _⟩ := hp.2
        exact hei ▸ hqlt e he
      | ranked => cases hqq
  · rcases List.mem_append.mp hb with hb | hb
    · have : (st.attempts.map (settledS now)).filter (fun a => a.ended = none) = [] :=
        List.length_eq_zero_iff.mp hzero
      rw [List.filter_eq_nil_iff] at this
      exact absurd (by simpa using hbo) (this b hb)
    · rw [List.mem_singleton] at hb
      subst hb
      cases src with
      | queued q0 =>
        cases Option.some.inj hbq
        obtain ⟨e0, he0, hei0, hmatch0⟩ := hp.2
        have := eq_of_key (·.id) (nodup_of_asc hqasc) he he0 (hei.trans hei0.symm)
        exact this ▸ hmatch0
      | ranked => cases hbq

/-! ## The attempt moves -/

theorem wf_update {st : State} {n : Nat} {a : Attempt} {f : Attempt → Attempt} {q : List QEntry}
    (hw : StateWF st) (ha : a ∈ st.attempts) (hn : a.n = n) (hfn : ∀ b, (f b).n = b.n)
    (hnode : AttemptNodeWF (f a)) (hrel : AttemptRelS (f a))
    (hopen : ∀ b, (f b).ended = none → b.ended = none) (hq : (f a).queued = a.queued)
    (ht : (f a).target = a.target) (hsub : List.Sublist q st.queue) :
    StateWF
      { st with
        attempts := atS n f st.attempts, queue := q } := by
  obtain
    ⟨⟨hnodes, hn1, hn2, hq1, hq2, hqn, hrk⟩, hasc, hlt, hop, hrels, hqasc, hqlt, hqnod, hqd,
      hmatch⟩ :=
    hw
  have hnod := nodup_of_asc hasc
  have hmem : ∀ b ∈ atS n f st.attempts, (b ∈ st.attempts ∧ b.n ≠ n) ∨ b = f a := fun b hb =>
    atS_mem hnod ha hn hb
  refine
    ⟨⟨(fun b hb => ?_), hn1, hn2, hq1, hq2, (fun e he => hqn e (hsub.subset he)), hrk⟩, ?_,
      (fun b hb => ?_), ?_, (fun b hb => ?_), asc_sub (hsub.map _) hqasc,
      (fun e he => hqlt e (hsub.subset he)), hqnod.sublist (hsub.map _), (fun b hb => ?_),
      (fun b hb hbo qq hbq e he hei => ?_)⟩
  · rcases hmem b hb with ⟨hb, _⟩ | rfl
    · exact hnodes b hb
    · exact hnode
  · show Ascending ((atS n f st.attempts).map (·.n))
    rw [atS_n hfn]
    exact hasc
  · rcases hmem b hb with ⟨hb, _⟩ | rfl
    · exact hlt b hb
    · rw [hfn]
      exact hlt a ha
  · exact Nat.le_trans (openCount_atS_le fun b => hopen b) hop
  · rcases hmem b hb with ⟨hb, _⟩ | rfl
    · exact hrels b hb
    · exact hrel
  · rcases hmem b hb with ⟨hb, _⟩ | rfl
    · exact hqd b hb
    · intro qq hqq
      rw [hq] at hqq
      exact hqd a ha qq hqq
  · rcases hmem b hb with ⟨hb, _⟩ | rfl
    · exact hmatch b hb hbo qq hbq e (hsub.subset he) hei
    · rw [ht]
      rw [hq] at hbq
      exact hmatch a ha (hopen a hbo) qq hbq e (hsub.subset he) hei

theorem close_end {cl : Closing} (hcf : ClosingForms cl) {a : Attempt} {now : Nat}
    (hrel : AttemptRelS a) (hnode : AttemptNodeWF a) (hs : a.started ≤ now) (hl : now < a.lease)
    (hM : now ≤ 253402300799) :
    EndNodeWF (endS cl now (chargeS a now)) ∧
      EndTimesS a (endS cl now (chargeS a now)) ∧ EndFieldsS (endS cl now (chargeS a now)) := by
  have hch : chargeS a now ≤ a.reserved := by
    unfold chargeS
    have := hrel.1
    omega
  have h1440 : a.reserved ≤ 1440 := hnode.2.2.2.2.2.2.2.1
  have times : EndTimesS a (endS cl now (chargeS a now)) := by
    cases cl <;> exact ⟨⟨(fun h => by cases h), (fun _ => ⟨hs, hl⟩)⟩, (fun h => by cases h), hch⟩
  cases cl with
  | admitted t
    r =>
    refine
      ⟨⟨(fun r' hr' => ?_), hM,
          (by
            simp only [endS]; omega),
          (fun s hs => by cases hs)⟩,
        times, (by simp [endS, EndFieldsS, JudgedS, ReasonedS])⟩
    cases Option.some.inj hr'
    exact hcf
  | drafted t
    r =>
    refine
      ⟨⟨(fun r' hr' => ?_), hM,
          (by
            simp only [endS]; omega),
          (fun s hs => by cases hs)⟩,
        times, (by simp [endS, EndFieldsS, JudgedS, ReasonedS])⟩
    cases Option.some.inj hr'
    exact hcf
  | refused t r
    why =>
    refine
      ⟨⟨(fun r' hr' => ?_), hM,
          (by
            simp only [endS]; omega),
          (fun s hs' => ?_)⟩,
        times, (by simp [endS, EndFieldsS, JudgedS, ReasonedS])⟩
    · cases Option.some.inj hr'
      exact hcf.1
    · cases Option.some.inj hs'
      exact hcf.2
  | declined
    why =>
    refine
      ⟨⟨(fun r' hr' => by cases hr'), hM,
          (by
            simp only [endS]; omega),
          (fun s hs' => ?_)⟩,
        times, (by simp [endS, EndFieldsS, JudgedS, ReasonedS])⟩
    cases Option.some.inj hs'
    exact hcf
  | abandoned
    why =>
    refine
      ⟨⟨(fun r' hr' => by cases hr'), hM,
          (by
            simp only [endS]; omega),
          (fun s hs' => ?_)⟩,
        times, (by simp [endS, EndFieldsS, JudgedS, ReasonedS])⟩
    cases Option.some.inj hs'
    exact hcf

/-- I4: a committed step from an S4-valid state, at a B6 clock, with its payload in S4's forms,
leaves an S4-valid state. -/
theorem stays_valid (c : Config) (st : State) (now : Nat) (m : Move) (st' : State) (hw : StateWF st)
    (hc : ClockS st now) (hm : MoveForms m) (h : step c st now m = .ok st') : StateWF st' := by
  cases m with
  | enqueue t =>
    obtain ⟨hnq, hlt, rfl⟩ := inv_enqueue h
    exact wf_enqueue hw hc hm hnq hlt
  | dequeue t =>
    rw [inv_dequeue h]
    exact wf_sub hw List.filter_sublist
  | rank d =>
    rw [inv_rank h]
    exact wf_rank hw hm
  | start p base ins =>
    obtain ⟨hnext, hl, r, hb, hp, rfl⟩ := inv_start h
    exact wf_start hw hc hm hnext hl hb hp
  | input n i =>
    obtain ⟨a, hf, hlen, hname, rfl⟩ := inv_input h
    obtain ⟨hfa, _, _⟩ := fence_live hf
    have ha := firstN_mem hfa
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hw.1.1 a ha.1
    obtain ⟨r1, r2, r3, r4, r5, _, r7, r8, r9, r10⟩ := hw.2.2.2.2.1 a ha.1
    refine
      wf_update hw ha.1 ha.2 (fun _ => rfl)
        ⟨h1, h2, (fun x hx => ?_), h4, h5, h6, h7, h8, h9, h10, h11⟩
        ⟨r1, r2, r3, r4, r5,
          (by
            simp only [List.length_append, List.length_singleton]; omega),
          r7, r8,
          (by
            rw [List.map_append]; exact nodup_snoc r9 hname),
          r10⟩
        (fun _ hb => hb) rfl rfl (List.Sublist.refl _)
    rcases List.mem_append.mp hx with hx | hx
    · exact h3 x hx
    · rw [List.mem_singleton] at hx
      exact hx ▸ hm
  | stop n k d tip =>
    obtain ⟨a, hf, hlen, rfl⟩ := inv_stop h
    obtain ⟨hfa, _, _⟩ := fence_live hf
    have ha := firstN_mem hfa
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hw.1.1 a ha.1
    obtain ⟨r1, r2, r3, r4, r5, r6, r7, _, r9, r10⟩ := hw.2.2.2.2.1 a ha.1
    refine
      wf_update hw ha.1 ha.2 (fun _ => rfl)
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, (fun x hx => ?_), h11⟩
        ⟨r1, r2, r3, r4, r5, r6, r7,
          (by
            simp only [List.length_append, List.length_singleton]; omega),
          r9, r10⟩
        (fun _ hb => hb) rfl rfl (List.Sublist.refl _)
    rcases List.mem_append.mp hx with hx | hx
    · exact h10 x hx
    · rw [List.mem_singleton] at hx
      subst hx
      exact ⟨hc.2, hm⟩
  | attach n fs =>
    obtain ⟨a, hf, hlen, hfresh, rfl⟩ := inv_attach h
    obtain ⟨hfa, _⟩ := fence_attach hf
    have ha := firstN_mem hfa
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hw.1.1 a ha.1
    obtain ⟨r1, r2, r3, r4, r5, r6, _, r8, r9, r10⟩ := hw.2.2.2.2.1 a ha.1
    refine
      wf_update hw ha.1 ha.2 (fun _ => rfl)
        ⟨h1, (fun x hx => ?_), h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
        ⟨r1, r2, r3, r4, r5, r6,
          (by
            simp only [List.length_append]; omega),
          r8, r9,
          (by
            rw [List.map_append]; exact nodup_fresh r10 hfresh)⟩
        (fun _ hb => hb) rfl rfl (List.Sublist.refl _)
    rcases List.mem_append.mp hx with hx | hx
    · exact h2 x hx
    · exact hm x hx
  | close n cl fs =>
    obtain ⟨a, hf, hlen, hfresh, rfl⟩ := inv_close h
    obtain ⟨hfa, hopen, hlive⟩ := fence_live hf
    have ha := firstN_mem hfa
    have hnode := hw.1.1 a ha.1
    have hrel := hw.2.2.2.2.1 a ha.1
    obtain ⟨en, et, ef⟩ := close_end hm.1 hrel hnode (hc.1 a ha.1) hlive hc.2
    obtain ⟨_, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := hnode
    obtain ⟨r1, _, r3, r4, _, r6, _, r8, r9, r10⟩ := hrel
    refine
      wf_update hw ha.1 ha.2 (fun _ => rfl)
        ⟨(fun e he => ?_), (fun x hx => ?_), h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
        ⟨r1, (fun e he => ?_), r3, r4, (fun e he => ?_), r6,
          (by
            simp only [List.length_append]; omega),
          r8, r9,
          (by
            rw [List.map_append]; exact nodup_fresh r10 hfresh)⟩
        (fun _ hb => by cases hb) rfl rfl ?_
    · cases Option.some.inj he
      exact en
    · rcases List.mem_append.mp hx with hx | hx
      · exact h2 x hx
      · exact hm.2 x hx
    · cases Option.some.inj he
      exact et
    · cases Option.some.inj he
      exact ef
    · unfold afterEndS
      split
      · split
        · exact List.filter_sublist
        · exact List.Sublist.refl _
      · exact List.Sublist.refl _

end FvdepAudit.Grow.Move.Proof

import FvdepAudit.Grow.Move.Proof.Step

/-! A9's invariants over a committed step (I1 `one_open`, I2 `ids_ascend`, I3 `ended_kept`) + B5's
budget statements (`start_cap`, `settle_nonincrease`), with the step's inversions + the list
lemmas they share with I4 (`FvdepAudit.Grow.Move.Proof.Valid`). -/

namespace FvdepAudit.Grow.Move.Proof

open FvdepCore.Grow FvdepAudit.Grow.Text.Spec FvdepAudit.Grow.State.Spec FvdepAudit.Grow.Budget.Spec
  FvdepAudit.Grow.Move.Spec

/-! ## Lists -/

theorem asc_iff : ∀ (l : List Nat), Ascending l ↔ l.Pairwise (· < ·)
  | [] => by simp [Ascending]
  | [a] => by simp [Ascending]
  | a :: b :: rest => by
    have ih := asc_iff (b :: rest)
    show (a < b ∧ Ascending (b :: rest)) ↔ List.Pairwise (· < ·) (a :: b :: rest)
    constructor
    · rintro ⟨hab, hp⟩
      have hp' := ih.mp hp
      refine List.Pairwise.cons (fun x hx => ?_) hp'
      rcases List.mem_cons.mp hx with hx | hx
      · exact hx ▸ hab
      · exact Nat.lt_trans hab ((List.pairwise_cons.mp hp').1 x hx)
    · intro hp
      have h := List.pairwise_cons.mp hp
      exact ⟨h.1 b (List.mem_cons.mpr (Or.inl rfl)), ih.mpr h.2⟩

theorem asc_sub {l l' : List Nat} (hs : List.Sublist l l') (h : Ascending l') : Ascending l :=
  (asc_iff l).mpr (((asc_iff l').mp h).sublist hs)

theorem nodup_of_asc {l : List Nat} (h : Ascending l) : l.Nodup :=
  ((asc_iff l).mp h).imp fun hab => Nat.ne_of_lt hab

theorem asc_snoc {l : List Nat} {x : Nat} (h : Ascending l) (hx : ∀ y ∈ l, y < x) :
    Ascending (l ++ [x]) := by
  rw [asc_iff] at h ⊢
  rw [List.pairwise_append]
  exact
    ⟨h, List.pairwise_singleton _ _, fun y hy z hz => by
      rw [List.mem_singleton] at hz
      exact hz ▸ hx y hy⟩

theorem eq_of_n {as : List Attempt} (h : (as.map (·.n)).Nodup) {a b : Attempt} (ha : a ∈ as)
    (hb : b ∈ as) (he : a.n = b.n) : a = b := by
  induction as with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.mem_cons] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · rw [ha, hb]
    · have hx : x.n ∈ xs.map (·.n) := by
        rw [← ha, he]
        exact List.mem_map.mpr ⟨b, hb, rfl⟩
      exact absurd hx h.1
    · have hx : x.n ∈ xs.map (·.n) := by
        rw [← hb, ← he]
        exact List.mem_map.mpr ⟨a, ha, rfl⟩
      exact absurd hx h.1
    · exact ih h.2 ha hb

theorem atS_mem {as : List Attempt} {n : Nat} {f : Attempt → Attempt} {a : Attempt}
    (hnod : (as.map (·.n)).Nodup) (ha : a ∈ as) (hn : a.n = n) {b : Attempt} (hb : b ∈ atS n f as) :
    (b ∈ as ∧ b.n ≠ n) ∨ b = f a := by
  unfold atS at hb
  obtain ⟨b0, hb0, hbe⟩ := List.mem_map.mp hb
  by_cases h : b0.n = n
  · right
    simp only [h, ↓reduceIte] at hbe
    rw [← hbe, eq_of_n hnod hb0 ha (h.trans hn.symm)]
  · left
    simp only [h, ↓reduceIte] at hbe
    exact hbe ▸ ⟨hb0, h⟩

theorem atS_n {n : Nat} {f : Attempt → Attempt} (hf : ∀ b, (f b).n = b.n) (as : List Attempt) :
    (atS n f as).map (·.n) = as.map (·.n) := by
  unfold atS
  rw [List.map_map]
  refine List.map_congr_left fun b _ => ?_
  by_cases h : b.n = n <;> simp [h, hf]

theorem atS_get {n : Nat} {f : Attempt → Attempt} {as : List Attempt} {i : Nat} {a : Attempt}
    (h : as[i]? = some a) : (atS n f as)[i]? = some (if a.n = n then f a else a) := by
  unfold atS
  rw [List.getElem?_map, h]
  rfl

theorem openCount_map_le {as : List Attempt} {g : Attempt → Attempt}
    (hg : ∀ b ∈ as, (g b).ended = none → b.ended = none) : openCount (as.map g) ≤ openCount as := by
  unfold openCount
  rw [List.filter_map, List.length_map, ← List.countP_eq_length_filter, ←
    List.countP_eq_length_filter]
  exact List.countP_mono_left fun b hb hp => by simpa using hg b hb (by simpa using hp)

theorem openCount_atS_le {as : List Attempt} {n : Nat} {f : Attempt → Attempt}
    (hf : ∀ b, (f b).ended = none → b.ended = none) : openCount (atS n f as) ≤ openCount as := by
  unfold atS
  refine openCount_map_le fun b _ hb => ?_
  by_cases h : b.n = n
  · simp only [h, ↓reduceIte] at hb
    exact hf b hb
  · simpa [h] using hb

theorem openCount_append (l l' : List Attempt) :
    openCount (l ++ l') = openCount l + openCount l' := by simp [openCount, List.filter_append]

/-- A3: after `start`'s checks, the settled attempts hold no open one. -/
theorem settled_closed {now : Nat} {as : List Attempt}
    (h : (as.filter fun a => a.ended = none ∧ now < a.lease) = []) :
    openCount (as.map (settledS now)) = 0 := by
  unfold openCount
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro b hb hbo
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
  rw [List.filter_eq_nil_iff] at h
  have h0 := h b0 hb0
  unfold settledS at hbo
  by_cases hs : b0.ended = none ∧ b0.lease ≤ now
  · simp [hs] at hbo
  · simp only [hs, ↓reduceIte, decide_eq_true_eq] at hbo
    have : now < b0.lease := by
      apply Classical.byContradiction
      intro hl
      exact hs ⟨hbo, by omega⟩
    exact h0 (by simp [hbo, this])

theorem settled_n (now : Nat) (a : Attempt) : (settledS now a).n = a.n := by
  unfold settledS
  split <;> rfl

theorem settled_started (now : Nat) (a : Attempt) : (settledS now a).started = a.started := by
  unfold settledS
  split <;> rfl

/-! ## Inversions of a committed step -/

theorem fence_live {as : List Attempt} {n now : Nat} {a : Attempt}
    (h : fence false as n now = .ok a) : FirstN as n a ∧ a.ended = none ∧ now < a.lease := by
  have hs := (fence_iff false as n now (.ok a)).mp h
  cases hs with
  | live hf he hl => exact ⟨hf, he, hl⟩
  | attached _ _ _ ha => cases ha

theorem fence_attach {as : List Attempt} {n now : Nat} {a : Attempt}
    (h : fence true as n now = .ok a) :
    FirstN as n a ∧
      (a.ended = none ∧ now < a.lease ∨ ∃ e, a.ended = some e ∧ e.result ≠ .superseded) := by
  have hs := (fence_iff true as n now (.ok a)).mp h
  cases hs with
  | live hf he hl => exact ⟨hf, Or.inl ⟨he, hl⟩⟩
  | attached hf he hr => exact ⟨hf, Or.inr ⟨_, he, hr⟩⟩

theorem inv_enqueue {c : Config} {st : State} {now : Nat} {t : String} {st' : State}
    (h : step c st now (.enqueue t) = .ok st') :
    (¬∃ e ∈ st.queue, e.target = t) ∧
      st.qnext < 2147483648 ∧
      st' =
        { st with
          queue := st.queue ++ [{ added := now, id := st.qnext, target := t }]
          qnext := st.qnext + 1 } := by
  rw [step_eq] at h
  unfold stepS at h
  by_cases h1 : ∃ e ∈ st.queue, e.target = t
  · simp [h1] at h
  · by_cases h2 : 2147483648 ≤ st.qnext
    · simp [h1, h2] at h
    · simp only [h1, h2, ↓reduceIte, Except.ok.injEq] at h
      exact ⟨h1, by omega, h.symm⟩

theorem inv_dequeue {c : Config} {st : State} {now : Nat} {t : String} {st' : State}
    (h : step c st now (.dequeue t) = .ok st') :
    st' = { st with queue := st.queue.filter fun e => e.target ≠ t } := by
  rw [step_eq] at h
  unfold stepS at h
  by_cases h1 : ∃ e ∈ st.queue, e.target = t
  · simp only [h1, ↓reduceIte, Except.ok.injEq] at h
    exact h.symm
  · simp [h1] at h

theorem inv_rank {c : Config} {st : State} {now : Nat} {d : String} {st' : State}
    (h : step c st now (.rank d) = .ok st') : st' = { st with ranking := some d } := by
  rw [step_eq] at h
  unfold stepS at h
  exact (Except.ok.inj h).symm

theorem inv_start {c : Config} {st : State} {now : Nat} {p : Pick} {base : FvdepCore.Ids.Commit}
    {ins : List Input} {st' : State} (h : step c st now (.start p base ins) = .ok st') :
    st.next < 2147483648 ∧
      (st.attempts.filter fun a => a.ended = none ∧ now < a.lease) = [] ∧
      ∃ r,
        budgetS c st.attempts now = .ok r ∧
          PickS st p ∧
          st' =
            { st with
              attempts := st.attempts.map (settledS now) ++ [openedS st now r p base ins]
              next := st.next + 1 } := by
  rw [step_eq] at h
  unfold stepS at h
  by_cases h1 : 2147483648 ≤ st.next
  · simp [h1] at h
  · simp only [h1, ↓reduceIte] at h
    split at h
    · simp at h
    · rename_i heq
      split at h
      · simp at h
      · rename_i r hb
        by_cases hp : PickS st p
        · simp only [hp, ↓reduceIte, Except.ok.injEq] at h
          exact ⟨by omega, List.head?_eq_none_iff.mp heq, r, hb, hp, h.symm⟩
        · simp [hp] at h

theorem inv_input {c : Config} {st : State} {now n : Nat} {i : Input} {st' : State}
    (h : step c st now (.input n i) = .ok st') :
    ∃ a,
      fence false st.attempts n now = .ok a ∧
        a.inputs.length < 16 ∧
        inputNameS i ∉ a.inputs.map inputNameS ∧
        st' =
          { st with
            attempts := atS n (fun b => { b with inputs := b.inputs ++ [i] }) st.attempts } := by
  rw [step_eq] at h
  unfold stepS at h
  cases hf : fence false st.attempts n now with
  | error s => simp [hf] at h
  | ok a =>
    simp only [hf] at h
    by_cases h1 : 16 ≤ a.inputs.length
    · simp [h1] at h
    · by_cases h2 : inputNameS i ∈ a.inputs.map inputNameS
      · simp [h1, h2] at h
      · simp only [h1, h2, ↓reduceIte, Except.ok.injEq] at h
        exact ⟨a, rfl, by omega, h2, h.symm⟩

theorem inv_stop {c : Config} {st : State} {now n : Nat} {k : StopKind} {d : String}
    {tip : FvdepCore.Ids.Commit} {st' : State} (h : step c st now (.stop n k d tip) = .ok st') :
    ∃ a,
      fence false st.attempts n now = .ok a ∧
        a.stops.length < 64 ∧
        st' =
          { st with
            attempts :=
              atS n
                (fun b =>
                  { b with
                    stops := b.stops ++ [{ time := now, detail := d, kind := k, tip := tip }] })
                st.attempts } := by
  rw [step_eq] at h
  unfold stepS at h
  cases hf : fence false st.attempts n now with
  | error s => simp [hf] at h
  | ok a =>
    simp only [hf] at h
    by_cases h1 : 64 ≤ a.stops.length
    · simp [h1] at h
    · simp only [h1, ↓reduceIte, Except.ok.injEq] at h
      exact ⟨a, rfl, by omega, h.symm⟩

theorem inv_close {c : Config} {st : State} {now n : Nat} {cl : Closing}
    {fs : List FvdepCore.Grow.Rec} {st' : State} (h : step c st now (.close n cl fs) = .ok st') :
    ∃ a,
      fence false st.attempts n now = .ok a ∧
        a.files.length + fs.length ≤ 64 ∧
        FreshS (a.files.map (·.name)) (fs.map (·.name)) ∧
        st' =
          { st with
            attempts :=
              atS n
                (fun b =>
                  { b with
                    ended := some (endS cl now (chargeS b now))
                    files := b.files ++ fs })
                st.attempts
            queue := afterEndS cl a st.queue } := by
  rw [step_eq] at h
  unfold stepS at h
  cases hf : fence false st.attempts n now with
  | error s => simp [hf] at h
  | ok a =>
    simp only [hf] at h
    by_cases h1 : 64 < a.files.length + fs.length
    · simp [h1] at h
    · by_cases h2 : FreshS (a.files.map (·.name)) (fs.map (·.name))
      · simp only [h1, h2, ↓reduceIte, not_true_eq_false, Except.ok.injEq] at h
        exact ⟨a, rfl, by omega, h2, h.symm⟩
      · simp [h1, h2] at h

theorem inv_attach {c : Config} {st : State} {now n : Nat} {fs : List FvdepCore.Grow.Rec}
    {st' : State} (h : step c st now (.attach n fs) = .ok st') :
    ∃ a,
      fence true st.attempts n now = .ok a ∧
        a.files.length + fs.length ≤ 64 ∧
        FreshS (a.files.map (·.name)) (fs.map (·.name)) ∧
        st' =
          { st with
            attempts := atS n (fun b => { b with files := b.files ++ fs }) st.attempts } := by
  rw [step_eq] at h
  unfold stepS at h
  cases hf : fence true st.attempts n now with
  | error s => simp [hf] at h
  | ok a =>
    simp only [hf] at h
    by_cases h1 : 64 < a.files.length + fs.length
    · simp [h1] at h
    · by_cases h2 : FreshS (a.files.map (·.name)) (fs.map (·.name))
      · simp only [h1, h2, ↓reduceIte, not_true_eq_false, Except.ok.injEq] at h
        exact ⟨a, rfl, by omega, h2, h.symm⟩
      · simp [h1, h2] at h

/-! ## I1, I2, I3 -/

/-- I1: a committed step keeps at most one open attempt. -/
theorem one_open (c : Config) (st : State) (now : Nat) (m : Move) (st' : State)
    (h1 : openCount st.attempts ≤ 1) (h : step c st now m = .ok st') :
    openCount st'.attempts ≤ 1 := by
  cases m with
  | enqueue t =>
    obtain ⟨_, _, rfl⟩ := inv_enqueue h; exact h1
  | dequeue t =>
    rw [inv_dequeue h]; exact h1
  | rank d =>
    rw [inv_rank h]; exact h1
  | start p base ins =>
    obtain ⟨_, hl, r, _, _, rfl⟩ := inv_start h
    simp only
    rw [openCount_append, settled_closed hl]
    simp [openCount, openedS]
  | input n i =>
    obtain ⟨_, _, _, _, rfl⟩ := inv_input h
    exact Nat.le_trans (openCount_atS_le fun _ hb => hb) h1
  | stop n k d tip =>
    obtain ⟨_, _, _, rfl⟩ := inv_stop h
    exact Nat.le_trans (openCount_atS_le fun _ hb => hb) h1
  | close n cl fs =>
    obtain ⟨_, _, _, _, rfl⟩ := inv_close h
    exact Nat.le_trans (openCount_atS_le fun _ hb => by cases hb) h1
  | attach n fs =>
    obtain ⟨_, _, _, _, rfl⟩ := inv_attach h
    exact Nat.le_trans (openCount_atS_le fun _ hb => hb) h1

/-- I2: a committed step keeps the numbers ascending + below `next`. -/
theorem ids_ascend (c : Config) (st : State) (now : Nat) (m : Move) (st' : State)
    (h1 : Ascending (st.attempts.map (·.n))) (h2 : ∀ a ∈ st.attempts, a.n < st.next)
    (h : step c st now m = .ok st') :
    Ascending (st'.attempts.map (·.n)) ∧ ∀ a ∈ st'.attempts, a.n < st'.next := by
  have upd :
    ∀ (n : Nat) (f : Attempt → Attempt),
      (∀ b, (f b).n = b.n) →
        Ascending ((atS n f st.attempts).map (·.n)) ∧ ∀ a ∈ atS n f st.attempts, a.n < st.next := by
    intro n f hf
    refine
      ⟨by
        rw [atS_n hf]; exact h1, fun a ha => ?_⟩
    unfold atS at ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    by_cases hbn : b.n = n
    · simp only [hbn, ↓reduceIte, hf]
      exact hbn ▸ h2 b hb
    · simp only [hbn, ↓reduceIte]
      exact h2 b hb
  cases m with
  | enqueue t =>
    obtain ⟨_, _, rfl⟩ := inv_enqueue h; exact ⟨h1, h2⟩
  | dequeue t =>
    rw [inv_dequeue h]; exact ⟨h1, h2⟩
  | rank d =>
    rw [inv_rank h]; exact ⟨h1, h2⟩
  | start p base ins =>
    obtain ⟨_, _, r, _, _, rfl⟩ := inv_start h
    have hm : (st.attempts.map (settledS now)).map (·.n) = st.attempts.map (·.n) := by
      rw [List.map_map]
      exact List.map_congr_left fun a _ => settled_n now a
    refine ⟨?_, fun a ha => ?_⟩
    · simp only [List.map_append, hm, List.map_cons, List.map_nil]
      exact
        asc_snoc h1 fun y hy => by
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
          exact h2 b hb
    · rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
        rw [settled_n]
        exact Nat.lt_succ_of_lt (h2 b hb)
      · rw [List.mem_singleton] at ha
        rw [ha]
        exact Nat.lt_succ_self _
  | input n i =>
    obtain ⟨_, _, _, _, rfl⟩ := inv_input h
    exact upd n _ fun _ => rfl
  | stop n k d tip =>
    obtain ⟨_, _, _, rfl⟩ := inv_stop h
    exact upd n _ fun _ => rfl
  | close n cl fs =>
    obtain ⟨_, _, _, _, rfl⟩ := inv_close h
    exact upd n _ fun _ => rfl
  | attach n fs =>
    obtain ⟨_, _, _, _, rfl⟩ := inv_attach h
    exact upd n _ fun _ => rfl

/-- I3: under unique numbers, an ended attempt's entry keeps its place + value through a committed
step, except `attach` to that attempt, ended other than `superseded`, adding files to it. -/
theorem ended_kept (c : Config) (st : State) (now : Nat) (m : Move) (st' : State)
    (hnod : (st.attempts.map (·.n)).Nodup) (h : step c st now m = .ok st') (i : Nat) (a : Attempt)
    (e : End) (hi : st.attempts[i]? = some a) (he : a.ended = some e) :
    st'.attempts[i]? = some a ∨
      ∃ (n : Nat) (fs : List FvdepCore.Grow.Rec),
        m = .attach n fs ∧
          n = a.n ∧
          e.result ≠ .superseded ∧ st'.attempts[i]? = some { a with files := a.files ++ fs } := by
  have ha : a ∈ st.attempts := List.mem_of_getElem? hi
  have other :
    ∀ (n : Nat) (a0 : Attempt) (f : Attempt → Attempt),
      FirstN st.attempts n a0 → a0.ended = none → (atS n f st.attempts)[i]? = some a := by
    intro n a0 f hf hopen
    rw [atS_get hi]
    have hne : a.n ≠ n := by
      intro hn
      have := eq_of_n hnod ha (firstN_mem hf).1 (hn.trans (firstN_mem hf).2.symm)
      rw [this, hopen] at he
      cases he
    simp [hne]
  cases m with
  | enqueue t =>
    obtain ⟨_, _, rfl⟩ := inv_enqueue h; exact Or.inl hi
  | dequeue t =>
    rw [inv_dequeue h]; exact Or.inl hi
  | rank d =>
    rw [inv_rank h]; exact Or.inl hi
  | start p base ins =>
    obtain ⟨_, _, r, _, _, rfl⟩ := inv_start h
    left
    simp only
    rw [List.getElem?_append_left
        (by
          rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp hi).1),
      List.getElem?_map, hi]
    simp [settledS, he]
  | input n i =>
    obtain ⟨a0, hf, _, _, rfl⟩ := inv_input h
    have hl := fence_live hf
    exact Or.inl (other n a0 _ hl.1 hl.2.1)
  | stop n k d tip =>
    obtain ⟨a0, hf, _, rfl⟩ := inv_stop h
    have hl := fence_live hf
    exact Or.inl (other n a0 _ hl.1 hl.2.1)
  | close n cl fs =>
    obtain ⟨a0, hf, _, _, rfl⟩ := inv_close h
    have hl := fence_live hf
    exact Or.inl (other n a0 _ hl.1 hl.2.1)
  | attach n fs =>
    obtain ⟨a0, hf, _, _, rfl⟩ := inv_attach h
    simp only
    rw [atS_get hi]
    by_cases hn : a.n = n
    · have h0 : a = a0 :=
        eq_of_n hnod ha (firstN_mem (fence_attach hf).1).1
          (hn.trans (firstN_mem (fence_attach hf).1).2.symm)
      subst h0
      rcases (fence_attach hf).2 with ⟨hopen, _⟩ | ⟨e', he', hr⟩
      · rw [hopen] at he
        cases he
      · rw [he'] at he
        cases he
        exact Or.inr ⟨n, fs, rfl, hn.symm, hr, by simp [hn]⟩
    · exact Or.inl (by simp [hn])

/-! ## B5 -/

/-- B1's cost of an attempt (its charge once ended, else its reservation). -/
def costS (a : Attempt) : Nat := (a.ended.map (·.charged)).getD a.reserved

theorem usedS_nil (d : Nat) : usedS d [] = 0 := rfl

theorem usedS_cons (d : Nat) (a : Attempt) (as : List Attempt) :
    usedS d (a :: as) = (if a.started / 86400 = d then costS a else 0) + usedS d as := by
  by_cases h : a.started / 86400 = d <;> simp [usedS, h, costS]

theorem usedS_append (d : Nat) (l l' : List Attempt) :
    usedS d (l ++ l') = usedS d l + usedS d l' := by
  simp [usedS, List.filter_append, List.map_append, List.sum_append]

theorem usedS_map_le {d : Nat} {g : Attempt → Attempt} :
    ∀ {as : List Attempt},
      (∀ b ∈ as, (g b).started = b.started ∧ costS (g b) ≤ costS b) →
        usedS d (as.map g) ≤ usedS d as
  | [], _ => Nat.le_refl _
  | b :: bs, hg => by
    rw [List.map_cons, usedS_cons, usedS_cons, (hg b (List.mem_cons.mpr (Or.inl rfl))).1]
    have h1 := (hg b (List.mem_cons.mpr (Or.inl rfl))).2
    have h2 : usedS d (bs.map g) ≤ usedS d bs :=
      usedS_map_le fun x hx => hg x (List.mem_cons.mpr (Or.inr hx))
    split <;> omega

theorem usedS_map_eq {d : Nat} {g : Attempt → Attempt} :
    ∀ {as : List Attempt},
      (∀ b ∈ as, (g b).started = b.started ∧ costS (g b) = costS b) →
        usedS d (as.map g) = usedS d as
  | [], _ => rfl
  | b :: bs, hg => by
    rw [List.map_cons, usedS_cons, usedS_cons, (hg b (List.mem_cons.mpr (Or.inl rfl))).1,
      (hg b (List.mem_cons.mpr (Or.inl rfl))).2,
      usedS_map_eq fun x hx => hg x (List.mem_cons.mpr (Or.inr hx))]

theorem settled_cost (now : Nat) (a : Attempt) : costS (settledS now a) = costS a := by
  unfold settledS costS
  by_cases h : a.ended = none ∧ a.lease ≤ now
  · simp [h, superS]
  · simp [h]

theorem used_settled (d now : Nat) (as : List Attempt) :
    usedS d (as.map (settledS now)) = usedS d as :=
  usedS_map_eq fun b _ => ⟨settled_started now b, settled_cost now b⟩

theorem budget_ok {c : Config} {as : List Attempt} {now r : Nat} (h : budgetS c as now = .ok r) :
    r = reservedS c now ∧ usedS (now / 86400) as + reservedS c now ≤ c.daily := by
  unfold budgetS at h
  by_cases h0 : reservedS c now = 0
  · simp [h0] at h
  · by_cases h1 : usedS (now / 86400) as + reservedS c now ≤ c.daily
    · simp only [h0, h1, ↓reduceIte, Except.ok.injEq] at h
      exact ⟨h.symm, h1⟩
    · simp [h0, h1] at h

/-- B5 `startCap`: a committed start's day holds used + the new reservation within
`daily_minutes`. -/
theorem start_cap (c : Config) (st : State) (now : Nat) (p : Pick) (base : FvdepCore.Ids.Commit)
    (ins : List Input) (st' : State) (h : step c st now (.start p base ins) = .ok st') :
    usedS (now / 86400) st'.attempts ≤ c.daily := by
  obtain ⟨_, _, r, hb, _, rfl⟩ := inv_start h
  obtain ⟨hr, hle⟩ := budget_ok hb
  simp only
  rw [usedS_append, used_settled, usedS_cons, usedS_nil]
  simp only [openedS, ↓reduceIte, costS, Option.map_none, Option.getD_none]
  omega

/-- B5 `settleNonincrease`: under S4, a committed step adds to no day's used, except a start to
its own day. -/
theorem settle_nonincrease (c : Config) (st : State) (now : Nat) (m : Move) (st' : State)
    (hw : StateWF st) (h : step c st now m = .ok st') (d : Nat)
    (hd :
      ∀ (p : Pick) (base : FvdepCore.Ids.Commit) (ins : List Input),
        m = .start p base ins → d ≠ now / 86400) :
    usedS d st'.attempts ≤ usedS d st.attempts := by
  have same :
    ∀ (n : Nat) (f : Attempt → Attempt),
      (∀ b, (f b).started = b.started) →
        (∀ b, (f b).ended = b.ended) →
        (∀ b, (f b).reserved = b.reserved) →
        usedS d (atS n f st.attempts) ≤ usedS d st.attempts := by
    intro n f hs he hr
    unfold atS
    refine usedS_map_le fun b _ => ?_
    by_cases hb : b.n = n
    · simp only [hb, ↓reduceIte]
      exact ⟨hs b, by simp only [costS, he, hr, Nat.le_refl]⟩
    · simp [hb]
  cases m with
  | enqueue t =>
    obtain ⟨_, _, rfl⟩ := inv_enqueue h; exact Nat.le_refl _
  | dequeue t =>
    rw [inv_dequeue h]; exact Nat.le_refl _
  | rank d =>
    rw [inv_rank h]; exact Nat.le_refl _
  | start p base ins =>
    obtain ⟨_, _, r, _, _, rfl⟩ := inv_start h
    have hne := hd p base ins rfl
    simp only
    rw [usedS_append, used_settled, usedS_cons, usedS_nil]
    simp only [openedS]
    have : ¬now / 86400 = d := fun h' => hne h'.symm
    simp [this]
  | input n i =>
    obtain ⟨_, _, _, _, rfl⟩ := inv_input h
    exact same n _ (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  | stop n k dd tip =>
    obtain ⟨_, _, _, rfl⟩ := inv_stop h
    exact same n _ (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  | attach n fs =>
    obtain ⟨_, _, _, _, rfl⟩ := inv_attach h
    exact same n _ (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  | close n cl fs =>
    obtain ⟨a, hf, _, _, rfl⟩ := inv_close h
    obtain ⟨hfa, hopen, hlive⟩ := fence_live hf
    have hnod := nodup_of_asc hw.2.1
    have hrel := hw.2.2.2.2.1 a (firstN_mem hfa).1
    have hcl := hw.2.2.2.2.1
    simp only
    unfold atS
    refine usedS_map_le fun b hb => ?_
    by_cases hbn : b.n = n
    · have hba := eq_of_n hnod hb (firstN_mem hfa).1 (hbn.trans (firstN_mem hfa).2.symm)
      subst hba
      simp only [hbn, ↓reduceIte]
      refine ⟨by trivial, ?_⟩
      simp only [costS, hopen, Option.map_some, Option.getD_some, Option.map_none, Option.getD_none]
      have hlease := hrel.1
      cases cl <;> simp only [endS, chargeS] <;> omega
    · simp [hbn]

end FvdepAudit.Grow.Move.Proof

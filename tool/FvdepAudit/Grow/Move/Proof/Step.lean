import FvdepAudit.Grow.Budget.Proof
import FvdepAudit.Grow.Move.Spec
import FvdepAudit.Grow.State.Proof.Rel
import FvdepAudit.Grow.Text.Proof

/-! A4's fence + A2's commit step: the code = `FvdepAudit.Grow.Move.Spec` (`fence_iff`,
`step_eq`), with the helpers' readings (`pickOk_iff`, `freshNames_iff`, `settle_eq`). -/

namespace FvdepAudit.Grow.Move.Proof

open FvdepCore.Grow FvdepAudit.Grow.Text.Spec FvdepAudit.Grow.State.Spec FvdepAudit.Grow.Budget.Spec
  FvdepAudit.Grow.Move.Spec

theorem find_iff (as : List Attempt) (n : Nat) (a : Attempt) :
    as.find? (·.n == n) = some a ↔ FirstN as n a := by
  rw [List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨h1, pre, post, h2, h3⟩
    exact ⟨pre, post, h2, by simpa using h1, fun b hb => by simpa using h3 b hb⟩
  · rintro ⟨pre, post, h2, h1, h3⟩
    exact ⟨by simpa using h1, pre, post, h2, fun b hb => by simpa using h3 b hb⟩

theorem find_none (as : List Attempt) (n : Nat) :
    as.find? (·.n == n) = none ↔ ∀ a ∈ as, a.n ≠ n := by simp [List.find?_eq_none]

theorem firstN_mem {as : List Attempt} {n : Nat} {a : Attempt} (h : FirstN as n a) :
    a ∈ as ∧ a.n = n := by
  obtain ⟨pre, post, h1, h2, _⟩ := h
  exact ⟨by simp [h1], h2⟩

theorem firstN_unique {as : List Attempt} {n : Nat} {a b : Attempt} (ha : FirstN as n a)
    (hb : FirstN as n b) : a = b := by
  have h1 := (find_iff as n a).mpr ha
  rw [(find_iff as n b).mpr hb] at h1
  exact (Option.some.inj h1).symm

theorem fence_spec (attach : Bool) (as : List Attempt) (n now : Nat) :
    FenceS attach as n now (fence attach as n now) := by
  cases hf : as.find? (·.n == n) with
  | none =>
    have h : fence attach as n now = .error .unknown := by simp [fence, hf]
    rw [h]
    exact .unknown ((find_none as n).mp hf)
  | some a =>
    have hfa := (find_iff as n a).mp hf
    cases he : a.ended with
    | none =>
      by_cases hl : now < a.lease
      · have h : fence attach as n now = .ok a := by simp [fence, hf, he, hl]
        rw [h]
        exact .live hfa he hl
      · have h : fence attach as n now = .error (.expired a.lease) := by simp [fence, hf, he, hl]
        rw [h]
        exact .expired hfa he (by omega)
    | some e =>
      by_cases hs : e.result = .superseded
      · have h : fence attach as n now = .error .superseded := by simp [fence, hf, he, hs]
        rw [h]
        exact .superseded hfa he hs
      · cases hat : attach
        · have h : fence false as n now = .error (.ended e.result) := by simp [fence, hf, he, hs]
          rw [h]
          exact .ended hfa he hs rfl
        · have h : fence true as n now = .ok a := by simp [fence, hf, he, hs]
          rw [h]
          exact .attached hfa he hs rfl

theorem fence_unique {attach : Bool} {as : List Attempt} {n now : Nat}
    {r r' : Except FenceStop Attempt} (h : FenceS attach as n now r)
    (h' : FenceS attach as n now r') : r = r' := by
  cases h with
  | unknown hn =>
    cases h' with
    | unknown => rfl
    | live hf
    | expired hf
    | superseded hf
    | ended hf
    | attached hf => exact absurd (firstN_mem hf).2 (hn _ (firstN_mem hf).1)
  | live hf he hl =>
    cases h' with
    | unknown hn => exact absurd (firstN_mem hf).2 (hn _ (firstN_mem hf).1)
    | live hf' => rw [firstN_unique hf hf']
    | expired hf' _ hl' =>
      rw [firstN_unique hf hf'] at hl; omega
    | superseded hf' he'
    | ended hf' he'
    | attached hf' he' =>
      rw [firstN_unique hf hf', he'] at he; cases he
  | expired hf he hl =>
    cases h' with
    | unknown hn => exact absurd (firstN_mem hf).2 (hn _ (firstN_mem hf).1)
    | live hf' _ hl' =>
      rw [firstN_unique hf hf'] at hl; omega
    | expired hf' => rw [firstN_unique hf hf']
    | superseded hf' he'
    | ended hf' he'
    | attached hf' he' =>
      rw [firstN_unique hf hf', he'] at he; cases he
  | superseded hf he hs =>
    cases h' with
    | unknown hn => exact absurd (firstN_mem hf).2 (hn _ (firstN_mem hf).1)
    | live hf' he'
    | expired hf' he' =>
      rw [firstN_unique hf hf', he'] at he; cases he
    | superseded => rfl
    | ended hf' he' hs'
    | attached hf' he' hs' =>
      rw [firstN_unique hf hf', he'] at he
      cases he
      exact absurd hs hs'
  | ended hf he hs ha =>
    cases h' with
    | unknown hn => exact absurd (firstN_mem hf).2 (hn _ (firstN_mem hf).1)
    | live hf' he'
    | expired hf' he' =>
      rw [firstN_unique hf hf', he'] at he; cases he
    | superseded hf' he' hs' =>
      rw [firstN_unique hf hf', he'] at he
      cases he
      exact absurd hs' hs
    | ended hf' he' =>
      rw [firstN_unique hf hf', he'] at he
      cases he
      rfl
    | attached _ _ _ ha' =>
      rw [ha] at ha'; cases ha'
  | attached hf he hs ha =>
    cases h' with
    | unknown hn => exact absurd (firstN_mem hf).2 (hn _ (firstN_mem hf).1)
    | live hf' he'
    | expired hf' he' =>
      rw [firstN_unique hf hf', he'] at he; cases he
    | superseded hf' he' hs' =>
      rw [firstN_unique hf hf', he'] at he
      cases he
      exact absurd hs' hs
    | ended _ _ _ ha' =>
      rw [ha] at ha'; cases ha'
    | attached hf' => rw [firstN_unique hf hf']

/-- A4 + A8: the fence = `FenceS`. -/
theorem fence_iff (attach : Bool) (as : List Attempt) (n now : Nat) (r : Except FenceStop Attempt) :
    fence attach as n now = r ↔ FenceS attach as n now r := by
  constructor
  · intro h
    exact h ▸ fence_spec attach as n now
  · intro h
    exact fence_unique (fence_spec attach as n now) h

theorem freshNames_iff : ∀ (old names : List String), freshNames old names = true ↔ FreshS old names
  | old, [] => by simp [freshNames, FreshS]
  | old, x :: xs => by
    rw [freshNames, Bool.and_eq_true, freshNames_iff (x :: old) xs]
    have hc : (!old.contains x) = true ↔ x ∉ old := by
      cases h : old.contains x
      · simp only [Bool.not_false, true_iff]
        intro hm
        rw [List.contains_iff_mem.mpr hm] at h
        cases h
      · simp only [Bool.not_true, Bool.false_eq_true, false_iff, Classical.not_not]
        exact List.contains_iff_mem.mp h
    rw [hc]
    unfold FreshS
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine
        ⟨fun y hy hm => ?_,
          List.nodup_cons.mpr ⟨fun hx => h2 x hx (List.mem_cons.mpr (Or.inl rfl)), h3⟩⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h1 hm
      · exact h2 y hy (List.mem_cons.mpr (Or.inr hm))
    · rintro ⟨h1, h2⟩
      have h2' := List.nodup_cons.mp h2
      refine ⟨h1 x (List.mem_cons.mpr (Or.inl rfl)), ⟨fun y hy hm => ?_, h2'.2⟩⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact h2'.1 hy
      · exact h1 y (List.mem_cons.mpr (Or.inr hy)) hm

theorem fresh_one (old : List String) (x : String) : freshNames old [x] = true ↔ x ∉ old := by
  rw [freshNames_iff]
  simp [FreshS]

theorem name_eq : Input.name = inputNameS := by
  funext i
  cases i <;> rfl

theorem pickOk_iff (st : State) (p : Pick) : pickOk st p = true ↔ PickS st p := by
  obtain ⟨key, src⟩ := p
  cases src with
  | queued q =>
    simp only [pickOk, PickS, Bool.and_eq_true, FvdepAudit.Grow.Text.Proof.isPid_iff,
      List.any_eq_true, beq_iff_eq, FvdepAudit.Grow.State.Proof.entryMatches_iff]
  | ranked =>
    simp only [pickOk, PickS, Bool.and_eq_true, FvdepAudit.Grow.Text.Proof.isPid_iff,
      Option.isSome_iff_ne_none]

theorem settled_eq (now : Nat) (a : Attempt) :
    (if a.ended.isNone && decide (a.lease ≤ now) then { a with ended := some (superEnd a) }
      else a) =
      settledS now a := by
  unfold settledS
  by_cases h : a.ended = none ∧ a.lease ≤ now
  · simp only [h]
    rfl
  · have h' : (a.ended.isNone && decide (a.lease ≤ now)) = false := by
      cases he : a.ended <;> simp_all
    simp only [h', Bool.false_eq_true, ↓reduceIte, h]

theorem settle_eq (now : Nat) (as : List Attempt) : settle now as = as.map (settledS now) := by
  unfold settle
  exact List.map_congr_left fun a _ => settled_eq now a

theorem update_eq (n : Nat) (f : Attempt → Attempt) (as : List Attempt) :
    update n f as = atS n f as := by
  unfold update atS
  refine List.map_congr_left fun a _ => ?_
  by_cases h : a.n = n <;> simp [h]

theorem toEnd_eq (cl : Closing) (time charged : Nat) :
    cl.toEnd time charged = endS cl time charged := by cases cl <;> rfl

theorem dequeues_iff (cl : Closing) : cl.dequeues = true ↔ DequeuesS cl := by
  cases cl <;> simp [Closing.dequeues, DequeuesS]

theorem dequeued_eq (cl : Closing) (a : Attempt) (q : List QEntry) :
    dequeued cl a q = afterEndS cl a q := by
  unfold dequeued afterEndS
  cases ha : a.queued with
  | none => cases cl.dequeues <;> rfl
  | some id =>
    cases hd : cl.dequeues
    · have hn : ¬DequeuesS cl := fun h => by simp [(dequeues_iff cl).mpr h] at hd
      simp [hn]
    · have hy : DequeuesS cl := (dequeues_iff cl).mp hd
      simp only [hy, ↓reduceIte]
      exact List.filter_congr fun e _ => by by_cases h : e.id = id <;> simp [h]

theorem liveAt_eq (now : Nat) (as : List Attempt) :
    liveAt now as = (as.filter fun a => a.ended = none ∧ now < a.lease).head? := by
  rw [List.head?_filter]
  unfold liveAt
  congr 1
  funext a
  cases a.ended <;> simp

theorem opened_eq (st : State) (now r : Nat) (p : Pick) (base : FvdepCore.Ids.Commit)
    (ins : List Input) : opened st now r p base ins = openedS st now r p base ins := by
  obtain ⟨key, src⟩ := p
  cases src <;> rfl

/-- A2: the commit step = `stepS` (each check in the contract's order, then the state). -/
theorem step_eq (c : Config) (st : State) (now : Nat) (m : Move) :
    step c st now m = stepS c st now m := by
  cases m with
  | enqueue t =>
    simp only [step, stepS, need, bind, Except.bind, pure, Except.pure, maxNext]
    by_cases h1 : ∃ e ∈ st.queue, e.target = t
    · have h1' : st.queue.any (·.target == t) = true := by
        obtain ⟨e, he, het⟩ := h1
        exact List.any_eq_true.mpr ⟨e, he, by simp [het]⟩
      simp only [h1', Bool.not_true, Bool.false_eq_true, ↓reduceIte, h1]
    · have h1' : st.queue.any (·.target == t) = false := by
        cases h : st.queue.any (·.target == t)
        · rfl
        · obtain ⟨e, he, het⟩ := List.any_eq_true.mp h
          exact absurd ⟨e, he, by simpa using het⟩ h1
      simp only [h1', Bool.not_false, ↓reduceIte, h1]
      by_cases h2 : 2147483648 ≤ st.qnext
      · simp only [show ¬st.qnext < 2147483648 by omega, decide_false, Bool.false_eq_true,
          ↓reduceIte, h2]
      · simp only [show st.qnext < 2147483648 by omega, decide_true, ↓reduceIte, h2]
  | dequeue t =>
    simp only [step, stepS, need, bind, Except.bind, pure, Except.pure]
    by_cases h1 : ∃ e ∈ st.queue, e.target = t
    · have h1' : st.queue.any (·.target == t) = true := by
        obtain ⟨e, he, het⟩ := h1
        exact List.any_eq_true.mpr ⟨e, he, by simp [het]⟩
      simp only [h1', ↓reduceIte, h1]
      congr 2
    · have h1' : st.queue.any (·.target == t) = false := by
        cases h : st.queue.any (·.target == t)
        · rfl
        · obtain ⟨e, he, het⟩ := List.any_eq_true.mp h
          exact absurd ⟨e, he, by simpa using het⟩ h1
      simp only [h1', Bool.false_eq_true, ↓reduceIte, h1]
  | rank d => rfl
  | start p base
    ins =>
    simp only [step, stepS, need, noLive, bind, Except.bind, pure, Except.pure, maxNext,
      Except.mapError, FvdepAudit.Grow.Budget.Proof.budget_eq, liveAt_eq, settle_eq, opened_eq]
    by_cases h1 : 2147483648 ≤ st.next
    · simp only [show ¬st.next < 2147483648 by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
        h1]
    · simp only [show st.next < 2147483648 by omega, decide_true, ↓reduceIte, h1]
      cases (st.attempts.filter fun a => a.ended = none ∧ now < a.lease).head? with
      | some a => rfl
      | none =>
        simp only
        cases budgetS c st.attempts now with
        | error s => rfl
        | ok r =>
          simp only
          by_cases hp : PickS st p
          · simp only [(pickOk_iff st p).mpr hp, ↓reduceIte, hp]
          · have hp' : pickOk st p = false := by
              cases h : pickOk st p
              · rfl
              · exact absurd ((pickOk_iff st p).mp h) hp
            simp only [hp', Bool.false_eq_true, ↓reduceIte, hp]
  | input n i =>
    simp only [step, stepS]
    cases fence false st.attempts n now with
    | error s => rfl
    | ok
      a =>
      simp only [Except.mapError, bind, Except.bind, need, pure, Except.pure, name_eq, update_eq]
      by_cases h1 : 16 ≤ a.inputs.length
      · simp only [show ¬a.inputs.length < 16 by omega, decide_false, Bool.false_eq_true,
          ↓reduceIte, h1]
      · simp only [show a.inputs.length < 16 by omega, decide_true, ↓reduceIte, h1]
        by_cases h2 : inputNameS i ∈ a.inputs.map inputNameS
        · have h2' : freshNames (a.inputs.map inputNameS) [inputNameS i] = false := by
            cases h : freshNames (a.inputs.map inputNameS) [inputNameS i]
            · rfl
            · exact absurd h2 ((fresh_one _ _).mp h)
          simp only [h2', Bool.false_eq_true, ↓reduceIte, h2]
        · simp only [(fresh_one _ _).mpr h2, ↓reduceIte, h2]
  | stop n k d tip =>
    simp only [step, stepS]
    cases fence false st.attempts n now with
    | error s => rfl
    | ok a =>
      simp only [Except.mapError, bind, Except.bind, need, pure, Except.pure, update_eq]
      by_cases h1 : 64 ≤ a.stops.length
      · simp only [show ¬a.stops.length < 64 by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
          h1]
      · simp only [show a.stops.length < 64 by omega, decide_true, ↓reduceIte, h1]
  | close n cl fs =>
    simp only [step, stepS]
    cases fence false st.attempts n now with
    | error s => rfl
    | ok
      a =>
      simp only [Except.mapError, bind, Except.bind, need, pure, Except.pure, update_eq,
        dequeued_eq, toEnd_eq]
      by_cases h1 : 64 < a.files.length + fs.length
      · simp only [show ¬a.files.length + fs.length ≤ 64 by omega, decide_false, Bool.false_eq_true,
          ↓reduceIte, h1]
      · simp only [show a.files.length + fs.length ≤ 64 by omega, decide_true, ↓reduceIte, h1]
        by_cases h2 : FreshS (a.files.map (·.name)) (fs.map (·.name))
        · simp only [(freshNames_iff _ _).mpr h2, ↓reduceIte, h2, not_true_eq_false]
          rfl
        · have h2' : freshNames (a.files.map (·.name)) (fs.map (·.name)) = false := by
            cases h : freshNames (a.files.map (·.name)) (fs.map (·.name))
            · rfl
            · exact absurd ((freshNames_iff _ _).mp h) h2
          simp only [h2', Bool.false_eq_true, ↓reduceIte, h2, not_false_eq_true]
  | attach n fs =>
    simp only [step, stepS]
    cases fence true st.attempts n now with
    | error s => rfl
    | ok a =>
      simp only [Except.mapError, bind, Except.bind, need, pure, Except.pure, update_eq]
      by_cases h1 : 64 < a.files.length + fs.length
      · simp only [show ¬a.files.length + fs.length ≤ 64 by omega, decide_false, Bool.false_eq_true,
          ↓reduceIte, h1]
      · simp only [show a.files.length + fs.length ≤ 64 by omega, decide_true, ↓reduceIte, h1]
        by_cases h2 : FreshS (a.files.map (·.name)) (fs.map (·.name))
        · simp only [(freshNames_iff _ _).mpr h2, ↓reduceIte, h2, not_true_eq_false]
        · have h2' : freshNames (a.files.map (·.name)) (fs.map (·.name)) = false := by
            cases h : freshNames (a.files.map (·.name)) (fs.map (·.name))
            · rfl
            · exact absurd ((freshNames_iff _ _).mp h) h2
          simp only [h2', Bool.false_eq_true, ↓reduceIte, h2, not_false_eq_true]

end FvdepAudit.Grow.Move.Proof

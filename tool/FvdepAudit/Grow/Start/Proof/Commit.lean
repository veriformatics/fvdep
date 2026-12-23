import FvdepAudit.Grow.Start.Proof.Bridge

/-! `fvdep-grow start`'s commit decision (contract `docs/contracts/U13-growth.md` A2, A3, E6): a
write = attempt `st.next` opened as A3's change at the commit's clock reading, its files + its ref
(`startCommit`); the selection's pick = the attempt the commit opens over the same state + clock
(`nextStartAgree`). -/

namespace FvdepAudit.Grow.Start.Proof

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Start FvdepCore.Ids FvdepCore.Index
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Start.Spec FvdepAudit.Grow.Next.Spec
  FvdepAudit.Grow.Select.Spec FvdepAudit.Grow.Move.Spec FvdepAudit.Grow.Budget.Spec

/-- A3's change, as `stepS` states it: a successful `start` = its four premises + the next state. -/
theorem stepS_start_ok {cfg : Config} {st : State} {now : Nat} {p : Pick} {base : Commit}
    {ins : List Input} {next : State} (h : stepS cfg st now (.start p base ins) = .ok next) :
    st.next < 2147483648 ∧
      (st.attempts.filter fun a => a.ended = none ∧ now < a.lease) = [] ∧
      ∃ res,
        budgetS cfg st.attempts now = .ok res ∧
          PickS st p ∧
          next =
            { st with
              attempts := st.attempts.map (settledS now) ++ [openedS st now res p base ins]
              next := st.next + 1 } := by
  simp only [stepS] at h
  split at h
  · cases h
  · rename_i hn
    split at h
    · cases h
    · rename_i hl
      split at h
      · cases h
      · rename_i res hres
        split at h
        · rename_i hp
          cases h
          exact ⟨Nat.lt_of_not_le hn, List.head?_eq_none_iff.mp hl, res, hres, hp, rfl⟩
        · cases h

/-- A3 + A2 (`startCommit`): a write decision of `start`'s commit = `CommitS`. -/
theorem start_commit (sha : ByteArray → String) (root : String) (cfg : Config) (p : Pick)
    (base : Commit) (r : Req) (doc : Registry.Doc) (pkg : ByteArray) (src : SrcS) (st : State)
    (now : Nat) (next : State) (ops : List Op) (refs : List RefOp) (out : List String)
    (h :
      Start.decide root cfg p base (stagedS sha r doc pkg src) st now = .write next ops refs out) :
    CommitS sha cfg p base r doc pkg src st now next ops refs := by
  rw [decide_staged] at h
  unfold decideS at h
  split at h
  · cases h
  · cases h
  · cases h
  · cases h
  · rename_i next' hs
    split at h
    · cases h
      obtain ⟨h1, h2, res, h3, h4, h5⟩ := stepS_start_ok hs
      exact ⟨h1, h2, res, h3, h4, h5, rfl, rfl⟩
    · cases h

/-- E5: a walk's pick carries the walk's reservation. -/
theorem walk_pick_res {α : Type} {c : Config} {st : State} {b : IndexFile} {now r q n : Nat}
    {ans : Req → Answer α} {cs : List Cand} {seen : List Req} {walked : Nat}
    {skips : List (Cand × Skip)} {asks : List Req} {o : Out α}
    (h : WalkS c st b now r q n ans cs seen walked skips asks o) :
    ∀ {skips' : List (Cand × Skip)} {cand : Cand} {key : String} {r' : Nat} {x : α},
      o = ⟨skips', .pick cand key r' x⟩ → r' = r := by
  induction h with
  | done =>
    intro _ _ _ _ _ ho
    cases ho
  | limit =>
    intro _ _ _ _ _ ho
    cases ho
  | fault =>
    intro _ _ _ _ _ ho
    cases ho
  | skip _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    intro _ _ _ _ _ ho
    exact ih ho
  | pick =>
    intro _ _ _ _ _ ho
    cases ho
    rfl

/-- E5's live attempt over the settled state = the first open attempt whose lease has not passed. -/
theorem live_filter (now : Nat) (st : State) :
    liveS now st = (st.attempts.filter fun a => a.ended = none ∧ now < a.lease).head? := by
  unfold liveS
  congr 1
  rw [List.filter_map]
  have h1 :
    st.attempts.filter ((fun a => decide (a.ended = none)) ∘ settledS now) =
      st.attempts.filter fun a => decide (a.ended = none ∧ now < a.lease) :=
    List.filter_congr fun a _ =>
      decide_eq_decide.mpr (FvdepAudit.Grow.Select.Proof.settled_open now a)
  rw [h1]
  refine (List.map_congr_left fun a ha => ?_).trans (List.map_id _)
  exact FvdepAudit.Grow.Select.Proof.settled_live now a (by simpa using (List.mem_filter.mp ha).2)

/-- E6 (`nextStartAgree`): the selection's pick (from any earlier answers, over the base + the
answers) = the attempt `start`'s commit opens over the same state + clock — an attempt number
available, A3's change succeeds with the pick's reservation + premises. -/
theorem next_start_agree {α : Type} (c : Config) (st : State) (snap : Option Snapshot) (now : Nat)
    (memo : List (Req × Answer α)) (b : IndexFile) (ans : Req → Answer α) (asks : List Req)
    (skips : List (Cand × Skip)) (cand : Cand) (key : String) (r : Nat) (x : α) (base : Commit)
    (ins : List Input)
    (h : (select c st snap now memo).trace b ans = (asks, ⟨skips, .pick cand key r x⟩))
    (hn : st.next < 2147483648) :
    step c st now (.start (cand.pick key) base ins) =
      .ok
        { st with
          attempts :=
            st.attempts.map (settledS now) ++ [openedS st now r (candPickS cand key) base ins]
          next := st.next + 1 } := by
  have hp :=
    FvdepAudit.Grow.Select.Proof.pick_sound c st snap now memo b ans asks skips cand key r x h
  have hs := (FvdepAudit.Grow.Select.Proof.select_iff c st snap now memo b ans asks _).mp h
  cases hs with
  | walk r' _ _ hl hb _ hw =>
    have hr : r = r' := walk_pick_res hw rfl
    subst hr
    rw [FvdepAudit.Grow.Move.Proof.step_eq, ←
      (FvdepAudit.Grow.Select.Proof.cand_exact cand key).2.2]
    have h1 : ¬2147483648 ≤ st.next := Nat.not_le_of_lt hn
    have h2 : (st.attempts.filter fun a => a.ended = none ∧ now < a.lease).head? = none := by
      rw [← live_filter]
      exact hl
    have h3 : budgetS c st.attempts now = .ok r := by
      rw [← FvdepAudit.Grow.Select.Proof.budget_settled]
      exact hb
    simp only [stepS, h1, ↓reduceIte, h2, h3, hp]

end FvdepAudit.Grow.Start.Proof

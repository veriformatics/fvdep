import FvdepAudit.Grow.Select.Proof.Judge

/-! E2 + E5 (contract `docs/contracts/U13-growth.md` E): the walk = `WalkS` (`walk_spec`,
`walk_unique`), the selection = `SelectS` (`select_iff`), its shape (`select_shape`: the local
checks decide before the base read), its requests (`select_asks`) + its pick's A3 premises
(`pick_sound`). -/

namespace FvdepAudit.Grow.Select.Proof

open FvdepCore.Grow FvdepCore.Index FvdepAudit.Grow.Text.Spec FvdepAudit.Grow.State.Spec
  FvdepAudit.Grow.Budget.Spec FvdepAudit.Grow.Move.Spec FvdepAudit.Grow.Select.Spec

/-! ## One candidate's step -/

theorem answer_cases {α : Type} (c : Config) (st : State) (b : IndexFile) (now : Nat) (cand : Cand)
    (a : Answer α) :
    (∃ e, a = .fault e) ∨
      (∀ e, a ≠ .fault e) ∧
        ((∃ s, judgeS c st b now cand a = .skip s) ∨
          ∃ key x, judgeS c st b now cand a = .pick key x) := by
  cases a with
  | fault e => exact Or.inl ⟨e, rfl⟩
  | unavailable => exact Or.inr ⟨(fun _ h => nomatch h), Or.inl ⟨_, rfl⟩⟩
  | unsupported _ => exact Or.inr ⟨(fun _ h => nomatch h), Or.inl ⟨_, rfl⟩⟩
  | found v y =>
    refine Or.inr ⟨(fun _ h => nomatch h), ?_⟩
    rcases h : judgeS c st b now cand (.found v y) with s | ⟨key, x⟩
    · exact Or.inl ⟨s, rfl⟩
    · exact Or.inr ⟨key, x, rfl⟩

theorem visit_fault {α : Type} {c : Config} {st : State} {b : IndexFile} {now r : Nat} {cand : Cand}
    {skips : List (Cand × Skip)} {next : Skip → Sel α} {a : Answer α} {e : String}
    (h : a = .fault e) :
    visit c st b now r cand skips next a = .done ⟨skips.reverse, .fault cand.req e⟩ := by
  subst h
  rfl

theorem visit_skip {α : Type} {c : Config} {st : State} {b : IndexFile} {now r : Nat} {cand : Cand}
    {skips : List (Cand × Skip)} {next : Skip → Sel α} {a : Answer α} {s : Skip}
    (hnf : ∀ e, a ≠ .fault e) (hs : judgeS c st b now cand a = .skip s) :
    visit c st b now r cand skips next a = next s := by
  unfold visit
  split
  · exact (hnf _ rfl).elim
  · rw [judge_eq, hs]

theorem visit_pick {α : Type} {c : Config} {st : State} {b : IndexFile} {now r : Nat} {cand : Cand}
    {skips : List (Cand × Skip)} {next : Skip → Sel α} {a : Answer α} {key : String} {x : α}
    (hnf : ∀ e, a ≠ .fault e) (hp : judgeS c st b now cand a = .pick key x) :
    visit c st b now r cand skips next a = .done ⟨skips.reverse, .pick cand key r x⟩ := by
  unfold visit
  split
  · exact (hnf _ rfl).elim
  · rw [judge_eq, hp]

theorem visit_baseFree {α : Type} {c : Config} {st : State} {b : IndexFile} {now r : Nat}
    {cand : Cand} {skips : List (Cand × Skip)} {next : Skip → Sel α} (a : Answer α)
    (h : ∀ s, BaseFree (next s)) : BaseFree (visit c st b now r cand skips next a) := by
  unfold visit
  split
  · exact BaseFree.done _
  · split
    · exact h _
    · exact BaseFree.done _

/-! ## The walk -/

/-- The walk's memo holds exactly the answers to the requests made, one entry each. -/
def MemoInv {α : Type} (ans : Req → Answer α) (memo : List (Req × Answer α)) (seen : List Req) :
    Prop :=
  (∀ q, memo.lookup q = if q ∈ seen then some (ans q) else none) ∧ memo.length = seen.length

theorem memo_nil {α : Type} (ans : Req → Answer α) : MemoInv ans [] [] := ⟨fun _ => by simp, rfl⟩

theorem memo_cons {α : Type} {ans : Req → Answer α} {memo : List (Req × Answer α)} {seen : List Req}
    {q : Req} (h : MemoInv ans memo seen) : MemoInv ans ((q, ans q) :: memo) (seen ++ [q]) := by
  refine ⟨fun r => ?_, by simp [h.2]⟩
  by_cases hr : r = q
  · subst hr
    simp
  · have hb : (r == q) = false := by simp [hr]
    simp only [List.lookup, hb, h.1 r, List.mem_append, List.mem_singleton, hr, or_false]

theorem walkS_new {α : Type} {c : Config} {st : State} {b : IndexFile} {now r q k : Nat}
    {ans : Req → Answer α} {cand : Cand} {cs : List Cand} {seen : List Req} {walked : Nat}
    {skips : List (Cand × Skip)} {s : Skip} {asks : List Req} {o : Out α} (hn : cand.req ∉ seen)
    (hl : seen.length ≠ c.resolveLimit) (hnf : ∀ e, ans cand.req ≠ .fault e)
    (hs : judgeS c st b now cand (ans cand.req) = .skip s)
    (h :
      WalkS c st b now r q k ans cs (seen ++ [cand.req]) (walked + 1) (skips ++ [(cand, s)]) asks
        o) :
    WalkS c st b now r q k ans (cand :: cs) seen walked skips (cand.req :: asks) o := by
  have hnew : newS cand.req seen = [cand.req] := by simp [newS, hn]
  have h' :
    WalkS c st b now r q k ans cs (seen ++ newS cand.req seen) (walked + 1) (skips ++ [(cand, s)])
      asks o := by
    rw [hnew]
    exact h
  have hw := WalkS.skip cand cs seen walked skips s asks o (Or.inr hl) hnf hs h'
  rw [hnew] at hw
  exact hw

theorem walkS_old {α : Type} {c : Config} {st : State} {b : IndexFile} {now r q k : Nat}
    {ans : Req → Answer α} {cand : Cand} {cs : List Cand} {seen : List Req} {walked : Nat}
    {skips : List (Cand × Skip)} {s : Skip} {asks : List Req} {o : Out α} (hi : cand.req ∈ seen)
    (hnf : ∀ e, ans cand.req ≠ .fault e) (hs : judgeS c st b now cand (ans cand.req) = .skip s)
    (h : WalkS c st b now r q k ans cs seen (walked + 1) (skips ++ [(cand, s)]) asks o) :
    WalkS c st b now r q k ans (cand :: cs) seen walked skips asks o := by
  have hnew : newS cand.req seen = [] := by simp [newS, hi]
  have h' :
    WalkS c st b now r q k ans cs (seen ++ newS cand.req seen) (walked + 1) (skips ++ [(cand, s)])
      asks o := by
    rw [hnew, List.append_nil]
    exact h
  have hw := WalkS.skip cand cs seen walked skips s asks o (Or.inl hi) hnf hs h'
  rw [hnew] at hw
  exact hw

/-- E2: the walk's requests + outcome = `WalkS`'s, from a memo holding the answers asked so far. -/
theorem walk_spec {α : Type} (c : Config) (st : State) (b : IndexFile) (now r q n : Nat)
    (ans : Req → Answer α) :
    ∀ (cs : List Cand) (memo : List (Req × Answer α)) (walked : Nat) (skips : List (Cand × Skip))
      (seen : List Req),
      MemoInv ans memo seen →
        WalkS c st b now r q n ans cs seen walked skips.reverse
          ((walk c st b now r q n cs memo walked skips).trace b ans).1
          ((walk c st b now r q n cs memo walked skips).trace b ans).2
  | [], _, walked, skips, seen, _ => WalkS.done seen walked skips.reverse
  | cand :: cs, memo, walked, skips, seen, hm => by
    have hl := hm.1 cand.req
    simp only [walk]
    rcases hlk : memo.lookup cand.req with _ | a
    · have hns : cand.req ∉ seen := fun hin => by simp [hlk, hin] at hl
      have hnew : newS cand.req seen = [cand.req] := by simp [newS, hns]
      by_cases hlim : memo.length = c.resolveLimit
      · simp only [hlim, ↓reduceIte]
        exact
          WalkS.limit cand cs seen walked skips.reverse hns
            (by
              rw [← hm.2]; exact hlim)
      · have hlim' : seen.length ≠ c.resolveLimit := by
          rw [← hm.2]; exact hlim
        simp only [hlim, ↓reduceIte, Sel.trace]
        rcases answer_cases c st b now cand (ans cand.req) with ⟨e, he⟩ |
          ⟨hnf, ⟨s, hs⟩ | ⟨key, x, hp⟩⟩
        · rw [visit_fault he]
          show
            WalkS c st b now r q n ans (cand :: cs) seen walked skips.reverse [cand.req]
              ⟨skips.reverse, .fault cand.req e⟩
          rw [← hnew]
          exact WalkS.fault cand cs seen walked skips.reverse e (Or.inr hlim') he
        · rw [visit_skip hnf hs]
          have ih :=
            walk_spec c st b now r q n ans cs ((cand.req, ans cand.req) :: memo) (walked + 1)
              ((cand, s) :: skips) (seen ++ [cand.req]) (memo_cons hm)
          rw [List.reverse_cons] at ih
          exact walkS_new hns hlim' hnf hs ih
        · rw [visit_pick hnf hp]
          show
            WalkS c st b now r q n ans (cand :: cs) seen walked skips.reverse [cand.req]
              ⟨skips.reverse, .pick cand key r x⟩
          rw [← hnew]
          exact WalkS.pick cand cs seen walked skips.reverse key x (Or.inr hlim') hnf hp
    · have hin : cand.req ∈ seen := Classical.byContradiction fun hn => by simp [hlk, hn] at hl
      have hav : a = ans cand.req := by simpa [hlk, hin] using hl
      subst hav
      have hnew : newS cand.req seen = [] := by simp [newS, hin]
      dsimp only
      rcases answer_cases c st b now cand (ans cand.req) with ⟨e, he⟩ |
        ⟨hnf, ⟨s, hs⟩ | ⟨key, x, hp⟩⟩
      · rw [visit_fault he]
        show
          WalkS c st b now r q n ans (cand :: cs) seen walked skips.reverse []
            ⟨skips.reverse, .fault cand.req e⟩
        rw [← hnew]
        exact WalkS.fault cand cs seen walked skips.reverse e (Or.inl hin) he
      · rw [visit_skip hnf hs]
        have ih := walk_spec c st b now r q n ans cs memo (walked + 1) ((cand, s) :: skips) seen hm
        rw [List.reverse_cons] at ih
        exact walkS_old hin hnf hs ih
      · rw [visit_pick hnf hp]
        show
          WalkS c st b now r q n ans (cand :: cs) seen walked skips.reverse []
            ⟨skips.reverse, .pick cand key r x⟩
        rw [← hnew]
        exact WalkS.pick cand cs seen walked skips.reverse key x (Or.inl hin) hnf hp

/-- E2: `WalkS` is functional. -/
theorem walk_unique {α : Type} {c : Config} {st : State} {b : IndexFile} {now r q n : Nat}
    {ans : Req → Answer α} {cs : List Cand} {seen : List Req} {walked : Nat}
    {skips : List (Cand × Skip)} {asks : List Req} {o : Out α}
    (h : WalkS c st b now r q n ans cs seen walked skips asks o) :
    ∀ {asks' : List Req} {o' : Out α},
      WalkS c st b now r q n ans cs seen walked skips asks' o' → asks = asks' ∧ o = o' := by
  induction h with
  | done =>
    intro _ _ h'
    cases h'
    exact ⟨rfl, rfl⟩
  | limit _ _ _ _ _ hn hl =>
    intro _ _ h'
    cases h' with
    | limit => exact ⟨rfl, rfl⟩
    | fault _ _ _ _ _ _ hp => exact absurd hl (hp.resolve_left hn)
    | skip _ _ _ _ _ _ _ _ hp => exact absurd hl (hp.resolve_left hn)
    | pick _ _ _ _ _ _ _ hp => exact absurd hl (hp.resolve_left hn)
  | fault _ _ _ _ _ e hp hf =>
    intro _ _ h'
    cases h' with
    | limit _ _ _ _ _ hn hl => exact absurd hl (hp.resolve_left hn)
    | fault _ _ _ _ _ _ _ hf' =>
      rw [hf] at hf'
      cases hf'
      exact ⟨rfl, rfl⟩
    | skip _ _ _ _ _ _ _ _ _ hnf => exact absurd hf (hnf e)
    | pick _ _ _ _ _ _ _ _ hnf => exact absurd hf (hnf e)
  | skip _ _ _ _ _ _ _ _ hp hnf hj _ ih =>
    intro _ _ h'
    cases h' with
    | limit _ _ _ _ _ hn hl => exact absurd hl (hp.resolve_left hn)
    | fault _ _ _ _ _ e _ hf => exact absurd hf (hnf e)
    | skip _ _ _ _ _ _ _ _ _ _ hj' hw' =>
      rw [hj] at hj'
      cases hj'
      obtain ⟨h1, h2⟩ := ih hw'
      exact ⟨by rw [h1], h2⟩
    | pick _ _ _ _ _ _ _ _ _ hj' =>
      rw [hj] at hj'
      cases hj'
  | pick _ _ _ _ _ _ _ hp hnf hj =>
    intro _ _ h'
    cases h' with
    | limit _ _ _ _ _ hn hl => exact absurd hl (hp.resolve_left hn)
    | fault _ _ _ _ _ e _ hf => exact absurd hf (hnf e)
    | skip _ _ _ _ _ _ _ _ _ _ hj' =>
      rw [hj] at hj'
      cases hj'
    | pick _ _ _ _ _ _ _ _ _ hj' =>
      rw [hj] at hj'
      cases hj'
      exact ⟨rfl, rfl⟩

theorem walk_baseFree {α : Type} (c : Config) (st : State) (b : IndexFile) (now r q n : Nat) :
    ∀ (cs : List Cand) (memo : List (Req × Answer α)) (walked : Nat) (skips : List (Cand × Skip)),
      BaseFree (walk c st b now r q n cs memo walked skips)
  | [], _, _, _ => BaseFree.done _
  | cand :: cs, memo, walked, skips => by
    simp only [walk]
    split
    · exact visit_baseFree _ fun _ => walk_baseFree c st b now r q n cs _ _ _
    · split
      · exact BaseFree.done _
      · exact
          BaseFree.ask _ _ fun a =>
            visit_baseFree a fun _ => walk_baseFree c st b now r q n cs _ _ _

theorem newS_ok {c : Config} {req : Req} {seen : List Req}
    (hp : req ∈ seen ∨ seen.length ≠ c.resolveLimit) (h1 : seen.Nodup)
    (h2 : seen.length ≤ c.resolveLimit) :
    (seen ++ newS req seen).Nodup ∧ (seen ++ newS req seen).length ≤ c.resolveLimit := by
  unfold newS
  by_cases hin : req ∈ seen
  · simp only [hin, ↓reduceIte, List.append_nil]
    exact ⟨h1, h2⟩
  · have hl := hp.resolve_left hin
    simp only [hin, ↓reduceIte]
    refine ⟨List.nodup_append.mpr ⟨h1, by simp, fun a ha b hb hab => hin ?_⟩, ?_⟩
    · rw [List.mem_singleton] at hb
      rw [← hb, ← hab]
      exact ha
    · rw [List.length_append, List.length_singleton]
      omega

theorem walk_asks {α : Type} {c : Config} {st : State} {b : IndexFile} {now r q n : Nat}
    {ans : Req → Answer α} {cs : List Cand} {seen : List Req} {walked : Nat}
    {skips : List (Cand × Skip)} {asks : List Req} {o : Out α}
    (h : WalkS c st b now r q n ans cs seen walked skips asks o) :
    seen.Nodup →
      seen.length ≤ c.resolveLimit →
      (seen ++ asks).Nodup ∧ (seen ++ asks).length ≤ c.resolveLimit := by
  induction h with
  | done => exact fun h1 h2 => by simpa using And.intro h1 h2
  | limit => exact fun h1 h2 => by simpa using And.intro h1 h2
  | fault _ _ _ _ _ _ hp => exact newS_ok hp
  | skip _ _ _ _ _ _ _ _ hp _ _ _ ih =>
    intro h1 h2
    obtain ⟨h3, h4⟩ := newS_ok hp h1 h2
    rw [← List.append_assoc]
    exact ih h3 h4
  | pick _ _ _ _ _ _ _ hp => exact newS_ok hp

theorem walk_pick {α : Type} {c : Config} {st : State} {b : IndexFile} {now r q n : Nat}
    {ans : Req → Answer α} {cs : List Cand} {seen : List Req} {walked : Nat}
    {skips : List (Cand × Skip)} {asks : List Req} {o : Out α}
    (h : WalkS c st b now r q n ans cs seen walked skips asks o) :
    ∀ {skips' : List (Cand × Skip)} {cand : Cand} {key : String} {r' : Nat} {x : α},
      o = ⟨skips', .pick cand key r' x⟩ →
        cand ∈ cs ∧ ∃ a, judgeS c st b now cand a = .pick key x := by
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
    obtain ⟨hm, ha⟩ := ih ho
    exact ⟨List.mem_cons_of_mem _ hm, ha⟩
  | pick _ _ _ _ _ _ _ _ _ hj =>
    intro _ _ _ _ _ ho
    cases ho
    exact ⟨List.mem_cons_self, _, hj⟩

/-! ## E5 selection -/

theorem settled_live (now : Nat) (a : Attempt) (h : a.ended = none ∧ now < a.lease) :
    settledS now a = a := by
  unfold settledS
  have hn : ¬(a.ended = none ∧ a.lease ≤ now) := fun h' =>
    Nat.lt_irrefl now (Nat.lt_of_lt_of_le h.2 h'.2)
  simp only [hn, ↓reduceIte]

theorem settled_open (now : Nat) (a : Attempt) :
    (settledS now a).ended = none ↔ a.ended = none ∧ now < a.lease := by
  unfold settledS
  by_cases h : a.ended = none ∧ a.lease ≤ now
  · simp only [h, and_self, ↓reduceIte]
    constructor
    · intro h'
      cases h'
    · intro h'
      exact absurd h.2 (Nat.not_le_of_lt h'.2)
  · simp only [h, ↓reduceIte]
    constructor
    · intro he
      exact ⟨he, Nat.lt_of_not_le fun hl => h ⟨he, hl⟩⟩
    · exact And.left

/-- E5: the code's live attempt = the settled state's open one. -/
theorem live_eq (now : Nat) (st : State) : liveAt now st.attempts = liveS now st := by
  have hf :
    (st.attempts.map (settledS now)).filter (fun a => decide (a.ended = none)) =
      st.attempts.filter fun a => decide (a.ended = none ∧ now < a.lease) := by
    rw [List.filter_map]
    have h1 :
      st.attempts.filter ((fun a => decide (a.ended = none)) ∘ settledS now) =
        st.attempts.filter fun a => decide (a.ended = none ∧ now < a.lease) :=
      List.filter_congr fun a _ => decide_eq_decide.mpr (settled_open now a)
    rw [h1]
    refine (List.map_congr_left fun a ha => ?_).trans (List.map_id _)
    exact settled_live now a (by simpa using (List.mem_filter.mp ha).2)
  rw [FvdepAudit.Grow.Move.Proof.liveAt_eq]
  unfold liveS
  rw [hf]

theorem budget_settled (c : Config) (as : List Attempt) (now : Nat) :
    budgetS c (as.map (settledS now)) now = budgetS c as now := by
  simp only [budgetS, FvdepAudit.Grow.Move.Proof.used_settled]

/-- E5: the selection's requests + outcome satisfy `SelectS`. -/
theorem select_spec {α : Type} (c : Config) (st : State) (snap : Option Snapshot) (now : Nat)
    (b : IndexFile) (ans : Req → Answer α) :
    SelectS c st snap now b ans ((select c st snap now).trace b ans).1
      ((select c st snap now).trace b ans).2 := by
  unfold select
  rcases hl : liveAt now st.attempts with _ | a
  · have hl' : liveS now st = none := by
      rw [← live_eq]; exact hl
    rw [FvdepAudit.Grow.Budget.Proof.budget_eq]
    rcases hb : budgetS c st.attempts now with s | r
    · exact
        SelectS.budget s hl'
          (by
            rw [budget_settled]; exact hb)
    · have hb' : budgetS c (st.attempts.map (settledS now)) now = .ok r := by
        rw [budget_settled]
        exact hb
      by_cases he : (st.queue.isEmpty && st.ranking.isNone) = true
      · simp only [he, ↓reduceIte]
        simp at he
        exact SelectS.empty r hl' hb' he.1 he.2
      · simp only [he, Bool.false_eq_true, ↓reduceIte, Sel.trace]
        refine SelectS.walk r _ _ hl' hb' ?_ ?_
        · by_cases hq : st.queue = []
          · refine Or.inr fun hr => he ?_
            simp [hq, hr]
          · exact Or.inl hq
        · rw [← candsOf_eq, ← snapCands_eq]
          exact
            walk_spec c st b now r st.queue.length (snapCands st snap).length ans (candsOf st snap)
              [] 0 [] [] (memo_nil ans)
  · exact
      SelectS.live a
        (by
          rw [← live_eq]; exact hl)

/-- E5: `SelectS` is functional. -/
theorem select_unique {α : Type} {c : Config} {st : State} {snap : Option Snapshot} {now : Nat}
    {b : IndexFile} {ans : Req → Answer α} {asks asks' : List Req} {o o' : Out α}
    (h : SelectS c st snap now b ans asks o) (h' : SelectS c st snap now b ans asks' o') :
    asks = asks' ∧ o = o' := by
  cases h with
  | live _ ha =>
    cases h' with
    | live _ ha' =>
      rw [ha] at ha'
      cases ha'
      exact ⟨rfl, rfl⟩
    | budget _ hl =>
      rw [ha] at hl; cases hl
    | empty _ hl =>
      rw [ha] at hl; cases hl
    | walk _ _ _ hl =>
      rw [ha] at hl; cases hl
  | budget _ hl hb =>
    cases h' with
    | live _ ha' =>
      rw [hl] at ha'; cases ha'
    | budget _ _ hb' =>
      rw [hb] at hb'
      cases hb'
      exact ⟨rfl, rfl⟩
    | empty _ _ hb' =>
      rw [hb] at hb'; cases hb'
    | walk _ _ _ _ hb' =>
      rw [hb] at hb'; cases hb'
  | empty _ hl hb hq hr =>
    cases h' with
    | live _ ha' =>
      rw [hl] at ha'; cases ha'
    | budget _ _ hb' =>
      rw [hb] at hb'; cases hb'
    | empty => exact ⟨rfl, rfl⟩
    | walk _ _ _ _ _ hne => exact absurd hne (by simp [hq, hr])
  | walk _ _ _ hl hb hne hw =>
    cases h' with
    | live _ ha' =>
      rw [hl] at ha'; cases ha'
    | budget _ _ hb' =>
      rw [hb] at hb'; cases hb'
    | empty _ _ _ hq hr => exact absurd hne (by simp [hq, hr])
    | walk _ _ _ _ hb' _ hw' =>
      rw [hb] at hb'
      cases hb'
      exact walk_unique hw hw'

/-- E5 (`selectExact`): the selection run with the base + the answers gives exactly the requests +
outcome `SelectS` describes. -/
theorem select_iff {α : Type} (c : Config) (st : State) (snap : Option Snapshot) (now : Nat)
    (b : IndexFile) (ans : Req → Answer α) (asks : List Req) (o : Out α) :
    (select c st snap now).trace b ans = (asks, o) ↔ SelectS c st snap now b ans asks o := by
  constructor
  · intro h
    have hs := select_spec c st snap now b ans
    rw [h] at hs
    exact hs
  · intro h
    obtain ⟨h1, h2⟩ := select_unique (select_spec c st snap now b ans) h
    rw [← h1, ← h2]

theorem local_live {α : Type} (a : Attempt) : LocalS (⟨[], .live a⟩ : Out α) :=
  ⟨rfl, Or.inl ⟨a, rfl⟩⟩

theorem local_budget {α : Type} (s : BudgetStop) : LocalS (⟨[], .budget s⟩ : Out α) :=
  ⟨rfl, Or.inr (Or.inl ⟨s, rfl⟩)⟩

theorem local_empty {α : Type} : LocalS (⟨[], .empty⟩ : Out α) := ⟨rfl, Or.inr (Or.inr rfl)⟩

/-- E5 (`selectShape`): a live attempt, B2's stop + E2's empty check decide before the base read;
past them the selection waits on the base, and each request's every answer leads on without
another base read. -/
theorem select_shape {α : Type} (c : Config) (st : State) (snap : Option Snapshot) (now : Nat) :
    (∃ o, (select c st snap now : Sel α) = .done o ∧ LocalS o) ∨
      ∃ k, (select c st snap now : Sel α) = .base k ∧ ∀ b, BaseFree (k b) := by
  unfold select
  rcases liveAt now st.attempts with _ | a
  · rcases budgetCheck c st.attempts now with s | r
    · exact Or.inl ⟨_, rfl, local_budget s⟩
    · by_cases he : (st.queue.isEmpty && st.ranking.isNone) = true
      · refine Or.inl ⟨_, ?_, local_empty⟩
        simp only [he, ↓reduceIte]
      · refine
          Or.inr
            ⟨fun b =>
              walk c st b now r st.queue.length (snapCands st snap).length (candsOf st snap) [] 0
                [],
              ?_, fun b => walk_baseFree c st b now _ _ _ _ _ _ _⟩
        simp only [he, Bool.false_eq_true, ↓reduceIte]
  · exact Or.inl ⟨_, rfl, local_live a⟩

/-- E2 (`selectAsks`): the selection's requests are distinct + at most `resolve_limit`. -/
theorem select_asks {α : Type} (c : Config) (st : State) (snap : Option Snapshot) (now : Nat)
    (b : IndexFile) (ans : Req → Answer α) :
    ((select c st snap now).trace b ans).1.Nodup ∧
      ((select c st snap now).trace b ans).1.length ≤ c.resolveLimit := by
  have h := select_spec c st snap now b ans
  generalize ((select c st snap now).trace b ans).1 = asks at h ⊢
  generalize ((select c st snap now).trace b ans).2 = o at h
  cases h with
  | live => exact ⟨List.nodup_nil, Nat.zero_le _⟩
  | budget => exact ⟨List.nodup_nil, Nat.zero_le _⟩
  | empty => exact ⟨List.nodup_nil, Nat.zero_le _⟩
  | walk _ _ _ _ _ _ hw => simpa using walk_asks hw List.nodup_nil (Nat.zero_le _)

/-- A pick's candidate + verdict meet A3's premises. -/
theorem pick_of {α : Type} {c : Config} {st : State} {snap : Option Snapshot} {b : IndexFile}
    {now : Nat} {cand : Cand} {key : String} {x : α} {a : Answer α} (hm : cand ∈ candsS st snap)
    (hj : judgeS c st b now cand a = .pick key x) : PickS st (cand.pick key) := by
  cases a with
  | found v
    y =>
    obtain ⟨hv, hw, hk⟩ :=
      judgeFound_pick (show judgeFoundS c st b now cand v y = .pick key x from hj)
    refine ⟨⟨_, hw, by simp, hk⟩, ?_⟩
    rcases mem_cands hm with ⟨e, t, rfl, he, ht⟩ | ⟨p, rfl, hr⟩
    · obtain ⟨htw, hte⟩ := target_of ht
      exact ⟨e, he, rfl, t, _, htw, hte, hw, hk, rfl, rfl, fun w hw' => by rw [hv w hw']⟩
    · exact hr
  | unavailable => cases hj
  | unsupported => cases hj
  | fault => cases hj

/-- A3 (`pickSound`): the selection's pick meets `start`'s premises over the same state. -/
theorem pick_sound {α : Type} (c : Config) (st : State) (snap : Option Snapshot) (now : Nat)
    (b : IndexFile) (ans : Req → Answer α) (asks : List Req) (skips : List (Cand × Skip))
    (cand : Cand) (key : String) (r : Nat) (x : α)
    (h : (select c st snap now).trace b ans = (asks, ⟨skips, .pick cand key r x⟩)) :
    PickS st (cand.pick key) := by
  have hs := (select_iff c st snap now b ans asks _).mp h
  cases hs with
  | walk _ _ _ _ _ _ hw =>
    obtain ⟨hm, _, hj⟩ := walk_pick hw rfl
    exact pick_of hm hj

end FvdepAudit.Grow.Select.Proof

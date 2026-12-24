import FvdepAudit.Admit.Run.Proof.Entries
import FvdepAudit.Grow.Admission.Spec

/-! A10: `fvdep admit`'s plan = the bridge, then its writes (`bridge`); a complete run of the bridge
= `JudgeRun` (`judge_exact`); its outcomes = a prefix of the targets (`judge_results`); the writes
print `Judged.text` (`text_exact`). -/

namespace FvdepAudit.Grow.Admission.Proof

open FvdepCore FvdepCore.Admit FvdepCore.Admit.Plan FvdepAudit.Admit.Run.Spec
open FvdepAudit.Admit.Run.Proof FvdepCore.Admit.Bridge FvdepAudit.Grow.Admission.Spec

theorem bind_assoc {α β γ : Type} (p : Plan α) (f : α → Plan β) (g : β → Plan γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | pure a => rfl
  | step e k ih =>
    simp only [Plan.bind]
    congr 1
    funext r
    exact ih r

theorem ask_bind {α β γ : Type} (e : Admit.Eff) (proj : Admit.Response → Option β) (other : Plan α)
    (k : β → Plan α) (f : α → Plan γ) :
    (ask e proj other k).bind f = ask e proj (other.bind f) fun x => (k x).bind f := by
  unfold ask
  simp only [Plan.bind]
  congr 1
  funext r
  cases r
  all_goals
    first
    | rfl
    | ( rename_i r
        dsimp only
        cases proj r <;> rfl)

/-- A cause's stop prints the cause's line. -/
theorem causeStop_line (k : Oracle.Cause) : (causeStop k).line = causeLine k := by
  obtain ⟨c, d⟩ := k
  cases c <;> rfl

/-- A10 `admissionBridge`. -/
theorem bridge (h : ByteArray → String) (lim : Plan.Limits) (p : Judge.VProfile) (dir : String)
    (rev : Option String) :
    Plan.plan h lim p dir rev = (judge h lim p dir rev).bind writeJudged := by
  unfold Plan.plan judge
  rw [bind_assoc]
  congr 1
  funext x
  cases x with
  | error g => rfl
  | ok c =>
    show Plan.entries h lim p c = (judgeEntries h lim p c).bind writeJudged
    unfold Plan.entries judgeEntries
    cases targets c.lists with
    | nil => rfl
    | cons t ts =>
      simp only
      by_cases hc : ((t :: ts).all fun t => (t.idle c.lists).isSome) = true
      · simp only [hc, ↓reduceIte]
        rfl
      · simp only [hc, Bool.false_eq_true, ↓reduceIte]
        rw [ask_bind]
        congr 1
        funext x
        cases x with
        | ok
          cp =>
          show
            (loop h lim p c cp (t :: ts)).bind (finish c.digest p.id) =
              ((loop h lim p c cp (t :: ts)).bind fun rs => .pure (Judged.results c p.id rs)).bind
                writeJudged
          rw [bind_assoc]
          rfl
        | error
          k =>
          show
            FvdepCore.Index.Command.stop [causeLine k] 2 =
              FvdepCore.Index.Command.stop [(causeStop k).line] 2
          rw [causeStop_line]

theorem runs_pure_judged (v j : Judged) (evs : Evs) :
    Plan.Runs (.pure v) evs (some j) ↔ evs = [] ∧ j = v := by
  simp only [Plan.runs_pure_iff, Option.some.injEq]

theorem runs_judgeEntries (h : ByteArray → String) (lim : Plan.Limits) (p : Judge.VProfile)
    (c : Ctx) (evs : Evs) (j : Judged) :
    Plan.Runs (judgeEntries h lim p c) evs (some j) ↔ JudgedRun h lim p c evs j := by
  unfold judgeEntries JudgedRun
  rw [targets_eq]
  cases hts : targetsS c.lists with
  | nil => exact runs_pure_judged _ _ _
  | cons t ts =>
    simp only [idle_eq]
    by_cases ha : ∀ x ∈ t :: ts, idleS c.lists x ≠ none
    · have ha' : ((t :: ts).all fun x => (idleS c.lists x).isSome) = true := by
        simp only [List.all_eq_true, Option.isSome_iff_ne_none]
        exact ha
      rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
      simp only [ha', ↓reduceIte]
      exact runs_pure_judged _ _ _
    · have ha' : ((t :: ts).all fun x => (idleS c.lists x).isSome) = false := by
        cases hall : (t :: ts).all fun x => (idleS c.lists x).isSome with
        | false => rfl
        | true =>
          exfalso
          apply ha
          intro x hx
          exact Option.isSome_iff_ne_none.mp (List.all_eq_true.mp hall x hx)
      rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]
      simp only [ha', Bool.false_eq_true, ↓reduceIte, phase2_eq]
      refine
        runs_ask _ Admit.Response.compile? _ (fit_compile _ _) (fun _ => rfl) _ _ _ _ _
          fun a rest => ?_
      rcases a with k | cp
      · simp only [causeStop_eq]
        exact runs_pure_judged _ _ _
      · simp only
        rw [Plan.runs_bind_some]
        constructor
        · rintro ⟨e₁, e₂, rs, rfl, hl, hp⟩
          obtain ⟨rfl, hj⟩ := (runs_pure_judged _ _ _).mp hp
          exact ⟨rs, by simpa using (runs_loop _ _ _ _ _ _ _ _).mp hl, hj⟩
        · rintro ⟨rs, hl, rfl⟩
          exact ⟨rest, [], rs, by simp, (runs_loop _ _ _ _ _ _ _ _).mpr hl, .done _⟩

/-- A10 `judgeExact`. -/
theorem judge_exact (h : ByteArray → String) (lim : Plan.Limits) (p : Judge.VProfile) (dir : String)
    (rev : Option String) (evs : Evs) (j : Judged) :
    Plan.Runs (judge h lim p dir rev) evs (some j) ↔ JudgeRun h lim p dir rev evs j := by
  unfold judge JudgeRun
  rw [Plan.runs_bind_some]
  refine exists_congr fun evs₁ => exists_congr fun evs₂ => exists_congr fun r => ?_
  rw [runs_global]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  cases r with
  | error g => exact runs_pure_judged _ _ _
  | ok c => exact runs_judgeEntries h lim p c evs₂ j

theorem loop_prefix (h : ByteArray → String) (lim : Plan.Limits) (p : Judge.VProfile) (c : Ctx)
    (cp : Compiled) :
    ∀ (ts : List Plan.Target) (evs : Evs) (rs : List (Admit.Outcome × List String)),
      LoopRun h lim p c cp ts evs rs →
        rs.length ≤ ts.length ∧
          (rs.length < ts.length → ∃ x, rs.getLast? = some x ∧ infraS x.1 = true)
  | [], evs, rs, hl => by
    obtain ⟨-, rfl⟩ := hl
    simp
  | t :: ts, evs, rs, hl => by
    obtain ⟨e₁, e₂, o, -, -, hr⟩ := hl
    cases hi : infraS o.1 with
    | true =>
      simp only [hi, ↓reduceIte] at hr
      obtain ⟨-, rfl⟩ := hr
      exact ⟨by simp, fun _ => ⟨o, rfl, hi⟩⟩
    | false =>
      simp only [hi, Bool.false_eq_true, ↓reduceIte] at hr
      obtain ⟨rest, hl', rfl⟩ := hr
      obtain ⟨hle, hlt⟩ := loop_prefix h lim p c cp ts e₂ rest hl'
      refine
        ⟨by
          simp only [List.length_cons]; omega, fun hs => ?_⟩
      simp only [List.length_cons] at hs
      obtain ⟨x, hx, hxi⟩ := hlt (by omega)
      cases rest with
      | nil => simp at hx
      | cons y ys =>
        exact
          ⟨x, by
            rw [List.getLast?_cons_cons]; exact hx, hxi⟩

theorem filterMap_all {α β : Type} (f : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, f x ≠ none) → (l.filterMap f).length = l.length
  | [], _ => rfl
  | x :: l, hl => by
    have hx := hl x (List.mem_cons_self ..)
    have ih := filterMap_all f l fun y hy => hl y (List.mem_cons_of_mem _ hy)
    cases hfx : f x with
    | none => exact absurd hfx hx
    | some b => simp [hfx, ih]

/-- A10 `judgeResults`. -/
theorem judge_results (h : ByteArray → String) (lim : Plan.Limits) (p : Judge.VProfile)
    (dir : String) (rev : Option String) (evs : Evs) (c : Ctx) (pid : String)
    (rs : List (Admit.Outcome × List String))
    (hr : Plan.Runs (judge h lim p dir rev) evs (some (.results c pid rs))) :
    pid = p.id ∧
      rs.length ≤ (targetsS c.lists).length ∧
      (rs.length < (targetsS c.lists).length → ∃ x, rs.getLast? = some x ∧ infraS x.1 = true) := by
  obtain ⟨-, e₂, r, -, -, hm⟩ := (judge_exact h lim p dir rev evs _).mp hr
  cases r with
  | error g =>
    obtain ⟨-, hj⟩ := hm
    cases hj
  | ok c' =>
    simp only [JudgedRun] at hm
    cases hts : targetsS c'.lists with
    | nil =>
      rw [hts] at hm
      dsimp only at hm
      obtain ⟨-, hj⟩ := hm
      cases hj
    | cons t ts =>
      rw [hts] at hm
      dsimp only at hm
      by_cases ha : ∀ x ∈ t :: ts, idleS c'.lists x ≠ none
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ha)] at hm
        obtain ⟨-, hj⟩ := hm
        simp only [Judged.results.injEq] at hj
        obtain ⟨rfl, rfl, rfl⟩ := hj
        rw [hts]
        have hlen :
          ((t :: ts).filterMap fun x =>
                (idleS c.lists x).map fun o => (o, ([] : List String))).length =
            (t :: ts).length :=
          filterMap_all _ (t :: ts) fun x hx => by
            have hne := ha x hx
            cases hix : idleS c.lists x with
            | none => exact absurd hix hne
            | some o => simp
        refine
          ⟨rfl, Nat.le_of_eq hlen, fun hs => by
            rw [hlen] at hs; omega⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ha)] at hm
        obtain ⟨a, rest, -, hp⟩ := hm
        rcases a with k | cp
        · obtain ⟨-, hj⟩ := hp
          cases hj
        · obtain ⟨rs', hl, hj⟩ := hp
          simp only [Judged.results.injEq] at hj
          obtain ⟨rfl, rfl, rfl⟩ := hj
          rw [hts]
          exact ⟨rfl, loop_prefix h lim p c cp (t :: ts) rest rs hl⟩

/-- A10 + R4 `textExact`. -/
theorem text_exact (j : Judged) (evs : Evs) (code : UInt32)
    (hr : Plan.Runs (writeJudged j) evs (some code)) :
    (∀ x ∈ evs, WriteS x.1) ∧
      OutS evs = FvdepAudit.Index.Command.Spec.Out (Judged.text j).1 ∧
      ErrS evs = FvdepAudit.Index.Command.Spec.Out (Judged.text j).2.1 ∧
      code = (Judged.text j).2.2 := by
  cases j with
  | global g =>
    simp only [writeJudged] at hr
    cases g with
    | refused ls =>
      obtain ⟨rfl, rfl⟩ := (runs_gstop _ _ _).mp hr
      refine ⟨by simp [WriteS], ?_, ?_, rfl⟩ <;>
        simp [OutS, ErrS, outOf, errOf, Judged.text, FvdepAudit.Index.Command.Spec.Out,
          refusedLine_eq]
    | fail l =>
      obtain ⟨rfl, rfl⟩ := (runs_gstop _ _ _).mp hr
      refine ⟨by simp [WriteS], ?_, ?_, rfl⟩ <;>
        simp [OutS, ErrS, outOf, errOf, Judged.text, FvdepAudit.Index.Command.Spec.Out]
  | empty =>
    simp only [writeJudged, FvdepCore.Index.Command.stop, List.isEmpty_cons, Bool.false_eq_true,
      ↓reduceIte, FvdepAudit.Index.Command.Proof.runs_last (Plan.fits_err _), lines_eq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨by simp [WriteS], ?_, ?_, rfl⟩ <;>
      simp [OutS, ErrS, outOf, errOf, Judged.text, FvdepAudit.Index.Command.Spec.Out]
  | build l =>
    simp only [writeJudged] at hr
    obtain ⟨rfl, rfl⟩ :=
      (FvdepAudit.Index.Command.Proof.runs_stop _ (List.cons_ne_nil _ _) _ _).mp hr
    refine ⟨by simp [WriteS], ?_, ?_, rfl⟩ <;>
      simp [OutS, ErrS, outOf, errOf, Judged.text, FvdepAudit.Index.Command.Spec.Out]
  | results c pid rs =>
    obtain ⟨rfl, rfl⟩ := (runs_finish _ _ _ _ _).mp hr
    refine ⟨by simp [WriteS], ?_, ?_, rfl⟩ <;> simp [OutS, ErrS, outOf, errOf, Judged.text]

end FvdepAudit.Grow.Admission.Proof

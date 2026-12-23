import FvdepAudit.Grow.Next.Proof.Allowed
import FvdepAudit.Grow.Next.Proof.Sel

/-! `fvdep-grow next` against its relations (contract `docs/contracts/U13-growth.md` C3, E5, G2,
I5, I7, B6, S1, S4–S6): a completed run = `NextRun`, an interrupted run a prefix of one — over any
base read (`planWith`), so over G2's (`plan`). -/

namespace FvdepAudit.Grow.Next.Proof

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Next FvdepCore.Index
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Next.Spec FvdepAudit.Grow.Run.Proof
open FvdepAudit.Index.Command.Proof (runs_fit runs_extends)
open FvdepAudit.Grow.Rank.Proof (statusCause_ok bodyCause_ok)

theorem runs_atNow (base : Plan (Except Outcome IndexFile)) (root : String) (cfg : Config)
    (st : State) (snap : Option Snapshot) (evs : Evs) (res : Outcome) :
    Plan.Runs (atNow base root cfg st snap) evs (some res) ↔
      NowRun base root cfg st snap evs res := by
  unfold atNow NowRun
  refine runs_ask _ _ Grow.Response.now fit_now (fun _ => rfl) _ _ evs res _ fun now rest => ?_
  cases clockStop st now with
  | some m => exact runs_out _ rest res
  | none => exact runs_selectRun base root cfg st snap now rest res

theorem runs_withSnapshot (sha : ByteArray → String) (root : String) (st : State)
    (k : Option Snapshot → Plan Outcome) (evs : Evs) (res : Outcome)
    (P : Option Snapshot → Evs → Prop)
    (hk : ∀ snap rest, Plan.Runs (k snap) rest (some res) ↔ P snap rest) :
    Plan.Runs (withSnapshot sha root st k) evs (some res) ↔ SnapRun sha root st evs res P := by
  unfold withSnapshot SnapRun
  rcases st.ranking with _ | d
  · exact hk none evs
  · dsimp only
    rw [runs_fit (fits_file _ _ _)]
    refine exists_congr fun o => exists_congr fun rest => and_congr_right fun _ => ?_
    dsimp only
    cases readSnapshot sha d o with
    | valid s => exact hk (some s) rest
    | absent => exact runs_out _ rest res
    | damaged why => exact runs_out _ rest res

theorem runs_stateRun (sha : ByteArray → String) (base : Plan (Except Outcome IndexFile))
    (root : String) (st : State) (evs : Evs) (res : Outcome) :
    Plan.Runs (withConfig root .pure fun cfg => withSnapshot sha root st (atNow base root cfg st))
        evs (some res) ↔
      StateRun sha base root st evs res := by
  unfold StateRun
  refine runs_withConfig root _ _ evs res _ _ (fun o rest => runs_out o rest res) fun cfg rest => ?_
  exact
    runs_withSnapshot sha root st _ rest res _ fun snap rest2 =>
      runs_atNow base root cfg st snap rest2 res

theorem runs_run (sha : ByteArray → String) (base : String → Plan (Except Outcome IndexFile))
    (root : String) (evs : Evs) (res : Outcome) :
    Plan.Runs (run sha base root) evs (some res) ↔ BodyRun sha base root evs res := by
  unfold run BodyRun
  rw [runs_fit (fits_file _ _ _)]
  refine exists_congr fun o => exists_congr fun rest => and_congr_right fun _ => ?_
  dsimp only
  cases readState o with
  | damaged why => exact runs_out _ rest res
  | absent => exact runs_stateRun sha (base root) root State.empty rest res
  | valid st => exact runs_stateRun sha (base root) root st rest res

/-- C3: a completed run of `next` over the base read `base` = `NextRun` over it. -/
theorem planWith_exact (sha : ByteArray → String) (base : String → Plan (Except Outcome IndexFile))
    (evs : Evs) (code : UInt32) :
    Plan.Runs (Next.planWith sha base) evs (some code) ↔ NextRun sha base evs code := by
  unfold Next.planWith NextRun
  rw [Plan.runs_bind_some]
  refine
    exists_congr fun evs₁ =>
      exists_congr fun evs₂ =>
        exists_congr fun r => and_congr_right fun _ => and_congr (runs_rooted false evs₁ r) ?_
  cases r with
  | dir root =>
    dsimp only
    rw [Plan.runs_bind_some]
    exact
      exists_congr fun evs₃ =>
        exists_congr fun evs₄ =>
          exists_congr fun o =>
            and_congr_right fun _ =>
              and_congr (runs_run sha base root evs₃ o) (runs_emit o evs₄ code)
  | absent root =>
    dsimp only
    rw [Plan.runs_bind_some]
    exact
      exists_congr fun evs₃ =>
        exists_congr fun evs₄ =>
          exists_congr fun o =>
            and_congr_right fun _ =>
              and_congr (runs_atNow (base root) root Config.defaults State.empty none evs₃ o)
                (runs_emit o evs₄ code)
  | stop o => exact runs_emit o evs₂ code

theorem expired_eq (st : State) (now : Nat) :
    expired st now = st.attempts.filter fun a => a.ended = none ∧ a.lease ≤ now := by
  unfold expired
  refine List.filter_congr fun a _ => ?_
  cases a.ended <;> simp

/-- C3 (`nextReport`): the result's lines = `nextLinesS`. -/
theorem next_report (st : State) (now : Nat) (o : Out Registry.Doc) :
    Next.report st now o = nextLinesS st now o := by
  unfold Next.report nextLinesS
  rw [expired_eq]
  rcases o with ⟨skips, res⟩
  cases res <;> rfl

/-- I2 + I5 + I7 (`fetchShape`): a completed registry request = `AnswerRun`. -/
theorem fetch_shape (dir : String) (r : Req) (evs : Evs) (a : Answer Registry.Doc) :
    Plan.Runs (fetchAnswer dir r) evs (some a) → AnswerRun dir r evs a := by
  intro h
  unfold fetchAnswer at h
  replace h :=
    (runs_ask _ Grow.Response.http? Grow.Response.http (fit_http _ _ _ _) (fun _ => rfl) _ _ evs a _
          fun _ _ => Iff.rfl).mp
      h
  obtain ⟨o, rest, rfl, h⟩ := h
  refine ⟨o, rest, rfl, ?_⟩
  split at h
  · rename_i c hc
    obtain ⟨rfl, hr⟩ := (Plan.runs_pure_iff _ _ _).mp h
    refine Or.inr ⟨?_, rfl, c, Option.some.inj hr⟩
    rintro ⟨code, hs⟩
    rw [Registry.accepts, (statusCause_ok _ _ _).mpr hs] at hc
    cases hc
  · rename_i code hc
    rw [runs_fit (fits_file _ _ _)] at h
    obtain ⟨fo, rest', rfl, h⟩ := h
    dsimp only at h
    refine Or.inl ⟨code, fo, (statusCause_ok _ _ _).mp hc, ?_⟩
    split at h
    · rename_i c hb
      obtain ⟨rfl, hr⟩ := (Plan.runs_pure_iff _ _ _).mp h
      refine ⟨rfl, Or.inr ⟨?_, c, Option.some.inj hr⟩⟩
      rintro ⟨b, hb'⟩
      rw [(bodyCause_ok _ _ _).mpr hb'] at hb
      cases hb
    · rename_i b hb
      obtain ⟨rfl, hr⟩ := (Plan.runs_pure_iff _ _ _).mp h
      exact ⟨rfl, Or.inl ⟨b, (bodyCause_ok _ _ _).mp hb, Option.some.inj hr⟩⟩

/-- C3 (`nextOrder`): a completed run of `next` = `NextRun` over G2's base read. -/
theorem next_exact (sha : ByteArray → String) (evs : Evs) (code : UInt32) :
    Plan.Runs (Next.plan sha) evs (some code) ↔ NextRun sha Base.read evs code :=
  planWith_exact sha Base.read evs code

/-- C3 (`nextPrefix`): an interrupted run of `next` = a prefix of a completed one. -/
theorem next_prefix (sha : ByteArray → String) (evs : Evs)
    (h : Plan.Runs (Next.plan sha) evs none) :
    ∃ rest code, NextRun sha Base.read (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := runs_extends h
  exact ⟨rest, code, (next_exact sha _ code).mp hc⟩

end FvdepAudit.Grow.Next.Proof

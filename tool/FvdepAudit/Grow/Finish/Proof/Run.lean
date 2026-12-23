import FvdepAudit.Grow.Finish.Proof.Bridge
import FvdepAudit.Grow.Overview.Proof

/-! `fvdep-grow finish` + `attach` against their relations (contract
`docs/contracts/U13-growth.md` A2, A4, A6, A8, B6, F1, F3, R3, S1, S4, S5): a completed run =
`FinishRun`, an interrupted run a prefix of one. -/

namespace FvdepAudit.Grow.Finish.Proof

open FvdepCore FvdepCore.Grow
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Finish.Spec FvdepAudit.Grow.Run.Proof
  FvdepAudit.Grow.Overview.Spec FvdepAudit.Grow.Drop.Spec
open FvdepAudit.Index.Command.Proof (runs_fit runs_extends)
open FvdepAudit.Grow.Overview.Proof (runs_out)

/-- A6 + A8 past the preflight = `AdmittedS`: the listings, R3's intake, A2's commit. -/
theorem runs_admitted (sha : ByteArray → String) (root : String) (cfg : Config) (m : Finish.Mode)
    (n : Nat) (evs : Evs) (res : Outcome) :
    Plan.Runs (Finish.admitted sha root cfg m n) evs (some res) ↔
      AdmittedS sha root cfg m n evs res := by
  unfold Finish.admitted AdmittedS
  refine
    FvdepAudit.Grow.Overview.Proof.runs_dirsOf root n _ evs res
      (fun d rest =>
        DropS sha root n rest res fun items rest2 =>
          CommitOnRun root ⟨some cfg.minFree, true⟩ (fun _ => true)
            (fun rest3 => rest3 = [] ∧ res = refusal [internalText "the state's read"])
            (decideS cfg m n items d) rest2 res)
      fun d rest => ?_
  refine FvdepAudit.Grow.Drop.Proof.runs_intake sha root n _ rest res _ fun items rest2 => ?_
  have hd : Finish.decide cfg m n items d = decideS cfg m n items d :=
    funext fun st => funext fun now => decide_eq cfg m n items d st now
  show
    Plan.Runs
        (commitOn root ⟨some cfg.minFree, true⟩ (fun _ => true)
          (.pure (refusal [internalText "the state's read"])) (Finish.decide cfg m n items d))
        rest2 (some res) ↔
      _
  rw [hd,
    runs_commitOn root _ (fun _ => true) _ _ rest2 res
      (fun rest3 => rest3 = [] ∧ res = refusal [internalText "the state's read"]) fun rest3 =>
      runs_out _ rest3 res]

/-- The preflight = `FromS`. -/
theorem runs_fromState (sha : ByteArray → String) (root : String) (m : Finish.Mode) (n : Nat)
    (st : State) (evs : Evs) (res : Outcome) :
    Plan.Runs (Finish.fromState sha root m n st) evs (some res) ↔
      FromS sha root m n st evs res := by
  unfold Finish.fromState FromS
  refine runs_withConfig root _ _ evs res _ _ (fun o rest => runs_out o rest res) fun cfg rest => ?_
  refine
    runs_ask _ Grow.Response.now? Grow.Response.now fit_now (fun _ => rfl) _ _ rest res _
      fun now rest2 => ?_
  cases clockStop st now with
  | some l => exact runs_out _ rest2 res
  | none =>
    dsimp only
    rw [exists_fence, ← attaches_eq]
    cases fence m.attaches st.attempts n now with
    | error s => exact runs_out _ rest2 res
    | ok a => exact runs_admitted sha root cfg m n rest2 res

/-- Over the root = `RunS`. -/
theorem runs_run (sha : ByteArray → String) (root : String) (m : Finish.Mode) (n : Nat) (evs : Evs)
    (res : Outcome) :
    Plan.Runs (Finish.run sha root m n) evs (some res) ↔ RunS sha root m n evs res := by
  unfold Finish.run RunS
  rw [runs_fit (fits_file _ _ _)]
  refine exists_congr fun o => exists_congr fun rest => and_congr_right fun _ => ?_
  dsimp only
  cases readState o with
  | damaged why => exact runs_out _ rest res
  | absent => exact runs_fromState sha root m n State.empty rest res
  | valid st => exact runs_fromState sha root m n st rest res

/-- A6 + A8 (`finishOrder`): a completed run of `finish <n> …` | `attach <n>` = `FinishRun`. -/
theorem finish_exact (sha : ByteArray → String) (m : Finish.Mode) (n : Nat) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (Finish.plan sha m n) evs (some code) ↔ FinishRun sha m n evs code := by
  unfold Finish.plan FinishRun
  rw [Plan.runs_bind_some]
  refine
    exists_congr fun evs₁ =>
      exists_congr fun evs₂ =>
        exists_congr fun r => and_congr_right fun _ => and_congr (runs_rooted true evs₁ r) ?_
  cases r with
  | dir root =>
    dsimp only
    rw [Plan.runs_bind_some]
    exact
      exists_congr fun evs₃ =>
        exists_congr fun evs₄ =>
          exists_congr fun o =>
            and_congr_right fun _ =>
              and_congr (runs_run sha root m n evs₃ o) (runs_emit o evs₄ code)
  | absent _ => exact runs_emit _ evs₂ code
  | stop o => exact runs_emit o evs₂ code

/-- A6 + A8 (`finishPrefix`): an interrupted run of `finish <n> …` | `attach <n>` = a prefix of a
completed one. -/
theorem finish_prefix (sha : ByteArray → String) (m : Finish.Mode) (n : Nat) (evs : Evs)
    (h : Plan.Runs (Finish.plan sha m n) evs none) :
    ∃ rest code, FinishRun sha m n (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := runs_extends h
  exact ⟨rest, code, (finish_exact sha m n _ code).mp hc⟩

end FvdepAudit.Grow.Finish.Proof

import FvdepAudit.Workflow.Check.Proof.Entries

/-! The check plan's claims (contract `docs/contracts/U8-workflow.md` C2, C8, O1): a complete run =
`CheckRun` (`checkOrder`), an interrupted run = a prefix of one (`checkPrefix`). -/

namespace FvdepAudit.Workflow.Check.Proof

open Lean FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Judge
open FvdepCore.Index FvdepCore.Workflow FvdepCore.Workflow.Check FvdepAudit.Workflow.Check.Spec
open FvdepAudit.Index.Command.Proof (runs_fit runs_then)
open FvdepAudit.Index.Command.Spec (Out)

theorem runs_finish (c : Ctx) (t : String) (outs : List (FvdepCore.Manifest.Entry × ModOut))
    (evs : Evs) (code : UInt32) :
    Plan.Runs (finish c t outs) evs (some code) ↔ Finished c t outs evs code := by
  unfold finish Finished
  simp only
  rw [runs_then (Plan.fits_out _)]
  simp only [lines_eq, FvdepCore.Index.Command.stop]
  by_cases he : (render c t outs).2.1 = []
  · simp only [he, List.isEmpty_nil, ↓reduceIte]
    constructor
    · rintro ⟨rest, rfl, hr⟩
      rw [Plan.runs_pure_iff] at hr
      obtain ⟨rfl, hr⟩ := hr
      exact ⟨rfl, Option.some.inj hr⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], rfl, Plan.Runs.done _⟩
  · have hb : (render c t outs).2.1.isEmpty = false := List.isEmpty_eq_false_iff.mpr he
    simp only [hb, Bool.false_eq_true, ↓reduceIte, he]
    constructor
    · rintro ⟨rest, rfl, hr⟩
      rw [runs_then (Plan.fits_err _)] at hr
      obtain ⟨rest2, rfl, hr⟩ := hr
      rw [Plan.runs_pure_iff] at hr
      obtain ⟨rfl, hr⟩ := hr
      exact ⟨by simp, Option.some.inj hr⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨[(.err (Out (render c t outs).2.1), .done)], rfl, ?_⟩
      rw [runs_then (Plan.fits_err _)]
      exact ⟨[], by simp, Plan.Runs.done _⟩

/-- U8 C2–C11: a completed run of `fvdep check` = exactly a run written apart (`CheckRun`). -/
theorem check_exact (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs) (code : UInt32) :
    Plan.Runs (Check.plan h lim a) evs (some code) ↔ CheckRun h lim a evs code := by
  unfold Check.plan CheckRun
  rw [Plan.runs_bind_some]
  refine exists_congr fun evs₁ => exists_congr fun evs₂ => exists_congr fun r => ?_
  refine and_congr_right fun _ => ?_
  rw [runs_preflight]
  refine and_congr_right fun _ => ?_
  cases r with
  | error st =>
    simp only
    rw [FvdepAudit.Index.Command.Proof.runs_stop _ (List.cons_ne_nil _ _)]
    rfl
  | ok c =>
    simp only
    rw [Plan.runs_bind_some]
    refine exists_congr fun evs₃ => exists_congr fun evs₄ => exists_congr fun outs => ?_
    refine and_congr_right fun _ => ?_
    rw [runs_loop]
    refine and_congr_right fun _ => ?_
    rw [runs_ask _ Workflow.Response.clock? Workflow.Response.clock fit_clock (fun _ => rfl) _ _
        evs₄ code (fun t rest => Finished c t outs rest code) fun t rest =>
        runs_finish c t outs rest code]
    rfl

/-- U8 C2: an interrupted run of `fvdep check` = a prefix of a complete one. -/
theorem check_prefix (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs)
    (hr : Plan.Runs (Check.plan h lim a) evs none) :
    ∃ rest code, CheckRun h lim a (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := FvdepAudit.Index.Command.Proof.runs_extends hr
  exact ⟨rest, code, (check_exact h lim a _ code).mp hc⟩

end FvdepAudit.Workflow.Check.Proof

import FvdepAudit.Doc.Proof.Rules
import FvdepAudit.Workflow.Check.Proof.Entries
import FvdepAudit.Workflow.Check.Proof.Report

/-! The check plan's claims (contract `docs/contracts/U8-workflow.md` C2, C8, O1): a complete run =
`CheckRun` (`checkOrder`), an interrupted run = a prefix of one (`checkPrefix`). -/

namespace FvdepAudit.Workflow.Check.Proof

open Lean FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Judge
open FvdepCore.Doc.Answer (jsonLine)
open FvdepCore.Index FvdepCore.Workflow FvdepCore.Workflow.Check FvdepAudit.Workflow.Check.Spec
open FvdepAudit.Index.Command.Proof (runs_fit runs_then)
open FvdepAudit.Index.Command.Spec (Out)

/-- C2's stop: its line, exit 2; `--json`: then its envelope. -/
theorem runs_stopped (json : Bool) (st : Stop) (evs : Evs) (code : UInt32) :
    Plan.Runs (stopped json st) evs (some code) ↔ Stopped json st evs ∧ code = 2 := by
  unfold stopped Stopped
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [FvdepAudit.Index.Command.Proof.runs_stop _ (List.cons_ne_nil _ _)]
    rfl
  | true =>
    simp only [↓reduceIte]
    rw [runs_then (Plan.fits_err _)]
    simp only [lines_eq]
    constructor
    · rintro ⟨rest, rfl, hr⟩
      rw [runs_then (Plan.fits_outBytes _)] at hr
      obtain ⟨rest2, rfl, hr⟩ := hr
      rw [Plan.runs_pure_iff] at hr
      obtain ⟨rfl, hr⟩ := hr
      exact ⟨rfl, Option.some.inj hr⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨_, rfl, ?_⟩
      rw [runs_then (Plan.fits_outBytes _)]
      exact ⟨[], rfl, Plan.Runs.done _⟩

/-- O2 + J2: the clock's refusal after the loop — each cause's line, then the clock's, exit 2;
`--json`: then the earliest cause's stop envelope. -/
theorem runs_clockStopped (json : Bool) (errs : List Stop) (evs : Evs) (code : UInt32) :
    Plan.Runs (clockStopped json errs) evs (some code) ↔ ClockStopped json errs evs ∧ code = 2 := by
  unfold clockStopped ClockStopped
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [FvdepAudit.Index.Command.Proof.runs_stop _ (by simp)]
    rfl
  | true =>
    simp only [↓reduceIte]
    rw [runs_then (Plan.fits_err _)]
    simp only [lines_eq]
    constructor
    · rintro ⟨rest, rfl, hr⟩
      rw [runs_then (Plan.fits_outBytes _)] at hr
      obtain ⟨rest2, rfl, hr⟩ := hr
      rw [Plan.runs_pure_iff] at hr
      obtain ⟨rfl, hr⟩ := hr
      exact ⟨rfl, Option.some.inj hr⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨_, rfl, ?_⟩
      rw [runs_then (Plan.fits_outBytes _)]
      exact ⟨[], rfl, Plan.Runs.done _⟩

/-- C8's writes over the report: text, or `--json`'s stderr + envelope. -/
theorem runs_finish (json : Bool) (c : Ctx) (t : String)
    (outs : List (FvdepCore.Manifest.Entry × ModOut)) (evs : Evs) (code : UInt32) :
    Plan.Runs (finish json c t outs) evs (some code) ↔ Finished json c t outs evs code := by
  unfold finish Finished
  simp only
  by_cases hu : FvdepCore.Doc.isUtc t = true
  case neg =>
    have hf : FvdepCore.Doc.isUtc t = false := by simpa using hu
    have hU : ¬FvdepAudit.Doc.Spec.UtcText t := fun h =>
      hu ((FvdepAudit.Doc.Proof.isUtc_iff t).mpr h)
    simp only [hf, Bool.not_false, ↓reduceIte, hU, not_false_eq_true, true_and, false_and, or_false]
    rw [runs_clockStopped]
    simp only [errOf_eq]
  have hU : FvdepAudit.Doc.Spec.UtcText t := (FvdepAudit.Doc.Proof.isUtc_iff t).mp hu
  simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hU, not_true_eq_false, false_and,
    true_and, false_or]
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runs_then (Plan.fits_out _)]
    simp only [lines_eq, FvdepCore.Index.Command.stop]
    by_cases he : (present (report c t outs)).2.1 = []
    · simp only [he, List.isEmpty_nil, ↓reduceIte]
      constructor
      · rintro ⟨rest, rfl, hr⟩
        rw [Plan.runs_pure_iff] at hr
        obtain ⟨rfl, hr⟩ := hr
        exact ⟨rfl, Option.some.inj hr⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨[], rfl, Plan.Runs.done _⟩
    · have hb : (present (report c t outs)).2.1.isEmpty = false := List.isEmpty_eq_false_iff.mpr he
      simp only [hb, Bool.false_eq_true, ↓reduceIte, he]
      constructor
      · rintro ⟨rest, rfl, hr⟩
        rw [runs_then (Plan.fits_err _)] at hr
        obtain ⟨rest2, rfl, hr⟩ := hr
        rw [Plan.runs_pure_iff] at hr
        obtain ⟨rfl, hr⟩ := hr
        exact ⟨by simp, Option.some.inj hr⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨[(.err (Out (present (report c t outs)).2.1), .done)], rfl, ?_⟩
        rw [runs_then (Plan.fits_err _)]
        exact ⟨[], by simp, Plan.Runs.done _⟩
  | true =>
    simp only [↓reduceIte]
    have last :
      Plan.Runs
          (.step (.outBytes (jsonLine (envelope (report c t outs)))) fun _ =>
            .pure (envelope (report c t outs)).exit.code)
          evs (some code) ↔
        evs = [(.outBytes (jsonLine (envelope (report c t outs))), .done)] ∧
          code = (envelope (report c t outs)).exit.code := by
      rw [runs_then (Plan.fits_outBytes _)]
      constructor
      · rintro ⟨rest, rfl, hr⟩
        rw [Plan.runs_pure_iff] at hr
        obtain ⟨rfl, hr⟩ := hr
        exact ⟨rfl, Option.some.inj hr⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨[], rfl, Plan.Runs.done _⟩
    by_cases he : (present (report c t outs)).2.1 = []
    · simp only [he, List.isEmpty_nil, ↓reduceIte, List.nil_append]
      exact last
    · have hb : (present (report c t outs)).2.1.isEmpty = false := List.isEmpty_eq_false_iff.mpr he
      simp only [hb, Bool.false_eq_true, ↓reduceIte, he]
      rw [runs_then (Plan.fits_err _)]
      simp only [lines_eq]
      constructor
      · rintro ⟨rest, rfl, hr⟩
        rw [runs_then (Plan.fits_outBytes _)] at hr
        obtain ⟨rest2, rfl, hr⟩ := hr
        rw [Plan.runs_pure_iff] at hr
        obtain ⟨rfl, hr⟩ := hr
        exact ⟨rfl, Option.some.inj hr⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨_, rfl, ?_⟩
        rw [runs_then (Plan.fits_outBytes _)]
        exact ⟨[], rfl, Plan.Runs.done _⟩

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
    exact runs_stopped a.json st evs₂ code
  | ok c =>
    simp only
    rw [Plan.runs_bind_some]
    refine exists_congr fun evs₃ => exists_congr fun evs₄ => exists_congr fun outs => ?_
    refine and_congr_right fun _ => ?_
    rw [runs_loop]
    refine and_congr_right fun _ => ?_
    rw [runs_ask _ Workflow.Response.clock? Workflow.Response.clock fit_clock (fun _ => rfl) _ _
        evs₄ code (fun t rest => Finished a.json c t outs rest code) fun t rest =>
        runs_finish a.json c t outs rest code]
    rfl

/-- U8 C2: an interrupted run of `fvdep check` = a prefix of a complete one. -/
theorem check_prefix (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs)
    (hr : Plan.Runs (Check.plan h lim a) evs none) :
    ∃ rest code, CheckRun h lim a (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := FvdepAudit.Index.Command.Proof.runs_extends hr
  exact ⟨rest, code, (check_exact h lim a _ code).mp hc⟩

end FvdepAudit.Workflow.Check.Proof

import FvdepAudit.Workflow.Report.Proof.Show

/-! `fvdep brief`'s runs (contract `docs/contracts/U8-workflow.md` R4): a complete run = `BriefRun`
(R4's lookup over R3's resolution: `runs_resolve`), an interrupted run = a prefix of one. -/

namespace FvdepAudit.Workflow.Report.Proof

open FvdepCore FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Limits)
open FvdepCore.Workflow.Report (TargetArgs)
open FvdepAudit.Workflow.Report.Spec
open FvdepAudit.Workflow.Check.Spec (Evs)

theorem runs_briefServed (h : ByteArray → String) (lim : Limits) (m : Ids.ModuleId)
    (v : Option Ids.EntryVersion) :
    ContOk (FvdepCore.Workflow.Report.briefServed h lim m v) (BriefServedRun h lim m v) := by
  intro c i s evs code
  unfold FvdepCore.Workflow.Report.briefServed BriefServedRun
  cases FvdepCore.Workflow.Report.find i m v with
  | unknown => exact runs_textStop _ evs code
  | removed r => exact runs_textStop _ evs code
  | active o =>
    exact
      runs_resolve runs_textStop (fun x evs2 code2 => runs_out0 _ evs2 code2) h lim 0 c i s o evs
        code

/-- U8 R4: a completed run of `fvdep brief` = exactly `BriefRun`. -/
theorem brief_exact (h : ByteArray → String) (lim : Limits) (a : TargetArgs) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.briefPlan h lim a) evs (some code) ↔
      BriefRun h lim a evs code := by
  unfold FvdepCore.Workflow.Report.briefPlan BriefRun
  cases Ids.ModuleRef.parse a.target with
  | none => exact runs_textStop _ evs code
  | some r =>
    exact runs_select runs_textStop (runs_briefServed h lim r.id r.version) lim a.project evs code

/-- U8 R4: an interrupted run of `fvdep brief` = a prefix of a complete one. -/
theorem brief_prefix (h : ByteArray → String) (lim : Limits) (a : TargetArgs) (evs : Evs)
    (hr : Plan.Runs (FvdepCore.Workflow.Report.briefPlan h lim a) evs none) :
    ∃ rest code, BriefRun h lim a (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := FvdepAudit.Index.Command.Proof.runs_extends hr
  exact ⟨rest, code, (brief_exact h lim a _ code).mp hc⟩

end FvdepAudit.Workflow.Report.Proof

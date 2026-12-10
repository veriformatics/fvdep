import FvdepAudit.Workflow.Check.Proof.Preflight
import FvdepAudit.Workflow.Check.Proof.Pure
import FvdepAudit.Workflow.Report.Spec

/-! R's runs (contract `docs/contracts/U8-workflow.md` R1 + R2): R1's selection = `SelectRun` for
every stop + continuation whose runs are their relations; `list`'s complete run = `ListRun`, an
interrupted one a prefix of one. -/

namespace FvdepAudit.Workflow.Report.Proof

open FvdepCore FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Limits jsonLine)
open FvdepCore.Workflow.Report (ListArgs Row)
open FvdepAudit.Workflow.Report.Spec
open FvdepAudit.Workflow.Check.Spec (Evs projectS manifestTextS manifestOfS libraryOfS snapStopS)
open FvdepAudit.Workflow.Check.Proof (lines_eq fits_file fits_project fits_parse fits_snapshot
  projectDir_eq manifestText_eq manifestOf_eq snapStop_eq libraryOf_eq internalStop_eq)
open FvdepAudit.Index.Command.Proof (runs_fit runs_then runs_stop)
open FvdepAudit.Index.Command.Spec (Out)

/-- A stop whose runs are `S`. -/
abbrev StopOk (stop : Stop → Plan UInt32) (S : StopRel) : Prop :=
  ∀ st evs code, Plan.Runs (stop st) evs (some code) ↔ S st evs code

/-- A continuation whose runs are `K`. -/
abbrev ContOk (k : Ids.Commit → FvdepCore.Index.IndexFile → FvdepCore.Oracle.Snap → Plan UInt32)
    (K : ContRel) : Prop := ∀ c i s evs code, Plan.Runs (k c i s) evs (some code) ↔ K c i s evs code

theorem runs_after {stop : Stop → Plan UInt32}
    {k : Ids.Commit → FvdepCore.Index.IndexFile → FvdepCore.Oracle.Snap → Plan UInt32} {S : StopRel}
    {K : ContRel} (hS : StopOk stop S) (hK : ContOk k K) (s : FvdepCore.Oracle.Snap) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.afterNotice stop k s) evs (some code) ↔
      AfterNotice S K s evs code := by
  unfold FvdepCore.Workflow.Report.afterNotice AfterNotice
  rw [libraryOf_eq]
  cases libraryOfS s with
  | error st => exact hS st evs code
  | ok i =>
    simp only
    cases Ids.Commit.parse s.commit with
    | none =>
      rw [internalStop_eq]
      exact hS _ evs code
    | some c => exact hK c i s evs code

theorem runs_served {stop : Stop → Plan UInt32}
    {k : Ids.Commit → FvdepCore.Index.IndexFile → FvdepCore.Oracle.Snap → Plan UInt32} {S : StopRel}
    {K : ContRel} (hS : StopOk stop S) (hK : ContOk k K) (s : FvdepCore.Oracle.Snap) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.served stop k s) evs (some code) ↔
      ServedRun S K s evs code := by
  unfold FvdepCore.Workflow.Report.served ServedRun
  cases s.notice with
  | none => exact runs_after hS hK s evs code
  | some n =>
    simp only
    rw [runs_then (Plan.fits_err _)]
    simp only [lines_eq]
    exact exists_congr fun rest => and_congr_right fun _ => runs_after hS hK s rest code

theorem runs_fetch {stop : Stop → Plan UInt32}
    {k : Ids.Commit → FvdepCore.Index.IndexFile → FvdepCore.Oracle.Snap → Plan UInt32} {S : StopRel}
    {K : ContRel} (hS : StopOk stop S) (hK : ContOk k K) (lim : Limits) (pin : Option String)
    (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.fetch stop k lim pin) evs (some code) ↔
      FetchRun S K lim pin evs code := by
  unfold FvdepCore.Workflow.Report.fetch FetchRun
  rw [runs_fit (fits_snapshot _ _)]
  refine exists_congr fun r => exists_congr fun rest => and_congr_right fun _ => ?_
  cases r with
  | ok s => exact runs_served hS hK s rest code
  | error x =>
    simp only [snapStop_eq]
    exact hS _ rest code

theorem runs_fromDir {stop : Stop → Plan UInt32}
    {k : Ids.Commit → FvdepCore.Index.IndexFile → FvdepCore.Oracle.Snap → Plan UInt32} {S : StopRel}
    {K : ContRel} (hS : StopOk stop S) (hK : ContOk k K) (lim : Limits) (dir : String) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.fromDir stop k lim dir) evs (some code) ↔
      DirRun S K lim dir evs code := by
  unfold FvdepCore.Workflow.Report.fromDir DirRun
  rw [runs_fit (fits_file _ _ _)]
  refine exists_congr fun o => exists_congr fun rest => and_congr_right fun _ => ?_
  simp only [manifestText_eq]
  cases manifestTextS dir o with
  | error st => exact hS st rest code
  | ok text =>
    simp only
    rw [runs_fit (fits_parse _)]
    refine exists_congr fun r => exists_congr fun rest2 => and_congr_right fun _ => ?_
    simp only [manifestOf_eq]
    cases manifestOfS dir r with
    | error st => exact hS st rest2 code
    | ok mf => exact runs_fetch hS hK lim _ rest2 code

/-- U8 R1: a completed run of R1's selection, for every stop + continuation whose runs are their
relations, = `SelectRun`. -/
theorem runs_select {stop : Stop → Plan UInt32}
    {k : Ids.Commit → FvdepCore.Index.IndexFile → FvdepCore.Oracle.Snap → Plan UInt32} {S : StopRel}
    {K : ContRel} (hS : StopOk stop S) (hK : ContOk k K) (lim : Limits) (project : Option String)
    (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.select stop k lim project) evs (some code) ↔
      SelectRun S K lim project evs code := by
  unfold FvdepCore.Workflow.Report.select SelectRun
  rw [runs_fit (fits_project _)]
  refine exists_congr fun seen => exists_congr fun rest => and_congr_right fun _ => ?_
  simp only [projectDir_eq, internalStop_eq]
  cases FvdepCore.Project.selectProject seen with
  | none => exact runs_fetch hS hK lim none rest code
  | project dir => exact runs_fromDir hS hK lim dir rest code
  | refuse r =>
    simp only
    cases projectS (.refuse r) with
    | error st => exact hS st rest code
    | ok _ => exact hS _ rest code

theorem runs_stopped (json : Bool) (st : Stop) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.stopped json st) evs (some code) ↔
      Stopped json st evs code := by
  unfold FvdepCore.Workflow.Report.stopped Stopped
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runs_stop _ (List.cons_ne_nil _ _)]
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

theorem runs_finish (json previews : Bool) (c : Ids.Commit) (i : FvdepCore.Index.IndexFile)
    (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.finish json previews c i) evs (some code) ↔
      Finished json previews c i evs code := by
  unfold FvdepCore.Workflow.Report.finish Finished
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runs_then (Plan.fits_out _)]
    simp only [lines_eq]
    constructor
    · rintro ⟨rest, rfl, hr⟩
      rw [Plan.runs_pure_iff] at hr
      obtain ⟨rfl, hr⟩ := hr
      exact ⟨rfl, Option.some.inj hr⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], rfl, Plan.Runs.done _⟩
  | true =>
    simp only [↓reduceIte]
    rw [runs_then (Plan.fits_outBytes _)]
    constructor
    · rintro ⟨rest, rfl, hr⟩
      rw [Plan.runs_pure_iff] at hr
      obtain ⟨rfl, hr⟩ := hr
      exact ⟨rfl, Option.some.inj hr⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], rfl, Plan.Runs.done _⟩

/-- U8 R2: a completed run of `fvdep list` = exactly `ListRun`. -/
theorem list_exact (lim : Limits) (a : ListArgs) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.listPlan lim a) evs (some code) ↔ ListRun lim a evs code :=
  runs_select (runs_stopped a.json) (fun c i _ => runs_finish a.json a.previews c i) lim a.project
    evs code

/-- U8 R2: an interrupted run of `fvdep list` = a prefix of a complete one. -/
theorem list_prefix (lim : Limits) (a : ListArgs) (evs : Evs)
    (hr : Plan.Runs (FvdepCore.Workflow.Report.listPlan lim a) evs none) :
    ∃ rest code, ListRun lim a (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := FvdepAudit.Index.Command.Proof.runs_extends hr
  exact ⟨rest, code, (list_exact lim a _ code).mp hc⟩

end FvdepAudit.Workflow.Report.Proof

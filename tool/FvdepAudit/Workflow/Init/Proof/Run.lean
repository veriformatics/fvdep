import FvdepAudit.Workflow.Init.Spec
import FvdepAudit.Workflow.Lock.Proof.Run

/-! The init plan's run claims (contract `docs/contracts/U8-workflow.md` I1, I2): a complete run =
`InitRun`, an interrupted run = a prefix of one. -/

namespace FvdepAudit.Workflow.Init.Proof

open FvdepCore FvdepCore.Status FvdepCore.Workflow FvdepCore.Workflow.Check
open FvdepAudit.Workflow.Check.Spec FvdepAudit.Workflow.Init.Spec
open FvdepAudit.Workflow.Check.Proof (lines_eq runs_ask)
open FvdepAudit.Workflow.Lock.Proof (fit_guard guardStop_eq)
open FvdepAudit.Index.Command.Proof (runs_fit runs_then runs_stop)
open FvdepAudit.Index.Command.Spec (Out)

theorem runs_stopped (st : Stop) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Init.stopped st) evs (some code) ↔
      FvdepAudit.Workflow.Init.Spec.Stopped st evs code := by
  unfold FvdepCore.Workflow.Init.stopped FvdepAudit.Workflow.Init.Spec.Stopped
  rw [runs_stop _ (List.cons_ne_nil _ _)]
  rfl

theorem existing_eq (dir : String) (o : FvdepCore.Project.FileObs) :
    FvdepCore.Workflow.Init.existingStop dir o = existingS dir o := by cases o <;> rfl

theorem head_eq (r : Except FvdepCore.Library.Refusal FvdepCore.Oracle.Snap) :
    FvdepCore.Workflow.Init.headOf r = headS r := by
  cases r with
  | ok s =>
    simp only [FvdepCore.Workflow.Init.headOf, headS]
    cases s.notice <;> rfl
  | error r =>
    simp [FvdepCore.Workflow.Init.headOf, headS, FvdepAudit.Workflow.Check.Proof.snapStop_eq]

theorem occupied_eq (dir c : String) :
    FvdepCore.Workflow.Init.occupied dir c = reservedS dir c := by
  unfold FvdepCore.Workflow.Init.occupied reservedS FvdepCore.Admit.Plan.inside componentsS
  rw [← List.head?_filter]
  cases List.filter _ _ <;> rfl

theorem cache_eq (d : FvdepCore.Admit.Dest) : FvdepCore.Workflow.Init.cacheStop d = cacheS d := by
  unfold FvdepCore.Workflow.Init.cacheStop cacheS
  simp only [occupied_eq]
  generalize d.cache = cs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.findSome?_cons, List.filterMap_cons]
    cases reservedS d.library c with
    | none => exact ih
    | some p => rfl

theorem dir_eq (seen : FvdepCore.Project.Seen) :
    FvdepCore.Workflow.Init.dirOf seen = dirS seen := by
  rcases seen with ⟨d, f⟩ | ⟨_ | ⟨_, _⟩⟩ <;> rfl

theorem policy_eq (a : FvdepCore.Workflow.Init.Args) :
    FvdepCore.Workflow.Init.policyOf a = policyS a := rfl

theorem runs_write (p : Policy) (s : FvdepCore.Oracle.Snap) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Init.write p s) evs (some code) ↔ WriteRun p s evs code := by
  unfold FvdepCore.Workflow.Init.write WriteRun
  cases
    FvdepCore.Library.toolchainRefusal s.commit (FvdepCore.Index.Command.textOfBytes s.toolchain)
      FvdepCore.Index.Command.toolchain with
  | some r => exact runs_stopped _ evs code
  | none =>
    simp only
    cases FvdepCore.Ids.Commit.parse s.commit with
    | none =>
      rw [FvdepAudit.Workflow.Check.Proof.internalStop_eq]
      exact runs_stopped _ evs code
    | some c =>
      simp only [commitFiles, Plan.bind]
      rw [runs_fit (FvdepAudit.Index.Command.Proof.fits_replace _ _)]
      refine exists_congr fun r => exists_congr fun rest => and_congr_right fun _ => ?_
      cases r with
      | ok u =>
        cases u
        simp only [Plan.bind]
        rw [runs_then (Plan.fits_out _)]
        simp only [lines_eq]
        constructor
        · rintro ⟨rest2, rfl, hr⟩
          rw [Plan.runs_pure_iff] at hr
          obtain ⟨rfl, hr⟩ := hr
          exact ⟨rfl, Option.some.inj hr⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨[], rfl, Plan.Runs.done _⟩
      | error e =>
        simp only [Plan.bind]
        exact runs_stopped _ rest code

/-- U8 I1: a completed run of `fvdep init` = exactly `InitRun`. -/
theorem init_exact (lim : Limits) (a : FvdepCore.Workflow.Init.Args) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Init.plan lim a) evs (some code) ↔ InitRun lim a evs code := by
  unfold FvdepCore.Workflow.Init.plan InitRun
  rw [runs_fit (FvdepAudit.Workflow.Check.Proof.fits_project _)]
  refine exists_congr fun seen => exists_congr fun rest => and_congr_right fun _ => ?_
  simp only
  rw [dir_eq]
  cases dirS seen with
  | none =>
    rw [FvdepAudit.Workflow.Check.Proof.internalStop_eq]
    exact runs_stopped _ rest code
  | some dir =>
    simp only
    refine
      runs_ask _ Workflow.Response.guard? Workflow.Response.guard (fit_guard dir) (fun _ => rfl) _ _
        rest code _ fun g rest3 => ?_
    simp only [guardStop_eq]
    cases FvdepAudit.Workflow.Lock.Spec.guardStopS dir g with
    | some st => exact runs_stopped st rest3 code
    | none =>
      simp only [FvdepCore.Workflow.Init.guarded]
      rw [runs_fit (FvdepAudit.Workflow.Check.Proof.fits_file _ _ _)]
      refine exists_congr fun o => exists_congr fun rest4 => and_congr_right fun _ => ?_
      simp only
      rw [existing_eq]
      cases existingS dir o with
      | some st => exact runs_stopped st rest4 code
      | none =>
        simp only
        refine
          runs_ask _ Workflow.Response.dest? Workflow.Response.dest
            (FvdepAudit.Workflow.Check.Proof.fit_dest dir) (fun _ => rfl) _ _ rest4 code _
            fun x rest5 => ?_
        cases x with
        | error why =>
          simp only
          rw [FvdepAudit.Workflow.Check.Proof.infra_eq]
          exact runs_stopped _ rest5 code
        | ok d =>
          simp only
          rw [cache_eq]
          cases cacheS d with
          | some st => exact runs_stopped st rest5 code
          | none =>
            simp only
            rw [runs_fit (FvdepAudit.Workflow.Check.Proof.fits_snapshot _ _)]
            refine exists_congr fun r => exists_congr fun rest6 => and_congr_right fun _ => ?_
            simp only
            rw [head_eq]
            cases headS r with
            | error st => exact runs_stopped st rest6 code
            | ok s => exact runs_write _ s rest6 code

/-- U8 I1: an interrupted run of `fvdep init` = a prefix of a complete one. -/
theorem init_prefix (lim : Limits) (a : FvdepCore.Workflow.Init.Args) (evs : Evs)
    (hr : Plan.Runs (FvdepCore.Workflow.Init.plan lim a) evs none) :
    ∃ rest code, InitRun lim a (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := FvdepAudit.Index.Command.Proof.runs_extends hr
  exact ⟨rest, code, (init_exact lim a _ code).mp hc⟩

end FvdepAudit.Workflow.Init.Proof

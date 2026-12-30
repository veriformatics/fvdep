import FvdepAudit.CLib.Proof
import FvdepAudit.Workflow.BuildLib.Spec
import FvdepAudit.Workflow.Deliver.Proof.Run

/-! `fvdep build-lib`'s runs = `BuildLibRun` (contract `docs/contracts/U9-clib.md` B2): the shared
stages' lemmas (`FvdepAudit.Workflow.Deliver.Proof`) over this command's own. -/

namespace FvdepAudit.Workflow.BuildLib.Proof

open Lean FvdepCore FvdepCore.Ids FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Limits)
open FvdepCore.Workflow.BuildLib
open FvdepCore.Workflow.Deliver (Delivered Bound Tools)
open FvdepCore.CLib
open FvdepAudit.Workflow.BuildLib.Spec
open FvdepAudit.Workflow.Deliver.Spec
open FvdepAudit.Workflow.Deliver.Proof
open FvdepAudit.Workflow.Check.Spec (Evs)
open FvdepAudit.Workflow.Check.Proof (runs_ask lines_eq infra_eq internalStop_eq subjectOf_eq)
open FvdepAudit.Index.Command.Proof (runs_last)
open FvdepAudit.Index.Command.Spec (Out)

theorem shapeWord_eq (n : Name) : shapeWord n = shapeS n := by cases n <;> rfl

/-- O2's names: the shipped constants = A2's literals (S7's stem = `stemS`: `stem_exact`). -/
theorem headerFile_eq (m : ModuleId) : headerFile m = headerS m := by
  simp only [headerFile, headerS, FvdepAudit.CLib.Proof.stem_exact]

theorem libraryFile_eq (m : ModuleId) : libraryFile m = libS m := by
  simp only [libraryFile, libS, FvdepAudit.CLib.Proof.stem_exact]

theorem helperFile_eq : helperFile = helperS := rfl

theorem recordFile_eq : recordFile = recordS := rfl

theorem lockFile_eq : lockFile = lockS := rfl

theorem shimId_eq : shimId = shimS := rfl

theorem runs_built (j : Delivered) (out shape root : String) (evs : Evs) (code : UInt32) :
    Plan.Runs (built j out shape root) evs (some code) ↔
      evs = [(.out (Out (builtLinesS j out shape root)), .done)] ∧ code = 0 := by
  unfold built
  rw [runs_last (Plan.fits_out _)]
  simp only [lines_eq, builtLinesS, subjectOf_eq, FvdepCore.Workflow.Status.trustedIds,
    libraryFile_eq, shimId_eq, FvdepAudit.Workflow.Check.Proof.line_eq]

theorem runs_stamp (h : ByteArray → String) (j : Delivered) (abi : Name) (out root : String)
    (lib helper : ByteArray) (evs : Evs) (code : UInt32) :
    Plan.Runs (stamp h j abi out root lib helper) evs (some code) ↔
      StampRun h j abi out root lib helper evs code := by
  unfold stamp StampRun
  refine runs_clocked (fun t rest code => ?_) evs code
  simp only [headerFile_eq, libraryFile_eq, helperFile_eq, recordFile_eq, lockFile_eq, shapeWord_eq]
  exact runs_publish _ _ _ _ _ _ _ _ (runs_built j out _ root) rest code

theorem runs_cStep (h : ByteArray → String) (j : Delivered) (out : String) (t : Tools) :
    Follows (cStep h j out t) (CStepRun h j out t) := by
  intro x evs code
  unfold cStep CStepRun
  simp only [helperFile_eq, libraryFile_eq]
  refine runs_ask _ _ _ (fit_cbuild _ _ _ _) (fun _ => rfl) _ _ evs code _ fun cb rest => ?_
  cases cb with
  | error k => simp only [runs_halt, infra_eq, stepCode_eq]
  | ok b =>
    simp only
    cases Recipe.verdict [helperS, libS j.e.decl.module] (b.framed.map (·.1)) b.result with
    | some f =>
      cases f with
      | failed d => simp only [runs_halt, infra_eq]
      | internal d => simp only [runs_halt, infra_eq]
      | infra c d => simp only [runs_halt, infra_eq, stepCode_eq]
      | toolchain d => simp only [runs_halt, infra_eq]
    | none =>
      simp only
      cases b.framed.lookup helperS with
      | none =>
        cases b.framed.lookup (libS j.e.decl.module) <;> simp only [runs_halt, internalStop_eq]
      | some helper =>
        cases b.framed.lookup (libS j.e.decl.module) with
        | none => simp only [runs_halt, internalStop_eq]
        | some l => exact runs_stamp h j x.abi out t.root l helper rest code

/-- U9 B2 `buildLibOrder`: a completed run of `fvdep build-lib` = `BuildLibRun`. -/
theorem buildLib_exact (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.BuildLib.plan h lim a) evs (some code) ↔
      BuildLibRun h lim a evs code := by
  refine runs_front _ lim _ _ _ _ _ (fun c es out evs code => ?_) evs code
  match es with
  | [] => exact runs_halt _ [] evs code
  | [e] =>
    exact
      runs_delivery h c 0 e
        (fun j => runs_pins fun t => runs_barrier h lim forms t.fp 0 j (runs_cStep h j out t)) evs
        code
  | _ :: _ :: _ => exact runs_halt _ [] evs code

/-- U9 B2 `buildLibPrefix`: an interrupted run of `fvdep build-lib` = a prefix of a complete one. -/
theorem buildLib_prefix (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs)
    (hr : Plan.Runs (FvdepCore.Workflow.BuildLib.plan h lim a) evs none) :
    ∃ rest code, BuildLibRun h lim a (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := FvdepAudit.Index.Command.Proof.runs_extends hr
  exact ⟨rest, code, (buildLib_exact h lim a _ code).mp hc⟩

end FvdepAudit.Workflow.BuildLib.Proof

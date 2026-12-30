import FvdepAudit.CLib.Proof
import FvdepAudit.Wasm.Slice.Proof.Cut
import FvdepAudit.Workflow.BuildWasm.Spec
import FvdepAudit.Workflow.Deliver.Proof.Run

/-! `fvdep build-wasm`'s runs = `BuildWasmRun` (contract `docs/contracts/U21-wasm.md` B3): the
shared stages' lemmas (`FvdepAudit.Workflow.Deliver.Proof`) over this command's own. -/

namespace FvdepAudit.Workflow.BuildWasm.Proof

open Lean FvdepCore FvdepCore.Ids FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Ctx Limits)
open FvdepCore.Workflow.BuildWasm
open FvdepCore.Workflow.Deliver (Delivered Bound Tools)
open FvdepCore.Wasm
open FvdepAudit.CLib.Spec (stemS utf8S)
open FvdepAudit.Workflow.BuildWasm.Spec
open FvdepAudit.Workflow.Deliver.Spec
open FvdepAudit.Workflow.Deliver.Proof
open FvdepAudit.Workflow.Check.Spec (Evs)
open FvdepAudit.Workflow.Check.Proof (runs_ask lines_eq infra_eq internalStop_eq subjectOf_eq
  fit_evaluate)
open FvdepAudit.Index.Command.Proof (runs_last)
open FvdepAudit.Index.Command.Spec (Out)

/-! ## The rows, the lines, the record -/

theorem callName_eq (m : ModuleId) : FvdepCore.CLib.callName m = callS m := by
  simp only [FvdepCore.CLib.callName, callS, FvdepAudit.CLib.Proof.stem_exact]

theorem row_eq (p : Part) : p.row = rowS p := by
  unfold Part.row rowS
  simp only [FvdepAudit.CLib.Proof.stem_exact]
  congr 1
  cases p.bound.form <;> rfl

theorem rows_eq (ps : List Part) : ps.map Part.row = ps.map rowS :=
  List.map_congr_left fun p _ => row_eq p

theorem subject_eq (ps : List Part) (id : String) : subject ps id = namedS ps id := by
  unfold subject namedS
  simp only [row_eq, rowS, subjectOf_eq]
  rfl

theorem held_eq (ps : List Part) : held ps = heldS ps := by
  unfold held heldS
  simp only [row_eq, rowS]
  rfl

theorem calls_eq (ps : List Part) :
    FvdepCore.Wasm.Build.calls (ps.map rowS) = ps.map fun p => callS p.job.e.decl.module := by
  unfold FvdepCore.Wasm.Build.calls
  rw [List.map_map]
  rfl

theorem runs_sliceStop (ps : List Part) (st : Slice.Stop) (evs : Evs) (code : UInt32) :
    Plan.Runs (sliceStop ps st) evs (some code) ↔ StoppedS ps st evs code := by
  unfold sliceStop StoppedS
  cases st with
  | missed n => simp only [runs_halt, infra_eq]
  | form path what => simp only [runs_halt, infra_eq, cModule_eq]
  | clash id other n => simp only [runs_notBuilt, subject_eq]
  | lacks id n => simp only [runs_notBuilt, subject_eq]

theorem recipe_eq : recipeId = recipeS := rfl

theorem runtime_eq : runtimeId = runtimeS := rfl

theorem runs_built (b : Build) (evs : Evs) (code : UInt32) :
    Plan.Runs (built b) evs (some code) ↔
      evs = [(.out (Out (builtLinesS b)), .done)] ∧ code = 0 := by
  unfold built
  rw [runs_last (Plan.fits_out _)]
  simp only [lines_eq, builtLinesS, subjectOf_eq, FvdepCore.Workflow.Status.trustedIds,
    FvdepAudit.Workflow.Check.Proof.line_eq, moduleFile, recipe_eq, runtime_eq]

theorem runs_stamp (h : ByteArray → String) (b : Build) (wasm : ByteArray) (evs : Evs)
    (code : UInt32) : Plan.Runs (stamp h b wasm) evs (some code) ↔ StampRun h b wasm evs code := by
  unfold stamp StampRun
  refine runs_clocked (fun t rest code => ?_) evs code
  simp only [callName_eq]
  exact runs_publish _ _ _ _ _ _ _ _ (runs_built b) rest code

/-! ## The stages -/

theorem runs_cStep (h : ByteArray → String) (b : Build) (view : String) (s : Slice.Cut)
    (hs : s.rows.map (·.name) = b.parts.map fun p => stemS p.job.e.decl.module) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (cStep h b view s) evs (some code) ↔ CStepRun h b view s evs code := by
  have hcalls :
    FvdepCore.Wasm.Build.calls s.rows = b.parts.map fun p => callS p.job.e.decl.module := by
    have h1 :
      FvdepCore.Wasm.Build.calls s.rows = (s.rows.map (·.name)).map ("fvdep_call_" ++ ·) := by
      rw [List.map_map]
      rfl
    rw [h1, hs, List.map_map]
    rfl
  unfold cStep CStepRun
  simp only [moduleFile, hcalls]
  refine runs_ask _ _ _ (fit_cbuild _ _ _ _) (fun _ => rfl) _ _ evs code _ fun cb rest => ?_
  cases cb with
  | error k => simp only [runs_halt, infra_eq, stepCode_eq]
  | ok r =>
    simp only
    cases FvdepCore.Wasm.Build.verdict (b.name ++ ".wasm") (r.framed.map (·.1)) r.result with
    | some f =>
      cases f with
      | failed d => simp only [runs_halt, infra_eq]
      | internal d => simp only [runs_halt, infra_eq]
      | infra c d => simp only [runs_halt, infra_eq, stepCode_eq]
      | toolchain d => simp only [runs_halt, infra_eq]
    | none =>
      simp only
      cases r.framed.lookup (b.name ++ ".wasm") with
      | none => simp only [runs_halt, internalStop_eq]
      | some wasm =>
        simp only
        cases Module.stop (b.parts.map fun p => callS p.job.e.decl.module) wasm.data.toList with
        | some what => simp only [runs_halt, infra_eq]
        | none => exact runs_stamp h b wasm rest code

theorem withMade_eq (made : List Slice.File) (ps : List Part) :
    FvdepCore.Wasm.Build.withMade made (ps.map rowS) =
      ps.map fun p => { rowS p with paths := (filesS p).map (·.1) ++ made.map (·.1) } := by
  unfold FvdepCore.Wasm.Build.withMade
  rw [List.map_map]
  rfl

theorem runs_afterEmit (h : ByteArray → String) (b : Build) (view : String)
    (files : List Slice.File) (r : Except FvdepCore.Oracle.Cause ByteArray) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (afterEmit h b view files r) evs (some code) ↔ EmitRun h b view files r evs code := by
  unfold afterEmit EmitRun
  cases r with
  | error k => simp only [runs_halt, infra_eq, stepCode_eq]
  | ok bytes =>
    simp only
    cases FvdepCore.Wasm.Build.readAnswer bytes with
    | none => simp only [runs_halt, infra_eq]
    | some x =>
      cases x with
      | differs m => simp only [runs_halt, infra_eq]
      | absent m => simp only [runs_halt, infra_eq]
      | made found made =>
        simp only [rows_eq, withMade_eq]
        cases hc :
          Slice.cut FvdepCore.Wasm.Build.table found (files ++ made)
            (b.parts.map fun p =>
              { rowS p with paths := (filesS p).map (·.1) ++ made.map (·.1) }) with
        | error st => exact runs_sliceStop b.parts st evs code
        | ok s =>
          refine runs_cStep h b view s ?_ evs code
          obtain ⟨sources, -, hs, -⟩ := FvdepAudit.Wasm.Slice.Proof.slice_exact _ _ _ _ _ hc
          rw [hs.same, List.map_map]
          rfl

theorem runs_join (h : ByteArray → String) (b : Build) (view : String) (evs : Evs) (code : UInt32) :
    Plan.Runs (assemble h b view) evs (some code) ↔ JoinRun h b view evs code := by
  unfold assemble JoinRun
  simp only [held_eq, rows_eq]
  cases union (heldS b.parts) with
  | error x =>
    obtain ⟨path, one, two⟩ := x
    simp only [runs_halt, infra_eq]
  | ok files =>
    simp only
    cases Slice.request files (b.parts.map rowS) with
    | error st => exact runs_sliceStop b.parts st evs code
    | ok names =>
      exact
        runs_ask _ _ _ (fit_evaluate _ _ _ _ _) (fun _ => rfl) _ _ evs code _ fun r rest =>
          runs_afterEmit h b view files r rest code

theorem runs_deliveries (h : ByteArray → String) (c : Ctx) :
    ∀ (es : List FvdepCore.Manifest.Entry) (i : Nat) {k : List Delivered → Plan UInt32}
      {K : List Delivered → Evs → UInt32 → Prop},
      Follows k K →
        ∀ evs code,
          Plan.Runs (deliveries h c i es k) evs (some code) ↔ DeliveriesRun h c i es K evs code
  | [], _, _, _, hk, evs, code => hk [] evs code
  | e :: es, i, _, _, hk, evs, code =>
    runs_delivery h c i e
      (fun j evs code =>
        runs_deliveries h c es (i + 1) (fun js evs code => hk (j :: js) evs code) evs code)
      evs code

theorem runs_rebuilds (h : ByteArray → String) (lim : Limits) (fp : String) :
    ∀ (js : List Delivered) (i : Nat) {k : List Part → Plan UInt32}
      {K : List Part → Evs → UInt32 → Prop},
      Follows k K →
        ∀ evs code,
          Plan.Runs (rebuilds h lim fp i js k) evs (some code) ↔
            RebuildsRun h lim fp i js K evs code
  | [], _, _, _, hk, evs, code => hk [] evs code
  | j :: js, i, _, _, hk, evs, code =>
    runs_barrier h lim shapes fp i j
      (fun x evs code =>
        runs_rebuilds h lim fp js (i + 1) (fun ps evs code => hk (⟨j, x⟩ :: ps) evs code) evs code)
      evs code

/-- U21 B3 `buildWasmOrder`: a completed run of `fvdep build-wasm` = `BuildWasmRun`. -/
theorem buildWasm_exact (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.BuildWasm.plan h lim a) evs (some code) ↔
      BuildWasmRun h lim a evs code :=
  runs_front _ lim _ _ _ _ _
    (fun c es out evs code =>
      runs_deliveries h c es 0
        (fun js =>
          runs_pins fun t =>
            runs_rebuilds h lim t.fp js 0 fun ps => runs_join h ⟨c, a.name, out, ps⟩ t.view)
        evs code)
    evs code

/-- U21 B3 `buildWasmPrefix`: an interrupted run of `fvdep build-wasm` = a prefix of a complete one.
-/
theorem buildWasm_prefix (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs)
    (hr : Plan.Runs (FvdepCore.Workflow.BuildWasm.plan h lim a) evs none) :
    ∃ rest code, BuildWasmRun h lim a (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := FvdepAudit.Index.Command.Proof.runs_extends hr
  exact ⟨rest, code, (buildWasm_exact h lim a _ code).mp hc⟩

end FvdepAudit.Workflow.BuildWasm.Proof

import FvdepAudit.CLib.Proof
import FvdepAudit.Doc.Proof.Rules
import FvdepAudit.Manifest.Proof.Rules
import FvdepAudit.Workflow.BuildLib.Spec
import FvdepAudit.Workflow.Check.Proof.Entries
import FvdepAudit.Workflow.Check.Proof.Report
import FvdepAudit.Workflow.Status.Proof.Run

/-! `fvdep build-lib`'s runs = `BuildLibRun` (contract `docs/contracts/U9-clib.md` B2): one lemma
per stage, bottom-up; each workflow effect's answer of its own kind (`Workflow.Fits`), each pure
decision rewritten to its statement. -/

namespace FvdepAudit.Workflow.BuildLib.Proof

open Lean FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Ctx Limits Got ask)
open FvdepCore.Workflow.BuildLib
open FvdepCore.CLib
open FvdepCore.Oracle (Cause Src)
open FvdepCore.Project (selectProject)
open FvdepAudit.Workflow.BuildLib.Spec
open FvdepAudit.Workflow.Check.Spec (Evs Asked Ends plainS infraS irregularS internalS publicS stepS
  subjectS projS SnapRun)
open FvdepAudit.Workflow.Check.Proof (runs_ask runs_ok fits_file fits_project fits_parse
  fits_snapshot fit_dest fit_capture fit_tools fit_rows fit_closure fit_view fit_leanexport
  fit_barrier fit_clock lines_eq infra_eq plain_eq irregular_eq internalStop_eq publicOf_eq
  subjectOf_eq projection_eq captureMods_eq projectDir_eq manifestText_eq manifestOf_eq requested_eq
  lockOf_eq runs_onSnapshot status_eq whyStop_eq)
open FvdepAudit.Workflow.Status.Proof (needs_iff)
open FvdepAudit.Workflow.Status.Spec (needsS)
open FvdepAudit.Index.Command.Proof (runs_fit runs_last)
open FvdepAudit.Index.Command.Spec (Out)

/-! ## The new kinds' answers -/

theorem fit_outDir (o : String) (r : Workflow.Response) :
    Workflow.Fits (.outDir o) r ↔ ∃ x, r = .outDir x := by cases r <;> simp [Workflow.Fits]

theorem fit_natives (r : Workflow.Response) : Workflow.Fits .natives r ↔ ∃ x, r = .natives x := by
  cases r <;> simp [Workflow.Fits]

theorem fit_sysview (r : Workflow.Response) : Workflow.Fits .sysview r ↔ ∃ x, r = .sysview x := by
  cases r <;> simp [Workflow.Fits]

theorem fit_phase1 (i : Nat) (q : PhaseReq) (r : Workflow.Response) :
    Workflow.Fits (.phase1 i q) r ↔ ∃ x, r = .phase1 x := by cases r <;> simp [Workflow.Fits]

theorem fit_cbuild (i : Nat) (v : String) (fs : List (String × ByteArray)) (cs : List (List String))
    (r : Workflow.Response) : Workflow.Fits (.cbuild i v fs cs) r ↔ ∃ x, r = .cbuild x := by
  cases r <;> simp [Workflow.Fits]

theorem fit_outMake (o : String) (r : Workflow.Response) :
    Workflow.Fits (.outMake o) r ↔ ∃ x, r = .written x := by cases r <;> simp [Workflow.Fits]

theorem fit_outGuard (o : String) (r : Workflow.Response) :
    Workflow.Fits (.outGuard o) r ↔ ∃ x, r = .guard x := by cases r <;> simp [Workflow.Fits]

theorem fit_outRemove (o : String) (r : Workflow.Response) :
    Workflow.Fits (.outRemove o) r ↔ ∃ x, r = .written x := by cases r <;> simp [Workflow.Fits]

theorem fit_outPut (o n : String) (b : ByteArray) (r : Workflow.Response) :
    Workflow.Fits (.outPut o n b) r ↔ ∃ x, r = .written x := by cases r <;> simp [Workflow.Fits]

/-! ## The writes + the pure decisions -/

theorem runs_halt (st : Stop) (ds : List String) (evs : Evs) (code : UInt32) :
    Plan.Runs (halt st ds) evs (some code) ↔ Halted st ds evs code := by
  unfold halt Halted FvdepCore.Index.Command.stop
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
  rw [runs_last (Plan.fits_err _)]
  simp only [lines_eq]

theorem runs_notBuilt (s r : String) (ds : List String) (evs : Evs) (code : UInt32) :
    Plan.Runs (notBuilt s r ds) evs (some code) ↔ Refused s r ds evs code := by
  unfold notBuilt Refused
  rw [runs_last (Plan.fits_out _)]
  simp only [lines_eq]

theorem entryRefusal_eq (e : FvdepCore.Manifest.Entry) : entryRefusal e = entryRefusalS e := by
  unfold entryRefusal entryRefusalS
  rfl

theorem notDelivered_eq (r : StatusReason) : notDelivered r = notDeliveredS r := rfl

theorem inside_iff (a b : String) : FvdepCore.Admit.Plan.inside a b = true ↔ atOrBelow a b := by
  unfold FvdepCore.Admit.Plan.inside atOrBelow
  have hf : ∀ p : String, (p.splitOn "/").filter (· != "") = (p.splitOn "/").filter (· ≠ "") := by
    intro p
    congr 1
  dsimp only
  rw [hf, hf]
  exact List.isPrefixOf_iff_prefix

theorem outStop_eq (out : String) (o : OutObs) : outStop out o = outStopS out o := by
  unfold outStop outStopS
  by_cases h1 : atOrBelow o.outPath o.cachePath
  · simp [(inside_iff _ _).mpr h1, h1, infra_eq]
  · by_cases h2 : atOrBelow o.cachePath o.outPath
    · simp [(inside_iff _ _).mpr h2, h2, infra_eq]
    · have n1 : FvdepCore.Admit.Plan.inside o.outPath o.cachePath = false := by
        cases hx : FvdepCore.Admit.Plan.inside o.outPath o.cachePath
        · rfl
        · exact absurd ((inside_iff _ _).mp hx) h1
      have n2 : FvdepCore.Admit.Plan.inside o.cachePath o.outPath = false := by
        cases hx : FvdepCore.Admit.Plan.inside o.cachePath o.outPath
        · rfl
        · exact absurd ((inside_iff _ _).mp hx) h2
      simp only [n1, n2, h1, h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte, or_self]
      cases o.kind <;> rfl

theorem cModule_eq (p : String) : cModule p = cModuleS p := by
  have hall (cs : List String) :
    cs.all (fun c => FvdepCore.Manifest.isComponent c.toList) = true ↔
      ∀ c ∈ cs, FvdepAudit.Manifest.Spec.Component c.toList := by
    simp [List.all_eq_true, FvdepAudit.Manifest.Proof.isComponent_iff]
  unfold cModule cModuleS
  split
  · dsimp only
    split
    · next ha =>
        split
        · rfl
        · next hn => exact absurd ((hall _).mp ha) hn
    · next ha =>
        split
        · next hp => exact absurd ((hall _).mpr hp) ha
        · rfl
  · rfl

theorem lineage_eq (h : ByteArray → String) (fs : List CFile) : lineage h fs = lineageS h fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    unfold lineage at ih
    rw [lineage, List.mapM_cons, ih, lineageS]
    by_cases hc : f.bytes.size = f.record.size ∧ h f.bytes = f.record.sha256
    · have hb : (f.bytes.size == f.record.size && h f.bytes == f.record.sha256) = true := by
        simp [hc.1, hc.2]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hb), ite_eq_left_of_eq_true _ _ (eq_true hc),
        cModule_eq]
      cases cModuleS f.record.path with
      | none => rfl
      | some cs => cases lineageS h fs <;> rfl
    · have hb : (f.bytes.size == f.record.size && h f.bytes == f.record.sha256) = false := by
        cases hx : (f.bytes.size == f.record.size && h f.bytes == f.record.sha256)
        · rfl
        · simp only [Bool.and_eq_true, beq_iff_eq] at hx
          exact absurd hx hc
      rw [ite_eq_right_of_eq_false _ _
          (eq_false
            (by
              rw [hb]; exact Bool.false_ne_true)),
        ite_eq_right_of_eq_false _ _ (eq_false hc)]
      rfl

theorem shapeWord_eq (n : Name) : shapeWord n = shapeS n := by cases n <;> rfl

theorem busyLine_eq (out : String) : busyLine out = busyS out := rfl

/-- O2's names: the shipped constants = A2's literals (S7's stem = `stemS`: `stem_exact`). -/
theorem headerFile_eq (m : ModuleId) : headerFile m = headerS m := by
  simp only [headerFile, headerS, FvdepAudit.CLib.Proof.stem_exact]

theorem libraryFile_eq (m : ModuleId) : libraryFile m = libS m := by
  simp only [libraryFile, libS, FvdepAudit.CLib.Proof.stem_exact]

theorem helperFile_eq : helperFile = helperS := rfl

theorem recordFile_eq : recordFile = recordS := rfl

theorem lockFile_eq : lockFile = lockS := rfl

theorem shimId_eq : shimId = shimS := rfl

/-- C3: the C step's own fault = U5's class (`check`'s `stepCode` = its spec's `stepS`). -/
theorem stepCode_eq (k : Infra) : FvdepCore.Workflow.Check.stepCode k = stepS k := by
  cases k <;> rfl

/-! ## The stages, bottom-up -/

theorem runs_put (out name : String) (b : ByteArray) (k : Plan UInt32) (K : Evs → UInt32 → Prop)
    (hk : ∀ evs code, Plan.Runs k evs (some code) ↔ K evs code) (evs : Evs) (code : UInt32) :
    Plan.Runs (put out name b k) evs (some code) ↔ PutRun out name b K evs code := by
  unfold put PutRun
  refine runs_ask _ _ _ (fit_outPut _ _ _) (fun _ => rfl) _ _ evs code _ fun w rest => ?_
  cases w with
  | error why => simp only [runs_halt, infra_eq]
  | ok u =>
    cases u
    exact hk rest code

theorem runs_built (j : Job) (shape root : String) (evs : Evs) (code : UInt32) :
    Plan.Runs (built j shape root) evs (some code) ↔
      evs = [(.out (Out (builtLinesS j shape root)), .done)] ∧ code = 0 := by
  unfold built
  rw [runs_last (Plan.fits_out _)]
  simp only [lines_eq, builtLinesS, subjectOf_eq, FvdepCore.Workflow.Status.trustedIds,
    libraryFile_eq, shimId_eq, FvdepAudit.Workflow.Check.Proof.line_eq]

theorem runs_publish (j : Job) (shape root : String) (header lib helper record : ByteArray)
    (evs : Evs) (code : UInt32) :
    Plan.Runs (publish j shape root header lib helper record) evs (some code) ↔
      PublishRun j shape root header lib helper record evs code := by
  unfold publish PublishRun
  simp only [headerFile_eq, libraryFile_eq, helperFile_eq, recordFile_eq, lockFile_eq]
  refine runs_ask _ _ _ (fit_outMake _) (fun _ => rfl) _ _ evs code _ fun w rest => ?_
  cases w with
  | error why => simp only [runs_halt, infra_eq]
  | ok u =>
    cases u
    refine runs_ask _ _ _ (fit_outGuard _) (fun _ => rfl) _ _ rest code _ fun g rest2 => ?_
    cases g with
    | busy => simp only [runs_halt, plain_eq, busyLine_eq]
    | nonregular k => simp only [runs_halt, infra_eq, irregular_eq]
    | fault r => simp only [runs_halt, infra_eq]
    | held =>
      refine runs_ask _ _ _ (fit_outRemove _) (fun _ => rfl) _ _ rest2 code _ fun rm rest3 => ?_
      cases rm with
      | error why => simp only [runs_halt, infra_eq]
      | ok u2 =>
        cases u2
        refine runs_put _ _ _ _ _ (fun evs code => ?_) rest3 code
        refine runs_put _ _ _ _ _ (fun evs code => ?_) evs code
        refine runs_put _ _ _ _ _ (fun evs code => ?_) evs code
        refine runs_put _ _ _ _ _ (fun evs code => ?_) evs code
        exact runs_built j shape root evs code

theorem runs_stamp (h : ByteArray → String) (j : Job) (abi : Name) (root : String)
    (lib helper : ByteArray) (evs : Evs) (code : UInt32) :
    Plan.Runs (stamp h j abi root lib helper) evs (some code) ↔
      StampRun h j abi root lib helper evs code := by
  unfold stamp StampRun
  refine runs_ask _ _ _ fit_clock (fun _ => rfl) _ _ evs code _ fun t rest => ?_
  by_cases hu : FvdepCore.Doc.isUtc t = true
  · have hU : FvdepAudit.Doc.Spec.UtcText t := (FvdepAudit.Doc.Proof.isUtc_iff t).mp hu
    simp only [hu, hU, Bool.not_true, Bool.false_eq_true, ↓reduceIte, shapeWord_eq, true_and,
      not_true_eq_false, false_and, or_false]
    exact runs_publish _ _ _ _ _ _ _ rest code
  · have hf : FvdepCore.Doc.isUtc t = false := by simpa using hu
    have hU : ¬FvdepAudit.Doc.Spec.UtcText t := fun x =>
      hu ((FvdepAudit.Doc.Proof.isUtc_iff t).mpr x)
    simp only [hf, hU, Bool.not_false, ↓reduceIte, runs_halt, false_and, not_false_eq_true,
      true_and, false_or]
    rfl

theorem runs_cStep (h : ByteArray → String) (j : Job) (abi : Name) (root view : String)
    (files : List (String × ByteArray)) (cmds : List (List String)) (evs : Evs) (code : UInt32) :
    Plan.Runs (cStep h j abi root view files cmds) evs (some code) ↔
      CStepRun h j abi root view files cmds evs code := by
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
        | some l => exact runs_stamp h j abi root l helper rest code

theorem runs_afterPhase1 (h : ByteArray → String) (j : Job) (implC : String) (abi : Name)
    (root view : String) (r : Except Cause Phase1Out) (evs : Evs) (code : UInt32) :
    Plan.Runs (afterPhase1 h j implC abi root view r) evs (some code) ↔
      Phase1Run h j implC abi root view r evs code := by
  unfold afterPhase1 Phase1Run
  cases r with
  | error k => simp only [runs_halt, infra_eq, publicOf_eq, subjectOf_eq]
  | ok out =>
    simp only [subjectOf_eq]
    cases hobs : out.obs with
    | phase1 b =>
      cases b with
      | ok d1 =>
        simp only
        by_cases hd : d1 = j.d1
        · subst hd
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          cases resultClass abi with
          | none => simp only [runs_notBuilt]
          | some cls =>
            simp only [lineage_eq]
            cases lineageS h out.impl with
            | error w => simp only [runs_halt, infra_eq]
            | ok implFs =>
              cases lineageS h out.library with
              | error w => simp only [runs_halt, infra_eq]
              | ok libFs =>
                simp only
                cases
                  qualify (FvdepCore.Oracle.nameOf implC)
                    (implFs.map fun f => (f.1.foldl Name.str .anonymous, f.2)) with
                | error w => simp only [runs_halt, infra_eq]
                | ok b => exact runs_cStep _ _ _ _ _ _ _ evs code
        · have hb : (d1 != j.d1) = true := by simp [hd]
          simp only [hb, hd, ↓reduceIte, runs_notBuilt]
      | failed reason => simp only [runs_notBuilt]
    | phase2 _ _ => simp only [runs_halt, internalStop_eq]
    | infra c d => simp only [runs_halt, infra_eq, publicOf_eq]
    | implProfile _ => simp only [runs_halt, internalStop_eq]
    | statement _ _ _ => simp only [runs_halt, internalStop_eq]
    | graph _ _ _ => simp only [runs_halt, internalStop_eq]
    | axioms _ _ => simp only [runs_halt, internalStop_eq]
    | kernel _ _ _ => simp only [runs_halt, internalStop_eq]
    | compare _ _ _ _ => simp only [runs_halt, internalStop_eq]

theorem runs_afterResolve (h : ByteArray → String) (j : Job) (root view : String) (spec : Name)
    (abi : Option (Name × Name)) (evs : Evs) (code : UInt32) :
    Plan.Runs (afterResolve h j root view spec abi) evs (some code) ↔
      ResolvedRun h j root view spec abi evs code := by
  unfold afterResolve ResolvedRun
  simp only [subjectOf_eq]
  cases j.e.decl.impl with
  | none => cases j.e.decl.proof <;> cases abi <;> simp only [runs_halt, infra_eq, internalStop_eq]
  | some implC =>
    cases j.e.decl.proof with
    | none => cases abi <;> simp only [runs_halt, infra_eq, internalStop_eq]
    | some proofC =>
      cases abi with
      | none => simp only [runs_halt, infra_eq]
      | some p =>
        obtain ⟨abiM, abiC⟩ := p
        simp only [FvdepCore.Workflow.Check.trustedNames, Option.toList_some, List.append_assoc,
          List.cons_append, List.nil_append]
        split
        · simp only [runs_halt, infra_eq]
        · split
          · simp only [runs_halt, infra_eq]
          · exact
              runs_ask _ _ _ (fit_phase1 _ _) (fun _ => rfl) _ _ evs code _ fun r rest =>
                runs_afterPhase1 h j _ abiC root view r rest code

theorem runs_resolve (h : ByteArray → String) (lim : Limits) (j : Job) (root view : String)
    (evs : Evs) (code : UInt32) :
    Plan.Runs (resolve h lim j root view) evs (some code) ↔
      ResolveRun h lim j root view evs code := by
  unfold resolve ResolveRun
  simp only [subjectOf_eq]
  refine runs_ask _ _ _ (fit_view _ _ _) (fun _ => rfl) _ _ evs code _ fun vw rest => ?_
  cases vw with
  | error k => simp only [runs_halt, infra_eq, publicOf_eq]
  | ok
    lv =>
    refine runs_ask _ _ _ (fit_leanexport _ _ _ _) (fun _ => rfl) _ _ rest code _ fun ex rest2 => ?_
    cases ex with
    | error k => simp only [runs_halt, infra_eq, publicOf_eq]
    | ok b =>
      simp only
      cases Export.read Lean.githash Lean.versionString b with
      | error r => simp only [runs_halt, infra_eq, String.append_assoc]
      | ok ds =>
        simp only
        cases
          FvdepCore.Oracle.entrySpec lim.decodeNodes j.e.decl.module j.e.decl.version
            (FvdepCore.Index.Rules.closure (FvdepCore.Oracle.factsOf j.srcs)
              (FvdepCore.Index.Rules.entryModule j.e.decl.module j.e.decl.version))
            ds with
        | error w => simp only [runs_halt, whyStop_eq]
        | ok spec =>
          cases
            FvdepCore.Oracle.entryAbi lim.decodeNodes j.e.decl.module j.e.decl.version
              (FvdepCore.Index.Rules.closure (FvdepCore.Oracle.factsOf j.srcs)
                (FvdepCore.Index.Rules.entryModule j.e.decl.module j.e.decl.version))
              ds with
          | error w => simp only [runs_halt, whyStop_eq]
          | ok abi => exact runs_afterResolve h j root view spec abi rest2 code

theorem runs_barrier (h : ByteArray → String) (lim : Limits) (j : Job) (fp root view : String)
    (evs : Evs) (code : UInt32) :
    Plan.Runs (barrier h lim j fp root view) evs (some code) ↔
      BarrierRun h lim j fp root view evs code := by
  unfold barrier BarrierRun
  simp only [subjectOf_eq]
  refine runs_ask _ _ _ (fit_rows _) (fun _ => rfl) _ _ evs code _ fun rw rest => ?_
  cases rw with
  | error why => simp only [runs_halt, infra_eq]
  | ok
    rows =>
    refine runs_ask _ _ _ (fit_barrier _ _ _) (fun _ => rfl) _ _ rest code _ fun bv rest2 => ?_
    cases bv with
    | error kd =>
      obtain ⟨k, d⟩ := kd
      simp only [runs_halt, infra_eq, publicOf_eq]
    | ok b =>
      simp only
      cases FvdepCore.Profile.verdictOf _ _ b with
      | accepted x => exact runs_resolve h lim j root view rest2 code
      | refused x f => simp only [runs_notBuilt]
      | infra k d => simp only [runs_halt, infra_eq, publicOf_eq]

theorem runs_pins (h : ByteArray → String) (lim : Limits) (j : Job) (evs : Evs) (code : UInt32) :
    Plan.Runs (pins h lim j) evs (some code) ↔ PinsRun h lim j evs code := by
  unfold pins PinsRun
  refine runs_ask _ _ _ (fit_tools _) (fun _ => rfl) _ _ evs code _ fun t rest => ?_
  cases t with
  | error k => simp only [runs_halt, infra_eq, publicOf_eq]
  | ok fp =>
    simp only
    cases fingerprintStop FvdepCore.Judge.v1 fp with
    | some why => simp only [runs_halt, infra_eq]
    | none =>
      refine runs_ask _ _ _ fit_natives (fun _ => rfl) _ _ rest code _ fun nv rest2 => ?_
      cases nv with
      | error k => simp only [runs_halt, infra_eq, publicOf_eq]
      | ok ro =>
        obtain ⟨root, obs⟩ := ro
        simp only
        cases nativeStop Native.manifest obs with
        | some p => simp only [runs_halt, infra_eq]
        | none =>
          refine runs_ask _ _ _ fit_sysview (fun _ => rfl) _ _ rest2 code _ fun sv rest3 => ?_
          cases sv with
          | view v => exact runs_barrier h lim j fp root v rest3 code
          | toolchain d => simp only [runs_halt, infra_eq]
          | fault k => simp only [runs_halt, infra_eq, publicOf_eq]

/-- C3 without a build with continuations: `entryWith` = `FoundRun`. -/
theorem runs_entryWith (h : ByteArray → String) (c : Ctx) (files : List (String × ByteArray))
    (i : Nat) (e : FvdepCore.Manifest.Entry) (code : UInt32) (stop : Stop → Plan UInt32)
    (k : Inputs → List Src → List (String × ByteArray) → Plan UInt32) (S : Stop → Evs → Prop)
    (K : Inputs → List Src → List (String × ByteArray) → Evs → Prop)
    (hs : ∀ st evs, Plan.Runs (stop st) evs (some code) ↔ S st evs)
    (hk : ∀ x srcs impl evs, Plan.Runs (k x srcs impl) evs (some code) ↔ K x srcs impl evs)
    (evs : Evs) :
    Plan.Runs (FvdepCore.Workflow.Status.entryWith h c files i e stop k) evs (some code) ↔
      FoundRun h c files i e S K evs := by
  unfold FvdepCore.Workflow.Status.entryWith FoundRun
  simp only [subjectOf_eq]
  cases FvdepCore.Oracle.rowOf c.index e.decl.module e.decl.version with
  | none =>
    simp only
    split <;> simp only [hs, infra_eq]
  | some row =>
    simp only
    refine
      FvdepAudit.Workflow.Check.Proof.runs_transportWith c i e _ _ _ S _ evs code hs fun tr evs0 =>
        ?_
    refine runs_ask _ _ _ (fit_closure _ _ _) (fun _ => rfl) _ _ evs0 code _ fun cl rest => ?_
    cases cl with
    | error why => simp only [hs, infra_eq]
    | ok srcs =>
      simp only
      cases
        FvdepCore.Oracle.coherence h (FvdepCore.Index.Command.textOfBytes c.snap.toolchain) c.index
          row (FvdepCore.Index.Rules.entryModule e.decl.module e.decl.version) srcs with
      | some why => simp only [hs, infra_eq]
      | none =>
        simp only [projection_eq]
        cases projS files e.implModules with
        | none => simp only [hs, infra_eq]
        | some impl =>
          cases projS files e.proofModules with
          | none => simp only [hs, infra_eq]
          | some
            proof =>
            simp only [FvdepCore.Workflow.Status.profile, FvdepCore.Hash.Tag.spelling]
            exact hk _ srcs impl rest

theorem runs_delivery (h : ByteArray → String) (lim : Limits) (c : Ctx) (out : String)
    (e : FvdepCore.Manifest.Entry) (evs : Evs) (code : UInt32) :
    Plan.Runs (delivery h lim c out e) evs (some code) ↔ DeliveryRun h lim c out e evs code := by
  unfold delivery DeliveryRun
  simp only [subjectOf_eq]
  cases c.lock with
  | none => simp only [runs_notBuilt, notDelivered_eq]
  | some lk =>
    simp only
    cases hag : agreement c.mf.manifest lk with
    | nil =>
      simp only
      by_cases hn : needsS lk e
      · have hb : FvdepCore.Workflow.Status.needs lk e = true := (needs_iff lk e).mpr hn
        simp only [hb, hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte, captureMods_eq]
        refine runs_ask _ _ _ (fit_capture _ _) (fun _ => rfl) _ _ evs code _ fun fs rest => ?_
        cases fs with
        | error d => simp only [runs_halt, infra_eq]
        | ok
          files =>
          refine
            runs_entryWith h c files 0 e code _ _ _ _ (fun st evs => runs_halt st [] evs code)
              (fun x srcs impl evs => ?_) rest
          simp only [status_eq]
          cases
            statusReason c.mf.manifest lk
              (FvdepAudit.Workflow.Check.Spec.snapshotS c.record c.index) x with
          | some r => simp only [runs_notBuilt, notDelivered_eq]
          | none =>
            simp only
            cases (entriesFor lk e.decl.module).head? with
            | none => simp only [runs_halt, internalStop_eq]
            | some rc =>
              cases rc with
              | proof cm d1 d2 => exact runs_pins h lim _ evs code
              | differential cm => simp only [runs_halt, internalStop_eq]
      · have hb : FvdepCore.Workflow.Status.needs lk e = false := by
          cases hx : FvdepCore.Workflow.Status.needs lk e
          · rfl
          · exact absurd ((needs_iff lk e).mp hx) hn
        simp only [hb, hn, Bool.not_false, ↓reduceIte, runs_notBuilt, notDelivered_eq]
    | cons d ds => simp only [runs_notBuilt, notDelivered_eq]

theorem runs_snapStage (h : ByteArray → String) (lim : Limits) (g : Got) (out : String)
    (e : FvdepCore.Manifest.Entry) (sr : Except FvdepCore.Library.Refusal FvdepCore.Oracle.Snap)
    (evs : Evs) (code : UInt32) :
    Plan.Runs (snapStage h lim g out e (.snapshot sr)) evs (some code) ↔
      ∃ evs₁ evs₂ r,
        evs = evs₁ ++ evs₂ ∧
          SnapRun (fun c evs r => Ends evs r (.ok c)) g sr evs₁ r ∧
          match r with
          | .error st => Halted st [] evs₂ code
          | .ok c => DeliveryRun h lim c out e evs₂ code := by
  unfold snapStage
  rw [Plan.runs_bind_some]
  refine exists_congr fun evs₁ => exists_congr fun evs₂ => exists_congr fun r => ?_
  refine and_congr_right fun _ => and_congr ?_ ?_
  · exact
      runs_onSnapshot (fun c => .pure (.ok c)) (fun c evs r => Ends evs r (.ok c))
        (fun c evs r => runs_ok c evs r) g sr evs₁ r
  · cases r with
    | error st => exact runs_halt st [] evs₂ code
    | ok c => exact runs_delivery h lim c out e evs₂ code

/-- U9 B2 `buildLibOrder`: a completed run of `fvdep build-lib` = `BuildLibRun`. -/
theorem buildLib_exact (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.BuildLib.plan h lim a) evs (some code) ↔
      BuildLibRun h lim a evs code := by
  unfold FvdepCore.Workflow.BuildLib.plan BuildLibRun
  rw [runs_fit (fits_project _)]
  refine exists_congr fun seen => exists_congr fun rest => and_congr_right fun _ => ?_
  simp only [projectDir_eq]
  cases FvdepAudit.Workflow.Check.Spec.projectS (selectProject seen) with
  | error st => exact runs_halt st [] rest code
  | ok dir =>
    simp only
    rw [runs_fit (fits_file _ _ _)]
    refine exists_congr fun mo => exists_congr fun rest2 => and_congr_right fun _ => ?_
    simp only [manifestStage, manifestText_eq]
    cases FvdepAudit.Workflow.Check.Spec.manifestTextS dir mo with
    | error st => exact runs_halt st [] rest2 code
    | ok text =>
      simp only
      rw [runs_fit (fits_parse _)]
      refine exists_congr fun pr => exists_congr fun rest3 => and_congr_right fun _ => ?_
      simp only [parseStage, manifestOf_eq]
      cases FvdepAudit.Workflow.Check.Spec.manifestOfS dir pr with
      | error st => exact runs_halt st [] rest3 code
      | ok mf =>
        simp only [requested_eq]
        cases hreq : FvdepAudit.Workflow.Check.Spec.requestedS mf [a.id] with
        | error st => exact runs_halt st [] rest3 code
        | ok es =>
          match es with
          | [] => exact runs_halt _ [] rest3 code
          | [e] =>
            simp only [entryRefusal_eq]
            cases entryRefusalS e with
            | some why => exact runs_notBuilt _ why [] rest3 code
            | none =>
              simp only
              rw [runs_fit (fits_file _ _ _)]
              refine exists_congr fun lo => exists_congr fun rest4 => and_congr_right fun _ => ?_
              simp only [lockStage, lockOf_eq]
              cases FvdepAudit.Workflow.Check.Spec.lockOfS dir lo with
              | error st => exact runs_halt st [] rest4 code
              | ok
                lock =>
                refine runs_ask _ _ _ (fit_dest _) (fun _ => rfl) _ _ rest4 code _ fun d rest5 => ?_
                simp only [destStage]
                cases d with
                | error why => simp only [runs_halt, infra_eq]
                | ok dd =>
                  simp only
                  cases FvdepCore.Admit.Plan.overlap dd with
                  | some x => simp only [runs_halt, infra_eq, overlapS]
                  | none =>
                    refine
                      runs_ask _ _ _ (fit_outDir _) (fun _ => rfl) _ _ rest5 code _ fun ob rest6 =>
                        ?_
                    simp only [outStage]
                    cases ob with
                    | error f =>
                      cases f with
                      | cache why => simp only [runs_halt, infra_eq]
                      | examine why => simp only [runs_halt, infra_eq, examineLine, examineS]
                    | ok o =>
                      simp only [outStop_eq]
                      cases outStopS (a.out.getD (dir ++ "/fvdep-build")) o with
                      | some st => exact runs_halt st [] rest6 code
                      | none =>
                        simp only
                        rw [runs_fit (fits_snapshot _ _)]
                        constructor
                        · rintro ⟨sr, rest7, rfl, hr⟩
                          obtain ⟨evs₁, evs₂, r, rfl, h1, h2⟩ :=
                            (runs_snapStage h lim _ _ e sr rest7 code).mp hr
                          exact ⟨sr, _, evs₁, evs₂, r, rfl, rfl, h1, h2⟩
                        · rintro ⟨sr, rest7, evs₁, evs₂, r, rfl, rfl, h1, h2⟩
                          exact
                            ⟨sr, _, rfl,
                              (runs_snapStage h lim _ _ e sr _ code).mpr
                                ⟨evs₁, evs₂, r, rfl, h1, h2⟩⟩
          | _ :: _ :: _ => exact runs_halt _ [] rest3 code

/-- U9 B2 `buildLibPrefix`: an interrupted run of `fvdep build-lib` = a prefix of a complete one. -/
theorem buildLib_prefix (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs)
    (hr : Plan.Runs (FvdepCore.Workflow.BuildLib.plan h lim a) evs none) :
    ∃ rest code, BuildLibRun h lim a (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := FvdepAudit.Index.Command.Proof.runs_extends hr
  exact ⟨rest, code, (buildLib_exact h lim a _ code).mp hc⟩

end FvdepAudit.Workflow.BuildLib.Proof

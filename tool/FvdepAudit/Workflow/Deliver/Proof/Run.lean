import FvdepAudit.CLib.Proof
import FvdepAudit.Doc.Proof.Rules
import FvdepAudit.Manifest.Proof.Rules
import FvdepAudit.Workflow.Check.Proof.Entries
import FvdepAudit.Workflow.Check.Proof.Report
import FvdepAudit.Workflow.Deliver.Spec
import FvdepAudit.Workflow.Status.Proof.Run

/-! The stages that `build-lib` + `build-wasm` share = their relations (contracts
`docs/contracts/U9-clib.md` B2, `docs/contracts/U21-wasm.md` B3): one lemma per stage, bottom-up;
each workflow effect's answer of its own kind (`Workflow.Fits`), each pure decision rewritten to its
statement; what follows a stage = any plan `k` with a relation `K` of its own. -/

namespace FvdepAudit.Workflow.Deliver.Proof

open Lean FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Ctx Limits Got ask)
open FvdepCore.Workflow.Deliver
open FvdepCore.CLib
open FvdepCore.Oracle (Cause Src)
open FvdepCore.Project (selectProject)
open FvdepAudit.Workflow.Deliver.Spec
open FvdepAudit.Workflow.Check.Spec (Evs Asked Ends plainS infraS irregularS internalS publicS stepS
  subjectS projS SnapRun)
open FvdepAudit.Workflow.Check.Proof (runs_projectStep runs_manifestStep runs_lockStep runs_destStep
  runs_pinned runs_ask runs_ok fits_file fits_project fits_parse fits_snapshot fit_dest fit_capture
  fit_tools fit_rows fit_closure fit_view fit_leanexport fit_barrier fit_clock lines_eq infra_eq
  plain_eq irregular_eq internalStop_eq publicOf_eq subjectOf_eq projection_eq captureMods_eq
  projectDir_eq manifestText_eq manifestOf_eq requested_eq lockOf_eq status_eq whyStop_eq)
open FvdepAudit.Workflow.Status.Proof (needs_iff)
open FvdepAudit.Workflow.Status.Spec (needsS)
open FvdepAudit.Index.Command.Proof (runs_fit runs_last)
open FvdepAudit.Index.Command.Spec (Out)

/-- What follows a stage, over the values that the stage gives: the plan `k` = the relation `K`. -/
def Follows {α : Type} (k : α → Plan UInt32) (K : α → Evs → UInt32 → Prop) : Prop :=
  ∀ a evs code, Plan.Runs (k a) evs (some code) ↔ K a evs code

/-! ## The effects' answers -/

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

theorem fit_outGuard (o l : String) (r : Workflow.Response) :
    Workflow.Fits (.outGuard o l) r ↔ ∃ x, r = .guard x := by cases r <;> simp [Workflow.Fits]

theorem fit_outRemove (o n : String) (r : Workflow.Response) :
    Workflow.Fits (.outRemove o n) r ↔ ∃ x, r = .written x := by cases r <;> simp [Workflow.Fits]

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

theorem entryRefusal_eq (word : String) (e : FvdepCore.Manifest.Entry) :
    entryRefusal word e = entryRefusalS word e := by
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

theorem busyLine_eq (word out : String) : busyLine word out = busyS word out := rfl

/-- C3: a build step's own fault = U5's class (`check`'s `stepCode` = its spec's `stepS`). -/
theorem stepCode_eq (k : Infra) : FvdepCore.Workflow.Check.stepCode k = stepS k := by
  cases k <;> rfl

/-- B2: the entries by their ids' texts, none lost, none added. -/
theorem byId_exact (es : List FvdepCore.Manifest.Entry) :
    (byId es).Perm es ∧
      (byId es).Pairwise fun a b => toString a.decl.module ≤ toString b.decl.module := by
  refine ⟨List.mergeSort_perm _ _, ?_⟩
  have h :=
    List.pairwise_mergeSort (le := fun a b : FvdepCore.Manifest.Entry =>
      decide (toString a.decl.module ≤ toString b.decl.module))
      (fun a b c h1 h2 => by
        simp only [decide_eq_true_eq] at h1 h2 ⊢
        exact Std.le_trans h1 h2)
      (fun a b => by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact Std.le_total ..)
      es
  exact h.imp fun h => by simpa using h

/-- B2: the entries asked for depend on the ids alone, never on their order in the line. -/
theorem requested_same {mf : FvdepCore.Manifest.ManifestFile} {ids other : List ModuleId}
    {es : List FvdepCore.Manifest.Entry} (hne : ids ≠ []) (h : ∀ m, m ∈ other ↔ m ∈ ids)
    (hr : FvdepCore.Workflow.Check.requested mf ids = .ok es) :
    FvdepCore.Workflow.Check.requested mf other = .ok es := by
  unfold FvdepCore.Workflow.Check.requested at hr ⊢
  split at hr
  · cases hr
  · rename_i hall
    have h1 : other.find? (fun m => !mf.modules.any (·.decl.module == m)) = none := by
      rw [List.find?_eq_none] at hall ⊢
      exact fun m hm => hall m ((h m).mp hm)
    have h2 : ids.isEmpty = false := by simpa [List.isEmpty_iff] using hne
    have h3 : other.isEmpty = false := by
      cases ids with
      | nil => exact absurd rfl hne
      | cons m ms =>
        have := (h m).mpr List.mem_cons_self
        cases other with
        | nil => cases this
        | cons _ _ => rfl
    have h4 (m : ModuleId) : other.contains m = ids.contains m := by
      rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]
      exact h m
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at hr
    simp only [h1, h3, Bool.false_eq_true, ↓reduceIte, h4]
    exact hr

/-- U21 B2 `byIdExact`. -/
theorem byId_claim :
    (∀ es : List FvdepCore.Manifest.Entry,
        (byId es).Perm es ∧
          (byId es).Pairwise fun a b => toString a.decl.module ≤ toString b.decl.module) ∧
      ∀ (mf : FvdepCore.Manifest.ManifestFile) (ids other : List ModuleId)
        (es : List FvdepCore.Manifest.Entry),
        ids ≠ [] →
          (∀ m, m ∈ other ↔ m ∈ ids) →
          FvdepCore.Workflow.Check.requested mf ids = .ok es →
          FvdepCore.Workflow.Check.requested mf other = .ok es :=
  ⟨byId_exact, fun _ _ _ _ hne h hr => requested_same hne h hr⟩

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

theorem runs_puts (out : String) (k : Plan UInt32) (K : Evs → UInt32 → Prop)
    (hk : ∀ evs code, Plan.Runs k evs (some code) ↔ K evs code) :
    ∀ (fs : List (String × ByteArray)) (evs : Evs) (code : UInt32),
      Plan.Runs (puts out fs k) evs (some code) ↔ PutsRun out fs K evs code
  | [], evs, code => hk evs code
  | f :: fs, evs, code => runs_put out f.1 f.2 _ _ (runs_puts out k K hk fs) evs code

theorem runs_publish (word out lock record : String) (files : List (String × ByteArray))
    (bytes : ByteArray) (k : Plan UInt32) (K : Evs → UInt32 → Prop)
    (hk : ∀ evs code, Plan.Runs k evs (some code) ↔ K evs code) (evs : Evs) (code : UInt32) :
    Plan.Runs (publish word out lock record files bytes k) evs (some code) ↔
      PublishRun word out lock record files bytes K evs code := by
  unfold publish PublishRun
  refine runs_ask _ _ _ (fit_outMake _) (fun _ => rfl) _ _ evs code _ fun w rest => ?_
  cases w with
  | error why => simp only [runs_halt, infra_eq]
  | ok u =>
    cases u
    refine runs_ask _ _ _ (fit_outGuard _ _) (fun _ => rfl) _ _ rest code _ fun g rest2 => ?_
    cases g with
    | busy => simp only [runs_halt, plain_eq, busyLine_eq]
    | nonregular k => simp only [runs_halt, infra_eq, irregular_eq]
    | fault r => simp only [runs_halt, infra_eq]
    | held =>
      refine runs_ask _ _ _ (fit_outRemove _ _) (fun _ => rfl) _ _ rest2 code _ fun rm rest3 => ?_
      cases rm with
      | error why => simp only [runs_halt, infra_eq]
      | ok u2 =>
        cases u2
        exact runs_puts out _ _ (runs_put out record bytes k K hk) files rest3 code

theorem runs_clocked {k : String → Plan UInt32} {K : String → Evs → UInt32 → Prop}
    (hk : Follows k K) (evs : Evs) (code : UInt32) :
    Plan.Runs (clocked k) evs (some code) ↔ ClockedRun K evs code := by
  unfold clocked ClockedRun
  refine runs_ask _ _ _ fit_clock (fun _ => rfl) _ _ evs code _ fun t rest => ?_
  by_cases hu : FvdepCore.Doc.isUtc t = true
  · have hU : FvdepAudit.Doc.Spec.UtcText t := (FvdepAudit.Doc.Proof.isUtc_iff t).mp hu
    simp only [hu, hU, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and, not_true_eq_false,
      false_and, or_false]
    exact hk t rest code
  · have hf : FvdepCore.Doc.isUtc t = false := by simpa using hu
    have hU : ¬FvdepAudit.Doc.Spec.UtcText t := fun x =>
      hu ((FvdepAudit.Doc.Proof.isUtc_iff t).mpr x)
    simp only [hf, hU, Bool.not_false, ↓reduceIte, runs_halt, false_and, not_false_eq_true,
      true_and, false_or]
    rfl

theorem runs_afterPhase1 {α : Type} (h : ByteArray → String) (F : Forms α) (j : Delivered)
    (implC : String) (abi : Name) {k : Bound α → Plan UInt32} {K : Bound α → Evs → UInt32 → Prop}
    (hk : Follows k K) (r : Except Cause Phase1Out) (evs : Evs) (code : UInt32) :
    Plan.Runs (afterPhase1 h F j implC abi k r) evs (some code) ↔
      Phase1Run h F j implC abi K r evs code := by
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
          cases F.of abi with
          | none => simp only [runs_notBuilt]
          | some form =>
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
                | ok b => exact hk _ evs code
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

theorem runs_afterResolve {α : Type} (h : ByteArray → String) (F : Forms α) (i : Nat)
    (j : Delivered) (spec : Name) (abi : Option (Name × Name)) {k : Bound α → Plan UInt32}
    {K : Bound α → Evs → UInt32 → Prop} (hk : Follows k K) (evs : Evs) (code : UInt32) :
    Plan.Runs (afterResolve h F i j spec abi k) evs (some code) ↔
      ResolvedRun h F i j spec abi K evs code := by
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
                runs_afterPhase1 h F j _ abiC hk r rest code

theorem runs_resolve {α : Type} (h : ByteArray → String) (lim : Limits) (F : Forms α) (i : Nat)
    (j : Delivered) {k : Bound α → Plan UInt32} {K : Bound α → Evs → UInt32 → Prop}
    (hk : Follows k K) (evs : Evs) (code : UInt32) :
    Plan.Runs (resolve h lim F i j k) evs (some code) ↔ ResolveRun h lim F i j K evs code := by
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
          | ok abi => exact runs_afterResolve h F i j spec abi hk rest2 code

theorem runs_barrier {α : Type} (h : ByteArray → String) (lim : Limits) (F : Forms α) (fp : String)
    (i : Nat) (j : Delivered) {k : Bound α → Plan UInt32} {K : Bound α → Evs → UInt32 → Prop}
    (hk : Follows k K) (evs : Evs) (code : UInt32) :
    Plan.Runs (barrier h lim F fp i j k) evs (some code) ↔
      BarrierRun h lim F fp i j K evs code := by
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
      | accepted x => exact runs_resolve h lim F i j hk rest2 code
      | refused x f => simp only [runs_notBuilt]
      | infra k d => simp only [runs_halt, infra_eq, publicOf_eq]

theorem runs_pins {k : Tools → Plan UInt32} {K : Tools → Evs → UInt32 → Prop} (hk : Follows k K)
    (evs : Evs) (code : UInt32) : Plan.Runs (pins k) evs (some code) ↔ PinsRun K evs code := by
  unfold pins PinsRun
  refine runs_ask _ _ _ (fit_tools _) (fun _ => rfl) _ _ evs code _ fun t rest => ?_
  cases t with
  | error k => simp only [runs_halt, infra_eq, publicOf_eq]
  | ok fp =>
    simp only
    cases fingerprintStop FvdepCore.Judge.verification fp with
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
          | view v => exact hk _ rest3 code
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

theorem runs_delivery (h : ByteArray → String) (c : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry)
    {k : Delivered → Plan UInt32} {K : Delivered → Evs → UInt32 → Prop} (hk : Follows k K)
    (evs : Evs) (code : UInt32) :
    Plan.Runs (delivery h c i e k) evs (some code) ↔ DeliveryRun h c i e K evs code := by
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
            runs_entryWith h c files i e code _ _ _ _ (fun st evs => runs_halt st [] evs code)
              (fun x srcs impl evs => ?_) rest
          simp only [status_eq]
          cases statusReason c.mf.manifest lk (FvdepAudit.Workflow.Check.Spec.ctxSnapshotS c) x with
          | some r => simp only [runs_notBuilt, notDelivered_eq]
          | none =>
            simp only
            cases (entriesFor lk e.decl.module).head? with
            | none => simp only [runs_halt, internalStop_eq]
            | some rc =>
              cases rc with
              | proof cm d1 d2 => exact hk _ evs code
              | differential cm => simp only [runs_halt, internalStop_eq]
      · have hb : FvdepCore.Workflow.Status.needs lk e = false := by
          cases hx : FvdepCore.Workflow.Status.needs lk e
          · rfl
          · exact absurd ((needs_iff lk e).mp hx) hn
        simp only [hb, hn, Bool.not_false, ↓reduceIte, runs_notBuilt, notDelivered_eq]
    | cons d ds => simp only [runs_notBuilt, notDelivered_eq]

theorem runs_snapStage (lim : Limits) (g : Got) {k : Ctx → Plan UInt32}
    {K : Ctx → Evs → UInt32 → Prop} (hk : Follows k K) (evs : Evs) (code : UInt32) :
    Plan.Runs (snapStage lim g k) evs (some code) ↔
      ∃ sr rest evs₁ evs₂ r,
        evs = (.snapshot (some (toString g.mf.library)) lim.library, .snapshot sr) :: rest ∧
          rest = evs₁ ++ evs₂ ∧
          SnapRun (fun c evs r => Ends evs r (.ok c)) g sr evs₁ r ∧
          match r with
          | .error st => Halted st [] evs₂ code
          | .ok c => K c evs₂ code := by
  unfold snapStage
  rw [Plan.runs_bind_some]
  have hp := runs_pinned (fun c => .pure (.ok c)) (fun c evs r => Ends evs r (.ok c)) runs_ok lim g
  constructor
  · rintro ⟨evs₀, evs₂, r, rfl, h1, h2⟩
    obtain ⟨sr, evs₁, rfl, h3⟩ := (hp evs₀ r).mp h1
    refine ⟨sr, evs₁ ++ evs₂, evs₁, evs₂, r, rfl, rfl, h3, ?_⟩
    cases r with
    | error st => exact (runs_halt st [] evs₂ code).mp h2
    | ok c => exact (hk c evs₂ code).mp h2
  · rintro ⟨sr, _, evs₁, evs₂, r, rfl, rfl, h1, h2⟩
    refine ⟨_ :: evs₁, evs₂, r, rfl, (hp _ r).mpr ⟨sr, evs₁, rfl, h1⟩, ?_⟩
    cases r with
    | error st => exact (runs_halt st [] evs₂ code).mpr h2
    | ok c => exact (hk c evs₂ code).mpr h2

theorem runs_front (word : String) (lim : Limits) (ids : List ModuleId)
    (project out : Option String) (k : Ctx → List FvdepCore.Manifest.Entry → String → Plan UInt32)
    (K : Ctx → List FvdepCore.Manifest.Entry → String → Evs → UInt32 → Prop)
    (hk : ∀ c es o evs code, Plan.Runs (k c es o) evs (some code) ↔ K c es o evs code) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (front word lim ids project out k) evs (some code) ↔
      FrontRun word lim ids project out K evs code := by
  have hs (st : Stop) (evs : Evs) (code : UInt32) := runs_halt st [] evs code
  let S (st : Stop) := Halted st []
  refine (runs_projectStep _ S hs _ _ _ (fun _ _ _ => Iff.rfl) evs code).trans ?_
  refine exists_congr fun seen => exists_congr fun rest => and_congr_right fun _ => ?_
  cases FvdepAudit.Workflow.Check.Spec.projectS (selectProject seen) with
  | error st => exact Iff.rfl
  | ok dir =>
    refine (runs_manifestStep _ S hs dir _ _ (fun _ _ _ => Iff.rfl) rest code).trans ?_
    refine exists_congr fun mo => exists_congr fun rest2 => and_congr_right fun _ => ?_
    cases FvdepAudit.Workflow.Check.Spec.manifestTextS dir mo with
    | error st => exact Iff.rfl
    | ok
      text =>
      refine exists_congr fun pr => exists_congr fun rest3 => and_congr_right fun _ => ?_
      cases FvdepAudit.Workflow.Check.Spec.manifestOfS dir pr with
      | error st => exact Iff.rfl
      | ok mf =>
        simp only [requested_eq]
        cases hreq : FvdepAudit.Workflow.Check.Spec.requestedS mf ids with
        | error st => exact hs st rest3 code
        | ok found =>
          simp only [entryRefusal_eq, subjectOf_eq]
          cases
            (byId found).findSome? fun e =>
              (entryRefusalS word e).map (FvdepAudit.Workflow.Check.Spec.subjectS e, ·) with
          | some r => exact runs_notBuilt _ _ [] rest3 code
          | none =>
            refine (runs_lockStep _ S hs dir _ _ (fun _ _ _ => Iff.rfl) rest3 code).trans ?_
            refine exists_congr fun lo => exists_congr fun rest4 => and_congr_right fun _ => ?_
            cases FvdepAudit.Workflow.Check.Spec.lockOfS dir lo with
            | error st => exact Iff.rfl
            | ok
              lock =>
              refine (runs_destStep _ S hs dir _ _ (fun _ _ => Iff.rfl) rest4 code).trans ?_
              refine exists_congr fun d => exists_congr fun rest5 => and_congr_right fun _ => ?_
              cases d with
              | error why => exact Iff.rfl
              | ok dd =>
                simp only
                cases FvdepCore.Admit.Plan.overlap dd with
                | some x => exact Iff.rfl
                | none =>
                  refine
                    runs_ask _ _ _ (fit_outDir _) (fun _ => rfl) _ _ rest5 code _ fun ob rest6 => ?_
                  simp only [outStage]
                  cases ob with
                  | error f =>
                    cases f with
                    | cache why => simp only [runs_halt, infra_eq]
                    | examine why => simp only [runs_halt, infra_eq, examineLine, examineS]
                  | ok o =>
                    simp only [outStop_eq]
                    cases outStopS (out.getD (dir ++ "/fvdep-build")) o with
                    | some st => exact hs st rest6 code
                    | none => exact runs_snapStage lim _ (fun c => hk c _ _) rest6 code

end FvdepAudit.Workflow.Deliver.Proof

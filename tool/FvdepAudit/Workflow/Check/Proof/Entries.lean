import FvdepAudit.Lifecycle.Transport.Proof
import FvdepAudit.Workflow.Check.Proof.Preflight
import FvdepAudit.Workflow.Differential.Proof

/-! Each entry's runs = `EntryRun` (C3–C6) + the loop = `LoopRun`: one lemma per stage,
bottom-up. -/

namespace FvdepAudit.Workflow.Check.Proof

open Lean FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Judge
open FvdepCore.Index FvdepCore.Workflow FvdepCore.Workflow.Check FvdepAudit.Workflow.Check.Spec
open FvdepCore.Oracle (Cause)
open FvdepAudit.Index.Command.Proof (runs_fit runs_then)

theorem runs_pure_out (v : ModOut) (evs : Evs) (o : ModOut) :
    Plan.Runs (.pure v : E) evs (some o) ↔ evs = [] ∧ o = v := by
  rw [Plan.runs_pure_iff]
  simp [eq_comm]

theorem built2_eq (os : List Obs) : built2 os = builtS os := rfl

theorem phaseCauses_eq (os : List Obs) : phaseCauses os = phaseCausesS os := rfl

theorem stepOut_eq (s : String) (k : Cause) :
    stepOut s k = .stop (infraS (stepS k.code) s!"{s}: {k.detail}") := by
  cases hk : k.code <;> simp [stepOut, stepCode, stepS, infra_eq, hk]

theorem causeOut_eq (s : String) (k : Cause) :
    causeOut s k = .stop (infraS (publicS k.code) s!"{s}: {k.detail}") := by
  simp only [causeOut, infra_eq, publicOf_eq]

theorem whyStop_eq (c : Ctx) (s : String) (w : FvdepCore.Oracle.Why) :
    whyStop c s w = whyS c s w := by cases w <;> rfl

theorem runs_onKernels (j : Job) (pre : Pre) (d1 d2 : Digest) (base : List Obs)
    (ks : Except (Infra × String) (List (Kernel × Except (Infra × String) KernelStatus × String)))
    (evs : Evs) (o : ModOut) :
    Plan.Runs (onKernels j pre d1 d2 base ks) evs (some o) ↔
      evs = [] ∧
        o =
          match ks with
          | .ok ks =>
            judgedS j.key (base ++ judgeObs pre d2 (FvdepCore.Admit.kresults ks))
              (pre.details.map FvdepCore.Profile.cutDetail ++ FvdepCore.Admit.kernelLines ks)
              (some (d1, d2))
          | .error (k, d) =>
            judgedS j.key (base ++ pre.obs ++ [.infra k d])
              (pre.details.map FvdepCore.Profile.cutDetail) (some (d1, d2)) := by
  cases ks with
  | ok ks => exact runs_pure_out _ evs o
  | error kd =>
    obtain ⟨k, d⟩ := kd
    exact runs_pure_out _ evs o

theorem runs_onPhases (h : ByteArray → String) (j : Job) (pr : Except Cause PhaseOut) (evs : Evs)
    (o : ModOut) :
    Plan.Runs (onPhases h j pr) evs (some o) ↔ JudgeRun h j.key j.jr j.i j.s pr evs o := by
  cases pr with
  | error k => simp only [onPhases, JudgeRun, runs_pure_out, causeOut_eq]
  | ok out =>
    simp only [onPhases, JudgeRun, built2_eq, phaseCauses_eq]
    cases builtS out.obs with
    | none => exact runs_pure_out _ evs o
    | some p =>
      obtain ⟨d1, d2⟩ := p
      cases out.e1 with
      | none => exact runs_pure_out _ evs o
      | some e1 =>
        cases out.e2 with
        | none => exact runs_pure_out _ evs o
        | some e2 =>
          simp only
          by_cases hd : h e1 ≠ d1 ∨ h e2 ≠ d2
          · have hb : (h e1 != d1 || h e2 != d2) = true := by simpa [bne_iff_ne] using hd
            simp only [hb, hd, ↓reduceIte]
            exact runs_pure_out _ evs o
          · have hb : (h e1 != d1 || h e2 != d2) = false := by simpa [bne_iff_ne] using hd
            simp only [hb, hd, Bool.false_eq_true, ↓reduceIte]
            split
            · exact
                runs_ask _ _ _ (fit_kernels _ _ _) (fun _ => rfl) _ _ evs o _ fun ks rest =>
                  runs_onKernels j _ d1 d2 _ ks rest o
            · exact runs_pure_out _ evs o

theorem subjectOf_eq (e : FvdepCore.Manifest.Entry) : subjectOf e = subjectS e := rfl

theorem projection_eq (files : List (String × ByteArray)) (ms : List String) :
    projection files ms = projS files ms := rfl

/-- U11 T5 + T6 `transportLineage`: the judged theorem + phase 2's extra sources = `transportedS`
over the transport + the names alone. -/
theorem transported_eq (tr : Option FvdepCore.Lifecycle.Transport) (implC proofC : String)
    (spec : Name) (shape : Option Name) :
    transported tr implC proofC spec shape = transportedS tr implC proofC spec shape := by
  cases tr with
  | none => rfl
  | some t =>
    simp only [transported, transportedS]
    cases (spec :: shape.toList).find? fun n => !FvdepCore.Package.Grammar.isPlainName n with
    | none => rfl
    | some n => simp only [infra_eq]

/-- U11 T3 + T4: the transport stage's runs = `TransportRun`, for any continuation + stop whose
runs are known. -/
theorem runs_transportWith {α : Type} (c : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry)
    (s : String) (stop : Stop → Plan α) (k : Option FvdepCore.Lifecycle.Transport → Plan α)
    (S : Stop → Evs → Prop) (K : Option FvdepCore.Lifecycle.Transport → Evs → Prop) (evs : Evs)
    (v : α) (hs : ∀ st rest, Plan.Runs (stop st) rest (some v) ↔ S st rest)
    (hk : ∀ tr rest, Plan.Runs (k tr) rest (some v) ↔ K tr rest) :
    Plan.Runs (transportWith c i e s stop k) evs (some v) ↔ TransportRun c i e s evs S K := by
  unfold transportWith TransportRun
  cases e.proofFor with
  | none => exact hk none evs
  | some u =>
    simp only
    cases FvdepCore.Lifecycle.originStop c.index c.mf.library e.decl.module u with
    | some st => exact hs st evs
    | none =>
      simp only
      rw [runs_fit (fits_file _ _ _)]
      refine exists_congr fun fo => exists_congr fun rest => and_congr_right fun _ => ?_
      simp only
      cases FvdepCore.Lifecycle.descriptorOf c.index c.mf.library c.snap.tree e u fo with
      | error st => exact hs st rest
      | ok d =>
        simp only
        rw [← FvdepAudit.Lifecycle.Transport.Proof.regs_eq d]
        refine
          runs_ask _ Workflow.Response.closure? Workflow.Response.closure (fit_closure _ _ _)
            (fun _ => rfl) _ _ rest v _ fun cl rest2 => ?_
        cases cl with
        | error why => exact hs _ rest2
        | ok srcs =>
          simp only
          cases
            FvdepCore.Lifecycle.selection c.mf.library
              (FvdepCore.Lifecycle.registryModules d.id (d.steps.map (·.1))) srcs with
          | error st => exact hs st rest2
          | ok lib => exact hk _ rest2

/-- The transport stage's events: the feed's read + one discovery (each meeting `Q` by `hfile` +
`hcl`), then its stop's or its continuation's. -/
theorem transport_events {c : Ctx} {i : Nat} {e : FvdepCore.Manifest.Entry} {s : String} {L : Evs}
    {S : Stop → Evs → Prop} {K : Option FvdepCore.Lifecycle.Transport → Evs → Prop}
    {Q : FvdepCore.Eff × FvdepCore.Response → Prop} (hr : TransportRun c i e s L S K)
    (hfile :
      ∀ fo, Q (.file c.snap.tree "lifecycle-v1.json" FvdepCore.Index.Command.feedCap, .file fo))
    (hcl : ∀ rs r, Q (.workflow (.closure i c.snap.tree rs), r))
    (hs : ∀ st rest, S st rest → ∀ x ∈ rest, Q x) (hk : ∀ tr rest, K tr rest → ∀ x ∈ rest, Q x) :
    ∀ x ∈ L, Q x := by
  unfold TransportRun at hr
  split at hr
  · exact hk none L hr
  · split at hr
    · exact hs _ L hr
    · obtain ⟨fo, rest, rfl, hr⟩ := hr
      intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hfile fo
      · split at hr
        · exact hs _ rest hr x hx
        · obtain ⟨cl, rest2, rfl, hp⟩ := hr
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact hcl _ _
          · split at hp
            · exact hs _ rest2 hp x hx
            · split at hp
              · exact hs _ rest2 hp x hx
              · exact hk _ rest2 hp x hx

theorem runs_resolved (h : ByteArray → String) (c : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry)
    (s specClosure implD proofD : String) (impl proof : List (String × ByteArray))
    (tr : Option FvdepCore.Lifecycle.Transport) (spec : Name) (abi : Option (Name × Name))
    (evs : Evs) (o : ModOut) :
    Plan.Runs (resolved h c i e s specClosure implD proofD impl proof tr spec abi) evs (some o) ↔
      ResolvedRun h c i e s specClosure implD proofD impl proof tr spec abi evs o := by
  unfold resolved ResolvedRun
  cases hI : e.decl.impl with
  | none => simp only [runs_pure_out, internalOut, internalStop_eq]
  | some implC =>
    cases hP : e.decl.proof with
    | none => simp only [runs_pure_out, internalOut, internalStop_eq]
    | some proofC =>
      cases hS : e.decl.shape with
      | none => simp only [runs_pure_out, internalOut, internalStop_eq]
      | some shape =>
        simp only [trustedNames]
        by_cases hc : shape = .abi ∧ abi = none
        · simp only [hc, and_self, ↓reduceIte, runs_pure_out, infra_eq]
        · simp only [hc, ↓reduceIte]
          by_cases h1 :
            FvdepCore.Oracle.nameOf implC ∈
              FvdepCore.Judge.mandatory ++ [`Eq, spec] ++
                ((if shape = .abi then abi else none).map (·.2)).toList
          · simp only [h1, ↓reduceIte, runs_pure_out, infra_eq]
          · simp only [h1, ↓reduceIte]
            by_cases h2 :
              FvdepCore.Oracle.nameOf proofC ∈
                FvdepCore.Judge.mandatory ++ [`Eq, spec] ++
                  ((if shape = .abi then abi else none).map (·.2)).toList
            · simp only [h2, ↓reduceIte, runs_pure_out, infra_eq]
            · simp only [h2, ↓reduceIte]
              rw [transported_eq]
              cases
                transportedS tr implC proofC spec
                  ((if shape = .abi then abi else none).map (·.2)) with
              | error st => exact runs_pure_out _ evs o
              | ok pe =>
                obtain ⟨proofT, extra⟩ := pe
                exact
                  runs_ask _ Workflow.Response.phases? Workflow.Response.phases (fit_phases _ _)
                    (fun _ => rfl) _ _ evs o _ fun pr rest => runs_onPhases h _ pr rest o

theorem runs_onEntryExport (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (s specClosure implD proofD : String)
    (impl proof : List (String × ByteArray)) (tr : Option FvdepCore.Lifecycle.Transport)
    (mods : List Name) (ex : Except Cause ByteArray) (evs : Evs) (o : ModOut) :
    Plan.Runs (onEntryExport h lim c i e s specClosure implD proofD impl proof tr mods ex) evs
        (some o) ↔
      match ex with
      | .error k => evs = [] ∧ o = .stop (infraS (publicS k.code) s!"{s}: {k.detail}")
      | .ok b3 =>
        match Export.read Lean.githash Lean.versionString b3 with
        | .error r =>
          evs = [] ∧
            o =
              .stop
                (infraS .io
                  (s!"{s}: the registry export is unreadable at line " ++ s!"{r.line}: {r.reason}"))
        | .ok ds =>
          match FvdepCore.Oracle.entrySpec lim.decodeNodes e.decl.module e.decl.version mods ds,
            FvdepCore.Oracle.entryAbi lim.decodeNodes e.decl.module e.decl.version mods ds with
          | .ok spec, .ok abi =>
            ResolvedRun h c i e s specClosure implD proofD impl proof tr spec abi evs o
          | .error w, _ => evs = [] ∧ o = .stop (whyS c s w)
          | _, .error w => evs = [] ∧ o = .stop (whyS c s w) := by
  cases ex with
  | error k => simp only [onEntryExport, runs_pure_out, causeOut_eq]
  | ok b3 =>
    simp only [onEntryExport]
    cases Export.read Lean.githash Lean.versionString b3 with
    | error r => simp only [runs_pure_out, infra_eq]
    | ok ds =>
      simp only
      cases FvdepCore.Oracle.entrySpec lim.decodeNodes e.decl.module e.decl.version mods ds with
      | error w => simp only [runs_pure_out, whyStop_eq]
      | ok spec =>
        cases FvdepCore.Oracle.entryAbi lim.decodeNodes e.decl.module e.decl.version mods ds with
        | error w => simp only [runs_pure_out, whyStop_eq]
        | ok abi =>
          exact runs_resolved h c i e s specClosure implD proofD impl proof tr spec abi evs o

theorem runs_entryProof (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (evs : Evs) (o : ModOut) :
    Plan.Runs (entryProof h lim c i e) evs (some o) ↔ ProofRun h lim c i e evs o := by
  unfold entryProof ProofRun
  simp only [subjectOf_eq]
  cases FvdepCore.Oracle.rowOf c.index e.decl.module e.decl.version with
  | none =>
    simp only
    split <;> simp only [runs_pure_out, infra_eq]
  | some row =>
    simp only
    refine
      runs_transportWith c i e _ _ _ (fun st rest => rest = [] ∧ o = .stop st) _ evs o
        (fun st rest => runs_pure_out _ rest o) fun tr evs0 => ?_
    refine
      runs_ask _ Workflow.Response.closure? Workflow.Response.closure (fit_closure _ _ _)
        (fun _ => rfl) _ _ evs0 o _ fun cl rest => ?_
    cases cl with
    | error why => simp only [runs_pure_out, infra_eq]
    | ok srcs =>
      simp only
      cases
        FvdepCore.Oracle.coherence h (FvdepCore.Index.Command.textOfBytes c.snap.toolchain) c.index
          row (FvdepCore.Index.Rules.entryModule e.decl.module e.decl.version) srcs with
      | some why => simp only [runs_pure_out, infra_eq]
      | none =>
        simp only [projection_eq]
        cases hi : projS c.files e.implModules with
        | none => simp only [runs_pure_out, infra_eq]
        | some impl =>
          cases hp : projS c.files e.proofModules with
          | none => simp only [runs_pure_out, infra_eq]
          | some proof =>
            simp only
            refine
              runs_ask _ Workflow.Response.barrier? Workflow.Response.barrier (fit_barrier _ _ _)
                (fun _ => rfl) _ _ rest o _ fun bv rest2 => ?_
            cases bv with
            | error kd =>
              obtain ⟨k, d⟩ := kd
              simp only [onBarrier, runs_pure_out, infra_eq, publicOf_eq]
            | ok b =>
              simp only [onBarrier]
              cases FvdepCore.Profile.verdictOf _ _ b with
              | refused r f => exact runs_pure_out _ rest2 o
              | infra k d => simp only [runs_pure_out, infra_eq, publicOf_eq]
              | accepted r =>
                simp only [afterBarrier]
                refine
                  runs_ask _ Workflow.Response.view? Workflow.Response.view (fit_view _ _ _)
                    (fun _ => rfl) _ _ rest2 o _ fun vw rest3 => ?_
                cases vw with
                | error k => simp only [runs_pure_out, causeOut_eq]
                | ok view =>
                  exact
                    runs_ask _ Workflow.Response.leanexport? Workflow.Response.leanexport
                      (fit_leanexport _ _ _ _) (fun _ => rfl) _ _ rest3 o _ fun ex rest4 =>
                      runs_onEntryExport h lim c i e _ _ _ _ impl proof tr _ ex rest4 o

/-! ### A differential entry (C7) -/

theorem fit_diffView (i : Nat) (t : String) (rs : List String) (r : Workflow.Response) :
    Workflow.Fits (.diffView i t rs) r ↔ ∃ x, r = .view x := by cases r <;> simp [Workflow.Fits]

theorem fit_diffExport (i : Nat) (v : String) (im rs : List String) (r : Workflow.Response) :
    Workflow.Fits (.diffExport i v im rs) r ↔ ∃ x, r = .leanexport x := by
  cases r <;> simp [Workflow.Fits]

theorem fit_evaluate (i : Nat) (v d : String) (b : ByteArray) (n : Nat) (r : Workflow.Response) :
    Workflow.Fits (.evaluate i v d b n) r ↔ ∃ x, r = .evaluate x := by
  cases r <;> simp [Workflow.Fits]

theorem fit_adapter (i : Nat) (d : String) (a : List String) (b : ByteArray)
    (r : Workflow.Response) : Workflow.Fits (.adapter i d a b) r ↔ ∃ x, r = .adapter x := by
  cases r <;> simp [Workflow.Fits]

theorem fit_frame (d : String) (a : List String) (r : Workflow.Response) :
    Workflow.Fits (.frame d a) r ↔ ∃ x, r = .frame x := by cases r <;> simp [Workflow.Fits]

theorem batch_eq (sig : FvdepCore.Protocol.Sig) (reqs : List (List FvdepCore.Protocol.Val)) :
    Differential.batch sig reqs =
      reqs.foldl (fun acc xs => (acc ++ FvdepCore.Workflow.Adapter.requestBytes sig xs).push 0x0A)
        .empty := rfl

theorem runs_onAdapter (c : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry) (s specClosure : String)
    (argv : List String) (sig : FvdepCore.Protocol.Sig) (reqs : List (List FvdepCore.Protocol.Val))
    (ws : List FvdepCore.Protocol.Reply) (lines : ByteArray) (evs : Evs) (o : ModOut) :
    Plan.Runs
        (ask (.adapter i c.dir argv lines) Workflow.Response.adapter?
          (.pure (internalOut "the adapter step")) (onAdapter c e s specClosure argv sig reqs ws))
        evs (some o) ↔
      AdapterRun c i e s specClosure argv sig reqs ws lines evs o := by
  unfold AdapterRun
  refine
    runs_ask _ Workflow.Response.adapter? Workflow.Response.adapter (fit_adapter _ _ _ _)
      (fun _ => rfl) _ _ evs o _ fun ad rest => ?_
  cases ad with
  | error k => simp only [onAdapter, runs_pure_out, stepOut_eq]
  | ok ob =>
    refine (runs_pure_out _ rest o).trans (and_congr_right fun _ => ⟨fun h => ?_, ?_⟩)
    · exact ⟨_, (FvdepAudit.Workflow.Differential.Proof.paired_exact sig reqs ws ob _).mp rfl, h⟩
    · rintro ⟨ps, hp, rfl⟩
      rw [← (FvdepAudit.Workflow.Differential.Proof.paired_exact sig reqs ws ob ps).mpr hp]
      rfl

theorem runs_onSpecExport (lim : Limits) (c : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry)
    (s specClosure : String) (argv : List String) (spec : Name) (view : String) (evs : Evs)
    (o : ModOut) :
    Plan.Runs
        (ask
          (.diffExport i view
            [FvdepCore.Oracle.Command.dotted (leanModule e.decl.module e.decl.version)]
            [toString spec])
          Workflow.Response.leanexport? (.pure (internalOut "the spec export"))
          (onSpecExport lim c i e s specClosure argv
            (FvdepCore.Index.Rules.entryModule e.decl.module e.decl.version) spec view))
        evs (some o) ↔
      OracleRun lim c i e s specClosure argv spec view evs o := by
  unfold OracleRun
  refine
    runs_ask _ Workflow.Response.leanexport? Workflow.Response.leanexport (fit_diffExport _ _ _ _)
      (fun _ => rfl) _ _ evs o _ fun sx rest => ?_
  cases sx with
  | error k => simp only [onSpecExport, runs_pure_out, causeOut_eq]
  | ok b =>
    simp only [onSpecExport]
    cases Export.read Lean.githash Lean.versionString b with
    | error r => simp only [runs_pure_out, infra_eq]
    | ok ds =>
      simp only
      cases FvdepCore.Oracle.specSig spec ds with
      | error w => simp only [runs_pure_out, whyStop_eq]
      | ok sig =>
        simp only [batch_eq]
        cases
          FvdepCore.Oracle.Command.stageFrom lim.oracle sig
            ((FvdepCore.Workflow.Adapter.of sig).foldl
              (fun acc xs => (acc ++ FvdepCore.Workflow.Adapter.requestBytes sig xs).push 0x0A)
              .empty)
            0 {} with
        | error x => simp only [runs_pure_out, infra_eq]
        | ok
          st =>
          refine
            runs_ask _ Workflow.Response.evaluate? Workflow.Response.evaluate
              (fit_evaluate _ _ _ _ _) (fun _ => rfl) _ _ rest o _ fun ev rest2 => ?_
          cases ev with
          | error k => simp only [onEvaluate, runs_pure_out, stepOut_eq]
          | ok out =>
            simp only [onEvaluate]
            cases FvdepCore.Oracle.merge sig.result st.reqs.reverse out with
            | error k => simp only [runs_pure_out, infra_eq]
            | ok ws => exact runs_onAdapter c i e s specClosure argv sig _ ws _ rest2 o

theorem runs_entryDiff (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (evs : Evs) (o : ModOut) :
    Plan.Runs (entryDiff h lim c i e) evs (some o) ↔ DiffRun h lim c i e evs o := by
  unfold entryDiff DiffRun
  simp only [subjectOf_eq]
  cases e.decl.adapter with
  | none => simp only [runs_pure_out, internalOut, internalStop_eq]
  | some argv =>
    cases FvdepCore.Oracle.rowOf c.index e.decl.module e.decl.version with
    | none =>
      simp only
      split <;> simp only [runs_pure_out, infra_eq]
    | some row =>
      simp only
      refine
        runs_ask _ Workflow.Response.closure? Workflow.Response.closure (fit_closure _ _ _)
          (fun _ => rfl) _ _ evs o _ fun cl rest => ?_
      cases cl with
      | error why => simp only [runs_pure_out, infra_eq]
      | ok srcs =>
        simp only
        cases
          FvdepCore.Oracle.coherence h (FvdepCore.Index.Command.textOfBytes c.snap.toolchain)
            c.index row (FvdepCore.Index.Rules.entryModule e.decl.module e.decl.version) srcs with
        | some why => simp only [runs_pure_out, infra_eq]
        | none =>
          simp only
          refine
            runs_ask _ Workflow.Response.view? Workflow.Response.view (fit_diffView _ _ _)
              (fun _ => rfl) _ _ rest o _ fun vw rest2 => ?_
          cases vw with
          | error k => simp only [runs_pure_out, causeOut_eq]
          | ok
            view =>
            refine
              runs_ask _ Workflow.Response.leanexport? Workflow.Response.leanexport
                (fit_diffExport _ _ _ _) (fun _ => rfl) _ _ rest2 o _ fun ex rest3 => ?_
            cases ex with
            | error k => simp only [onDiffEntry, runs_pure_out, causeOut_eq]
            | ok b3 =>
              simp only [onDiffEntry]
              cases Export.read Lean.githash Lean.versionString b3 with
              | error r => simp only [runs_pure_out, infra_eq]
              | ok ds =>
                simp only
                cases
                  FvdepCore.Oracle.entrySpec lim.decodeNodes e.decl.module e.decl.version
                    (FvdepCore.Index.Rules.closure _ _) ds with
                | error w => simp only [runs_pure_out, whyStop_eq]
                | ok spec => exact runs_onSpecExport lim c i e _ _ argv spec view rest3 o

theorem runs_entryOut (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (evs : Evs) (o : ModOut) :
    Plan.Runs (entryOut h lim c i e) evs (some o) ↔ EntryRun h lim c i e evs o := by
  unfold entryOut EntryRun isProof
  by_cases hp : e.decl.kind = .proof
  · simp only [hp, ↓reduceIte]
    exact runs_entryProof h lim c i e evs o
  · have hb : (e.decl.kind == .proof) = false := by simpa using hp
    simp only [hb, hp, Bool.false_eq_true, ↓reduceIte]
    exact runs_entryDiff h lim c i e evs o

theorem runs_loop (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (es : List FvdepCore.Manifest.Entry) (evs : Evs)
    (outs : List (FvdepCore.Manifest.Entry × ModOut)) :
    Plan.Runs (loop h lim c i es) evs (some outs) ↔ LoopRun h lim c i es evs outs := by
  induction es generalizing i evs outs with
  | nil =>
    simp only [loop, LoopRun]
    rw [Plan.runs_pure_iff]
    simp
  | cons e es ih =>
    simp only [loop, LoopRun]
    rw [Plan.runs_bind_some]
    constructor
    · rintro ⟨evs₁, evs₂, o, rfl, h1, h2⟩
      rw [Plan.runs_bind_some] at h2
      obtain ⟨evs₃, evs₄, rest, rfl, h3, h4⟩ := h2
      rw [Plan.runs_pure_iff] at h4
      obtain ⟨rfl, h4⟩ := h4
      cases h4
      exact
        ⟨evs₁, evs₃, o, rest, by simp, (runs_entryOut h lim c i e evs₁ o).mp h1,
          (ih (i + 1) evs₃ rest).mp h3, rfl⟩
    · rintro ⟨evs₁, evs₂, o, rest, rfl, h1, h2, rfl⟩
      refine ⟨evs₁, evs₂, o, rfl, (runs_entryOut h lim c i e evs₁ o).mpr h1, ?_⟩
      rw [Plan.runs_bind_some]
      exact ⟨evs₂, [], rest, by simp, (ih (i + 1) evs₂ rest).mpr h2, Plan.Runs.done _⟩

end FvdepAudit.Workflow.Check.Proof

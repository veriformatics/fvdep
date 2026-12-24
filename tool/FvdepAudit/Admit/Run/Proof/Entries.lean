import FvdepAudit.Admit.Run.Proof.Global

/-! Each entry's runs = `EntryRun` (B6, B7), the loop = `LoopRun`, the entries + results =
`EntriesRun`, the whole plan = `AdmitRun`. -/

namespace FvdepAudit.Admit.Run.Proof

open Lean FvdepCore FvdepCore.Admit FvdepCore.Admit.Plan FvdepCore.Evidence FvdepCore.Judge
open FvdepCore.Export FvdepCore.Index FvdepCore.Index.Registry FvdepCore.Index.Rules
open FvdepCore.Index.Statuses FvdepAudit.Admit.Run.Spec
open FvdepCore.Oracle (Cause)

theorem runs_pure_eends (v r : Admit.Outcome × List String) (evs : Evs) :
    Plan.Runs (.pure v) evs (some r) ↔ EEnds evs r v := by simp [Plan.runs_pure_iff, EEnds]

theorem runs_eout (o : Admit.Outcome) (evs : Evs) (r : Admit.Outcome × List String) :
    Plan.Runs (eout o) evs (some r) ↔ EEnds evs r (o, []) := runs_pure_eends _ _ _

/-! ## B7 -/

theorem runs_onKernels (j : Plan.Job) (d2 : Digest) (ps : List (Option ChallengeKey × Pre))
    (ws : List String)
    (a : Except (Infra × String) (List (Kernel × Except (Infra × String) KernelStatus × String)))
    (evs : Evs) (r : Admit.Outcome × List String) :
    Plan.Runs (onKernels j d2 ps ws a) evs (some r) ↔ Kerneled j d2 ps ws a evs r := by
  rcases a with ⟨c, d⟩ | ks
  · simp only [onKernels, Kerneled]
    cases ps with
    | nil => exact runs_pure_eends _ _ _
    | cons y ys =>
      simp only [verdict_eq]
      exact runs_pure_eends _ _ _
  · simp only [onKernels, Kerneled, judged_eq, kresults_eq, kernelLines_eq]
    exact runs_pure_eends _ _ _

theorem runs_onExport2 (j : Plan.Job) (items : List (Stmt × Name)) (ws : List String)
    (a : Except Cause (Except String ByteArray)) (evs : Evs) (r : Admit.Outcome × List String) :
    Plan.Runs (onExport2 j items ws a) evs (some r) ↔ Exported2 j items ws a evs r := by
  rcases a with k | why | b2
  · simp only [onExport2, Exported2, infraOf]
    exact runs_pure_eends _ _ _
  · simp only [onExport2, Exported2]
    exact runs_pure_eends _ _ _
  · simp only [onExport2, Exported2, preAll_eq, preOf_eq, List.map_map]
    have hj :
      (items.map fun y =>
          (((keyBase j.h j.p j.c j.sc).bind fun b =>
                  keyOf j.h b j.e y.2 (templateOf j.e.spec y.2 y.1),
                requestOf j.e.spec y.2 y.1).1,
            preS j.p j.c.d1 (j.h b2) j.c.w1 (readTables Lean.githash Lean.versionString b2)
              (((keyBase j.h j.p j.c j.sc).bind fun b =>
                    keyOf j.h b j.e y.2 (templateOf j.e.spec y.2 y.1),
                  requestOf j.e.spec y.2 y.1).2))) =
        items.map fun y =>
          (keyS j.h j.p j.c j.e j.sc y.2 y.1,
            preS j.p j.c.d1 (j.h b2) j.c.w1 (readTables Lean.githash Lean.versionString b2)
              (reqS j.e.spec y.2 y.1)) := by
      congr 1
      funext y
      rw [keyOf_eq]
      cases y.1 <;> rfl
    simp only [Function.comp_def] at hj ⊢
    rw [hj]
    cases
      (items.map fun y =>
            (keyS j.h j.p j.c j.e j.sc y.2 y.1,
              preS j.p j.c.d1 (j.h b2) j.c.w1 (readTables Lean.githash Lean.versionString b2)
                (reqS j.e.spec y.2 y.1))).find?
        fun y => !y.2.kernels with
    | some x =>
      obtain ⟨k, pre⟩ := x
      simp only [Option.elim, verdict_eq]
      exact runs_pure_eends _ _ _
    | none =>
      simp only [Option.elim]
      exact
        runs_ask _ Admit.Response.kernels? _ (fit_kernels _ _) (fun _ => rfl) _ _ _ _ _
          fun a rest => runs_onKernels j _ _ ws a rest r

theorem runs_onRootsT (j : Plan.Job) (items : List (Stmt × Name)) (ws : List String)
    (a : Except Cause (Option (Option Nat))) (evs : Evs) (r : Admit.Outcome × List String) :
    Plan.Runs (onRootsT j items ws a) evs (some r) ↔ RootedT j items ws a evs r := by
  rcases a with k | _ | l
  · simp only [onRootsT, RootedT, infraOf]
    exact runs_pure_eends _ _ _
  · simp only [onRootsT, RootedT, roots2_eq]
    exact
      runs_ask _ Admit.Response.leanexport? _ (fit_leanexport _ _ _) (fun _ => rfl) _ _ _ _ _
        fun a rest => runs_onExport2 j items ws a rest r
  · simp only [onRootsT, RootedT, missingRoot_eq, dedupStr_eq]
    exact runs_pure_eends _ _ _

theorem runs_onProofs (j : Plan.Job) (ss : List Stmt) (a : Except Cause (Except String ByteArray))
    (evs : Evs) (r : Admit.Outcome × List String) :
    Plan.Runs (onProofs j ss a) evs (some r) ↔ Proved j ss a evs r := by
  rcases a with k | why | b
  · simp only [onProofs, Proved, infraOf]
    exact runs_eout _ _ _
  · simp only [onProofs, Proved]
    exact runs_eout _ _ _
  · simp only [onProofs, Proved]
    cases readTables Lean.githash Lean.versionString b with
    | error f =>
      simp only [MapFail.text]
      exact runs_eout _ _ _
    | ok tp =>
      simp only [mapping_eq, proofFacts]
      cases mappingS j.lim.decodeNodes (factsWith (fun _ => .anonymous) tp) j.P ss with
      | error m =>
        simp only
        have hm : m.text = mapMsg m := by cases m <;> rfl
        rw [hm]
        exact runs_eout _ _ _
      | ok pt =>
        obtain ⟨pr, ts⟩ := pt
        simp only [ignoredCompat_eq, firstBadName_eq, dedupStr_eq]
        cases badS 0 (ts.map ("", ·)) with
        | some sn =>
          obtain ⟨_, n⟩ := sn
          exact runs_pure_eends _ _ _
        | none =>
          simp only
          exact
            runs_ask _ Admit.Response.roots? _ (fit_roots _ _ _) (fun _ => rfl) _ _ _ _ _
              fun a rest => runs_onRootsT j (ss.zip ts) _ a rest r

theorem runs_onRootsP (j : Plan.Job) (ss : List Stmt) (a : Except Cause (Option (Option Nat)))
    (evs : Evs) (r : Admit.Outcome × List String) :
    Plan.Runs (onRootsP j ss a) evs (some r) ↔ RootedP j ss a evs r := by
  rcases a with k | _ | l
  · simp only [onRootsP, RootedP, infraOf]
    exact runs_eout _ _ _
  · simp only [onRootsP, RootedP]
    exact
      runs_ask _ Admit.Response.leanexport? _ (fit_leanexport _ _ _) (fun _ => rfl) _ _ _ _ _
        fun a rest => runs_onProofs j ss a rest r
  · simp only [onRootsP, RootedP]
    exact runs_eout _ _ _

theorem runs_registry (j : Plan.Job) (k : Except Cause (Option (Option Nat)) → E)
    (K : Except Cause (Option (Option Nat)) → Evs → Admit.Outcome × List String → Prop)
    (hk : ∀ a evs r, Plan.Runs (k a) evs (some r) ↔ K a evs r) (evs : Evs)
    (r : Admit.Outcome × List String) :
    Plan.Runs (registry j k) evs (some r) ↔ Registered j K evs r := by
  unfold registry Registered
  cases j.cp.mods.lookup j.R with
  | none => exact runs_eout _ _ _
  | some m =>
    cases m with
    | ok =>
      exact
        runs_ask _ Admit.Response.roots? _ (fit_roots _ _ _) (fun _ => rfl) _ _ _ _ _ fun a rest =>
          hk a rest r
    | failed d => exact runs_eout _ _ _
    | skipped d => exact runs_eout _ _ _

theorem runs_entryWith (j : Plan.Job) (ss : List Stmt) (evs : Evs)
    (r : Admit.Outcome × List String) :
    Plan.Runs (entryWith j ss) evs (some r) ↔ EntryRunWith j ss evs r := by
  unfold entryWith EntryRunWith
  by_cases hs : ss = []
  · subst hs
    simp only [List.isEmpty_nil, ↓reduceIte]
    exact runs_eout _ _ _
  · have hs' : ss.isEmpty = false := List.isEmpty_eq_false_iff.mpr hs
    simp only [hs', hs, Bool.false_eq_true, ↓reduceIte]
    exact runs_registry j _ _ (fun a evs r => runs_onRootsP j ss a evs r) evs r

theorem runs_entry (h : ByteArray → String) (lim : Plan.Limits) (p : VProfile) (c : Ctx)
    (cp : Compiled) (e : Registry.Entry) (evs : Evs) (r : Admit.Outcome × List String) :
    Plan.Runs (entry h lim p c cp e) evs (some r) ↔ EntryRun h lim p c cp e evs r := by
  unfold entry EntryRun
  rw [statementsOf_eq]
  exact runs_entryWith _ _ _ _

theorem runs_publishedEntry (h : ByteArray → String) (lim : Plan.Limits) (p : VProfile) (c : Ctx)
    (cp : Compiled) (pe : ProfileEntry) (evs : Evs) (r : Admit.Outcome × List String) :
    Plan.Runs (publishedEntry h lim p c cp pe) evs (some r) ↔
      PublishedRun h lim p c cp pe evs r := by
  unfold publishedEntry PublishedRun
  rw [carrier_eq, claimsOf_eq]
  exact runs_entryWith _ _ _ _

/-! ## A preview (U10 B2) -/

theorem runs_previewOut (j : Plan.Job) (pe : ProfileEntry) (ws : List String)
    (x : Except Admit.Outcome (List (Name × Option String))) (evs : Evs)
    (r : Admit.Outcome × List String) :
    Plan.Runs (previewOut j pe ws x) evs (some r) ↔ PreOut j pe ws x evs r := by
  rcases x with o | rs
  · exact runs_pure_eends _ _ _
  · simp only [previewOut, PreOut, publishWarnings_eq]
    have hf :
      (rs.filterMap fun r => if r.2.isNone then some r.1 else none) =
        rs.filterMap fun y => if y.2 = none then some y.1 else none := by
      congr 1
      funext y
      cases y.2 <;> rfl
    rw [hf]
    exact runs_pure_eends _ _ _

theorem runs_onPreKernels (j : Plan.Job) (pe : ProfileEntry) (d2 : Digest)
    (ps : List (Name × Option (Option ChallengeKey × Pre))) (ws : List String)
    (a : Except (Infra × String) (List (Kernel × Except (Infra × String) KernelStatus × String)))
    (evs : Evs) (r : Admit.Outcome × List String) :
    Plan.Runs (onPreKernels j pe d2 ps ws a) evs (some r) ↔ PreKerneled j pe d2 ps ws a evs r := by
  rcases a with ⟨c, d⟩ | ks
  · simp only [onPreKernels, PreKerneled]
    rw [findSome_head]
    cases ps.filterMap (·.2) with
    | nil =>
      simp only [List.head?_nil, internalOf, internal_eq]
      exact runs_pure_eends _ _ _
    | cons y ys =>
      simp only [List.head?_cons, verdict_eq]
      exact runs_pure_eends _ _ _
  · simp only [onPreKernels, PreKerneled, verdict_eq, kresults_eq, kernelLines_eq, claimResults_eq]
    exact runs_previewOut _ _ _ _ _ _

theorem runs_onPreExport2 (j : Plan.Job) (pe : ProfileEntry) (cs : List (Name × Option Name))
    (ws : List String) (a : Except Cause (Except String ByteArray)) (evs : Evs)
    (r : Admit.Outcome × List String) :
    Plan.Runs (onPreExport2 j pe cs ws a) evs (some r) ↔ PreExported2 j pe cs ws a evs r := by
  rcases a with k | why | b2
  · simp only [onPreExport2, PreExported2, infraOf]
    exact runs_pure_eends _ _ _
  · simp only [onPreExport2, PreExported2]
    exact runs_pure_eends _ _ _
  · simp only [onPreExport2, PreExported2]
    have hps :
      (cs.map fun y =>
          (y.1,
            y.2.map fun t =>
              ((keyBase j.h j.p j.c j.sc).bind fun b =>
                  keyOf j.h b j.e t (templateOf j.e.spec t (.prop y.1)),
                preOf j.p j.c.d1 (j.h b2) j.c.w1
                  ((readTables Lean.githash Lean.versionString b2).map viewOf)
                  (requestOf j.e.spec t (.prop y.1))))) =
        cs.map fun y =>
          (y.1,
            y.2.map fun t =>
              (keyS j.h j.p j.c j.e j.sc t (.prop y.1),
                preS j.p j.c.d1 (j.h b2) j.c.w1 (readTables Lean.githash Lean.versionString b2)
                  (reqS j.e.spec t (.prop y.1)))) := by
      congr 1
      funext y
      congr 1
      congr 1
      funext t
      rw [keyOf_eq, preOf_eq]
      rfl
    rw [hps]
    generalize
      (cs.map fun y =>
        (y.1,
          y.2.map fun t =>
            (keyS j.h j.p j.c j.e j.sc t (.prop y.1),
              preS j.p j.c.d1 (j.h b2) j.c.w1 (readTables Lean.githash Lean.versionString b2)
                (reqS j.e.spec t (.prop y.1))))) =
      ps
    cases (ps.filter fun y => y.2.any fun x => !x.2.kernels).head? with
    | none =>
      exact
        runs_ask _ Admit.Response.kernels? _ (fit_kernels _ _) (fun _ => rfl) _ _ _ _ _
          fun a rest => runs_onPreKernels j pe _ ps ws a rest r
    | some fx =>
      obtain ⟨f, x⟩ := fx
      simp only [failedResults, verdict_eq, stageReason_eq, claimResults_eq, negLine_eq,
        withNegs_eq]
      exact runs_previewOut _ _ _ _ _ _

theorem runs_onPreRootsT (j : Plan.Job) (pe : ProfileEntry) (cs : List (Name × Option Name))
    (ws : List String) (a : Except Cause (Option (Option Nat))) (evs : Evs)
    (r : Admit.Outcome × List String) :
    Plan.Runs (onPreRootsT j pe cs ws a) evs (some r) ↔ PreRootedT j pe cs ws a evs r := by
  rcases a with k | _ | l
  · simp only [onPreRootsT, PreRootedT, infraOf]
    exact runs_pure_eends _ _ _
  · simp only [onPreRootsT, PreRootedT, roots2_eq]
    exact
      runs_ask _ Admit.Response.leanexport? _ (fit_leanexport _ _ _) (fun _ => rfl) _ _ _ _ _
        fun a rest => runs_onPreExport2 j pe cs ws a rest r
  · simp only [onPreRootsT, PreRootedT, missingRoot_eq, dedupStr_eq]
    exact runs_pure_eends _ _ _

theorem runs_onPreProofs (j : Plan.Job) (pe : ProfileEntry) (cl : List Name)
    (a : Except Cause (Except String ByteArray)) (evs : Evs) (r : Admit.Outcome × List String) :
    Plan.Runs (onPreProofs j pe cl a) evs (some r) ↔ PreProved j pe cl a evs r := by
  rcases a with k | why | b
  · simp only [onPreProofs, PreProved, infraOf]
    exact runs_eout _ _ _
  · simp only [onPreProofs, PreProved]
    exact runs_eout _ _ _
  · simp only [onPreProofs, PreProved]
    cases readTables Lean.githash Lean.versionString b with
    | error f =>
      simp only [MapFail.text]
      exact runs_eout _ _ _
    | ok tp =>
      simp only [previewMapping_eq, proofFacts]
      cases preMappingS j.lim.decodeNodes (factsWith (fun _ => .anonymous) tp) j.P cl with
      | error m =>
        simp only
        have hm : m.text = mapMsg m := by cases m <;> rfl
        rw [hm]
        exact runs_eout _ _ _
      | ok pt =>
        obtain ⟨pr, ts⟩ := pt
        simp only [ignoredCompat_eq, firstBadName_eq, dedupStr_eq]
        cases hm : ts.filterMap id with
        | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte]
          exact runs_previewOut _ _ _ _ _ _
        | cons t rest =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          cases badS 0 ((t :: rest).map ("", ·)) with
          | some sn =>
            obtain ⟨_, n⟩ := sn
            exact runs_pure_eends _ _ _
          | none =>
            simp only
            exact
              runs_ask _ Admit.Response.roots? _ (fit_roots _ _ _) (fun _ => rfl) _ _ _ _ _
                fun a rest => runs_onPreRootsT j pe (cl.zip ts) _ a rest r

theorem runs_onPreRootsP (j : Plan.Job) (pe : ProfileEntry) (cl : List Name)
    (a : Except Cause (Option (Option Nat))) (evs : Evs) (r : Admit.Outcome × List String) :
    Plan.Runs (onPreRootsP j pe cl a) evs (some r) ↔ PreRootedP j pe cl a evs r := by
  rcases a with k | _ | l
  · simp only [onPreRootsP, PreRootedP, infraOf]
    exact runs_eout _ _ _
  · simp only [onPreRootsP, PreRootedP]
    exact
      runs_ask _ Admit.Response.leanexport? _ (fit_leanexport _ _ _) (fun _ => rfl) _ _ _ _ _
        fun a rest => runs_onPreProofs j pe cl a rest r
  · simp only [onPreRootsP, PreRootedP]
    exact runs_eout _ _ _

theorem runs_previewEntry (h : ByteArray → String) (lim : Plan.Limits) (p : VProfile) (c : Ctx)
    (cp : Compiled) (pe : ProfileEntry) (evs : Evs) (r : Admit.Outcome × List String) :
    Plan.Runs (previewEntry h lim p c cp pe) evs (some r) ↔ PreviewRun h lim p c cp pe evs r := by
  unfold previewEntry PreviewRun
  cases hops : pe.operations with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte]
    exact runs_eout _ _ _
  | cons o
    os =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, carrier_eq, claimsOf_eq,
      profileProofsName, previewRoot_eq]
    exact runs_registry _ _ _ (fun a evs r => runs_onPreRootsP _ _ _ a evs r) evs r

theorem runs_targetRun (h : ByteArray → String) (lim : Plan.Limits) (p : VProfile) (c : Ctx)
    (cp : Compiled) (t : Plan.Target) (evs : Evs) (r : Admit.Outcome × List String) :
    Plan.Runs (t.run h lim p c cp) evs (some r) ↔ TargetRun h lim p c cp t evs r := by
  cases t with
  | op e => exact runs_entry _ _ _ _ _ _ _ _
  | pub pe => exact runs_publishedEntry _ _ _ _ _ _ _ _
  | pre pe => exact runs_previewEntry _ _ _ _ _ _ _ _

/-! ## The loop, the entries, the plan -/

theorem runs_loop (h : ByteArray → String) (lim : Plan.Limits) (p : VProfile) (c : Ctx)
    (cp : Compiled) (ts : List Plan.Target) (evs : Evs) (rs : List (Admit.Outcome × List String)) :
    Plan.Runs (loop h lim p c cp ts) evs (some rs) ↔ LoopRun h lim p c cp ts evs rs := by
  induction ts generalizing evs rs with
  | nil => simp only [loop, LoopRun, Plan.runs_pure_iff, Option.some.injEq]
  | cons t ts ih =>
    simp only [loop, LoopRun]
    rw [Plan.runs_bind_some]
    refine exists_congr fun evs₁ => exists_congr fun evs₂ => exists_congr fun o => ?_
    rw [runs_targetRun]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [← isInfra_eq]
    cases hi : o.1.isInfra with
    | true => simp only [↓reduceIte, Plan.runs_pure_iff, Option.some.injEq]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Plan.runs_bind_some]
      constructor
      · rintro ⟨e₁, e₂, rest, rfl, hl, hp⟩
        obtain ⟨rfl, hr⟩ := (Plan.runs_pure_iff _ _ _).mp hp
        exact ⟨rest, by simpa using (ih e₁ rest).mp hl, Option.some.inj hr⟩
      · rintro ⟨rest, hl, rfl⟩
        refine ⟨evs₂, [], rest, by simp, (ih evs₂ rest).mpr hl, ?_⟩
        exact .done _

theorem runs_finish (digest pid : String) (rs : List (Admit.Outcome × List String)) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (finish digest pid rs) evs (some code) ↔ Finished digest pid rs evs code := by
  unfold finish Finished
  simp only [FvdepAudit.Index.Command.Proof.runs_then (Plan.fits_out _),
    FvdepAudit.Index.Command.Proof.runs_last (Plan.fits_err _), lines_eq]
  constructor
  · rintro ⟨rest, rfl, rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, rfl, rfl, rfl⟩

theorem runs_entries (h : ByteArray → String) (lim : Plan.Limits) (p : VProfile) (c : Ctx)
    (evs : Evs) (code : UInt32) :
    Plan.Runs (entries h lim p c) evs (some code) ↔ EntriesRun h lim p c evs code := by
  unfold Plan.entries EntriesRun
  rw [targets_eq]
  cases hts : targetsS c.lists with
  | nil =>
    simp only [FvdepCore.Index.Command.stop, noEntry, List.isEmpty_cons, Bool.false_eq_true,
      ↓reduceIte, FvdepAudit.Index.Command.Proof.runs_last (Plan.fits_err _), lines_eq]
  | cons t ts =>
    simp only [idle_eq]
    by_cases ha : ∀ x ∈ t :: ts, idleS c.lists x ≠ none
    · have ha' : ((t :: ts).all fun x => (idleS c.lists x).isSome) = true := by
        simp only [List.all_eq_true, Option.isSome_iff_ne_none]
        exact ha
      rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
      simp only [ha', ↓reduceIte]
      exact runs_finish _ _ _ _ _
    · have ha' : ((t :: ts).all fun x => (idleS c.lists x).isSome) = false := by
        cases hall : (t :: ts).all fun x => (idleS c.lists x).isSome with
        | false => rfl
        | true =>
          exfalso
          apply ha
          intro x hx
          exact Option.isSome_iff_ne_none.mp (List.all_eq_true.mp hall x hx)
      rw [ite_eq_right_of_eq_false _ _ (eq_false ha)]
      simp only [ha', Bool.false_eq_true, ↓reduceIte, phase2_eq]
      refine
        runs_ask _ Admit.Response.compile? _ (fit_compile _ _) (fun _ => rfl) _ _ _ _ _
          fun a rest => ?_
      rcases a with k | cp
      · simp only
        rw [FvdepAudit.Index.Command.Proof.runs_stop _ (List.cons_ne_nil _ _), causeLine_eq]
        rfl
      · simp only
        rw [Plan.runs_bind_some]
        refine exists_congr fun evs₁ => exists_congr fun evs₂ => exists_congr fun rs => ?_
        rw [runs_loop, runs_finish]

theorem runs_gstop (g : GStop) (evs : Evs) (code : UInt32) :
    Plan.Runs (gstop g) evs (some code) ↔ Stopped g evs code := by
  cases g with
  | refused ls =>
    simp only [gstop, Stopped, FvdepAudit.Index.Command.Proof.runs_last (Plan.fits_out _), lines_eq,
      refusedLine_eq]
  | fail l =>
    simp only [gstop, Stopped]
    rw [FvdepAudit.Index.Command.Proof.runs_stop _ (List.cons_ne_nil _ _)]
    rfl

/-- B1–B10: a completed run of `fvdep admit` = a run written apart. -/
theorem admit_exact (h : ByteArray → String) (lim : Plan.Limits) (p : VProfile) (dir : String)
    (rev : Option String) (evs : Evs) (code : UInt32) :
    Plan.Runs (Plan.plan h lim p dir rev) evs (some code) ↔ AdmitRun h lim p dir rev evs code := by
  unfold Plan.plan AdmitRun
  rw [Plan.runs_bind_some]
  refine exists_congr fun evs₁ => exists_congr fun evs₂ => exists_congr fun r => ?_
  rw [runs_global]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  cases r with
  | error g => exact runs_gstop g evs₂ code
  | ok c => exact runs_entries h lim p c evs₂ code

end FvdepAudit.Admit.Run.Proof

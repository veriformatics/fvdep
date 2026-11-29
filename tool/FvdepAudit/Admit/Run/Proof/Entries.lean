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
          (((keyBase j.h j.p j.c j.e).bind fun b =>
                  keyOf j.h b j.e y.2 (templateOf j.e.spec y.2 y.1),
                requestOf j.e.spec y.2 y.1).1,
            preS j.p j.c.d1 (j.h b2) j.c.w1 (readTables Lean.githash Lean.versionString b2)
              (((keyBase j.h j.p j.c j.e).bind fun b =>
                    keyOf j.h b j.e y.2 (templateOf j.e.spec y.2 y.1),
                  requestOf j.e.spec y.2 y.1).2))) =
        items.map fun y =>
          (keyS j.h j.p j.c j.e y.2 y.1,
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
            (keyS j.h j.p j.c j.e y.2 y.1,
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
      cases
        mappingS j.lim.decodeNodes (factsWith (fun _ => .anonymous) tp) (proofsName j.e.module)
          ss with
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

theorem runs_entry (h : ByteArray → String) (lim : Plan.Limits) (p : VProfile) (c : Ctx)
    (cp : Compiled) (e : Registry.Entry) (evs : Evs) (r : Admit.Outcome × List String) :
    Plan.Runs (entry h lim p c cp e) evs (some r) ↔ EntryRun h lim p c cp e evs r := by
  simp only [entry, EntryRun, statementsOf_eq]
  by_cases hs : stmtsS c.lists e = []
  · simp only [hs, List.isEmpty_nil, ↓reduceIte]
    exact runs_eout _ _ _
  · have hs' : (stmtsS c.lists e).isEmpty = false := List.isEmpty_eq_false_iff.mpr hs
    simp only [hs', hs, Bool.false_eq_true, ↓reduceIte]
    cases cp.mods.lookup (dotted (reroot e.module)) with
    | none => exact runs_eout _ _ _
    | some m =>
      cases m with
      | ok =>
        exact
          runs_ask _ Admit.Response.roots? _ (fit_roots _ _ _) (fun _ => rfl) _ _ _ _ _
            fun a rest => runs_onRootsP _ _ a rest r
      | failed d => exact runs_eout _ _ _
      | skipped d => exact runs_eout _ _ _

/-! ## The loop, the entries, the plan -/

theorem runs_loop (h : ByteArray → String) (lim : Plan.Limits) (p : VProfile) (c : Ctx)
    (cp : Compiled) (es : List Registry.Entry) (evs : Evs)
    (rs : List (Admit.Outcome × List String)) :
    Plan.Runs (loop h lim p c cp es) evs (some rs) ↔ LoopRun h lim p c cp es evs rs := by
  induction es generalizing evs rs with
  | nil => simp only [loop, LoopRun, Plan.runs_pure_iff, Option.some.injEq]
  | cons e es ih =>
    simp only [loop, LoopRun]
    rw [Plan.runs_bind_some]
    refine exists_congr fun evs₁ => exists_congr fun evs₂ => exists_congr fun o => ?_
    rw [runs_entry]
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
  cases hes : c.lists.entries with
  | nil =>
    simp only [FvdepCore.Index.Command.stop, noEntry, List.isEmpty_cons, Bool.false_eq_true,
      ↓reduceIte, FvdepAudit.Index.Command.Proof.runs_last (Plan.fits_err _), lines_eq]
  | cons e es =>
    simp only
    by_cases ha : ∀ x ∈ e :: es, stmtsS c.lists x = []
    · have ha' : ((e :: es).all fun x => (statementsOf c.lists x).isEmpty) = true := by
        simp only [List.all_eq_true, statementsOf_eq, List.isEmpty_iff]
        exact ha
      rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
      simp only [ha', ↓reduceIte]
      exact runs_finish _ _ _ _ _
    · have ha' : ((e :: es).all fun x => (statementsOf c.lists x).isEmpty) = false := by
        cases hall : (e :: es).all fun x => (statementsOf c.lists x).isEmpty with
        | false => rfl
        | true =>
          exfalso
          apply ha
          intro x hx
          have hx' := List.all_eq_true.mp hall x hx
          simpa [statementsOf_eq] using hx'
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
    simp only [gstop, Stopped, FvdepAudit.Index.Command.Proof.runs_last (Plan.fits_out _), lines_eq]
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

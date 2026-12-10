import FvdepAudit.Admit.Run.Proof.Pure
import FvdepAudit.Index.Command.Proof.Basic

/-! The global stage's runs = `GlobalRun` (B10 → B5): one lemma per stage, bottom-up; each
admission effect's answer of its own kind (`Admit.Fits`), each pure decision rewritten to its
statement (`Proof.Pure`). -/

namespace FvdepAudit.Admit.Run.Proof

open Lean FvdepCore FvdepCore.Admit FvdepCore.Admit.Plan FvdepCore.Evidence FvdepCore.Judge
open FvdepCore.Export FvdepCore.Index FvdepCore.Index.Registry FvdepCore.Index.Rules
open FvdepCore.Index.Statuses FvdepAudit.Admit.Run.Spec
open FvdepCore.Oracle (Cause)

/-! ## One admission effect -/

theorem fits_admit (e : Admit.Eff) (resp : FvdepCore.Response) :
    FvdepCore.Fits (.admit e) resp ↔ ∃ r, resp = .admit r ∧ Admit.Fits e r := by
  cases resp <;> simp [FvdepCore.Fits]

theorem runs_ask {α β : Type} (e : Admit.Eff) (proj : Admit.Response → Option β)
    (inj : β → Admit.Response) (hfit : ∀ r, Admit.Fits e r ↔ ∃ x, r = inj x)
    (hproj : ∀ x, proj (inj x) = some x) (other : Plan α) (k : β → Plan α) (evs : Evs) (v : α)
    (P : β → Evs → Prop) (hk : ∀ x rest, Plan.Runs (k x) rest (some v) ↔ P x rest) :
    Plan.Runs (ask e proj other k) evs (some v) ↔ Asked e inj evs P := by
  unfold ask Asked
  rw [FvdepAudit.Index.Command.Proof.runs_fit (C := fun x => .admit (inj x))]
  · simp only [hproj, hk]
  · intro resp
    rw [fits_admit]
    constructor
    · rintro ⟨r, rfl, hr⟩
      obtain ⟨x, rfl⟩ := (hfit r).mp hr
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨inj x, rfl, (hfit _).mpr ⟨x, rfl⟩⟩

/-! Each kind's answers. -/

theorem fit_dest (d : String) (r : Admit.Response) : Admit.Fits (.dest d) r ↔ ∃ x, r = .dest x := by
  cases r <;> simp [Admit.Fits]

theorem fit_base (d v : String) (r : Admit.Response) :
    Admit.Fits (.base d v) r ↔ ∃ x, r = .base x := by cases r <;> simp [Admit.Fits]

theorem fit_tools (r : Admit.Response) : Admit.Fits .tools r ↔ ∃ x, r = .tools x := by
  cases r <;> simp [Admit.Fits]

theorem fit_capture (d : String) (r : Admit.Response) :
    Admit.Fits (.capture d) r ↔ ∃ x, r = .capture x := by cases r <;> simp [Admit.Fits]

theorem fit_barrier (b : ByteArray) (fs : List (String × ByteArray)) (r : Admit.Response) :
    Admit.Fits (.barrier b fs) r ↔ ∃ x, r = .barrier x := by cases r <;> simp [Admit.Fits]

theorem fit_fill (fs : List (String × ByteArray)) (r : Admit.Response) :
    Admit.Fits (.fill fs) r ↔ ∃ x, r = .fill x := by cases r <;> simp [Admit.Fits]

theorem fit_roots (v : String) (is rs : List String) (r : Admit.Response) :
    Admit.Fits (.roots v is rs) r ↔ ∃ x, r = .roots x := by cases r <;> simp [Admit.Fits]

theorem fit_leanexport (v : String) (is rs : List String) (r : Admit.Response) :
    Admit.Fits (.leanexport v is rs) r ↔ ∃ x, r = .leanexport x := by cases r <;> simp [Admit.Fits]

theorem fit_observe (v d : String) (b : ByteArray) (n : Nat) (r : Admit.Response) :
    Admit.Fits (.observe v d b n) r ↔ ∃ x, r = .observe x := by cases r <;> simp [Admit.Fits]

theorem fit_compile (v : String) (fs : List (String × ByteArray)) (r : Admit.Response) :
    Admit.Fits (.compile v fs) r ↔ ∃ x, r = .compile x := by cases r <;> simp [Admit.Fits]

theorem fit_kernels (b : ByteArray) (d : String) (r : Admit.Response) :
    Admit.Fits (.kernels b d) r ↔ ∃ x, r = .kernels x := by cases r <;> simp [Admit.Fits]

/-! ## Terminal values -/

theorem runs_pure_ends (v r : Except GStop Ctx) (evs : Evs) :
    Plan.Runs (.pure v) evs (some r) ↔ Ends evs r v := by simp [Plan.runs_pure_iff, Ends]

theorem runs_gfail (g : GStop) (evs : Evs) (r : Except GStop Ctx) :
    Plan.Runs (gfail g) evs (some r) ↔ Ends evs r (.error g) := runs_pure_ends _ _ _

/-! ## B4a → B5 → C7 -/

theorem runs_onObserve (x : Plan.Run) (view : String) (b1 : ByteArray) (t1 : Tables) (q : Questions)
    (rd : String) (prov : RawLists) (fmods : List (String × List String))
    (a : Except Cause ByteArray) (evs : Evs) (r : Except GStop Ctx) :
    Plan.Runs (onObserve x view b1 t1 q rd prov fmods a) evs (some r) ↔
      Observed1 x view b1 t1 q rd prov fmods a evs r := by
  rcases a with c | b
  · simp only [onObserve, Observed1, runs_gfail, causeLine_eq]
  · simp only [onObserve, Observed1]
    cases observeRead q rd b with
    | error e =>
      simp only [runs_gfail, ioLine_eq]
      rfl
    | ok ans =>
      simp only [modFactsOf_eq, entryFilesOf_eq]
      cases observed t1 q ans (modFactsS x.mods fmods) (entryFilesS x.mods) with
      | error why => simp only [runs_gfail, ioLine_eq]
      | ok o0 =>
        simp only [candidateIndex_eq, withFiles_eq]
        generalize withFilesS x.mods o0 = o
        cases largeS x.lim.decodeNodes o.facts with
        | some c =>
          simp only [Option.elim, runs_gfail]
          rfl
        | none =>
          simp only [Option.elim]
          cases candidateS x.lim.decodeNodes x.h x.tc o prov with
          | error st =>
            cases st with
            | refused s m =>
              simp only [runs_gfail]
              rfl
            | infra d => simp only [runs_gfail, ioLine_eq]
          | ok il =>
            obtain ⟨i, l⟩ := il
            simp only
            cases x.base with
            | none => exact runs_pure_ends _ _ _
            | some ob =>
              obtain ⟨oid, bi⟩ := ob
              simp only [baseStops_eq]
              cases History.history (.ok (some i)) ⟨oid, bi.map .ok⟩ [] with
              | nil => exact runs_pure_ends _ _ _
              | cons y ys =>
                simp only [List.map_cons, List.map_map, runs_gfail]
                rfl

/-! ## B4 -/

theorem runs_onExport1 (x : Plan.Run) (view : String) (prov : RawLists)
    (fmods : List (String × List String)) (a : Except Cause (Except String ByteArray)) (evs : Evs)
    (r : Except GStop Ctx) :
    Plan.Runs (onExport1 x view prov fmods a) evs (some r) ↔
      Exported1 x view prov fmods a evs r := by
  rcases a with c | why | b1
  · simp only [onExport1, Exported1, runs_gfail, causeLine_eq]
  · simp only [onExport1, Exported1, runs_gfail]
    rfl
  · simp only [onExport1, Exported1]
    cases readTables Lean.githash Lean.versionString b1 with
    | error f =>
      simp only [runs_gfail]
      rfl
    | ok t1 =>
      simp only
      cases questionsOf (e1Names t1) prov with
      | none => simp only [runs_gfail, ioLine_eq]
      | some q =>
        simp only
        split
        · simp only [runs_gfail, ioLine_eq]
          rfl
        · exact
            runs_ask _ Admit.Response.observe? _ (fit_observe _ _ _ _) (fun _ => rfl) _ _ _ _ _
              fun a rest => runs_onObserve x view b1 t1 q _ prov fmods a rest r

theorem runs_onRoots1 (x : Plan.Run) (view : String) (prov : RawLists)
    (fmods : List (String × List String)) (cands : List (String × Name))
    (a : Except Cause (Option (Option Nat))) (evs : Evs) (r : Except GStop Ctx) :
    Plan.Runs (onRoots1 x view prov fmods cands a) evs (some r) ↔
      Rooted1 x view prov fmods cands a evs r := by
  rcases a with c | _ | l
  · simp only [onRoots1, Rooted1, runs_gfail, causeLine_eq]
  · simp only [onRoots1, Rooted1, roots1_eq]
    exact
      runs_ask _ Admit.Response.leanexport? _ (fit_leanexport _ _ _) (fun _ => rfl) _ _ _ _ _
        fun a rest => runs_onExport1 x view prov fmods a rest r
  · simp only [onRoots1, Rooted1, runs_gfail, missingRoot_eq]
    rfl

theorem runs_onExportA (x : Plan.Run) (view : String) (fmods : List (String × List String))
    (a : Except Cause (Except String ByteArray)) (evs : Evs) (r : Except GStop Ctx) :
    Plan.Runs (onExportA x view fmods a) evs (some r) ↔ ExportedA x view fmods a evs r := by
  rcases a with c | why | b
  · simp only [onExportA, ExportedA, runs_gfail, causeLine_eq]
  · simp only [onExportA, ExportedA, runs_gfail]
    rfl
  · simp only [onExportA, ExportedA]
    cases readTables Lean.githash Lean.versionString b with
    | error f =>
      simp only [runs_gfail]
      rfl
    | ok ta =>
      simp only [budgetedRaw_eq, provisionalFacts_eq, modFactsOf_eq]
      cases
        readS x.lim.decodeNodes { factsWith guessS ta with modules := modFactsS x.mods fmods } with
      | error rf =>
        cases rf with
        | form c =>
          simp only [readStop, runs_gfail]
          rfl
        | budget c n =>
          simp only [readStop, runs_gfail]
          rfl
      | ok prov =>
        simp only [cands_eq, firstBadName_eq]
        cases badS 0 (cands1S prov fmods) with
        | some sn =>
          obtain ⟨s, n⟩ := sn
          simp only [runs_gfail]
          rfl
        | none =>
          simp only
          exact
            runs_ask _ Admit.Response.roots? _ (fit_roots _ _ _) (fun _ => rfl) _ _ _ _ _
              fun a rest => runs_onRoots1 x view prov fmods (cands1S prov fmods) a rest r

theorem runs_onRootsReg (x : Plan.Run) (view : String) (fmods : List (String × List String))
    (a : Except Cause (Option (Option Nat))) (evs : Evs) (r : Except GStop Ctx) :
    Plan.Runs (onRootsReg x view fmods a) evs (some r) ↔ RootedReg x view fmods a evs r := by
  rcases a with c | _ | l
  · simp only [onRootsReg, RootedReg, runs_gfail, causeLine_eq]
  · simp only [onRootsReg, RootedReg]
    exact
      runs_ask _ Admit.Response.leanexport? _ (fit_leanexport _ _ _) (fun _ => rfl) _ _ _ _ _
        fun a rest => runs_onExportA x view fmods a rest r
  · simp only [onRootsReg, RootedReg, runs_gfail, missingRoot_eq]
    rfl

theorem runs_onFill (x : Plan.Run) (a : Except Cause Filled) (evs : Evs) (r : Except GStop Ctx) :
    Plan.Runs (onFill x a) evs (some r) ↔ Filled1 x a evs r := by
  rcases a with c | ⟨m, l⟩ | ⟨view, fmods⟩
  · simp only [onFill, Filled1, runs_gfail, causeLine_eq]
  · simp only [onFill, Filled1, runs_gfail]
    rfl
  · simp only [onFill, Filled1]
    exact
      runs_ask _ Admit.Response.roots? _ (fit_roots _ _ _) (fun _ => rfl) _ _ _ _ _ fun a rest =>
        runs_onRootsReg x view fmods a rest r

theorem runs_onBarrier (x : Plan.Run) (req : FvdepCore.Profile.Request) (rd : String)
    (a : Except (Infra × String) ByteArray) (evs : Evs) (r : Except GStop Ctx) :
    Plan.Runs (onBarrier x req rd a) evs (some r) ↔ Barred x req rd a evs r := by
  rcases a with ⟨c, d⟩ | b
  · simp only [onBarrier, Barred, runs_gfail, infraLine_eq]
  · simp only [onBarrier, Barred]
    cases FvdepCore.Profile.verdictOf req rd b with
    | accepted _ =>
      simp only [phase1_eq]
      exact
        runs_ask _ Admit.Response.fill? _ (fit_fill _) (fun _ => rfl) _ _ _ _ _ fun a rest =>
          runs_onFill x a rest r
    | refused _ f =>
      simp only [runs_gfail]
      rfl
    | infra c d => simp only [runs_gfail, infraLine_eq]

theorem runs_onCapture (h : ByteArray → String) (lim : Plan.Limits)
    (base : Option (String × Option IndexFile)) (fp : String) (a : Except Cause Sigma) (evs : Evs)
    (r : Except GStop Ctx) :
    Plan.Runs (onCapture h lim base fp a) evs (some r) ↔ Captured h lim base fp a evs r := by
  rcases a with c | s
  · simp only [onCapture, Captured, runs_gfail, causeLine_eq]
  · simp only [onCapture, Captured]
    cases sigmaModules s with
    | error p =>
      simp only [runs_gfail, ioLine_eq]
      rfl
    | ok mods =>
      simp only
      by_cases ht :
        FvdepCore.Index.Assemble.trimText (FvdepCore.Index.Command.textOfBytes s.toolchain) =
          FvdepCore.Index.Command.toolchain
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ht), ite_eq_left_of_eq_true _ _ (eq_true ht)]
        simp only [phase1_eq, sigmaDigest_eq]
        exact
          runs_ask _ Admit.Response.barrier? _ (fit_barrier _ _) (fun _ => rfl) _ _ _ _ _
            fun a rest => runs_onBarrier _ _ _ a rest r
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ht), ite_eq_right_of_eq_false _ _ (eq_false ht)]
        exact runs_gfail _ _ _

theorem runs_tools (h : ByteArray → String) (lim : Plan.Limits) (dir : String)
    (base : Option (String × Option IndexFile)) (evs : Evs) (r : Except GStop Ctx) :
    Plan.Runs (tools h lim dir base) evs (some r) ↔ Tooled h lim dir base evs r := by
  unfold tools Tooled
  refine runs_ask _ Admit.Response.tools? _ fit_tools (fun _ => rfl) _ _ _ _ _ fun a rest => ?_
  rcases a with c | fp
  · simp only [onTools, runs_gfail, causeLine_eq]
  · simp only [onTools]
    exact
      runs_ask _ Admit.Response.capture? _ (fit_capture _) (fun _ => rfl) _ _ _ _ _ fun a rest =>
        runs_onCapture h lim base fp a rest r

theorem runs_global (h : ByteArray → String) (lim : Plan.Limits) (dir : String)
    (rev : Option String) (evs : Evs) (r : Except GStop Ctx) :
    Plan.Runs (global h lim dir rev) evs (some r) ↔ GlobalRun h lim dir rev evs r := by
  unfold global GlobalRun
  refine runs_ask _ Admit.Response.dest? _ (fit_dest _) (fun _ => rfl) _ _ _ _ _ fun a rest => ?_
  rcases a with why | d
  · simp only [onDest, runs_gfail]
  · simp only [onDest, overlap_eq]
    cases overlapS d with
    | some c =>
      simp only [runs_gfail]
      rfl
    | none =>
      simp only
      cases rev with
      | none => exact runs_tools h lim dir none rest r
      | some rv =>
        simp only
        refine
          runs_ask _ Admit.Response.base? _ (fit_base _ _) (fun _ => rfl) _ _ _ _ _ fun b post => ?_
        match b with
        | .error (.usage l) => simp only [onBase, runs_gfail]
        | .error (.infra l) => simp only [onBase, runs_gfail]
        | .ok (oid, none) =>
          simp only [onBase]
          exact runs_tools h lim dir _ post r
        | .ok (oid, some bytes) =>
          simp only [onBase]
          cases decodeIndex bytes with
          | error e =>
            simp only [runs_gfail, ioLine_eq]
            rfl
          | ok i =>
            simp only
            exact runs_tools h lim dir _ post r

end FvdepAudit.Admit.Run.Proof

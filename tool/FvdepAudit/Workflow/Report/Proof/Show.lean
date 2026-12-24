import FvdepAudit.Workflow.Report.Proof.Results
import FvdepAudit.Workflow.Report.Proof.Run

/-! `fvdep show`'s runs (contract `docs/contracts/U8-workflow.md` R3): a complete run = `ShowRun`
(one lemma per stage of R3's resolution, bottom-up), an interrupted run = a prefix of one. -/

namespace FvdepAudit.Workflow.Report.Proof

open FvdepCore FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Limits)
open FvdepCore.Workflow.Report (Shown TargetArgs Target)
open FvdepAudit.Workflow.Report.Spec
open FvdepAudit.Workflow.Check.Spec (Evs Asked)
open FvdepAudit.Workflow.Check.Proof (runs_ask fit_tools fit_closure fit_view fit_leanexport
  lines_eq)
open FvdepAudit.Index.Command.Proof (runs_then runs_stop)
open FvdepAudit.Index.Command.Spec (Out)

theorem runs_textStop (st : Stop) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.textStop st) evs (some code) ↔
      TextStopped st evs code := by
  unfold FvdepCore.Workflow.Report.textStop TextStopped
  rw [runs_stop _ (List.cons_ne_nil _ _)]
  rfl

theorem causeStop_eq (ref : String) (k : FvdepCore.Oracle.Cause) :
    FvdepCore.Workflow.Report.causeStop ref k = stageStopS ref k := by
  simp [FvdepCore.Workflow.Report.causeStop, stageStopS,
    FvdepAudit.Workflow.Check.Proof.publicOf_eq]

theorem whyStop_eq (ref : String) (c : Ids.Commit) (w : FvdepCore.Oracle.Why) :
    FvdepCore.Workflow.Report.whyStop ref c w = entryWhyS ref c w := by cases w <;> rfl

/-- A continuation over the shown operation whose runs are `K`. -/
abbrev ShownOk (k : Shown → Plan UInt32) (K : ShownRel) : Prop :=
  ∀ x evs code, Plan.Runs (k x) evs (some code) ↔ K x evs code

theorem runs_specExport {stop : Stop → Plan UInt32} {k : Shown → Plan UInt32} {S : StopRel}
    {K : ShownRel} (hS : StopOk stop S) (hK : ShownOk k K) (ref : String)
    (o : FvdepCore.Index.Operation) (spec : Lean.Name) (abi : Option (Lean.Name × Lean.Name))
    (r : Except FvdepCore.Oracle.Cause ByteArray) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.onSpecExport stop k ref o spec abi r) evs (some code) ↔
      SpecExportRun S K ref o spec abi r evs code := by
  unfold FvdepCore.Workflow.Report.onSpecExport SpecExportRun
  cases r with
  | error e =>
    simp only [causeStop_eq]
    exact hS _ evs code
  | ok b =>
    simp only
    cases FvdepCore.Export.read Lean.githash Lean.versionString b with
    | error x => exact hS _ evs code
    | ok ds => exact hK _ evs code

theorem runs_entryExport {stop : Stop → Plan UInt32} {k : Shown → Plan UInt32} {S : StopRel}
    {K : ShownRel} (hS : StopOk stop S) (hK : ShownOk k K) (lim : Limits) (n : Nat) (c : Ids.Commit)
    (ref : String) (o : FvdepCore.Index.Operation) (mods : List Lean.Name) (view : String)
    (r : Except FvdepCore.Oracle.Cause ByteArray) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.onEntryExport lim n stop k c ref o mods view r) evs
        (some code) ↔
      EntryExportRun lim n S K c ref o mods view r evs code := by
  unfold FvdepCore.Workflow.Report.onEntryExport EntryExportRun
  cases r with
  | error e =>
    simp only [causeStop_eq]
    exact hS _ evs code
  | ok b =>
    simp only
    cases FvdepCore.Export.read Lean.githash Lean.versionString b with
    | error x => exact hS _ evs code
    | ok ds =>
      simp only
      cases FvdepCore.Oracle.entrySpec lim.decodeNodes o.id o.version mods ds with
      | error w =>
        simp only [whyStop_eq]
        exact hS _ evs code
      | ok spec =>
        cases FvdepCore.Oracle.entryAbi lim.decodeNodes o.id o.version mods ds with
        | error w =>
          simp only [whyStop_eq]
          exact hS _ evs code
        | ok abi =>
          exact
            runs_ask _ Workflow.Response.leanexport? Workflow.Response.leanexport
              (fit_leanexport _ _ _ _) (fun _ => rfl) _ _ evs code _ fun x rest =>
              runs_specExport hS hK ref o spec abi x rest code

theorem runs_onView {stop : Stop → Plan UInt32} {k : Shown → Plan UInt32} {S : StopRel}
    {K : ShownRel} (hS : StopOk stop S) (hK : ShownOk k K) (lim : Limits) (n : Nat) (c : Ids.Commit)
    (ref : String) (o : FvdepCore.Index.Operation) (mods : List Lean.Name) (MT : String)
    (r : Except FvdepCore.Oracle.Cause String) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.onView lim n stop k c ref o mods MT r) evs (some code) ↔
      ViewRun lim n S K c ref o mods MT r evs code := by
  unfold FvdepCore.Workflow.Report.onView ViewRun
  cases r with
  | error e =>
    simp only [causeStop_eq]
    exact hS _ evs code
  | ok view =>
    exact
      runs_ask _ Workflow.Response.leanexport? Workflow.Response.leanexport (fit_leanexport _ _ _ _)
        (fun _ => rfl) _ _ evs code _ fun x rest =>
        runs_entryExport hS hK lim n c ref o mods view x rest code

theorem runs_onClosure {stop : Stop → Plan UInt32} {k : Shown → Plan UInt32} {S : StopRel}
    {K : ShownRel} (hS : StopOk stop S) (hK : ShownOk k K) (h : ByteArray → String) (lim : Limits)
    (n : Nat) (c : Ids.Commit) (i : FvdepCore.Index.IndexFile) (s : FvdepCore.Oracle.Snap)
    (o : FvdepCore.Index.Operation) (ref MT : String)
    (r : Except String (List FvdepCore.Oracle.Src)) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.onClosure h lim n stop k c i s o ref MT r) evs
        (some code) ↔
      ClosureRun h lim n S K c i s o ref MT r evs code := by
  unfold FvdepCore.Workflow.Report.onClosure ClosureRun
  cases r with
  | error why => exact hS _ evs code
  | ok srcs =>
    simp only
    cases
      FvdepCore.Oracle.coherence h (FvdepCore.Index.Command.textOfBytes s.toolchain) i o
        (FvdepCore.Index.Rules.entryModule o.id o.version) srcs with
    | some why => exact hS _ evs code
    | none =>
      exact
        runs_ask _ Workflow.Response.view? Workflow.Response.view (fit_view _ _ _) (fun _ => rfl) _
          _ evs code _ fun x rest => runs_onView hS hK lim n c ref o _ MT x rest code

theorem runs_resolve {stop : Stop → Plan UInt32} {k : Shown → Plan UInt32} {S : StopRel}
    {K : ShownRel} (hS : StopOk stop S) (hK : ShownOk k K) (h : ByteArray → String) (lim : Limits)
    (n : Nat) (c : Ids.Commit) (i : FvdepCore.Index.IndexFile) (s : FvdepCore.Oracle.Snap)
    (o : FvdepCore.Index.Operation) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.resolve h lim n stop k c i s o) evs (some code) ↔
      ResolveRun h lim n S K c i s o evs code := by
  unfold FvdepCore.Workflow.Report.resolve ResolveRun
  refine
    runs_ask _ Workflow.Response.tools? Workflow.Response.tools (fit_tools _) (fun _ => rfl) _ _ evs
      code _ fun x rest => ?_
  cases x with
  | error e =>
    simp only [causeStop_eq]
    exact hS _ rest code
  | ok _ =>
    exact
      runs_ask _ Workflow.Response.closure? Workflow.Response.closure (fit_closure _ _ _)
        (fun _ => rfl) _ _ rest code _ fun y rest2 =>
        runs_onClosure hS hK h lim n c i s o _ _ y rest2 code

theorem runs_out0 (ms : List String) (evs : Evs) (code : UInt32) :
    Plan.Runs (.step (.out (FvdepCore.Index.Command.lines ms)) fun _ => .pure 0) evs (some code) ↔
      evs = [(.out (Out ms), .done)] ∧ code = 0 := by
  rw [runs_then (Plan.fits_out _)]
  simp only [lines_eq]
  constructor
  · rintro ⟨rest, rfl, hr⟩
    rw [Plan.runs_pure_iff] at hr
    obtain ⟨rfl, hr⟩ := hr
    exact ⟨rfl, Option.some.inj hr⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨[], rfl, Plan.Runs.done _⟩

theorem runs_showStop (json : Bool) (st : Stop) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.showStop json st) evs (some code) ↔
      ShowStopped json st evs code := FvdepAudit.Doc.Answer.Proof.runs_stopAs json _ _ evs code

theorem runs_showWrite (json : Bool) (c : Ids.Commit) (ls : List String)
    (d : FvdepCore.Workflow.Report.ShowDoc) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.showWrite json c ls d) evs (some code) ↔
      ShowWritten json c ls d evs code := FvdepAudit.Doc.Answer.Proof.runs_write json _ _ evs code

theorem runs_showServed (h : ByteArray → String) (lim : Limits) (json : Bool) (t : Target) :
    ContOk (FvdepCore.Workflow.Report.showServed h lim json t) (ShowServedRun h lim json t) := by
  intro c i s evs code
  unfold FvdepCore.Workflow.Report.showServed ShowServedRun
  cases t with
  | profile r =>
    simp only [← removedProfileDoc_eq, ← profilesDoc_eq]
    cases FvdepCore.Workflow.Report.profileFind i r with
    | unknown => exact runs_showStop json _ evs code
    | removed x => exact runs_showWrite json c _ _ evs code
    | rows xs => exact runs_showWrite json c _ _ evs code
  | op m v =>
    simp only [← removedDoc_eq, ← shownDoc_eq]
    cases FvdepCore.Workflow.Report.find i m v with
    | unknown => exact runs_showStop json _ evs code
    | removed r => exact runs_showWrite json c _ _ evs code
    | active o =>
      exact
        runs_resolve (runs_showStop json) (fun x evs2 code2 => runs_showWrite json c _ _ evs2 code2)
          h lim 0 c i s o evs code

/-- U8 R3: a completed run of `fvdep show` = exactly `ShowRun`. -/
theorem show_exact (h : ByteArray → String) (lim : Limits) (a : TargetArgs) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.showPlan h lim a) evs (some code) ↔
      ShowRun h lim a evs code := by
  unfold FvdepCore.Workflow.Report.showPlan ShowRun
  cases Target.parse a.target with
  | none => exact runs_showStop a.json _ evs code
  | some t =>
    exact runs_select (runs_showStop a.json) (runs_showServed h lim a.json t) lim a.project evs code

/-- U8 R3: an interrupted run of `fvdep show` = a prefix of a complete one. -/
theorem show_prefix (h : ByteArray → String) (lim : Limits) (a : TargetArgs) (evs : Evs)
    (hr : Plan.Runs (FvdepCore.Workflow.Report.showPlan h lim a) evs none) :
    ∃ rest code, ShowRun h lim a (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := FvdepAudit.Index.Command.Proof.runs_extends hr
  exact ⟨rest, code, (show_exact h lim a _ code).mp hc⟩

end FvdepAudit.Workflow.Report.Proof

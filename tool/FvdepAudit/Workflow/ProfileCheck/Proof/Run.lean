import FvdepAudit.Workflow.Check.Proof.Entries
import FvdepAudit.Workflow.ProfileCheck.Spec
import FvdepAudit.Workflow.Report.Proof.Show

/-! `fvdep profile … --check`'s runs (contract `docs/contracts/U10-profiles.md` C5): a complete run
= `ProfileCheckRun` (one lemma per stage, bottom-up), an interrupted run = a prefix of one. -/

namespace FvdepAudit.Workflow.ProfileCheck.Proof

open FvdepCore FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Limits)
open FvdepAudit.Workflow.ProfileCheck.Spec
open FvdepAudit.Workflow.Report.Spec (StopRel ContRel SelectRun stageStopS)
open FvdepAudit.Workflow.Report.Proof (causeStop_eq runs_select ContOk)
open FvdepAudit.Workflow.Check.Spec (Evs Asked)
open FvdepAudit.Workflow.Check.Proof (runs_ask fit_tools fit_closure fit_view fit_leanexport
  fit_evaluate fit_adapter lines_eq publicOf_eq)
open FvdepAudit.Index.Command.Proof (runs_then)
open FvdepAudit.Index.Command.Spec (Out)

theorem runs_code (evs : Evs) (c code : UInt32) :
    Plan.Runs (.pure c : Plan UInt32) evs (some code) ↔ evs = [] ∧ code = c := by
  rw [Plan.runs_pure_iff]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, Option.some.inj h⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- C5's stderr write (when any), then the exit. -/
theorem runs_errTail (err : List String) (c : UInt32) (evs : Evs) (code : UInt32) :
    Plan.Runs
        (if err.isEmpty then (.pure c : Plan UInt32)
        else .step (.err (FvdepCore.Index.Command.lines err)) fun _ => .pure c)
        evs (some code) ↔
      evs = (if err = [] then [] else [(.err (Out err), .done)]) ∧ code = c := by
  by_cases h : err = []
  · subst h
    simp only [List.isEmpty_nil, ↓reduceIte]
    exact runs_code evs c code
  · have hb : err.isEmpty = false := List.isEmpty_eq_false_iff.mpr h
    simp only [hb, h, Bool.false_eq_true, ↓reduceIte]
    rw [runs_then (Plan.fits_err _)]
    constructor
    · rintro ⟨r, rfl, hr⟩
      obtain ⟨rfl, rfl⟩ := (runs_code r c code).1 hr
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨[], rfl, (runs_code [] code code).2 ⟨rfl, rfl⟩⟩

/-- C5's final writes. -/
theorem runs_finish (out err : List String) (c : UInt32) (evs : Evs) (code : UInt32) :
    Plan.Runs (ProfileCheck.finish out err c) evs (some code) ↔ Finished out err c evs code := by
  unfold ProfileCheck.finish Finished
  dsimp only
  by_cases h : out = []
  · subst h
    simp only [List.isEmpty_nil, ↓reduceIte, List.nil_append]
    exact runs_errTail err c evs code
  · have hb : out.isEmpty = false := List.isEmpty_eq_false_iff.mpr h
    simp only [hb, h, Bool.false_eq_true, ↓reduceIte, List.singleton_append]
    rw [runs_then (Plan.fits_out _)]
    constructor
    · rintro ⟨r, rfl, hr⟩
      obtain ⟨rfl, rfl⟩ := (runs_errTail err c r code).1 hr
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, rfl, (runs_errTail err code _ code).2 ⟨rfl, rfl⟩⟩

theorem scopeOf_eq (acc : ProfileCheck.Acc) : ProfileCheck.scopeOf acc = scopeS acc := rfl

theorem resultOf_eq (p : Option String) (b : Option Bool) (acc : ProfileCheck.Acc) :
    ProfileCheck.resultOf p b acc = resultS p b acc := by
  unfold ProfileCheck.resultOf resultS
  cases p <;> cases b <;> rfl

theorem empty_eq : ProfileCheck.resultOf none none {} = emptyS := rfl

theorem empty_fits : FvdepCore.Doc.fits 31 (.obj emptyS) = true := by decide

/-- J2 under `profile --check`: every envelope it prints is well-formed + = J2's layout whenever
that layout is, else fvdep's `internal` fault. -/
theorem check_results (e : FvdepCore.Doc.Envelope) :
    FvdepAudit.Doc.Answer.Spec.SealedS emptyS e (ProfileCheck.sealedCheck e) := by
  unfold ProfileCheck.sealedCheck
  rw [empty_eq]
  exact FvdepAudit.Doc.Answer.Proof.sealed_exact _ empty_fits e

theorem lines_eq' (subject : String) (ms : List ProfileCheck.Mismatch) :
    ms.map (ProfileCheck.Mismatch.line subject) = mismatchLinesS subject ms := rfl

theorem runs_startStop (json : Bool) (subject : Option String) (st : Stop) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (ProfileCheck.startStop json subject st) evs (some code) ↔
      StartStopped json subject st evs code := by
  unfold ProfileCheck.startStop StartStopped
  rw [resultOf_eq]
  exact FvdepAudit.Doc.Answer.Proof.runs_stopAs json _ _ evs code

theorem runs_stopped (w : ProfileCheck.Sink) (subject : String) (acc : ProfileCheck.Acc) (st : Stop)
    (evs : Evs) (code : UInt32) :
    Plan.Runs (ProfileCheck.stopped w subject acc st) evs (some code) ↔
      StoppedS w subject acc st evs code := by
  unfold ProfileCheck.stopped StoppedS
  rw [scopeOf_eq, resultOf_eq]
  cases w.json with
  | true => exact FvdepAudit.Doc.Answer.Proof.runs_document _ _ evs code
  | false => exact runs_finish _ _ _ evs code

theorem runs_done (w : ProfileCheck.Sink) (subject : String) (acc : ProfileCheck.Acc) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (ProfileCheck.done w subject acc) evs (some code) ↔ DoneS w subject acc evs code := by
  unfold ProfileCheck.done DoneS
  rw [scopeOf_eq, resultOf_eq]
  by_cases h : acc.differs = []
  · simp only [h, List.isEmpty_nil, ↓reduceIte, decide_true]
    cases w.json with
    | true => exact FvdepAudit.Doc.Answer.Proof.runs_document _ _ evs code
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact runs_finish _ _ _ evs code
  · have he : acc.differs.isEmpty = false := by simpa using h
    simp only [he, h, Bool.false_eq_true, ↓reduceIte, decide_false]
    cases w.json with
    | true => exact FvdepAudit.Doc.Answer.Proof.runs_document _ _ evs code
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact runs_finish _ _ _ evs code

/-- C5's loop = `LoopRun`. -/
theorem runs_loop (w : ProfileCheck.Sink) (lim : Limits) (subject : String) (M : Lean.Name)
    (view dir : String) (argv : List String) :
    ∀ (k : Nat) (acc : ProfileCheck.Acc)
      (ops : List (FvdepCore.Index.Registry.ProfileOp × FvdepCore.Oracle.Part)) (evs : Evs)
      (code : UInt32),
      Plan.Runs (ProfileCheck.loop w lim subject M view dir argv k acc ops) evs (some code) ↔
        LoopRun w lim subject M view dir argv k acc ops evs code
  | k, acc, [], evs, code => by
    simp only [ProfileCheck.loop, LoopRun]
    exact runs_done w subject acc evs code
  | k, acc, (o, p) :: rest, evs, code => by
    simp only [ProfileCheck.loop, LoopRun]
    refine
      runs_ask _ Workflow.Response.evaluate? Workflow.Response.evaluate (fit_evaluate _ _ _ _ _)
        (fun _ => rfl) _ _ evs code _ fun x rest1 => ?_
    cases x with
    | error c =>
      simp only [ProfileCheck.stepStop]
      exact runs_stopped _ _ _ _ rest1 code
    | ok b =>
      simp only
      cases FvdepCore.Oracle.SampleRead.read p.sig o.deviations.length b with
      | error f =>
        simp only [ProfileCheck.sampleStop]
        exact runs_stopped _ _ _ _ rest1 code
      | ok recs =>
        simp only
        cases ProfileCheck.requests p.sig lim.oracle.requestBytes (recs.map (·.1)) with
        | error q => exact runs_stopped _ _ _ _ rest1 code
        | ok batch =>
          simp only
          refine
            runs_ask _ Workflow.Response.adapter? Workflow.Response.adapter (fit_adapter _ _ _ _)
              (fun _ => rfl) _ _ rest1 code _ fun y rest2 => ?_
          cases y with
          | error c =>
            simp only [ProfileCheck.stepStop]
            exact runs_stopped _ _ _ _ rest2 code
          | ok ob =>
            simp only
            cases
              (ProfileCheck.opOut o.name
                  (Differential.pair p.sig argv (recs.map (·.1)) (recs.map (·.2)) ob)).infra with
            | some cd =>
              obtain ⟨cd, d⟩ := cd
              simp only [publicOf_eq]
              exact runs_stopped _ _ _ _ rest2 code
            | none => exact runs_loop w lim subject M view dir argv (k + 1) _ rest rest2 code

theorem runs_onModels (w : ProfileCheck.Sink) (lim : Limits) (t : FvdepCore.Oracle.Target)
    (c : String) (M : Lean.Name) (view dir : String) (argv : List String)
    (ops : List FvdepCore.Index.Registry.ProfileOp) (r : Except FvdepCore.Oracle.Cause ByteArray)
    (evs : Evs) (code : UInt32) :
    Plan.Runs (ProfileCheck.onModels w lim t c M view dir argv ops r) evs (some code) ↔
      ModelsRun w lim t c M view dir argv ops r evs code := by
  unfold ProfileCheck.onModels ModelsRun
  cases r with
  | error e =>
    simp only [causeStop_eq]
    exact runs_startStop _ _ _ evs code
  | ok b =>
    simp only
    cases FvdepCore.Export.read Lean.githash Lean.versionString b with
    | error x => exact runs_startStop _ _ _ evs code
    | ok ds =>
      simp only
      cases FvdepCore.Oracle.modelParts ds ops with
      | error y => exact runs_startStop _ _ _ evs code
      | ok parts => exact runs_loop w lim t.text M view dir argv 0 {} _ evs code

theorem runs_onEntry (w : ProfileCheck.Sink) (lim : Limits) (t : FvdepCore.Oracle.Target)
    (x : FvdepCore.Index.ProfileRow) (c : String) (M : Lean.Name) (view dir : String)
    (argv : List String) (r : Except FvdepCore.Oracle.Cause ByteArray) (evs : Evs) (code : UInt32) :
    Plan.Runs (ProfileCheck.onEntry w lim t x c M view dir argv r) evs (some code) ↔
      EntryRun w lim t x c M view dir argv r evs code := by
  unfold ProfileCheck.onEntry EntryRun
  cases r with
  | error e =>
    simp only [causeStop_eq]
    exact runs_startStop _ _ _ evs code
  | ok b =>
    simp only
    cases FvdepCore.Export.read Lean.githash Lean.versionString b with
    | error y => exact runs_startStop _ _ _ evs code
    | ok ds =>
      simp only
      cases FvdepCore.Oracle.profileEntry lim.decodeNodes x M ds with
      | error y => exact runs_startStop _ _ _ evs code
      | ok e =>
        simp only
        cases ProfileCheck.plainRefs e.operations with
        | false => exact runs_startStop _ _ _ evs code
        | true =>
          exact
            runs_ask _ Workflow.Response.leanexport? Workflow.Response.leanexport
              (fit_leanexport _ _ _ _) (fun _ => rfl) _ _ evs code _ fun y rest =>
              runs_onModels w lim t c M view dir argv e.operations y rest code

theorem runs_chain (w : ProfileCheck.Sink) (h : ByteArray → String) (lim : Limits)
    (x : FvdepCore.Index.ProfileRow) (s : FvdepCore.Oracle.Snap) (i : FvdepCore.Index.IndexFile)
    (dir : String) (argv : List String) (evs : Evs) (code : UInt32) :
    Plan.Runs (ProfileCheck.chain w h lim x s i dir argv) evs (some code) ↔
      ChainRun w h lim x s i dir argv evs code := by
  unfold ProfileCheck.chain ChainRun
  refine
    runs_ask _ Workflow.Response.closure? Workflow.Response.closure (fit_closure _ _ _)
      (fun _ => rfl) _ _ evs code _ fun y rest => ?_
  cases y with
  | error why => exact runs_startStop _ _ _ rest code
  | ok srcs =>
    simp only
    cases
      FvdepCore.Oracle.profileCoherence h (FvdepCore.Index.Command.textOfBytes s.toolchain) i x
        (FvdepCore.Oracle.nameOf x.module) srcs with
    | some why => exact runs_startStop _ _ _ rest code
    | none =>
      simp only
      refine
        runs_ask _ Workflow.Response.tools? Workflow.Response.tools (fit_tools _) (fun _ => rfl) _ _
          rest code _ fun z rest2 => ?_
      cases z with
      | error e =>
        simp only [causeStop_eq]
        exact runs_startStop _ _ _ rest2 code
      | ok
        _ =>
        refine
          runs_ask _ Workflow.Response.view? Workflow.Response.view (fit_view _ _ _) (fun _ => rfl)
            _ _ rest2 code _ fun v rest3 => ?_
        cases v with
        | error e =>
          simp only [causeStop_eq]
          exact runs_startStop _ _ _ rest3 code
        | ok view =>
          exact
            runs_ask _ Workflow.Response.leanexport? Workflow.Response.leanexport
              (fit_leanexport _ _ _ _) (fun _ => rfl) _ _ rest3 code _ fun y rest4 =>
              runs_onEntry w lim _ x s.commit _ view dir argv y rest4 code

theorem runs_served (h : ByteArray → String) (lim : Limits) (a : ProfileCheck.Args) :
    ContOk (ProfileCheck.served h lim a) (ServedCheck h lim a) := by
  intro c i s evs code
  unfold ProfileCheck.served ServedCheck
  cases ProfileCheck.checkTarget (i.profiles.getD []) a.target with
  | none => exact runs_startStop _ _ _ evs code
  | some x =>
    simp only
    by_cases he : x.operations = []
    · simp only [he, List.isEmpty_nil, ↓reduceIte]
      exact runs_startStop _ _ _ evs code
    · have hb : x.operations.isEmpty = false := by simpa using he
      simp only [hb, he, Bool.false_eq_true, ↓reduceIte]
      cases a.argv with
      | none => exact runs_startStop _ _ _ evs code
      | some argv => exact runs_chain _ h lim x s i _ argv evs code

/-- U10 C5 `profileOrder`: a completed run of `fvdep profile … --check` = exactly
`ProfileCheckRun`. -/
theorem profile_exact (h : ByteArray → String) (lim : Limits) (a : ProfileCheck.Args) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (ProfileCheck.plan h lim a) evs (some code) ↔ ProfileCheckRun h lim a evs code := by
  unfold ProfileCheck.plan ProfileCheckRun
  exact runs_select (runs_startStop a.json none) (runs_served h lim a) lim a.project evs code

/-- U10 C5 `profilePrefix`: an interrupted run = a prefix of a complete one. -/
theorem profile_prefix (h : ByteArray → String) (lim : Limits) (a : ProfileCheck.Args) (evs : Evs)
    (hr : Plan.Runs (ProfileCheck.plan h lim a) evs none) :
    ∃ rest code, ProfileCheckRun h lim a (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := FvdepAudit.Index.Command.Proof.runs_extends hr
  exact ⟨rest, code, (profile_exact h lim a _ code).1 hc⟩

end FvdepAudit.Workflow.ProfileCheck.Proof

import FvdepAudit.Workflow.Check.Proof.Entries
import FvdepAudit.Workflow.Check.Proof.Report
import FvdepAudit.Workflow.Status.Spec

/-! `fvdep status`'s runs (contract `docs/contracts/U8-workflow.md` S1): a complete run =
`StatusRun` (one lemma per stage, bottom-up), an interrupted run = a prefix of one. -/

namespace FvdepAudit.Workflow.Status.Proof

open FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Ctx Limits)
open FvdepCore.Doc.Answer (jsonLine)
open FvdepCore.Workflow.Status
open FvdepAudit.Workflow.Status.Spec
open FvdepAudit.Workflow.Check.Spec (Evs Ends Asked PreflightRunWith infraS subjectS projS
  captureModsS snapshotS ctxSnapshotS statusHeadS)
open FvdepAudit.Workflow.Check.Proof (runs_ask fit_closure fit_capture fit_frame runs_preflightWith
  lines_eq infra_eq internalStop_eq subjectOf_eq projection_eq captureMods_eq runs_ok publicOf_eq)
open FvdepAudit.Index.Command.Proof (runs_fit runs_then)
open FvdepAudit.Index.Command.Spec (Out)

theorem runs_pure_in (v : ModIn) (evs : Evs) (o : ModIn) :
    Plan.Runs (.pure v : Plan ModIn) evs (some o) ↔ evs = [] ∧ o = v := by
  rw [Plan.runs_pure_iff]
  simp [eq_comm]

/-- S1's `needs` = its statement. -/
theorem needs_iff (lk : Lock) (e : FvdepCore.Manifest.Entry) : needs lk e = true ↔ needsS lk e := by
  unfold needs needsS
  cases (entriesFor lk e.decl.module).head? <;> simp [profile]

theorem runs_entryInputs (h : ByteArray → String) (c : Ctx) (files : List (String × ByteArray))
    (i : Nat) (e : FvdepCore.Manifest.Entry) (evs : Evs) (o : ModIn) :
    Plan.Runs (entryInputs h c files i e) evs (some o) ↔ InputsRun h c files i e evs o := by
  unfold entryInputs entryWith InputsRun
  simp only [subjectOf_eq]
  cases FvdepCore.Oracle.rowOf c.index e.decl.module e.decl.version with
  | none =>
    simp only
    split <;> simp only [runs_pure_in, infra_eq]
  | some row =>
    simp only
    refine
      FvdepAudit.Workflow.Check.Proof.runs_transportWith c i e _ _ _
        (fun st rest => rest = [] ∧ o = .stop st) _ evs o (fun st rest => runs_pure_in _ rest o)
        fun tr evs0 => ?_
    refine
      runs_ask _ Workflow.Response.closure? Workflow.Response.closure (fit_closure _ _ _)
        (fun _ => rfl) _ _ evs0 o _ fun cl rest => ?_
    cases cl with
    | error why => simp only [runs_pure_in, infra_eq]
    | ok srcs =>
      simp only
      cases
        FvdepCore.Oracle.coherence h (FvdepCore.Index.Command.textOfBytes c.snap.toolchain) c.index
          row (FvdepCore.Index.Rules.entryModule e.decl.module e.decl.version) srcs with
      | some why => simp only [runs_pure_in, infra_eq]
      | none =>
        simp only [projection_eq]
        cases projS files e.implModules with
        | none => simp only [runs_pure_in, infra_eq]
        | some impl =>
          cases projS files e.proofModules with
          | none => simp only [runs_pure_in, infra_eq]
          | some proof => simp only [runs_pure_in, profile, FvdepCore.Hash.Tag.spelling]

theorem runs_diffInputs (h : ByteArray → String) (c : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry)
    (evs : Evs) (o : ModIn) :
    Plan.Runs (FvdepCore.Workflow.Status.diffInputs h c i e) evs (some o) ↔
      DiffInputsRun h c i e evs o := by
  unfold FvdepCore.Workflow.Status.diffInputs DiffInputsRun
  simp only [subjectOf_eq]
  cases e.decl.adapter with
  | none => simp only [runs_pure_in, internalStop_eq]
  | some argv =>
    cases FvdepCore.Oracle.rowOf c.index e.decl.module e.decl.version with
    | none =>
      simp only
      split <;> simp only [runs_pure_in, infra_eq]
    | some row =>
      simp only
      refine
        runs_ask _ Workflow.Response.closure? Workflow.Response.closure (fit_closure _ _ _)
          (fun _ => rfl) _ _ evs o _ fun cl rest => ?_
      cases cl with
      | error why => simp only [runs_pure_in, infra_eq]
      | ok srcs =>
        simp only
        cases
          FvdepCore.Oracle.coherence h (FvdepCore.Index.Command.textOfBytes c.snap.toolchain)
            c.index row (FvdepCore.Index.Rules.entryModule e.decl.module e.decl.version) srcs with
        | some why => simp only [runs_pure_in, infra_eq]
        | none =>
          simp only
          refine
            runs_ask _ Workflow.Response.frame? Workflow.Response.frame (fit_frame _ _)
              (fun _ => rfl) _ _ rest o _ fun fr rest2 => ?_
          cases fr with
          | error k => simp only [runs_pure_in, infra_eq]
          | ok d => simp only [runs_pure_in, profile, FvdepCore.Hash.Tag.spelling]

theorem runs_entryOut (h : ByteArray → String) (lk : Lock) (c : Ctx)
    (files : List (String × ByteArray)) (i : Nat) (e : FvdepCore.Manifest.Entry) (evs : Evs)
    (o : ModIn) :
    Plan.Runs (FvdepCore.Workflow.Status.entryOut h lk c files i e) evs (some o) ↔
      EntryRun h lk c files i e evs o := by
  unfold FvdepCore.Workflow.Status.entryOut EntryRun FvdepCore.Workflow.Check.isProof
  by_cases hs : needsS lk e
  · have hb : needs lk e = true := (needs_iff lk e).mpr hs
    simp only [hb, hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hp : e.decl.kind = .proof
    · simp only [hp, ↓reduceIte]
      exact runs_entryInputs h c files i e evs o
    · have hb2 : (e.decl.kind == .proof) = false := by simpa using hp
      simp only [hb2, hp, Bool.false_eq_true, ↓reduceIte]
      exact runs_diffInputs h c i e evs o
  · have hb : needs lk e = false := by
      cases hn : needs lk e
      · rfl
      · exact absurd ((needs_iff lk e).mp hn) hs
    simp only [hb, hs, Bool.not_false, ↓reduceIte, runs_pure_in]

theorem runs_loop (h : ByteArray → String) (lk : Lock) (c : Ctx) (files : List (String × ByteArray))
    (i : Nat) (es : List FvdepCore.Manifest.Entry) (evs : Evs)
    (outs : List (FvdepCore.Manifest.Entry × ModIn)) :
    Plan.Runs (FvdepCore.Workflow.Status.loop h lk c files i es) evs (some outs) ↔
      LoopRun h lk c files i es evs outs := by
  induction es generalizing i evs outs with
  | nil =>
    simp only [FvdepCore.Workflow.Status.loop, LoopRun]
    rw [Plan.runs_pure_iff]
    simp
  | cons e es ih =>
    simp only [FvdepCore.Workflow.Status.loop, LoopRun]
    rw [Plan.runs_bind_some]
    constructor
    · rintro ⟨evs₁, evs₂, o, rfl, h1, h2⟩
      rw [Plan.runs_bind_some] at h2
      obtain ⟨evs₃, evs₄, rest, rfl, h3, h4⟩ := h2
      rw [Plan.runs_pure_iff] at h4
      obtain ⟨rfl, h4⟩ := h4
      cases h4
      exact
        ⟨evs₁, evs₃, o, rest, by simp, (runs_entryOut h lk c files i e evs₁ o).mp h1,
          (ih (i + 1) evs₃ rest).mp h3, rfl⟩
    · rintro ⟨evs₁, evs₂, o, rest, rfl, h1, h2, rfl⟩
      refine ⟨evs₁, evs₂, o, rfl, (runs_entryOut h lk c files i e evs₁ o).mpr h1, ?_⟩
      rw [Plan.runs_bind_some]
      exact ⟨evs₂, [], rest, by simp, (ih (i + 1) evs₂ rest).mpr h2, Plan.Runs.done _⟩

/-- A stop: its line, exit 2; `--json`: then its envelope. -/
theorem runs_stopped (json : Bool) (st : Stop) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Status.stopped json st) evs (some code) ↔
      FvdepAudit.Workflow.Status.Spec.Stopped json st evs ∧ code = 2 := by
  unfold FvdepCore.Workflow.Status.stopped FvdepAudit.Workflow.Status.Spec.Stopped
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [FvdepAudit.Index.Command.Proof.runs_stop _ (List.cons_ne_nil _ _)]
    rfl
  | true =>
    simp only [↓reduceIte]
    rw [runs_then (Plan.fits_err _)]
    simp only [lines_eq]
    constructor
    · rintro ⟨rest, rfl, hr⟩
      rw [runs_then (Plan.fits_outBytes _)] at hr
      obtain ⟨rest2, rfl, hr⟩ := hr
      rw [Plan.runs_pure_iff] at hr
      obtain ⟨rfl, hr⟩ := hr
      exact ⟨rfl, Option.some.inj hr⟩
    · rintro ⟨rfl, rfl⟩
      refine ⟨_, rfl, ?_⟩
      rw [runs_then (Plan.fits_outBytes _)]
      exact ⟨[], rfl, Plan.Runs.done _⟩

/-- `Finished`'s stderr lines + exit, written apart, = `present`'s (its definition). -/
theorem finished_present (json : Bool) (r : Report) (evs : Evs) (code : UInt32) :
    FvdepAudit.Workflow.Status.Spec.Finished json r evs code ↔
      if json then
        evs =
            (if (present r).2.1 = [] then [] else [(.err (Out (present r).2.1), .done)]) ++
              [(.outBytes (jsonLine (FvdepCore.Workflow.Status.envelope r)), .done)] ∧
          code = (FvdepCore.Workflow.Status.envelope r).exit.code
      else
        evs =
            (.out (Out (present r).1), .done) ::
              (if (present r).2.1 = [] then [] else [(.err (Out (present r).2.1), .done)]) ∧
          code = (present r).2.2 := by
  have hp : (present r).2.1 = r.errs.map (·.line) := rfl
  have hc : (present r).2.2 = r.exit.code := rfl
  unfold FvdepAudit.Workflow.Status.Spec.Finished
  rw [hp, hc]
  simp only [List.map_eq_nil_iff]

/-- S2's writes: text, or `--json`'s stderr + envelope. -/
theorem runs_finish (json : Bool) (r : Report) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Status.finish json r) evs (some code) ↔
      FvdepAudit.Workflow.Status.Spec.Finished json r evs code := by
  rw [finished_present]
  unfold FvdepCore.Workflow.Status.finish
  simp only
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runs_then (Plan.fits_out _)]
    simp only [lines_eq, FvdepCore.Index.Command.stop]
    by_cases he : (present r).2.1 = []
    · simp only [he, List.isEmpty_nil, ↓reduceIte]
      constructor
      · rintro ⟨rest, rfl, hr⟩
        rw [Plan.runs_pure_iff] at hr
        obtain ⟨rfl, hr⟩ := hr
        exact ⟨rfl, Option.some.inj hr⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨[], rfl, Plan.Runs.done _⟩
    · have hb : (present r).2.1.isEmpty = false := List.isEmpty_eq_false_iff.mpr he
      simp only [hb, Bool.false_eq_true, ↓reduceIte, he]
      constructor
      · rintro ⟨rest, rfl, hr⟩
        rw [runs_then (Plan.fits_err _)] at hr
        obtain ⟨rest2, rfl, hr⟩ := hr
        rw [Plan.runs_pure_iff] at hr
        obtain ⟨rfl, hr⟩ := hr
        exact ⟨by simp, Option.some.inj hr⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨[(.err (Out (present r).2.1), .done)], rfl, ?_⟩
        rw [runs_then (Plan.fits_err _)]
        exact ⟨[], by simp, Plan.Runs.done _⟩
  | true =>
    simp only [↓reduceIte]
    have last :
      Plan.Runs
          (.step (.outBytes (jsonLine (FvdepCore.Workflow.Status.envelope r))) fun _ =>
            .pure (FvdepCore.Workflow.Status.envelope r).exit.code)
          evs (some code) ↔
        evs = [(.outBytes (jsonLine (FvdepCore.Workflow.Status.envelope r)), .done)] ∧
          code = (FvdepCore.Workflow.Status.envelope r).exit.code := by
      rw [runs_then (Plan.fits_outBytes _)]
      constructor
      · rintro ⟨rest, rfl, hr⟩
        rw [Plan.runs_pure_iff] at hr
        obtain ⟨rfl, hr⟩ := hr
        exact ⟨rfl, Option.some.inj hr⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨[], rfl, Plan.Runs.done _⟩
    by_cases he : (present r).2.1 = []
    · simp only [he, List.isEmpty_nil, ↓reduceIte, List.nil_append]
      exact last
    · have hb : (present r).2.1.isEmpty = false := List.isEmpty_eq_false_iff.mpr he
      simp only [hb, Bool.false_eq_true, ↓reduceIte, he]
      rw [runs_then (Plan.fits_err _)]
      simp only [lines_eq]
      constructor
      · rintro ⟨rest, rfl, hr⟩
        rw [runs_then (Plan.fits_outBytes _)] at hr
        obtain ⟨rest2, rfl, hr⟩ := hr
        rw [Plan.runs_pure_iff] at hr
        obtain ⟨rfl, hr⟩ := hr
        exact ⟨rfl, Option.some.inj hr⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨_, rfl, ?_⟩
        rw [runs_then (Plan.fits_outBytes _)]
        exact ⟨[], rfl, Plan.Runs.done _⟩

theorem inputsFor_eq (c : Ctx) (e : FvdepCore.Manifest.Entry) (o : ModIn) :
    inputsFor c e o = inputsS c e o := by cases o <;> rfl

/-- The report over agreeing files = its statement (`statusReportS`). -/
theorem report_eq (c : Ctx) (lk : Lock) (outs : List (FvdepCore.Manifest.Entry × ModIn)) :
    FvdepCore.Workflow.Status.report c lk outs = statusReportS c lk outs := by
  unfold FvdepCore.Workflow.Status.report statusReportS
  simp only [inputsFor_eq, FvdepAudit.Workflow.Check.Proof.status_eq,
    FvdepAudit.Workflow.Check.Proof.head_eq]
  rfl

/-- The absent lock's report + the disagreement's = their statements. -/
theorem absent_eq (c : Ctx) : absent c = absentS c := by
  simp [absent, absentS, List.isEmpty_iff, FvdepAudit.Workflow.Check.Proof.head_eq]

theorem disagree_eq (c : Ctx) (ds : List Disagreement) : disagree c ds = disagreeS c ds := rfl

/-- S1 after the capture: every module, then the report's writes. -/
theorem runs_go (h : ByteArray → String) (json : Bool) (lk : Lock) (c : Ctx)
    (files : List (String × ByteArray)) (evs : Evs) (code : UInt32) :
    Plan.Runs
        ((FvdepCore.Workflow.Status.loop h lk c files 0 c.entries).bind fun outs =>
          FvdepCore.Workflow.Status.finish json (FvdepCore.Workflow.Status.report c lk outs))
        evs (some code) ↔
      BodyRun h json lk c files evs code := by
  unfold BodyRun
  rw [Plan.runs_bind_some]
  refine exists_congr fun evs₁ => exists_congr fun evs₂ => exists_congr fun outs => ?_
  refine and_congr_right fun _ => ?_
  rw [runs_loop, runs_finish, report_eq]

/-- S1 → S2: a complete run of `fvdep status` = `StatusRun`. -/
theorem status_exact (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Status.Args)
    (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Status.plan h lim a) evs (some code) ↔
      StatusRun h lim a evs code := by
  unfold FvdepCore.Workflow.Status.plan StatusRun
  rw [Plan.runs_bind_some]
  refine exists_congr fun evs₁ => exists_congr fun evs₂ => exists_congr fun r => ?_
  refine and_congr_right fun _ => ?_
  rw [runs_preflightWith (fun c => .pure (.ok c)) (fun c evs r => Ends evs r (.ok c))
      (fun c evs r => runs_ok c evs r)]
  refine and_congr_right fun _ => ?_
  cases r with
  | error st => exact runs_stopped a.json st evs₂ code
  | ok c =>
    simp only [FvdepCore.Workflow.Status.body]
    cases hl : c.lock with
    | none => rw [runs_finish, absent_eq]
    | some lk =>
      simp only
      cases hag : agreement c.mf.manifest lk with
      | cons d ds => rw [runs_finish, disagree_eq]
      | nil =>
        simp only [captureMods_eq]
        have hf :
          (c.entries.filter (needs lk)) = c.entries.filter fun e => decide (needsS lk e) := by
          congr 1
          funext e
          by_cases hs : needsS lk e
          · simp [(needs_iff lk e).mpr hs, hs]
          · have : needs lk e = false := by
              cases hn : needs lk e
              · rfl
              · exact absurd ((needs_iff lk e).mp hn) hs
            simp [this, hs]
        rw [hf]
        by_cases hm : captureModsS (c.entries.filter fun e => decide (needsS lk e)) = []
        · simp only [hm, List.isEmpty_nil, ↓reduceIte]
          exact runs_go h a.json lk c [] evs₂ code
        · have hb :
            (captureModsS (c.entries.filter fun e => decide (needsS lk e))).isEmpty = false :=
            List.isEmpty_eq_false_iff.mpr hm
          simp only [hb, Bool.false_eq_true, ↓reduceIte, hm]
          refine
            runs_ask _ Workflow.Response.capture? Workflow.Response.capture (fit_capture _ _)
              (fun _ => rfl) _ _ evs₂ code _ fun fs rest => ?_
          cases fs with
          | error d => rw [runs_stopped, infra_eq]
          | ok files => exact runs_go h a.json lk c files rest code

/-- S1: an interrupted run of `fvdep status` = a prefix of a complete one. -/
theorem status_prefix (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Status.Args)
    (evs : Evs) (hr : Plan.Runs (FvdepCore.Workflow.Status.plan h lim a) evs none) :
    ∃ rest code, StatusRun h lim a (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := FvdepAudit.Index.Command.Proof.runs_extends hr
  exact ⟨rest, code, (status_exact h lim a _ code).mp hc⟩

end FvdepAudit.Workflow.Status.Proof

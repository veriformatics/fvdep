import FvdepAudit.Workflow.Check.Proof.Claims
import FvdepAudit.Workflow.Check.Proof.Report
import FvdepAudit.Workflow.Lock.Spec

/-! The lock plan's run claims (contract `docs/contracts/U8-workflow.md` K1, K2): a complete run =
`LockRun`, an interrupted run = a prefix of one. -/

namespace FvdepAudit.Workflow.Lock.Proof

open FvdepCore FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow FvdepCore.Workflow.Check
open FvdepCore.Doc.Answer (jsonLine)
open FvdepAudit.Workflow.Check.Spec FvdepAudit.Workflow.Lock.Spec
open FvdepAudit.Workflow.Check.Proof (lines_eq runs_ask runs_loop runs_fromDir fit_clock)
open FvdepAudit.Index.Command.Proof (runs_fit runs_then)
open FvdepAudit.Index.Command.Spec (Out)
open FvdepCore.Project (selectProject)

theorem fit_guard (d : String) (r : Workflow.Response) :
    Workflow.Fits (.guard d) r ↔ ∃ x, r = .guard x := by cases r <;> simp [Workflow.Fits]

/-- K1: the guard's stop = the table written apart. -/
theorem guardStop_eq (dir : String) (g : GuardObs) :
    FvdepCore.Workflow.Lock.guardStop dir g = guardStopS dir g := by
  cases g <;>
    simp [FvdepCore.Workflow.Lock.guardStop, guardStopS, FvdepCore.Workflow.Lock.busyLine, busyS,
      FvdepCore.Workflow.Lock.guardFile, FvdepCore.Workflow.irregular, irregularS, Stop.plain,
      Stop.infra, plainS, infraS, guardFileS]

/-- A stop under `lock`: its line, exit 2; `--json`: then its envelope. -/
theorem runs_stopped (json : Bool) (st : Stop) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Lock.stopped json st) evs (some code) ↔
      FvdepAudit.Workflow.Lock.Spec.Stopped json st evs ∧ code = 2 := by
  unfold FvdepCore.Workflow.Lock.stopped FvdepAudit.Workflow.Lock.Spec.Stopped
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

/-- O2 + J2 under `lock`: the clock's refusal after the loop — each cause's line, then the
clock's, exit 2; `--json`: then the earliest cause's stop envelope. -/
theorem runs_clockStopped (json : Bool) (errs : List Stop) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Lock.clockStopped json errs) evs (some code) ↔
      FvdepAudit.Workflow.Lock.Spec.ClockStopped json errs evs ∧ code = 2 := by
  unfold FvdepCore.Workflow.Lock.clockStopped FvdepAudit.Workflow.Lock.Spec.ClockStopped
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [FvdepAudit.Index.Command.Proof.runs_stop _ (by simp)]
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

/-- K1 + K2's writes after the commit step: text, or `--json`'s stderr + envelope. -/
theorem runs_finish (json : Bool) (r : Report) (k : FvdepCore.Workflow.Lock.Commit) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Lock.finish json r k) evs (some code) ↔
      FvdepAudit.Workflow.Lock.Spec.Finished json r k evs code := by
  unfold FvdepCore.Workflow.Lock.finish FvdepAudit.Workflow.Lock.Spec.Finished
  simp only
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runs_then (Plan.fits_out _)]
    simp only [lines_eq, FvdepCore.Index.Command.stop]
    by_cases he : (FvdepCore.Workflow.Lock.texts r k).2.1 = []
    · simp only [he, List.isEmpty_nil, ↓reduceIte]
      constructor
      · rintro ⟨rest, rfl, hr⟩
        rw [Plan.runs_pure_iff] at hr
        obtain ⟨rfl, hr⟩ := hr
        exact ⟨rfl, Option.some.inj hr⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨[], rfl, Plan.Runs.done _⟩
    · have hb : (FvdepCore.Workflow.Lock.texts r k).2.1.isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr he
      simp only [hb, Bool.false_eq_true, ↓reduceIte, he]
      constructor
      · rintro ⟨rest, rfl, hr⟩
        rw [runs_then (Plan.fits_err _)] at hr
        obtain ⟨rest2, rfl, hr⟩ := hr
        rw [Plan.runs_pure_iff] at hr
        obtain ⟨rfl, hr⟩ := hr
        exact ⟨by simp, Option.some.inj hr⟩
      · rintro ⟨rfl, rfl⟩
        refine ⟨[(.err (Out (FvdepCore.Workflow.Lock.texts r k).2.1), .done)], rfl, ?_⟩
        rw [runs_then (Plan.fits_err _)]
        exact ⟨[], by simp, Plan.Runs.done _⟩
  | true =>
    simp only [↓reduceIte]
    have last :
      Plan.Runs
          (.step (.outBytes (jsonLine (FvdepCore.Workflow.Lock.envelope r k))) fun _ =>
            .pure (FvdepCore.Workflow.Lock.envelope r k).exit.code)
          evs (some code) ↔
        evs = [(.outBytes (jsonLine (FvdepCore.Workflow.Lock.envelope r k)), .done)] ∧
          code = (FvdepCore.Workflow.Lock.envelope r k).exit.code := by
      rw [runs_then (Plan.fits_outBytes _)]
      constructor
      · rintro ⟨rest, rfl, hr⟩
        rw [Plan.runs_pure_iff] at hr
        obtain ⟨rfl, hr⟩ := hr
        exact ⟨rfl, Option.some.inj hr⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨[], rfl, Plan.Runs.done _⟩
    by_cases he : (FvdepCore.Workflow.Lock.texts r k).2.1 = []
    · simp only [he, List.isEmpty_nil, ↓reduceIte, List.nil_append]
      exact last
    · have hb : (FvdepCore.Workflow.Lock.texts r k).2.1.isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr he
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

/-- A commit step that ends without an effect, its outcome `k0`. -/
theorem ends_iff (json : Bool) (R : Report) (k0 : FvdepCore.Workflow.Lock.Commit) (evs : Evs)
    (code : UInt32) (P : Evs → FvdepCore.Workflow.Lock.Commit → Prop)
    (hP : ∀ e k, P e k ↔ e = [] ∧ k = k0) :
    Plan.Runs (FvdepCore.Workflow.Lock.finish json R k0) evs (some code) ↔
      ∃ evs₅ evs₆ k,
        evs = evs₅ ++ evs₆ ∧
          P evs₅ k ∧ FvdepAudit.Workflow.Lock.Spec.Finished json R k evs₆ code := by
  rw [runs_finish]
  constructor
  · intro h
    exact ⟨[], evs, k0, rfl, (hP _ _).mpr ⟨rfl, rfl⟩, h⟩
  · rintro ⟨e5, e6, k, rfl, hp, h⟩
    obtain ⟨rfl, rfl⟩ := (hP _ _).mp hp
    exact h

/-- K1 + K2: the commit step + its writes = `CommitRun`, then `Finished`; a clock answer outside
D2's UTC = the clock's refusal after the loop's exit-2 causes. -/
theorem runs_commit (json : Bool) (c : Ctx) (t : String)
    (outs : List (FvdepCore.Manifest.Entry × ModOut)) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Lock.commit json c t outs) evs (some code) ↔
      ¬FvdepAudit.Doc.Spec.UtcText t ∧
          FvdepAudit.Workflow.Lock.Spec.ClockStopped json (outs.filterMap fun x => errS x.1 x.2)
            evs ∧
          code = 2 ∨
        FvdepAudit.Doc.Spec.UtcText t ∧
          ∃ evs₅ evs₆ k,
            evs = evs₅ ++ evs₆ ∧
              CommitRun c t outs evs₅ k ∧
              FvdepAudit.Workflow.Lock.Spec.Finished json (reportS { c with lock := none } t outs) k
                evs₆ code := by
  unfold FvdepCore.Workflow.Lock.commit
  by_cases hu : FvdepCore.Doc.isUtc t = true
  case neg =>
    have hf : FvdepCore.Doc.isUtc t = false := by simpa using hu
    have hU : ¬FvdepAudit.Doc.Spec.UtcText t := fun h =>
      hu ((FvdepAudit.Doc.Proof.isUtc_iff t).mpr h)
    simp only [hf, Bool.not_false, ↓reduceIte, hU, not_false_eq_true, true_and, false_and, or_false]
    rw [runs_clockStopped]
    simp only [FvdepAudit.Workflow.Check.Proof.errOf_eq]
  have hU : FvdepAudit.Doc.Spec.UtcText t := (FvdepAudit.Doc.Proof.isUtc_iff t).mp hu
  simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hU, not_true_eq_false, false_and,
    true_and, false_or]
  unfold CommitRun
  simp only [(FvdepAudit.Workflow.Check.Proof.check_results).1,
    FvdepAudit.Workflow.Check.Proof.resultOf_eq, FvdepAudit.Workflow.Check.Proof.status_eq]
  by_cases hall :
    ((outs.map fun x =>
            (resultS x.2, retraction (ctxSnapshotS c) x.1.decl.module x.1.decl.version)).all
        fun x => meets c.mf.policy x.1 x.2) =
      true
  · have hd :
      lockDecision c.mf.policy
          (outs.map fun x =>
            (resultS x.2, retraction (ctxSnapshotS c) x.1.decl.module x.1.decl.version)) =
        .commit := by
      simp [lockDecision, hall]
    simp only [hd, hall, ↓reduceIte]
    unfold FvdepCore.Workflow.Lock.lockOf
    simp only [FvdepAudit.Workflow.Check.Proof.freshOf_eq]
    cases hm : outs.mapM fun x => freshS c t x.2 with
    | none =>
      simp only [Option.map_none]
      exact ends_iff json _ _ evs code _ fun _ _ => Iff.rfl
    | some recs =>
      simp only [Option.map_some]
      by_cases hw : ((⟨c.mf.library, recs⟩ : FvdepCore.Status.Lock).normalize).wellFormed = false
      · simp only [hw, Bool.not_false, ↓reduceIte]
        exact ends_iff json _ _ evs code _ fun _ _ => Iff.rfl
      · have hw2 :
          ((⟨c.mf.library, recs⟩ : FvdepCore.Status.Lock).normalize).wellFormed = true := by
          simpa using hw
        simp only [hw2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hs :
          lockBytes <
            (FvdepCore.Doc.encodeLock
                ((⟨c.mf.library, recs⟩ : FvdepCore.Status.Lock).normalize)).size
        · simp only [hs, ↓reduceIte]
          exact ends_iff json _ _ evs code _ fun _ _ => Iff.rfl
        · simp only [hs, ↓reduceIte]
          rw [Plan.runs_bind_some]
          simp only [commitFiles]
          constructor
          · rintro ⟨e1, e2, a, rfl, h1, h2⟩
            rw [runs_fit (FvdepAudit.Index.Command.Proof.fits_replace _ _)] at h1
            obtain ⟨r, rest, rfl, h1⟩ := h1
            cases r with
            | ok u =>
              cases u
              rw [Plan.runs_pure_iff] at h1
              obtain ⟨rfl, ha⟩ := h1
              cases Option.some.inj ha
              exact ⟨_, e2, _, rfl, ⟨.ok (), rfl, rfl⟩, (runs_finish json _ _ e2 code).mp h2⟩
            | error e =>
              rw [Plan.runs_pure_iff] at h1
              obtain ⟨rfl, ha⟩ := h1
              cases Option.some.inj ha
              exact ⟨_, e2, _, rfl, ⟨.error e, rfl, rfl⟩, (runs_finish json _ _ e2 code).mp h2⟩
          · rintro ⟨e5, e6, k, rfl, ⟨r, rfl, rfl⟩, h⟩
            cases r with
            | ok u =>
              cases u
              refine ⟨_, e6, none, rfl, ?_, (runs_finish json _ _ e6 code).mpr h⟩
              rw [runs_fit (FvdepAudit.Index.Command.Proof.fits_replace _ _)]
              exact ⟨.ok (), [], rfl, Plan.Runs.done _⟩
            | error
              e =>
              refine ⟨_, e6, some (.lock, e), rfl, ?_, (runs_finish json _ _ e6 code).mpr h⟩
              rw [runs_fit (FvdepAudit.Index.Command.Proof.fits_replace _ _)]
              exact ⟨.error e, [], rfl, Plan.Runs.done _⟩
  · have hall2 :
      ((outs.map fun x =>
              (resultS x.2, retraction (ctxSnapshotS c) x.1.decl.module x.1.decl.version)).all
          fun x => meets c.mf.policy x.1 x.2) =
        false := by
      simpa using hall
    have hd :
      ∃ e,
        lockDecision c.mf.policy
            (outs.map fun x =>
              (resultS x.2, retraction (ctxSnapshotS c) x.1.decl.module x.1.decl.version)) =
          .refuse e :=
      ⟨checkExit c.mf.policy
          (outs.map fun x =>
            (resultS x.2, retraction (ctxSnapshotS c) x.1.decl.module x.1.decl.version)),
        by simp [lockDecision, hall2]⟩
    obtain ⟨e, hd⟩ := hd
    simp only [hd, hall2, Bool.false_eq_true, ↓reduceIte]
    exact ends_iff json _ _ evs code _ fun _ _ => Iff.rfl

/-- After the guard: C2 from the project directory, each entry, the clock, the commit step. -/
theorem runs_body (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Lock.Args)
    (dir : String) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Lock.body h lim a dir) evs (some code) ↔
      ∃ evs₁ evs₂ r,
        evs = evs₁ ++ evs₂ ∧
          (∃ o rest3,
            evs₁ = (.file dir "fvdep.toml" (FvdepCore.Manifest.maxBytes + 1), .file o) :: rest3 ∧
              ManifestRun lim
                { ids := []
                  json := a.json
                  project := a.project } dir o rest3 r) ∧
          match r with
          | .error st => FvdepAudit.Workflow.Lock.Spec.Stopped a.json st evs₂ ∧ code = 2
          | .ok c =>
            ∃ evs₃ evs₄ outs,
              evs₂ = evs₃ ++ evs₄ ∧
                LoopRun h lim c 0 c.entries evs₃ outs ∧
                Asked .clock Workflow.Response.clock evs₄ fun t rest4 =>
                  ¬FvdepAudit.Doc.Spec.UtcText t ∧
                      FvdepAudit.Workflow.Lock.Spec.ClockStopped a.json
                        (outs.filterMap fun x => errS x.1 x.2) rest4 ∧
                      code = 2 ∨
                    FvdepAudit.Doc.Spec.UtcText t ∧
                      ∃ evs₅ evs₆ k,
                        rest4 = evs₅ ++ evs₆ ∧
                          CommitRun c t outs evs₅ k ∧
                          FvdepAudit.Workflow.Lock.Spec.Finished a.json
                            (reportS { c with lock := none } t outs) k evs₆ code := by
  unfold FvdepCore.Workflow.Lock.body
  rw [Plan.runs_bind_some]
  refine exists_congr fun evs₁ => exists_congr fun evs₂ => exists_congr fun r => ?_
  refine and_congr_right fun _ => ?_
  rw [runs_fromDir]
  refine and_congr_right fun _ => ?_
  cases r with
  | error st =>
    simp only
    exact runs_stopped a.json st evs₂ code
  | ok c =>
    simp only
    rw [Plan.runs_bind_some]
    refine exists_congr fun evs₃ => exists_congr fun evs₄ => exists_congr fun outs => ?_
    refine and_congr_right fun _ => ?_
    rw [runs_loop]
    refine and_congr_right fun _ => ?_
    exact
      runs_ask _ Workflow.Response.clock? Workflow.Response.clock fit_clock (fun _ => rfl) _ _ evs₄
        code _ fun t rest => runs_commit a.json c t outs rest code

/-- K1's guard, then the rest (`S` = the command's stop, `K` = the rest). -/
theorem runs_guardStep {α : Type} (stop : Stop → Plan α) (S : Stop → Evs → α → Prop)
    (hs : ∀ st evs v, Plan.Runs (stop st) evs (some v) ↔ S st evs v) (dir : String) (k : Plan α)
    (K : Evs → α → Prop) (hk : ∀ evs v, Plan.Runs k evs (some v) ↔ K evs v) (evs : Evs) (v : α) :
    Plan.Runs (FvdepCore.Workflow.Lock.guardStep stop dir k) evs (some v) ↔
      Asked (.guard dir) Workflow.Response.guard evs fun g rest =>
        match guardStopS dir g with
        | some st => S st rest v
        | none => K rest v := by
  unfold FvdepCore.Workflow.Lock.guardStep
  refine
    runs_ask _ Workflow.Response.guard? Workflow.Response.guard (fit_guard dir) (fun _ => rfl) _ _
      evs v _ fun g rest => ?_
  simp only [guardStop_eq]
  cases guardStopS dir g with
  | some st => exact hs st rest v
  | none => exact hk rest v

/-- U8 K1 + K2: a completed run of `fvdep lock` = exactly a run written apart (`LockRun`). -/
theorem lock_exact (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Lock.Args)
    (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Lock.plan h lim a) evs (some code) ↔ LockRun h lim a evs code :=
  FvdepAudit.Workflow.Check.Proof.runs_projectStep _ _ (runs_stopped a.json) _ _ _
    (fun dir =>
      runs_guardStep _ _ (runs_stopped a.json) dir _ _ fun evs code =>
        runs_body h lim a dir evs code)
    evs code

/-- U8 K1: an interrupted run of `fvdep lock` = a prefix of a complete one. -/
theorem lock_prefix (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Lock.Args)
    (evs : Evs) (hr : Plan.Runs (FvdepCore.Workflow.Lock.plan h lim a) evs none) :
    ∃ rest code, LockRun h lim a (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := FvdepAudit.Index.Command.Proof.runs_extends hr
  exact ⟨rest, code, (lock_exact h lim a _ code).mp hc⟩

end FvdepAudit.Workflow.Lock.Proof

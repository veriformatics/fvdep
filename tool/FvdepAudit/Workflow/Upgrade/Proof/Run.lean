import FvdepAudit.Workflow.Fetch.Proof.Run
import FvdepAudit.Workflow.Lock.Proof.Run
import FvdepAudit.Workflow.Outdated.Proof.Run
import FvdepAudit.Workflow.Upgrade.Spec

/-! The upgrade plan's run claims (contract `docs/contracts/U11-updates.md` U1–U3): a complete run =
`UpgradeRun`, an interrupted run = a prefix of one. One lemma per stage, bottom-up; the refresh =
F2's `refreshExact`, `check`'s chain = its own lemmas (`runs_served`, `runs_lakeStep`,
`runs_captureStage`, `runs_loop`). -/

namespace FvdepAudit.Workflow.Upgrade.Proof

open FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow
  FvdepCore.Workflow.Check
open FvdepCore.Doc.Answer (jsonLine)
open FvdepCore.Lifecycle (Feed Record)
open FvdepCore.Workflow.Fetch (Refreshed)
open FvdepCore.Workflow.Upgrade (Base Outcome)
open FvdepAudit.Workflow.Check.Spec (Evs Asked ServedRun LakeRun CaptureRun LoopRun ctxSnapshotS
  reportS resultS freshS errS projectS manifestTextS manifestOfS lockOfS libraryOfS snapStopS plainS
  infraS)
open FvdepAudit.Workflow.Upgrade.Spec
open FvdepAudit.Workflow.Check.Proof (lines_eq runs_ask runs_loop fit_clock fit_dest fits_file
  fits_parse fits_snapshot fits_project projectDir_eq manifestText_eq manifestOf_eq lockOf_eq
  libraryOf_eq snapStop_eq runs_served runs_lakeStep runs_captureStage)
open FvdepAudit.Index.Command.Proof (runs_fit runs_then runs_last runs_stop)
open FvdepAudit.Index.Command.Spec (Out)
open FvdepCore.Project (FileObs selectProject)
open FvdepAudit.Workflow.Outdated.Spec (pinFeedS)

theorem listed_iff (i : FvdepCore.Index.IndexFile) (m : ModuleId) (w : EntryVersion) :
    FvdepCore.Workflow.Upgrade.listed i m w = true ↔ ListedS i m w := by
  simp [FvdepCore.Workflow.Upgrade.listed, ListedS]

theorem needsFeed_iff (e : FvdepCore.Manifest.Entry) (w : EntryVersion) :
    FvdepCore.Workflow.Upgrade.needsFeed e w = true ↔ e.decl.kind = .proof ∧ originS e ≠ w := by
  simp [FvdepCore.Workflow.Upgrade.needsFeed, originS]

/-- A stop under `upgrade`: its line, exit 2; `--json`: then its envelope. -/
theorem runs_stopped (json : Bool) (st : Stop) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Upgrade.stopped json st) evs (some code) ↔
      (runTails json).stop st evs code := by
  show _ ↔ FvdepAudit.Workflow.Upgrade.Spec.Stopped json st evs ∧ code = 2
  unfold FvdepCore.Workflow.Upgrade.stopped FvdepAudit.Workflow.Upgrade.Spec.Stopped
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runs_stop _ (List.cons_ne_nil _ _)]
    rfl
  | true =>
    simp only [↓reduceIte]
    rw [runs_then (Plan.fits_err _)]
    simp only [lines_eq]
    constructor
    · rintro ⟨rest, rfl, hr⟩
      obtain ⟨rfl, rfl⟩ := (runs_last (Plan.fits_outBytes _) _ rest code).mp hr
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, rfl, (runs_last (Plan.fits_outBytes _) _ _ _).mpr ⟨rfl, rfl⟩⟩

/-- O2 + J2 under `upgrade`: the clock's refusal after the loop. -/
theorem runs_clockStopped (json : Bool) (errs : List Stop) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Upgrade.clockStopped json errs) evs (some code) ↔
      (runTails json).clock errs evs code := by
  show _ ↔ FvdepAudit.Workflow.Upgrade.Spec.ClockStopped json errs evs ∧ code = 2
  unfold FvdepCore.Workflow.Upgrade.clockStopped FvdepAudit.Workflow.Upgrade.Spec.ClockStopped
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runs_stop _ (by simp)]
    rfl
  | true =>
    simp only [↓reduceIte]
    rw [runs_then (Plan.fits_err _)]
    simp only [lines_eq]
    constructor
    · rintro ⟨rest, rfl, hr⟩
      obtain ⟨rfl, rfl⟩ := (runs_last (Plan.fits_outBytes _) _ rest code).mp hr
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, rfl, (runs_last (Plan.fits_outBytes _) _ _ _).mpr ⟨rfl, rfl⟩⟩

/-- U1–U3's writes after the commit step: text, or `--json`'s stderr + envelope. -/
theorem runs_finish (json : Bool) (r : Report) (k : Outcome) (moved : Option (Commit × Commit))
    (done : String) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Upgrade.finish json r k moved done) evs (some code) ↔
      FvdepAudit.Workflow.Upgrade.Spec.Finished json r k moved done evs code := by
  unfold FvdepCore.Workflow.Upgrade.finish FvdepAudit.Workflow.Upgrade.Spec.Finished
  simp only
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runs_then (Plan.fits_out _)]
    simp only [lines_eq, FvdepCore.Index.Command.stop]
    by_cases he : (FvdepCore.Workflow.Upgrade.texts r k done).2.1 = []
    · simp only [he, List.isEmpty_nil, ↓reduceIte]
      constructor
      · rintro ⟨rest, rfl, hr⟩
        rw [Plan.runs_pure_iff] at hr
        obtain ⟨rfl, hr⟩ := hr
        exact ⟨rfl, Option.some.inj hr⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨[], rfl, Plan.Runs.done _⟩
    · have hb : (FvdepCore.Workflow.Upgrade.texts r k done).2.1.isEmpty = false :=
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
        refine ⟨[(.err (Out (FvdepCore.Workflow.Upgrade.texts r k done).2.1), .done)], rfl, ?_⟩
        rw [runs_then (Plan.fits_err _)]
        exact ⟨[], by simp, Plan.Runs.done _⟩
  | true =>
    simp only [↓reduceIte]
    have last :
      Plan.Runs
          (.step (.outBytes (jsonLine (FvdepCore.Workflow.Upgrade.envelope r k moved))) fun _ =>
            .pure (FvdepCore.Workflow.Upgrade.envelope r k moved).exit.code)
          evs (some code) ↔
        evs = [(.outBytes (jsonLine (FvdepCore.Workflow.Upgrade.envelope r k moved)), .done)] ∧
          code = (FvdepCore.Workflow.Upgrade.envelope r k moved).exit.code := by
      rw [runs_then (Plan.fits_outBytes _)]
      constructor
      · rintro ⟨rest, rfl, hr⟩
        rw [Plan.runs_pure_iff] at hr
        obtain ⟨rfl, hr⟩ := hr
        exact ⟨rfl, Option.some.inj hr⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨[], rfl, Plan.Runs.done _⟩
    by_cases he : (FvdepCore.Workflow.Upgrade.texts r k done).2.1 = []
    · simp only [he, List.isEmpty_nil, ↓reduceIte, List.nil_append]
      exact last
    · have hb : (FvdepCore.Workflow.Upgrade.texts r k done).2.1.isEmpty = false :=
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

/-- U2: the replaces in order, then the writes. -/
theorem runs_replaces (json : Bool) (r : Report) (moved : Option (Commit × Commit))
    (done : String) :
    ∀ (fs : List (ProjectFile × ByteArray)) (acked : List ProjectFile) (evs : Evs) (code : UInt32),
      Plan.Runs (FvdepCore.Workflow.Upgrade.replaces json r moved done fs acked) evs (some code) ↔
        ∃ e₁ e₂ k,
          evs = e₁ ++ e₂ ∧
            ReplacesS fs acked e₁ k ∧
            FvdepAudit.Workflow.Upgrade.Spec.Finished json r k moved done e₂ code
  | [], acked, evs, code => by
    simp only [FvdepCore.Workflow.Upgrade.replaces, ReplacesS]
    rw [runs_finish]
    constructor
    · intro h
      exact ⟨[], evs, _, rfl, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨e₁, e₂, k, rfl, ⟨rfl, rfl⟩, h⟩
      exact h
  | (f, b) :: fs, acked, evs, code => by
    simp only [FvdepCore.Workflow.Upgrade.replaces, ReplacesS]
    rw [runs_fit (FvdepAudit.Index.Command.Proof.fits_replace _ _)]
    constructor
    · rintro ⟨res, rest, rfl, hr⟩
      cases res with
      | ok u =>
        cases u
        obtain ⟨e₁, e₂, k, rfl, h1, h2⟩ :=
          (runs_replaces json r moved done fs (acked ++ [f]) rest code).mp hr
        exact ⟨_ :: e₁, e₂, k, rfl, ⟨.ok (), e₁, rfl, h1⟩, h2⟩
      | error e =>
        exact
          ⟨[(.replace f b, .replace (.error e))], rest, _, rfl, ⟨.error e, [], rfl, rfl, rfl⟩,
            (runs_finish json r _ moved done rest code).mp hr⟩
    · rintro ⟨e₁, e₂, k, rfl, ⟨res, rest, rfl, hres⟩, h2⟩
      cases res with
      | ok u =>
        cases u
        exact
          ⟨.ok (), rest ++ e₂, rfl,
            (runs_replaces json r moved done fs (acked ++ [f]) (rest ++ e₂) code).mpr
              ⟨rest, e₂, k, rfl, hres, h2⟩⟩
      | error e =>
        obtain ⟨rfl, rfl⟩ := hres
        exact ⟨.error e, e₂, rfl, (runs_finish json r _ moved done e₂ code).mpr h2⟩

/-- U1 + U2: J2's layout over every reachable outcome, then the replaces. -/
theorem runs_replaceAll (json : Bool) (r : Report) (moved : Option (Commit × Commit))
    (done : String) (fs : List (ProjectFile × ByteArray)) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Upgrade.replaceAll json r moved done fs) evs (some code) ↔
      LaidOutS (runTails json) r moved done fs evs code := by
  unfold FvdepCore.Workflow.Upgrade.replaceAll LaidOutS
  cases hl : FvdepCore.Workflow.Upgrade.layoutOk r moved (fs.map (·.1)) with
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact runs_replaces json r moved done fs [] evs code
  | false =>
    simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    exact runs_finish json r _ moved done evs code

/-- U1: Q3's reader over M′'s printed bytes, then the layout + the replaces. -/
theorem runs_readBack (json : Bool) (dir : String) (r : Report) (moved : Option (Commit × Commit))
    (done : String) (mf' : FvdepCore.Manifest.ManifestFile) (mb : ByteArray)
    (fs : List (ProjectFile × ByteArray)) (evs : Evs) (code : UInt32) :
    Plan.Runs
        (FvdepCore.Workflow.Upgrade.readBack json dir r moved done mf' mb
          (FvdepCore.Workflow.Upgrade.replaceAll json r moved done fs))
        evs (some code) ↔
      ReadBackS (runTails json) dir r moved done mf' mb fs evs code := by
  unfold FvdepCore.Workflow.Upgrade.readBack ReadBackS
  rw [manifestText_eq]
  cases manifestTextS dir (.bytes mb) with
  | error _ => exact runs_finish json r _ moved done evs code
  | ok text =>
    simp only
    rw [runs_fit (fits_parse _)]
    refine exists_congr fun pr => exists_congr fun rest => and_congr_right fun _ => ?_
    simp only
    rw [manifestOf_eq]
    cases manifestOfS dir pr with
    | ok m' =>
      simp only
      by_cases hm : m' = mf'
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hm), ite_eq_left_of_eq_true _ _ (eq_true hm)]
        exact runs_replaceAll json r moved done fs rest code
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hm), ite_eq_right_of_eq_false _ _ (eq_false hm)]
        exact runs_finish json r _ moved done rest code
    | error _ => exact runs_finish json r _ moved done rest code

/-- U1 + U2 + U3: the commit step + its writes = `CommitS` over the run's ends; a clock answer
outside D2's UTC = the clock's refusal after the loop's exit-2 causes. -/
theorem runs_commit (json : Bool) (b : Base) (w : EntryVersion) (moved : Option (Commit × Commit))
    (c : Ctx) (t : String) (outs : List (FvdepCore.Manifest.Entry × ModOut)) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Upgrade.commit json b w moved c t outs) evs (some code) ↔
      ¬FvdepAudit.Doc.Spec.UtcText t ∧
          (runTails json).clock (outs.filterMap fun x => errS x.1 x.2) evs code ∨
        FvdepAudit.Doc.Spec.UtcText t ∧ CommitS (runTails json) b moved w c t outs evs code := by
  unfold FvdepCore.Workflow.Upgrade.commit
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
  unfold CommitS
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
      exact runs_finish json _ _ moved _ evs code
    | some recs =>
      simp only [Option.map_some]
      by_cases hw : ((⟨c.mf.library, recs⟩ : FvdepCore.Status.Lock).normalize).wellFormed = false
      · simp only [hw, Bool.not_false, ↓reduceIte]
        exact runs_finish json _ _ moved _ evs code
      · have hw2 :
          ((⟨c.mf.library, recs⟩ : FvdepCore.Status.Lock).normalize).wellFormed = true := by
          simpa using hw
        simp only [hw2, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte]
        by_cases hs :
          lockBytes <
            (FvdepCore.Doc.encodeLock
                ((⟨c.mf.library, recs⟩ : FvdepCore.Status.Lock).normalize)).size
        · simp only [hs, ↓reduceIte]
          exact runs_finish json _ _ moved _ evs code
        · simp only [hs, ↓reduceIte]
          by_cases hmf : c.mf = b.mf
          · rw [ite_eq_left_of_eq_true _ _ (eq_true hmf), ite_eq_left_of_eq_true _ _ (eq_true hmf)]
            exact runs_replaceAll json _ moved _ _ evs code
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hmf),
              ite_eq_right_of_eq_false _ _ (eq_false hmf)]
            by_cases hp : FvdepCore.Manifest.maxBytes < (FvdepCore.Manifest.printManifest c.mf).size
            · simp only [hp, ↓reduceIte]
              exact runs_finish json _ _ moved _ evs code
            · simp only [hp, ↓reduceIte]
              exact runs_readBack json b.dir _ moved _ c.mf _ _ evs code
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
    exact runs_finish json _ _ moved _ evs code

/-- U1 + S1 after T9's choice: M′'s chain, every module, the clock, the commit step. -/
theorem runs_chainOver (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Upgrade.Args)
    (b : Base) (w : EntryVersion) (s : FvdepCore.Oracle.Snap) (i : FvdepCore.Index.IndexFile)
    (pin : Commit) (prior : List FvdepCore.Status.Notice) (rec : Option Record)
    (pf : Option EntryVersion) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Upgrade.chainOver h lim a b w s i pin prior rec pf) evs
        (some code) ↔
      ChainS (runTails a.json) h lim b w s i pin prior rec pf evs code := by
  unfold FvdepCore.Workflow.Upgrade.chainOver ChainS
  simp only
  rw [Plan.runs_bind_some]
  refine exists_congr fun evs₁ => exists_congr fun evs₂ => exists_congr fun r => ?_
  refine and_congr_right fun _ => and_congr ?_ ?_
  · cases rec with
    | some rr => exact runs_lakeStep captureStage CaptureRun runs_captureStage _ evs₁ r
    | none => exact runs_served captureStage CaptureRun runs_captureStage _ s evs₁ r
  · cases r with
    | error st => exact runs_stopped a.json st evs₂ code
    | ok c =>
      simp only
      rw [Plan.runs_bind_some]
      refine exists_congr fun evs₃ => exists_congr fun evs₄ => exists_congr fun outs => ?_
      refine and_congr_right fun _ => ?_
      rw [runs_loop]
      refine and_congr_right fun _ => ?_
      exact
        runs_ask _ Workflow.Response.clock? Workflow.Response.clock fit_clock (fun _ => rfl) _ _
          evs₄ code _ fun t rest => runs_commit a.json b w _ c t outs rest code

/-- U1 + T9 after the target: the final tree's feed when T9 needs it, then `chainOver`. -/
theorem runs_withTarget (h : ByteArray → String) (lim : Limits)
    (a : FvdepCore.Workflow.Upgrade.Args) (b : Base) (w : EntryVersion) (s : FvdepCore.Oracle.Snap)
    (i : FvdepCore.Index.IndexFile) (pin : Commit) (prior : List FvdepCore.Status.Notice)
    (rec : Option Record) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Upgrade.withTarget h lim a b w s i pin prior rec) evs
        (some code) ↔
      WithTargetS (runTails a.json) h lim b w s i pin prior rec evs code := by
  unfold FvdepCore.Workflow.Upgrade.withTarget WithTargetS
  by_cases hn : b.entry.decl.kind = .proof ∧ originS b.entry ≠ w
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((needsFeed_iff b.entry w).mpr hn)),
      ite_eq_left_of_eq_true _ _ (eq_true hn)]
    rw [runs_fit (fits_file _ _ _)]
    refine exists_congr fun o => exists_congr fun rest => and_congr_right fun _ => ?_
    simp only
    rw [FvdepAudit.Workflow.Outdated.Proof.pinFeed_eq]
    cases pinFeedS s o with
    | ok f => exact runs_chainOver h lim a b w s i pin prior rec _ rest code
    | error st => exact runs_stopped a.json st rest code
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt (needsFeed_iff b.entry w).mp hn)),
      ite_eq_right_of_eq_false _ _ (eq_false hn)]
    exact runs_chainOver h lim a b w s i pin prior rec none evs code

theorem pinNotices_eq (i : FvdepCore.Index.IndexFile) :
    FvdepCore.Workflow.Upgrade.pinNotices i = pinNoticesS i := rfl

/-- U1 after `refresh`. -/
theorem runs_afterRefresh (h : ByteArray → String) (lim : Limits)
    (a : FvdepCore.Workflow.Upgrade.Args) (b : Base) (s : FvdepCore.Oracle.Snap)
    (i : FvdepCore.Index.IndexFile) (res : Refreshed) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Upgrade.afterRefresh h lim a b s i res) evs (some code) ↔
      AfterS (runTails a.json) h lim a b s i res evs code := by
  cases res with
  | ok r =>
    simp only [FvdepCore.Workflow.Upgrade.afterRefresh, AfterS]
    cases FvdepCore.Workflow.Upgrade.targetOf b.entry.decl.module i a.to r with
    | error st => exact runs_stopped a.json st evs code
    | ok w =>
      simp only
      by_cases hl : ListedS i b.entry.decl.module w
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ((listed_iff _ _ _).mpr hl)),
          ite_eq_left_of_eq_true _ _ (eq_true hl)]
        exact runs_withTarget h lim a b w s i b.mf.library [] (some r) evs code
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt (listed_iff _ _ _).mp hl)),
          ite_eq_right_of_eq_false _ _ (eq_false hl)]
        rw [runs_fit (fits_snapshot _ _)]
        refine exists_congr fun sr => exists_congr fun rest => and_congr_right fun _ => ?_
        cases sr with
        | error x =>
          simp only
          rw [snapStop_eq]
          exact runs_stopped a.json _ rest code
        | ok s' =>
          simp only
          rw [libraryOf_eq, pinNotices_eq]
          cases hli : libraryOfS s' with
          | error st =>
            simp only
            cases hn : s'.notice with
            | some l =>
              simp only [NoticeThen]
              rw [runs_then (Plan.fits_err _)]
              simp only [lines_eq]
              exact
                exists_congr fun rest2 => and_congr_right fun _ => runs_stopped a.json st rest2 code
            | none =>
              simp only [NoticeThen]
              exact runs_stopped a.json st rest code
          | ok i' =>
            simp only
            by_cases hl' : ListedS i' b.entry.decl.module w
            · simp only [(listed_iff _ _ _).mpr hl', eq_true hl', ↓reduceIte]
              cases hn : s'.notice with
              | some l =>
                simp only [NoticeThen]
                rw [runs_then (Plan.fits_err _)]
                simp only [lines_eq]
                exact
                  exists_congr fun rest2 =>
                    and_congr_right fun _ =>
                      runs_withTarget h lim a b w s' i' r.commit _ (some r) rest2 code
              | none =>
                simp only [NoticeThen]
                exact runs_withTarget h lim a b w s' i' r.commit _ (some r) rest code
            · have hf : FvdepCore.Workflow.Upgrade.listed i' b.entry.decl.module w = false := by
                cases hb : FvdepCore.Workflow.Upgrade.listed i' b.entry.decl.module w
                · rfl
                · exact absurd ((listed_iff _ _ _).mp hb) hl'
              simp only [hf, eq_false hl', Bool.false_eq_true, ↓reduceIte]
              cases hn : s'.notice with
              | some l =>
                simp only [NoticeThen]
                rw [runs_then (Plan.fits_err _)]
                simp only [lines_eq]
                exact
                  exists_congr fun rest2 =>
                    and_congr_right fun _ => runs_stopped a.json _ rest2 code
              | none =>
                simp only [NoticeThen]
                exact runs_stopped a.json _ rest code
  | failed why prev =>
    simp only [FvdepCore.Workflow.Upgrade.afterRefresh, AfterS]
    exact runs_stopped a.json _ evs code
  | stop st =>
    simp only [FvdepCore.Workflow.Upgrade.afterRefresh, AfterS]
    exact runs_stopped a.json st evs code

/-- U1: `refresh`, then `afterRefresh`. -/
theorem runs_refreshed (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Upgrade.Args)
    (b : Base) (s : FvdepCore.Oracle.Snap) (i : FvdepCore.Index.IndexFile) (evs : Evs)
    (code : UInt32) :
    Plan.Runs
        ((FvdepCore.Workflow.Fetch.refresh lim.library).bind
          (FvdepCore.Workflow.Upgrade.afterRefresh h lim a b s i))
        evs (some code) ↔
      RefreshedS (runTails a.json) h lim a b s i evs code := by
  unfold RefreshedS
  rw [Plan.runs_bind_some]
  exact
    exists_congr fun evs₁ =>
      exists_congr fun evs₂ =>
        exists_congr fun res =>
          and_congr_right fun _ =>
            and_congr (FvdepAudit.Workflow.Fetch.Proof.refresh_exact _ _ _)
              (runs_afterRefresh h lim a b s i res evs₂ code)

/-- Q5: the pinned snapshot, its notice, then the target. -/
theorem runs_pinned (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Upgrade.Args)
    (b : Base) (sr : Except FvdepCore.Library.Refusal FvdepCore.Oracle.Snap) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Upgrade.pinned h lim a b (.snapshot sr)) evs (some code) ↔
      PinnedS (runTails a.json) h lim a b sr evs code := by
  cases sr with
  | error x =>
    simp only [FvdepCore.Workflow.Upgrade.pinned, PinnedS]
    rw [snapStop_eq]
    exact runs_stopped a.json _ evs code
  | ok s =>
    simp only [FvdepCore.Workflow.Upgrade.pinned, PinnedS]
    rw [libraryOf_eq]
    cases hli : libraryOfS s with
    | error st =>
      simp only
      cases hn : s.notice with
      | some l =>
        simp only [NoticeThen]
        rw [runs_then (Plan.fits_err _)]
        simp only [lines_eq]
        exact exists_congr fun rest => and_congr_right fun _ => runs_stopped a.json st rest code
      | none =>
        simp only [NoticeThen]
        exact runs_stopped a.json st evs code
    | ok i =>
      simp only
      cases hto : a.to with
      | none =>
        simp only
        cases hn : s.notice with
        | some l =>
          simp only [NoticeThen]
          rw [runs_then (Plan.fits_err _)]
          simp only [lines_eq]
          exact
            exists_congr fun rest => and_congr_right fun _ => runs_refreshed h lim a b s i rest code
        | none =>
          simp only [NoticeThen]
          exact runs_refreshed h lim a b s i evs code
      | some w =>
        simp only
        by_cases hl : ListedS i b.entry.decl.module w
        · simp only [(listed_iff _ _ _).mpr hl, eq_true hl, ↓reduceIte]
          cases hn : s.notice with
          | some l =>
            simp only [NoticeThen]
            rw [runs_then (Plan.fits_err _)]
            simp only [lines_eq]
            exact
              exists_congr fun rest =>
                and_congr_right fun _ =>
                  runs_withTarget h lim a b w s i b.mf.library [] none rest code
          | none =>
            simp only [NoticeThen]
            exact runs_withTarget h lim a b w s i b.mf.library [] none evs code
        · have hf : FvdepCore.Workflow.Upgrade.listed i b.entry.decl.module w = false := by
            cases hb : FvdepCore.Workflow.Upgrade.listed i b.entry.decl.module w
            · rfl
            · exact absurd ((listed_iff _ _ _).mp hb) hl
          simp only [hf, eq_false hl, Bool.false_eq_true, ↓reduceIte]
          cases hn : s.notice with
          | some l =>
            simp only [NoticeThen]
            rw [runs_then (Plan.fits_err _)]
            simp only [lines_eq]
            exact
              exists_congr fun rest =>
                and_congr_right fun _ => runs_refreshed h lim a b s i rest code
          | none =>
            simp only [NoticeThen]
            exact runs_refreshed h lim a b s i evs code

/-- W1, then Q5. -/
theorem runs_onDest (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Upgrade.Args)
    (b : Base) (d : Except String FvdepCore.Admit.Dest) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Upgrade.onDest h lim a b d) evs (some code) ↔
      DestS (runTails a.json) h lim a b d evs code := by
  cases d with
  | error why =>
    simp only [FvdepCore.Workflow.Upgrade.onDest, DestS]
    exact runs_stopped a.json _ evs code
  | ok dd =>
    simp only [FvdepCore.Workflow.Upgrade.onDest, DestS]
    cases FvdepCore.Admit.Plan.overlap dd with
    | some x => exact runs_stopped a.json _ evs code
    | none =>
      simp only
      rw [runs_fit (fits_snapshot _ _)]
      exact
        exists_congr fun sr =>
          exists_congr fun rest => and_congr_right fun _ => runs_pinned h lim a b sr rest code

/-- Q3 on: the manifest's text, Lake's parse, `validate`, the id's entry, Q4, W1, Q5 …. -/
theorem runs_onManifest (h : ByteArray → String) (lim : Limits)
    (a : FvdepCore.Workflow.Upgrade.Args) (dir : String) (o : FileObs) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Upgrade.onManifest h lim a dir (.file o)) evs (some code) ↔
      ManifestS (runTails a.json) h lim a dir o evs code := by
  simp only [FvdepCore.Workflow.Upgrade.onManifest, ManifestS]
  rw [manifestText_eq]
  cases manifestTextS dir o with
  | error st => exact runs_stopped a.json st evs code
  | ok text =>
    simp only
    rw [runs_fit (fits_parse _)]
    refine exists_congr fun pr => exists_congr fun rest => and_congr_right fun _ => ?_
    simp only [FvdepCore.Workflow.Upgrade.onParse]
    rw [manifestOf_eq]
    cases manifestOfS dir pr with
    | error st => exact runs_stopped a.json st rest code
    | ok mf =>
      simp only
      cases mf.modules.find? fun e => decide (e.decl.module = a.id) with
      | none => exact runs_stopped a.json _ rest code
      | some e =>
        simp only
        rw [runs_fit (fits_file _ _ _)]
        refine exists_congr fun lo => exists_congr fun rest2 => and_congr_right fun _ => ?_
        simp only [FvdepCore.Workflow.Upgrade.onLock]
        rw [lockOf_eq]
        cases lockOfS dir lo with
        | error st => exact runs_stopped a.json st rest2 code
        | ok lock =>
          exact
            runs_ask _ Workflow.Response.dest? Workflow.Response.dest (fit_dest dir) (fun _ => rfl)
              _ _ rest2 code _ fun d rest3 => runs_onDest h lim a ⟨dir, mf, lock, e⟩ d rest3 code

theorem fit_guard (d : String) (r : Workflow.Response) :
    Workflow.Fits (.guard d) r ↔ ∃ x, r = .guard x := by cases r <;> simp [Workflow.Fits]

/-- U11 U1 `upgradeOrder`: a completed run of `fvdep upgrade` = exactly a run written apart
(`UpgradeRun`). -/
theorem upgrade_exact (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Upgrade.Args)
    (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Upgrade.plan h lim a) evs (some code) ↔
      UpgradeRun h lim a evs code := by
  unfold FvdepCore.Workflow.Upgrade.plan UpgradeRun UpgradeRunWith
  rw [runs_fit (fits_project _)]
  refine exists_congr fun seen => exists_congr fun rest => and_congr_right fun _ => ?_
  simp only
  rw [projectDir_eq]
  cases projectS (selectProject seen) with
  | error st => exact runs_stopped a.json st rest code
  | ok dir =>
    simp only
    refine
      runs_ask _ Workflow.Response.guard? Workflow.Response.guard (fit_guard dir) (fun _ => rfl) _ _
        rest code _ fun g rest2 => ?_
    rw [FvdepAudit.Workflow.Lock.Proof.guardStop_eq]
    cases FvdepAudit.Workflow.Lock.Spec.guardStopS dir g with
    | some st => exact runs_stopped a.json st rest2 code
    | none =>
      simp only
      rw [runs_fit (fits_file _ _ _)]
      exact
        exists_congr fun o =>
          exists_congr fun rest3 =>
            and_congr_right fun _ => runs_onManifest h lim a dir o rest3 code

/-- U11 U1 `upgradePrefix`: an interrupted run of `fvdep upgrade` = a prefix of a complete one. -/
theorem upgrade_prefix (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Upgrade.Args)
    (evs : Evs) (hr : Plan.Runs (FvdepCore.Workflow.Upgrade.plan h lim a) evs none) :
    ∃ rest code, UpgradeRun h lim a (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := FvdepAudit.Index.Command.Proof.runs_extends hr
  exact ⟨rest, code, (upgrade_exact h lim a _ code).mp hc⟩

end FvdepAudit.Workflow.Upgrade.Proof

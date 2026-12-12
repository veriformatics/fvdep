import FvdepAudit.Workflow.Fetch.Proof.Run
import FvdepAudit.Workflow.Init.Proof.Run
import FvdepAudit.Workflow.Outdated.Spec

/-! The outdated plan's run claims (contract `docs/contracts/U11-updates.md` O1–O5): a complete
run = `OutdatedRun`, an interrupted run = a prefix of one. One lemma per stage, bottom-up; the
refresh = F4's `refreshExact`. -/

namespace FvdepAudit.Workflow.Outdated.Proof

open FvdepCore FvdepCore.Status FvdepCore.Workflow FvdepCore.Lifecycle
open FvdepAudit.Workflow.Check.Spec (Evs Asked)
open FvdepAudit.Workflow.Outdated.Spec
open FvdepCore.Workflow.Fetch (Refreshed)
open FvdepAudit.Workflow.Check.Proof (runs_ask lines_eq fits_file fits_project fits_parse
  fits_snapshot fit_dest projectDir_eq manifestText_eq manifestOf_eq snapStop_eq irregular_eq
  infra_eq)
open FvdepAudit.Index.Command.Proof (runs_fit runs_then runs_last runs_stop)

/-- O5: a stop — its line, exit 2; `--json`: then its envelope. -/
theorem runs_stopped (json : Bool) (rec : Option Record) (why : Option String) (st : Stop)
    (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Outdated.stopped json rec why st) evs (some code) ↔
      StoppedS json rec why st evs code := by
  unfold FvdepCore.Workflow.Outdated.stopped StoppedS
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runs_stop _ (List.cons_ne_nil _ _)]
    exact and_comm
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

/-- O3 + O4 + O5: the rows' lines or envelope after the pin's metadata. -/
theorem runs_finish (json : Bool) (mf : Manifest.ManifestFile) (rec : Option Record)
    (why : Option String) (pf : Feed) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Outdated.finish json mf rec why pf) evs (some code) ↔
      FinishS json mf rec why pf evs code := by
  unfold FvdepCore.Workflow.Outdated.finish FinishS
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [runs_last (Plan.fits_out _)]
    cases rec <;> exact Iff.rfl
  | true =>
    simp only [↓reduceIte]
    rw [runs_last (Plan.fits_outBytes _)]
    cases rec <;> exact Iff.rfl

theorem pinFeed_eq (s : FvdepCore.Oracle.Snap) (o : FvdepCore.Project.FileObs) :
    FvdepCore.Workflow.Outdated.pinFeed s o = pinFeedS s o := by
  cases o with
  | bytes b =>
    simp only [FvdepCore.Workflow.Outdated.pinFeed, pinFeedS]
    cases decodeLifecycle b <;> rfl
  | absent =>
    simp only [FvdepCore.Workflow.Outdated.pinFeed, pinFeedS]
    cases FvdepCore.Index.decodeIndex s.index <;> rfl
  | nonregular k =>
    simp only [FvdepCore.Workflow.Outdated.pinFeed, pinFeedS, irregular_eq, infra_eq]
  | tooLarge => rfl
  | fault r => rfl

/-- O1 after the refresh: the pin's tree, its `lifecycle-v1.json`, then the rows. -/
theorem runs_pinRead (lim : FvdepCore.Library.Limits) (json : Bool) (mf : Manifest.ManifestFile)
    (rec : Option Record) (why : Option String) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Outdated.pinRead lim json mf rec why) evs (some code) ↔
      PinS lim json mf rec why evs code := by
  unfold FvdepCore.Workflow.Outdated.pinRead PinS
  rw [runs_fit (fits_snapshot _ _)]
  refine exists_congr fun sr => exists_congr fun rest => and_congr_right fun _ => ?_
  cases sr with
  | ok s =>
    simp only
    rw [runs_fit (fits_file _ _ _)]
    refine exists_congr fun o => exists_congr fun rest2 => and_congr_right fun _ => ?_
    simp only
    rw [pinFeed_eq]
    cases pinFeedS s o with
    | ok pf => exact runs_finish json mf rec why pf rest2 code
    | error st => exact runs_stopped json rec why st rest2 code
  | error r =>
    simp only
    rw [snapStop_eq]
    exact runs_stopped json rec why _ rest code

/-- O1 + O5 after `refresh`. -/
theorem runs_afterRefresh (lim : FvdepCore.Library.Limits) (json : Bool)
    (mf : Manifest.ManifestFile) (res : Refreshed) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Outdated.afterRefresh lim json mf res) evs (some code) ↔
      AfterS lim json mf res evs code := by
  cases res with
  | ok r => exact runs_pinRead lim json mf (some r) none evs code
  | failed why prev =>
    simp only [FvdepCore.Workflow.Outdated.afterRefresh, AfterS]
    rw [runs_then (Plan.fits_err _)]
    simp only [lines_eq]
    exact
      exists_congr fun rest =>
        and_congr_right fun _ => runs_pinRead lim json mf prev (some why) rest code
  | stop st => exact runs_stopped json none none st evs code

/-- U8 I1's narrowed W1, then the refresh + the rest. -/
theorem runs_onDest (lim : FvdepCore.Workflow.Check.Limits) (a : FvdepCore.Workflow.Outdated.Args)
    (mf : Manifest.ManifestFile) (d : Except String FvdepCore.Admit.Dest) (evs : Evs)
    (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Outdated.onDest lim a mf d) evs (some code) ↔
      DestS lim a mf d evs code := by
  cases d with
  | error why => exact runs_stopped a.json none none _ evs code
  | ok dd =>
    simp only [FvdepCore.Workflow.Outdated.onDest, DestS]
    rw [FvdepAudit.Workflow.Init.Proof.cache_eq]
    cases FvdepAudit.Workflow.Init.Spec.cacheS dd with
    | some st => exact runs_stopped a.json none none st evs code
    | none =>
      simp only
      rw [Plan.runs_bind_some]
      exact
        exists_congr fun evs₁ =>
          exists_congr fun evs₂ =>
            exists_congr fun res =>
              and_congr_right fun _ =>
                and_congr (FvdepAudit.Workflow.Fetch.Proof.refresh_exact _ _ _)
                  (runs_afterRefresh _ _ _ res evs₂ code)

/-- U11 O1 `outdatedOrder`: a completed run of `fvdep outdated` = exactly `OutdatedRun` — Q1's
project, Q3's manifest, the cache's place, F2's refresh, the pin's metadata, the rows, O5's
stops. -/
theorem outdated_exact (lim : FvdepCore.Workflow.Check.Limits)
    (a : FvdepCore.Workflow.Outdated.Args) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Outdated.plan lim a) evs (some code) ↔
      OutdatedRun lim a evs code := by
  unfold FvdepCore.Workflow.Outdated.plan OutdatedRun
  rw [runs_fit (fits_project _)]
  refine exists_congr fun seen => exists_congr fun rest => and_congr_right fun _ => ?_
  simp only [FvdepCore.Workflow.Outdated.onProject]
  rw [projectDir_eq]
  cases FvdepAudit.Workflow.Check.Spec.projectS (FvdepCore.Project.selectProject seen) with
  | error st => exact runs_stopped a.json none none st rest code
  | ok dir =>
    simp only
    rw [runs_fit (fits_file _ _ _)]
    refine exists_congr fun o => exists_congr fun rest2 => and_congr_right fun _ => ?_
    simp only [FvdepCore.Workflow.Outdated.onManifest]
    rw [manifestText_eq]
    cases FvdepAudit.Workflow.Check.Spec.manifestTextS dir o with
    | error st => exact runs_stopped a.json none none st rest2 code
    | ok text =>
      simp only
      rw [runs_fit (fits_parse _)]
      refine exists_congr fun pr => exists_congr fun rest3 => and_congr_right fun _ => ?_
      simp only [FvdepCore.Workflow.Outdated.onParse]
      rw [manifestOf_eq]
      cases FvdepAudit.Workflow.Check.Spec.manifestOfS dir pr with
      | error st => exact runs_stopped a.json none none st rest3 code
      | ok mf =>
        exact
          runs_ask _ Workflow.Response.dest? Workflow.Response.dest (fit_dest dir) (fun _ => rfl) _
            _ rest3 code _ fun d rest4 => runs_onDest lim a mf d rest4 code

/-- U11 O1 `outdatedPrefix`: an interrupted run of `fvdep outdated` = a prefix of a complete
one. -/
theorem outdated_prefix (lim : FvdepCore.Workflow.Check.Limits)
    (a : FvdepCore.Workflow.Outdated.Args) (evs : Evs)
    (hr : Plan.Runs (FvdepCore.Workflow.Outdated.plan lim a) evs none) :
    ∃ rest code, OutdatedRun lim a (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := FvdepAudit.Index.Command.Proof.runs_extends hr
  exact ⟨rest, code, (outdated_exact lim a _ code).mp hc⟩

end FvdepAudit.Workflow.Outdated.Proof

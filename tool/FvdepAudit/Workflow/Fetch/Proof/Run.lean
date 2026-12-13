import FvdepAudit.Workflow.Check.Proof.Preflight
import FvdepAudit.Workflow.Fetch.Spec

/-! The fetch plan's run claims (contract `docs/contracts/U11-updates.md` F2–F4 + L5): a complete
run of `refresh` = `RefreshRun`, of `fvdep fetch` = `FetchRun`, an interrupted run = a prefix of
one. One lemma per stage, bottom-up. -/

namespace FvdepAudit.Workflow.Fetch.Proof

open FvdepCore FvdepCore.Status FvdepCore.Workflow FvdepCore.Lifecycle
open FvdepAudit.Workflow.Check.Spec (Evs Asked)
open FvdepAudit.Workflow.Fetch.Spec
open FvdepCore.Workflow.Fetch (Refreshed failedLine)
open FvdepAudit.Workflow.Check.Proof (runs_ask fits_workflow fit_clock fit_store fits_file)
open FvdepAudit.Index.Command.Proof (runs_fit runs_stop runs_say)

/-! Each new kind's answers. -/

theorem fit_storeLock (d : String) (s : Nat) (r : Workflow.Response) :
    Workflow.Fits (.storeLock d s) r ↔ ∃ x, r = .storeLock x := by cases r <;> simp [Workflow.Fits]

theorem fit_storeUnlock (d : String) (r : Workflow.Response) :
    Workflow.Fits (.storeUnlock d) r ↔ ∃ x, r = .written x := by cases r <;> simp [Workflow.Fits]

theorem fit_feed (s : String) (l : FvdepCore.Library.Limits) (r : Workflow.Response) :
    Workflow.Fits (.feed s l) r ↔ ∃ x, r = .feed x := by cases r <;> simp [Workflow.Fits]

theorem fit_recordPut (d : String) (b : ByteArray) (r : Workflow.Response) :
    Workflow.Fits (.recordPut d b) r ↔ ∃ x, r = .written x := by cases r <;> simp [Workflow.Fits]

/-! The stages. -/

theorem runs_release (id : StoreId) (x : Refreshed) (evs : Evs) (res : Refreshed) :
    Plan.Runs (FvdepCore.Workflow.Fetch.release id x) evs (some res) ↔
      Unlocked id.dir evs res x := by
  unfold FvdepCore.Workflow.Fetch.release Unlocked
  rw [Plan.runs_step_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨resp, rest, rfl, hf, hr⟩)
    · cases h
    · obtain ⟨w, rfl, hw⟩ := (fits_workflow _ resp).mp hf
      obtain ⟨u, rfl⟩ := (fit_storeUnlock _ w).mp hw
      obtain ⟨rfl, h⟩ := (Plan.runs_pure_iff _ rest _).mp hr
      exact ⟨u, rfl, Option.some.inj h⟩
  · rintro ⟨u, rfl, rfl⟩
    exact
      .inr
        ⟨.workflow (.written u), [], rfl,
          (fits_workflow _ _).mpr ⟨_, rfl, (fit_storeUnlock _ _).mpr ⟨u, rfl⟩⟩, .done _⟩

theorem runs_onClock (id : StoreId) (prev : Option Record) (doc : Feed) (c : Ids.Commit)
    (t : String) (evs : Evs) (res : Refreshed) :
    Plan.Runs (FvdepCore.Workflow.Fetch.onClock id prev doc c t) evs (some res) ↔
      ClockRun id prev doc c t evs res := by
  unfold FvdepCore.Workflow.Fetch.onClock ClockRun
  by_cases hu : FvdepCore.Doc.isUtc t = true
  case neg =>
    have hf : FvdepCore.Doc.isUtc t = false := by simpa using hu
    have hU : ¬FvdepAudit.Doc.Spec.UtcText t := fun h =>
      hu ((FvdepAudit.Doc.Proof.isUtc_iff t).mpr h)
    simp only [hf, Bool.not_false, ↓reduceIte, hU, not_false_eq_true, true_and, false_and, or_false]
    exact runs_release id _ evs res
  have hU : FvdepAudit.Doc.Spec.UtcText t := (FvdepAudit.Doc.Proof.isUtc_iff t).mp hu
  simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hU, not_true_eq_false, false_and,
    true_and, false_or]
  cases transition id.key prev doc c t with
  | overCap => exact runs_release id _ evs res
  | refused e => exact runs_release id _ evs res
  | write r
    b =>
    refine
      runs_ask _ Workflow.Response.written? Workflow.Response.written (fit_recordPut id.dir b)
        (fun _ => rfl) _ _ evs res _ fun w rest => ?_
    cases w with
    | ok u =>
      cases u
      exact runs_release id _ rest res
    | error why => exact runs_release id _ rest res

theorem runs_onFeed (id : StoreId) (prev : Option Record) (x : Except String (String × ByteArray))
    (evs : Evs) (res : Refreshed) :
    Plan.Runs (FvdepCore.Workflow.Fetch.onFeed id prev x) evs (some res) ↔
      FedRun id prev x evs res := by
  unfold FedRun
  cases x with
  | error why => exact runs_release id _ evs res
  | ok p =>
    obtain ⟨commit, b⟩ := p
    simp only [FvdepCore.Workflow.Fetch.onFeed]
    cases Ids.Commit.parse commit with
    | none => exact runs_release id _ evs res
    | some c =>
      simp only
      cases decodeLifecycle b with
      | error e => exact runs_release id _ evs res
      | ok doc =>
        exact
          runs_ask _ Workflow.Response.clock? Workflow.Response.clock fit_clock (fun _ => rfl) _ _
            evs res _ fun t rest => runs_onClock id prev doc c t rest res

theorem runs_feedStep (id : StoreId) (lim : FvdepCore.Library.Limits) (prev : Option Record)
    (evs : Evs) (res : Refreshed) :
    Plan.Runs (FvdepCore.Workflow.Fetch.feedStep id lim prev) evs (some res) ↔
      FeedRun id lim prev evs res := by
  unfold FvdepCore.Workflow.Fetch.feedStep FeedRun
  exact
    runs_ask _ Workflow.Response.feed? Workflow.Response.feed (fit_feed id.source lim)
      (fun _ => rfl) _ _ evs res _ fun x rest => runs_onFeed id prev x rest res

theorem runs_onRecord (id : StoreId) (lim : FvdepCore.Library.Limits)
    (o : FvdepCore.Project.FileObs) (evs : Evs) (res : Refreshed) :
    Plan.Runs (FvdepCore.Workflow.Fetch.onRecord id lim (.file o)) evs (some res) ↔
      RecordRun id lim o evs res := by
  unfold RecordRun
  simp only [FvdepCore.Workflow.Fetch.onRecord]
  cases readRecord id.key o with
  | damaged why => exact runs_release id _ evs res
  | absent => exact runs_feedStep id lim none evs res
  | valid r => exact runs_feedStep id lim (some r) evs res

theorem runs_onStore (lim : FvdepCore.Library.Limits) (x : Except String StoreId) (evs : Evs)
    (res : Refreshed) :
    Plan.Runs (FvdepCore.Workflow.Fetch.onStore lim x) evs (some res) ↔ StoreRun lim x evs res := by
  unfold StoreRun
  cases x with
  | error
    why =>
    simp only [FvdepCore.Workflow.Fetch.onStore, Plan.runs_pure_iff, Option.some.injEq]
    exact Iff.rfl
  | ok id =>
    simp only [FvdepCore.Workflow.Fetch.onStore]
    refine
      runs_ask _ Workflow.Response.storeLock? Workflow.Response.storeLock
        (fit_storeLock id.dir lim.lockSeconds) (fun _ => rfl) _ _ evs res _ fun l rest => ?_
    unfold LockRun
    cases l with
    | held =>
      simp only
      rw [runs_fit (fits_file _ _ _)]
      exact
        exists_congr fun o =>
          exists_congr fun rest3 => and_congr_right fun _ => runs_onRecord id lim o rest3 res
    | stayedLocked =>
      simp only [Plan.runs_pure_iff, Option.some.injEq]
      exact Iff.rfl
    | fault why =>
      simp only [Plan.runs_pure_iff, Option.some.injEq]
      exact Iff.rfl

/-- U11 F4 `refreshExact`: a completed run of `refresh` = exactly `RefreshRun` — the acquired
commit + blob, the clock's answer + the prior record bound to L4's outcome, or to F3's failure. -/
theorem refresh_exact (lim : FvdepCore.Library.Limits) (evs : Evs) (res : Refreshed) :
    Plan.Runs (FvdepCore.Workflow.Fetch.refresh lim) evs (some res) ↔ RefreshRun lim evs res := by
  unfold FvdepCore.Workflow.Fetch.refresh RefreshRun
  exact
    runs_ask _ Workflow.Response.store? Workflow.Response.store fit_store (fun _ => rfl) _ _ evs res
      _ fun x rest => runs_onStore lim x rest res

/-- U11 F4 `fetchOrder`: a completed run of `fvdep fetch` = exactly `FetchRun`. -/
theorem fetch_exact (lim : FvdepCore.Workflow.Check.Limits) (evs : Evs) (code : UInt32) :
    Plan.Runs (FvdepCore.Workflow.Fetch.plan lim) evs (some code) ↔ FetchRun lim evs code := by
  unfold FvdepCore.Workflow.Fetch.plan FetchRun
  rw [Plan.runs_bind_some]
  refine
    exists_congr fun evs₁ =>
      exists_congr fun evs₂ =>
        exists_congr fun res => and_congr_right fun _ => and_congr (refresh_exact _ _ _) ?_
  cases res with
  | ok r => exact runs_say _ 0 evs₂ code
  | failed why prev => exact runs_stop [failedLine why prev] (List.cons_ne_nil _ _) evs₂ code
  | stop st => exact runs_stop [st.line] (List.cons_ne_nil _ _) evs₂ code

/-- U11 F4 `fetchPrefix`: an interrupted run of `fvdep fetch` = a prefix of a complete one. -/
theorem fetch_prefix (lim : FvdepCore.Workflow.Check.Limits) (evs : Evs)
    (hr : Plan.Runs (FvdepCore.Workflow.Fetch.plan lim) evs none) :
    ∃ rest code, FetchRun lim (evs ++ rest) code := by
  obtain ⟨rest, code, hc⟩ := FvdepAudit.Index.Command.Proof.runs_extends hr
  exact ⟨rest, code, (fetch_exact lim _ code).mp hc⟩

/-- U11 F2 + F3 (U11 close) `fetchTextsExact`: `fetch`'s failure + success lines written apart. -/
theorem fetch_texts :
    (∀ (why : String),
        FvdepCore.Workflow.Fetch.failedLine why none =
          "Fetch failed: " ++ why ++ ". Last successful fetch: " ++ "never" ++ ".") ∧
      (∀ (why : String) (r : FvdepCore.Lifecycle.Record),
        FvdepCore.Workflow.Fetch.failedLine why (some r) =
          "Fetch failed: " ++ why ++ ". Last successful fetch: " ++ r.fetched ++ ".") ∧
      ∀ (r : FvdepCore.Lifecycle.Record),
        FvdepCore.Workflow.Fetch.fetchedLine r =
          "Fetched library status at " ++ toString r.commit ++ " (" ++ r.fetched ++ ")" :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

end FvdepAudit.Workflow.Fetch.Proof

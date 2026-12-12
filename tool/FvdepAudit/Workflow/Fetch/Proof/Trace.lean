import FvdepAudit.Index.Command.Proof.Basic
import FvdepAudit.Workflow.Fetch.Proof.Run

/-! The trace claims over `fvdep fetch`'s plan (contract `docs/contracts/U11-updates.md` F4,
interface §1): every effect of every run is one `FetchAllowed` names (the store, its lock + its
release, the feed, the record's read + replace, the clock, an output), every text write = escaped
lines. Each from the run written apart (`fetch_exact`, `fetch_prefix`). -/

namespace FvdepAudit.Workflow.Fetch.Proof

open FvdepCore FvdepCore.Status FvdepCore.Workflow FvdepCore.Lifecycle
open FvdepAudit.Workflow.Fetch.Spec
open FvdepCore.Workflow.Fetch (Refreshed)
open FvdepAudit.Workflow.Check.Spec (Evs)
open FvdepAudit.Index.Command.Spec (Out)

/-- An event fit for a `fetch` run: its effect allowed (F4), a text write = escaped lines. -/
def FEv (x : FvdepCore.Eff × FvdepCore.Response) : Prop :=
  FetchAllowed x.1 ∧ ∀ s, x.1 = .out s ∨ x.1 = .err s → ∃ ms, s = FvdepCore.Index.Command.lines ms

theorem fev_err (ms : List String) (r : FvdepCore.Response) : FEv (.err (Out ms), r) := by
  refine ⟨by simp [FetchAllowed], fun s hs => ?_⟩
  rcases hs with hs | hs
  · cases hs
  · cases hs
    exact ⟨ms, rfl⟩

theorem fev_out (ms : List String) (r : FvdepCore.Response) : FEv (.out (Out ms), r) := by
  refine ⟨by simp [FetchAllowed], fun s hs => ?_⟩
  rcases hs with hs | hs
  · cases hs
    exact ⟨ms, rfl⟩
  · cases hs

theorem fev_quiet {e : FvdepCore.Eff} (r : FvdepCore.Response) (ha : FetchAllowed e)
    (ho : ∀ s, e ≠ .out s) (he : ∀ s, e ≠ .err s) : FEv (e, r) := by
  refine ⟨ha, fun s hs => ?_⟩
  rcases hs with hs | hs
  · exact absurd hs (ho s)
  · exact absurd hs (he s)

theorem unlocked_ev {dir : String} {evs : Evs} {res v : Refreshed} (h : Unlocked dir evs res v) :
    ∀ x ∈ evs, FEv x := by
  obtain ⟨u, rfl, -⟩ := h
  intro x hx
  rw [List.mem_singleton] at hx
  subst hx
  exact fev_quiet _ (by simp [FetchAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)

theorem clockRun_ev {id : StoreId} {prev : Option Record} {doc : Feed} {c : Ids.Commit} {t : String}
    {evs : Evs} {res : Refreshed} (h : ClockRun id prev doc c t evs res) : ∀ x ∈ evs, FEv x := by
  unfold ClockRun at h
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact unlocked_ev h
  · split at h
    · exact unlocked_ev h
    · exact unlocked_ev h
    · obtain ⟨w, rest, rfl, h⟩ := h
      intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact fev_quiet _ (by simp [FetchAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
      · split at h
        · exact unlocked_ev h x hx
        · exact unlocked_ev h x hx

theorem fedRun_ev {id : StoreId} {prev : Option Record} {x : Except String (String × ByteArray)}
    {evs : Evs} {res : Refreshed} (h : FedRun id prev x evs res) : ∀ y ∈ evs, FEv y := by
  unfold FedRun at h
  split at h
  · exact unlocked_ev h
  · split at h
    · exact unlocked_ev h
    · split at h
      · exact unlocked_ev h
      · obtain ⟨t, rest, rfl, h⟩ := h
        intro y hy
        rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact fev_quiet _ (by simp [FetchAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
        · exact clockRun_ev h y hy

theorem feedRun_ev {id : StoreId} {lim : FvdepCore.Library.Limits} {prev : Option Record}
    {evs : Evs} {res : Refreshed} (h : FeedRun id lim prev evs res) : ∀ y ∈ evs, FEv y := by
  obtain ⟨x, rest, rfl, h⟩ := h
  intro y hy
  rw [List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact fev_quiet _ (by simp [FetchAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
  · exact fedRun_ev h y hy

theorem recordRun_ev {id : StoreId} {lim : FvdepCore.Library.Limits} {o : FvdepCore.Project.FileObs}
    {evs : Evs} {res : Refreshed} (h : RecordRun id lim o evs res) : ∀ y ∈ evs, FEv y := by
  unfold RecordRun at h
  split at h
  · exact unlocked_ev h
  · exact feedRun_ev h
  · exact feedRun_ev h

theorem lockRun_ev {id : StoreId} {lim : FvdepCore.Library.Limits} {l : LockObs} {evs : Evs}
    {res : Refreshed} (h : LockRun id lim l evs res) : ∀ y ∈ evs, FEv y := by
  unfold LockRun at h
  split at h
  · obtain ⟨o, rest, rfl, h⟩ := h
    intro y hy
    rw [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact fev_quiet _ (by simp [FetchAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
    · exact recordRun_ev h y hy
  · obtain ⟨rfl, -⟩ := h
    intro y hy
    cases hy
  · obtain ⟨rfl, -⟩ := h
    intro y hy
    cases hy

theorem storeRun_ev {lim : FvdepCore.Library.Limits} {x : Except String StoreId} {evs : Evs}
    {res : Refreshed} (h : StoreRun lim x evs res) : ∀ y ∈ evs, FEv y := by
  unfold StoreRun at h
  split at h
  · obtain ⟨rfl, -⟩ := h
    intro y hy
    cases hy
  · obtain ⟨l, rest, rfl, h⟩ := h
    intro y hy
    rw [List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact fev_quiet _ (by simp [FetchAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
    · exact lockRun_ev h y hy

theorem refreshRun_ev {lim : FvdepCore.Library.Limits} {evs : Evs} {res : Refreshed}
    (h : RefreshRun lim evs res) : ∀ y ∈ evs, FEv y := by
  obtain ⟨x, rest, rfl, h⟩ := h
  intro y hy
  rw [List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact fev_quiet _ (by simp [FetchAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
  · exact storeRun_ev h y hy

theorem fetchRun_ev {lim : FvdepCore.Workflow.Check.Limits} {evs : Evs} {code : UInt32}
    (h : FetchRun lim evs code) : ∀ y ∈ evs, FEv y := by
  obtain ⟨evs₁, evs₂, res, rfl, h1, h2⟩ := h
  intro y hy
  rw [List.mem_append] at hy
  rcases hy with hy | hy
  · exact refreshRun_ev h1 y hy
  · cases res with
    | ok r =>
      obtain ⟨rfl, -⟩ := h2
      rw [List.mem_singleton] at hy
      subst hy
      exact fev_out _ _
    | failed why prev =>
      obtain ⟨rfl, -⟩ := h2
      rw [List.mem_singleton] at hy
      subst hy
      exact fev_err _ _
    | stop st =>
      obtain ⟨rfl, -⟩ := h2
      rw [List.mem_singleton] at hy
      subst hy
      exact fev_err _ _

theorem fetch_covered (lim : FvdepCore.Workflow.Check.Limits) (evs : Evs) (r : Option UInt32)
    (hr : Plan.Runs (FvdepCore.Workflow.Fetch.plan lim) evs r) :
    ∃ rest code, FetchRun lim (evs ++ rest) code := by
  cases r with
  | none => exact fetch_prefix lim evs hr
  | some code => exact ⟨[], code, by simpa using (fetch_exact lim evs code).mp hr⟩

/-- U11 F4 `fetchAllowed`: every effect of every run of `fvdep fetch`, completed or interrupted,
is one `FetchAllowed` names. -/
theorem fetch_allowed (lim : FvdepCore.Workflow.Check.Limits) (evs : Evs) (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Fetch.plan lim) evs r → ∀ x ∈ evs, FetchAllowed x.1 := by
  intro hr x hx
  obtain ⟨rest, code, hl⟩ := fetch_covered lim evs r hr
  exact (fetchRun_ev hl x (List.mem_append_left _ hx)).1

/-- Interface §1's line rule for `fvdep fetch`: every text write of every run (`out` + `err`) =
lines, each ending in LF, with no Unicode `Cc` character inside a line. -/
theorem fetch_lines (lim : FvdepCore.Workflow.Check.Limits) (evs : Evs) (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Fetch.plan lim) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  obtain ⟨rest, code, hl⟩ := fetch_covered lim evs r hr
  obtain ⟨ms, rfl⟩ := (fetchRun_ev hl x (List.mem_append_left _ hx)).2 s hs
  refine ⟨ms.map FvdepCore.Doc.escapeControls, ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · intro l hl' c hc
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hl'
    exact
      FvdepAudit.Index.Command.Proof.isControl_false.mp
        (FvdepAudit.Index.Command.Proof.escapeControls_clean m c hc)

end FvdepAudit.Workflow.Fetch.Proof

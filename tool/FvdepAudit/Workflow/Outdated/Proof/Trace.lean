import FvdepAudit.Workflow.Fetch.Proof.Trace
import FvdepAudit.Workflow.Outdated.Proof.Run

/-! The trace claims over `fvdep outdated`'s plan (contract `docs/contracts/U11-updates.md` O6,
interface §1): every effect of every run is one `OutdatedAllowed` names (`fetch`'s, the project +
its manifest + Lake's parse, the cache's place, the pin's tree + its `lifecycle-v1.json`, the
envelope: no writer lock, project write, capture, step or build), every text write = escaped lines.
Each from the run written apart (`outdated_exact`, `outdated_prefix`). -/

namespace FvdepAudit.Workflow.Outdated.Proof

open FvdepCore FvdepCore.Status FvdepCore.Workflow FvdepCore.Lifecycle
open FvdepAudit.Workflow.Outdated.Spec
open FvdepCore.Workflow.Fetch (Refreshed)
open FvdepAudit.Workflow.Check.Spec (Evs)
open FvdepAudit.Index.Command.Spec (Out)

/-- An event fit for an `outdated` run: its effect allowed (O6), a text write = escaped lines. -/
def OEv (x : FvdepCore.Eff × FvdepCore.Response) : Prop :=
  OutdatedAllowed x.1 ∧
    ∀ s, x.1 = .out s ∨ x.1 = .err s → ∃ ms, s = FvdepCore.Index.Command.lines ms

theorem oev_of_fev {x : FvdepCore.Eff × FvdepCore.Response}
    (h : FvdepAudit.Workflow.Fetch.Proof.FEv x) : OEv x := ⟨.inl h.1, h.2⟩

theorem oev_err (ms : List String) (r : FvdepCore.Response) : OEv (.err (Out ms), r) :=
  oev_of_fev (FvdepAudit.Workflow.Fetch.Proof.fev_err ms r)

theorem oev_out (ms : List String) (r : FvdepCore.Response) : OEv (.out (Out ms), r) :=
  oev_of_fev (FvdepAudit.Workflow.Fetch.Proof.fev_out ms r)

theorem oev_quiet {e : FvdepCore.Eff} (r : FvdepCore.Response) (ha : OutdatedAllowed e)
    (ho : ∀ s, e ≠ .out s) (he : ∀ s, e ≠ .err s) : OEv (e, r) := by
  refine ⟨ha, fun s hs => ?_⟩
  rcases hs with hs | hs
  · exact absurd hs (ho s)
  · exact absurd hs (he s)

theorem stopped_ev {json : Bool} {rec : Option Record} {why : Option String} {st : Stop} {evs : Evs}
    {code : UInt32} (h : StoppedS json rec why st evs code) : ∀ x ∈ evs, OEv x := by
  obtain ⟨-, h⟩ := h
  intro x hx
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    subst h
    rw [List.mem_singleton] at hx
    subst hx
    exact oev_err _ _
  | true =>
    simp only [↓reduceIte] at h
    subst h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact oev_err _ _
    · exact oev_quiet _ (by simp [OutdatedAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)

theorem finish_ev {json : Bool} {mf : Manifest.ManifestFile} {rec : Option Record}
    {why : Option String} {pf : Feed} {evs : Evs} {code : UInt32}
    (h : FinishS json mf rec why pf evs code) : ∀ x ∈ evs, OEv x := by
  intro x hx
  unfold FinishS at h
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, -⟩ := h
    rw [List.mem_singleton] at hx
    subst hx
    exact oev_out _ _
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨rfl, -⟩ := h
    rw [List.mem_singleton] at hx
    subst hx
    exact oev_quiet _ (by simp [OutdatedAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)

theorem pin_ev {lim : FvdepCore.Library.Limits} {json : Bool} {mf : Manifest.ManifestFile}
    {rec : Option Record} {why : Option String} {evs : Evs} {code : UInt32}
    (h : PinS lim json mf rec why evs code) : ∀ x ∈ evs, OEv x := by
  obtain ⟨sr, rest, rfl, h⟩ := h
  intro x hx
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact oev_quiet _ (by simp [OutdatedAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
  cases sr with
  | ok s =>
    obtain ⟨o, rest2, rfl, h⟩ := h
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact oev_quiet _ (by simp [OutdatedAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
    split at h
    · exact finish_ev h x hx
    · exact stopped_ev h x hx
  | error r => exact stopped_ev h x hx

theorem after_ev {lim : FvdepCore.Library.Limits} {json : Bool} {mf : Manifest.ManifestFile}
    {res : Refreshed} {evs : Evs} {code : UInt32} (h : AfterS lim json mf res evs code) :
    ∀ x ∈ evs, OEv x := by
  cases res with
  | ok r => exact pin_ev h
  | failed why prev =>
    obtain ⟨rest, rfl, h⟩ := h
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact oev_err _ _
    · exact pin_ev h x hx
  | stop st => exact stopped_ev h

theorem dest_ev {lim : FvdepCore.Workflow.Check.Limits} {a : FvdepCore.Workflow.Outdated.Args}
    {mf : Manifest.ManifestFile} {d : Except String FvdepCore.Admit.Dest} {evs : Evs}
    {code : UInt32} (h : DestS lim a mf d evs code) : ∀ x ∈ evs, OEv x := by
  cases d with
  | error why => exact stopped_ev h
  | ok dd =>
    simp only [DestS] at h
    split at h
    · exact stopped_ev h
    · obtain ⟨evs₁, evs₂, res, rfl, h1, h2⟩ := h
      intro x hx
      rw [List.mem_append] at hx
      rcases hx with hx | hx
      · exact oev_of_fev (FvdepAudit.Workflow.Fetch.Proof.refreshRun_ev h1 x hx)
      · exact after_ev h2 x hx

theorem run_ev {lim : FvdepCore.Workflow.Check.Limits} {a : FvdepCore.Workflow.Outdated.Args}
    {evs : Evs} {code : UInt32} (h : OutdatedRun lim a evs code) : ∀ x ∈ evs, OEv x := by
  obtain ⟨seen, rest, rfl, h⟩ := h
  intro x hx
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact oev_quiet _ (by simp [OutdatedAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
  split at h
  · exact stopped_ev h x hx
  obtain ⟨o, rest2, rfl, h⟩ := h
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact oev_quiet _ (by simp [OutdatedAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
  split at h
  · exact stopped_ev h x hx
  obtain ⟨pr, rest3, rfl, h⟩ := h
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact oev_quiet _ (by simp [OutdatedAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
  split at h
  · exact stopped_ev h x hx
  obtain ⟨d, rest4, rfl, h⟩ := h
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact oev_quiet _ (by simp [OutdatedAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
  exact dest_ev h x hx

theorem outdated_covered (lim : FvdepCore.Workflow.Check.Limits)
    (a : FvdepCore.Workflow.Outdated.Args) (evs : Evs) (r : Option UInt32)
    (hr : Plan.Runs (FvdepCore.Workflow.Outdated.plan lim a) evs r) :
    ∃ rest code, OutdatedRun lim a (evs ++ rest) code := by
  cases r with
  | none => exact outdated_prefix lim a evs hr
  | some code => exact ⟨[], code, by simpa using (outdated_exact lim a evs code).mp hr⟩

/-- U11 O6 `outdatedAllowed`: every effect of every run of `fvdep outdated`, completed or
interrupted, is one `OutdatedAllowed` names. -/
theorem outdated_allowed (lim : FvdepCore.Workflow.Check.Limits)
    (a : FvdepCore.Workflow.Outdated.Args) (evs : Evs) (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Outdated.plan lim a) evs r → ∀ x ∈ evs, OutdatedAllowed x.1 := by
  intro hr x hx
  obtain ⟨rest, code, hl⟩ := outdated_covered lim a evs r hr
  exact (run_ev hl x (List.mem_append_left _ hx)).1

/-- Interface §1's line rule for `fvdep outdated`: every text write of every run (`out` + `err`)
= lines, each ending in LF, with no Unicode `Cc` character inside a line. -/
theorem outdated_lines (lim : FvdepCore.Workflow.Check.Limits)
    (a : FvdepCore.Workflow.Outdated.Args) (evs : Evs) (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Outdated.plan lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  obtain ⟨rest, code, hl⟩ := outdated_covered lim a evs r hr
  obtain ⟨ms, rfl⟩ := (run_ev hl x (List.mem_append_left _ hx)).2 s hs
  refine ⟨ms.map FvdepCore.Doc.escapeControls, ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · intro l hl' c hc
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hl'
    exact
      FvdepAudit.Index.Command.Proof.isControl_false.mp
        (FvdepAudit.Index.Command.Proof.escapeControls_clean m c hc)

end FvdepAudit.Workflow.Outdated.Proof

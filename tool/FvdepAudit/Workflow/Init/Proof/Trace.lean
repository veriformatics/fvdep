import FvdepAudit.Index.Command.Proof.Basic
import FvdepAudit.Workflow.Init.Proof.Run

/-! The trace claims over `fvdep init`'s plan (contract `docs/contracts/U8-workflow.md` I1, O1):
every effect of every run is one `InitAllowed` names (the project observation, the guard, the read
of `fvdep.toml`, the cache's destinations, the snapshot, a `replace` of `fvdep.toml`, an output),
every text write = escaped lines. Each from the run written apart (`init_exact`, `init_prefix`). -/

namespace FvdepAudit.Workflow.Init.Proof

open FvdepCore FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Limits)
open FvdepAudit.Workflow.Init.Spec
open FvdepAudit.Workflow.Check.Spec (Evs Asked)
open FvdepAudit.Index.Command.Spec (Out)

/-- An event fit for an `init` run: its effect allowed (I1), a text write = escaped lines. -/
def IEv (x : FvdepCore.Eff × FvdepCore.Response) : Prop :=
  InitAllowed x.1 ∧ ∀ s, x.1 = .out s ∨ x.1 = .err s → ∃ ms, s = FvdepCore.Index.Command.lines ms

theorem iev_err (ms : List String) (r : FvdepCore.Response) : IEv (.err (Out ms), r) := by
  refine ⟨by simp [InitAllowed], fun s hs => ?_⟩
  rcases hs with hs | hs
  · cases hs
  · cases hs
    exact ⟨ms, rfl⟩

theorem iev_out (ms : List String) (r : FvdepCore.Response) : IEv (.out (Out ms), r) := by
  refine ⟨by simp [InitAllowed], fun s hs => ?_⟩
  rcases hs with hs | hs
  · cases hs
    exact ⟨ms, rfl⟩
  · cases hs

theorem iev_quiet {e : FvdepCore.Eff} (r : FvdepCore.Response) (ha : InitAllowed e)
    (ho : ∀ s, e ≠ .out s) (he : ∀ s, e ≠ .err s) : IEv (e, r) := by
  refine ⟨ha, fun s hs => ?_⟩
  rcases hs with hs | hs
  · exact absurd hs (ho s)
  · exact absurd hs (he s)

theorem stoppedI_ev {st : Stop} {L : Evs} {code : UInt32}
    (h : FvdepAudit.Workflow.Init.Spec.Stopped st L code) : ∀ x ∈ L, IEv x := by
  obtain ⟨rfl, -⟩ := h
  intro x hx
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact iev_err _ _
  · cases hx

theorem write_ev {p : Policy} {s : FvdepCore.Oracle.Snap} {L : Evs} {code : UInt32}
    (h : WriteRun p s L code) : ∀ x ∈ L, IEv x := by
  unfold WriteRun at h
  split at h
  · exact stoppedI_ev h
  · split at h
    · exact stoppedI_ev h
    · obtain ⟨r, rest, rfl, hr⟩ := h
      intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact iev_quiet _ (by simp [InitAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
      · cases r with
        | ok u =>
          obtain ⟨rfl, -⟩ := hr
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact iev_out _ _
          · cases hx
        | error e => exact stoppedI_ev hr x hx

theorem initRun_ev (lim : Limits) (a : FvdepCore.Workflow.Init.Args) (L : Evs) (code : UInt32)
    (h : InitRun lim a L code) : ∀ x ∈ L, IEv x := by
  obtain ⟨seen, rest, rfl, h⟩ := h
  intro x hx
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact iev_quiet _ (by simp [InitAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
  split at h
  · exact stoppedI_ev h x hx
  · obtain ⟨g, rest3, rfl, h⟩ := h
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact iev_quiet _ (by simp [InitAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
    split at h
    · exact stoppedI_ev h x hx
    · obtain ⟨o, rest4, rfl, h⟩ := h
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact iev_quiet _ (by simp [InitAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
      split at h
      · exact stoppedI_ev h x hx
      · obtain ⟨y, rest5, rfl, h⟩ := h
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact iev_quiet _ (by simp [InitAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
        split at h
        · exact stoppedI_ev h x hx
        · split at h
          · exact stoppedI_ev h x hx
          · obtain ⟨r, rest6, rfl, h⟩ := h
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact
                iev_quiet _ (by simp [InitAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
            split at h
            · exact stoppedI_ev h x hx
            · exact write_ev h x hx

theorem init_covered (lim : Limits) (a : FvdepCore.Workflow.Init.Args) (evs : Evs)
    (r : Option UInt32) (hr : Plan.Runs (FvdepCore.Workflow.Init.plan lim a) evs r) :
    ∃ rest code, InitRun lim a (evs ++ rest) code := by
  cases r with
  | none => exact init_prefix lim a evs hr
  | some code => exact ⟨[], code, by simpa using (init_exact lim a evs code).mp hr⟩

/-- U8 I1 `initAllowed`: every effect of every run of `fvdep init`, completed or interrupted, is
one `InitAllowed` names. -/
theorem init_allowed (lim : Limits) (a : FvdepCore.Workflow.Init.Args) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Init.plan lim a) evs r → ∀ x ∈ evs, InitAllowed x.1 := by
  intro hr x hx
  obtain ⟨rest, code, hl⟩ := init_covered lim a evs r hr
  exact (initRun_ev lim a _ code hl x (List.mem_append_left _ hx)).1

/-- Interface §1's line rule for `fvdep init`: every text write of every run (`out` + `err`) =
lines, each ending in LF, with no Unicode `Cc` character inside a line. -/
theorem init_lines (lim : Limits) (a : FvdepCore.Workflow.Init.Args) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Init.plan lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  obtain ⟨rest, code, hl⟩ := init_covered lim a evs r hr
  obtain ⟨ms, rfl⟩ := (initRun_ev lim a _ code hl x (List.mem_append_left _ hx)).2 s hs
  refine ⟨ms.map FvdepCore.Doc.escapeControls, ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · intro l hl' c hc
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hl'
    exact
      FvdepAudit.Index.Command.Proof.isControl_false.mp
        (FvdepAudit.Index.Command.Proof.escapeControls_clean m c hc)

end FvdepAudit.Workflow.Init.Proof

import FvdepAudit.Index.Command.Proof.Basic
import FvdepAudit.Workflow.Report.Proof.Run

/-! The trace claims over `fvdep list`'s plan (contract `docs/contracts/U8-workflow.md` R2, O1):
every effect of every run is one `ListAllowed` names (the project observation, the read of
`fvdep.toml`, Lake's parse, the snapshot, an output), every text write = escaped lines. Each from
the run written apart (`list_exact`, `list_prefix`); R1's part (`selectRun_ev`) for every command
whose stop + continuation events are fit. -/

namespace FvdepAudit.Workflow.Report.Proof

open FvdepCore FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Limits)
open FvdepCore.Workflow.Report (ListArgs)
open FvdepAudit.Workflow.Report.Spec
open FvdepAudit.Workflow.Check.Spec (Evs)
open FvdepAudit.Index.Command.Spec (Out)

/-- An event fit for a `list` run: its effect allowed (R2), a text write = escaped lines. -/
def LEv (x : FvdepCore.Eff × FvdepCore.Response) : Prop :=
  ListAllowed x.1 ∧ ∀ s, x.1 = .out s ∨ x.1 = .err s → ∃ ms, s = FvdepCore.Index.Command.lines ms

theorem lev_err (ms : List String) (r : FvdepCore.Response) : LEv (.err (Out ms), r) := by
  refine ⟨by simp [ListAllowed], fun s hs => ?_⟩
  rcases hs with hs | hs
  · cases hs
  · cases hs
    exact ⟨ms, rfl⟩

theorem lev_out (ms : List String) (r : FvdepCore.Response) : LEv (.out (Out ms), r) := by
  refine ⟨by simp [ListAllowed], fun s hs => ?_⟩
  rcases hs with hs | hs
  · cases hs
    exact ⟨ms, rfl⟩
  · cases hs

theorem lev_quiet {e : FvdepCore.Eff} (r : FvdepCore.Response) (ha : ListAllowed e)
    (ho : ∀ s, e ≠ .out s) (he : ∀ s, e ≠ .err s) : LEv (e, r) := by
  refine ⟨ha, fun s hs => ?_⟩
  rcases hs with hs | hs
  · exact absurd hs (ho s)
  · exact absurd hs (he s)

/-- The events of a stop + a continuation are all fit. -/
abbrev StopFit (S : StopRel) : Prop := ∀ st evs code, S st evs code → ∀ x ∈ evs, LEv x

abbrev ContFit (K : ContRel) : Prop := ∀ c i s evs code, K c i s evs code → ∀ x ∈ evs, LEv x

theorem afterNotice_ev {S : StopRel} {K : ContRel} (hS : StopFit S) (hK : ContFit K)
    {s : FvdepCore.Oracle.Snap} {L : Evs} {code : UInt32} (h : AfterNotice S K s L code) :
    ∀ x ∈ L, LEv x := by
  unfold AfterNotice at h
  split at h
  · exact hS _ _ _ h
  · split at h
    · exact hS _ _ _ h
    · exact hK _ _ _ _ _ h

theorem servedRun_ev {S : StopRel} {K : ContRel} (hS : StopFit S) (hK : ContFit K)
    {s : FvdepCore.Oracle.Snap} {L : Evs} {code : UInt32} (h : ServedRun S K s L code) :
    ∀ x ∈ L, LEv x := by
  unfold ServedRun at h
  split at h
  · obtain ⟨rest, rfl, h⟩ := h
    intro x hx
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact lev_err _ _
    · exact afterNotice_ev hS hK h x hx
  · exact afterNotice_ev hS hK h

theorem fetchRun_ev {S : StopRel} {K : ContRel} (hS : StopFit S) (hK : ContFit K) {lim : Limits}
    {pin : Option String} {L : Evs} {code : UInt32} (h : FetchRun S K lim pin L code) :
    ∀ x ∈ L, LEv x := by
  obtain ⟨r, rest, rfl, h⟩ := h
  intro x hx
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact lev_quiet _ (by simp [ListAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
  · cases r with
    | ok s => exact servedRun_ev hS hK h x hx
    | error e => exact hS _ _ _ h x hx

theorem dirRun_ev {S : StopRel} {K : ContRel} (hS : StopFit S) (hK : ContFit K) {lim : Limits}
    {dir : String} {L : Evs} {code : UInt32} (h : DirRun S K lim dir L code) : ∀ x ∈ L, LEv x := by
  obtain ⟨o, rest, rfl, h⟩ := h
  intro x hx
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact lev_quiet _ (by simp [ListAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
  split at h
  · exact hS _ _ _ h x hx
  · obtain ⟨r, rest2, rfl, h⟩ := h
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact lev_quiet _ (by simp [ListAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
    split at h
    · exact hS _ _ _ h x hx
    · exact fetchRun_ev hS hK h x hx

/-- R1's events: every effect allowed + every text write = lines, given the command's own. -/
theorem selectRun_ev {S : StopRel} {K : ContRel} (hS : StopFit S) (hK : ContFit K) {lim : Limits}
    {p : Option String} {L : Evs} {code : UInt32} (h : SelectRun S K lim p L code) :
    ∀ x ∈ L, LEv x := by
  obtain ⟨seen, rest, rfl, h⟩ := h
  intro x hx
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact lev_quiet _ (by simp [ListAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
  split at h
  · exact fetchRun_ev hS hK h x hx
  · exact dirRun_ev hS hK h x hx
  · split at h
    · exact hS _ _ _ h x hx
    · exact hS _ _ _ h x hx

theorem stopped_ev (json : Bool) : StopFit (Stopped json) := by
  intro st evs code h x hx
  obtain ⟨rfl, -⟩ := h
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact lev_err _ _
  | true =>
    simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact lev_err _ _
    · exact lev_quiet _ (by simp [ListAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)

theorem finished_ev (json : Bool) : ContFit fun c i _ => Finished json c i := by
  intro c i s evs code h x hx
  unfold Finished at h
  cases json with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨rfl, -⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact lev_out _ _
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨rfl, -⟩ := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx
    exact lev_quiet _ (by simp [ListAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)

theorem list_covered (lim : Limits) (a : ListArgs) (evs : Evs) (r : Option UInt32)
    (hr : Plan.Runs (FvdepCore.Workflow.Report.listPlan lim a) evs r) :
    ∃ rest code, ListRun lim a (evs ++ rest) code := by
  cases r with
  | none => exact list_prefix lim a evs hr
  | some code => exact ⟨[], code, by simpa using (list_exact lim a evs code).mp hr⟩

theorem listRun_ev (lim : Limits) (a : ListArgs) (L : Evs) (code : UInt32)
    (h : ListRun lim a L code) : ∀ x ∈ L, LEv x :=
  selectRun_ev (stopped_ev a.json) (finished_ev a.json) h

/-- U8 R2 `listAllowed`: every effect of every run of `fvdep list`, completed or interrupted, is
one `ListAllowed` names. -/
theorem list_allowed (lim : Limits) (a : ListArgs) (evs : Evs) (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.listPlan lim a) evs r → ∀ x ∈ evs, ListAllowed x.1 := by
  intro hr x hx
  obtain ⟨rest, code, hl⟩ := list_covered lim a evs r hr
  exact (listRun_ev lim a _ code hl x (List.mem_append_left _ hx)).1

/-- Interface §1's line rule for `fvdep list`: every text write of every run (`out` + `err`) =
lines, each ending in LF, with no Unicode `Cc` character inside a line. -/
theorem list_lines (lim : Limits) (a : ListArgs) (evs : Evs) (r : Option UInt32) :
    Plan.Runs (FvdepCore.Workflow.Report.listPlan lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  obtain ⟨rest, code, hl⟩ := list_covered lim a evs r hr
  obtain ⟨ms, rfl⟩ := (listRun_ev lim a _ code hl x (List.mem_append_left _ hx)).2 s hs
  refine ⟨ms.map FvdepCore.Doc.escapeControls, ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · intro l hl' c hc
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hl'
    exact
      FvdepAudit.Index.Command.Proof.isControl_false.mp
        (FvdepAudit.Index.Command.Proof.escapeControls_clean m c hc)

end FvdepAudit.Workflow.Report.Proof

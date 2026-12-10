import FvdepAudit.Workflow.ProfileCheck.Proof.Run
import FvdepAudit.Workflow.Report.Proof.Trace

/-! The trace claims over `fvdep profile … --check` (contract `docs/contracts/U10-profiles.md` C5):
every effect of every run is one `ProfileAllowed` names, every text write = escaped lines — from
the run written apart (`profile_exact` + `profile_prefix`) over R1's part (`selectRun_ev`). -/

namespace FvdepAudit.Workflow.ProfileCheck.Proof

open FvdepCore FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Limits)
open FvdepAudit.Workflow.ProfileCheck.Spec
open FvdepAudit.Workflow.Report.Spec (StopRel ContRel SelectRun TextStopped)
open FvdepAudit.Workflow.Report.Proof (LEv R1Fits StopFit ContFit lev_err lev_out lev_quiet
  selectRun_ev lines_of_ev)
open FvdepAudit.Workflow.Check.Spec (Evs Asked)
open FvdepAudit.Index.Command.Spec (Out)

theorem profileR1 : R1Fits ProfileAllowed where
  project _ := by simp [ProfileAllowed]
  file _ _ := by simp [ProfileAllowed]
  parse _ := by simp [ProfileAllowed]
  snapshot _ _ := by simp [ProfileAllowed]
  err _ := by simp [ProfileAllowed]

theorem pTextStopped_ev : StopFit ProfileAllowed TextStopped := by
  intro st evs code h x hx
  obtain ⟨rfl, -⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact lev_err profileR1.err _ _

theorem finished_ev {out err : List String} {c : UInt32} {L : Evs} {code : UInt32}
    (h : Finished out err c L code) : ∀ x ∈ L, LEv ProfileAllowed x := by
  obtain ⟨rfl, -⟩ := h
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · split at hx
    · cases hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact lev_out (fun _ => by simp [ProfileAllowed]) _ _
  · split at hx
    · cases hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact lev_err profileR1.err _ _

theorem pAsked_ev {β : Type} {e : Workflow.Eff} {inj : β → Workflow.Response} {L : Evs}
    {P : β → Evs → Prop} (he : ProfileAllowed (.workflow e))
    (hP : ∀ x rest, P x rest → ∀ y ∈ rest, LEv ProfileAllowed y) (h : Asked e inj L P) :
    ∀ y ∈ L, LEv ProfileAllowed y := by
  obtain ⟨x, rest, rfl, h⟩ := h
  intro y hy
  rw [List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact lev_quiet _ he (fun _ h => by cases h) (fun _ h => by cases h)
  · exact hP x rest h y hy

theorem loopRun_ev (lim : Limits) (subject : String) (M : Lean.Name) (view dir : String)
    (argv : List String) :
    ∀ (k : Nat) (acc : ProfileCheck.Acc)
      (ops : List (FvdepCore.Index.Registry.ProfileOp × FvdepCore.Oracle.Part)) (L : Evs)
      (code : UInt32),
      LoopRun lim subject M view dir argv k acc ops L code → ∀ y ∈ L, LEv ProfileAllowed y
  | k, acc, [], L, code, h => by
    unfold LoopRun DoneS at h
    split at h
    · exact finished_ev h
    · exact finished_ev h
  | k, acc, (o, p) :: rest, L, code, h => by
    unfold LoopRun at h
    refine pAsked_ev (by simp [ProfileAllowed]) (fun x rest1 hx => ?_) h
    split at hx
    · exact finished_ev hx
    · split at hx
      · exact finished_ev hx
      · split at hx
        · exact finished_ev hx
        · refine pAsked_ev (by simp [ProfileAllowed]) (fun y rest2 hy => ?_) hx
          split at hy
          · exact finished_ev hy
          · dsimp only at hy
            split at hy
            · exact finished_ev hy
            · exact loopRun_ev lim subject M view dir argv (k + 1) _ rest rest2 code hy

theorem chainRun_ev (h : ByteArray → String) (lim : Limits) (x : FvdepCore.Index.ProfileRow)
    (s : FvdepCore.Oracle.Snap) (i : FvdepCore.Index.IndexFile) (dir : String) (argv : List String)
    (L : Evs) (code : UInt32) (hr : ChainRun h lim x s i dir argv L code) :
    ∀ y ∈ L, LEv ProfileAllowed y := by
  refine pAsked_ev (by simp [ProfileAllowed]) (fun y rest hy => ?_) hr
  split at hy
  · exact pTextStopped_ev _ _ _ hy
  · split at hy
    · exact pTextStopped_ev _ _ _ hy
    · refine pAsked_ev (by simp [ProfileAllowed]) (fun z rest2 hz => ?_) hy
      split at hz
      · exact pTextStopped_ev _ _ _ hz
      · refine pAsked_ev (by simp [ProfileAllowed]) (fun v rest3 hv => ?_) hz
        split at hv
        · exact pTextStopped_ev _ _ _ hv
        · refine pAsked_ev (by simp [ProfileAllowed]) (fun w rest4 hw => ?_) hv
          unfold EntryRun at hw
          split at hw
          · exact pTextStopped_ev _ _ _ hw
          · split at hw
            · exact pTextStopped_ev _ _ _ hw
            · split at hw
              · exact pTextStopped_ev _ _ _ hw
              · split at hw
                · refine pAsked_ev (by simp [ProfileAllowed]) (fun u rest5 hu => ?_) hw
                  unfold ModelsRun at hu
                  split at hu
                  · exact pTextStopped_ev _ _ _ hu
                  · split at hu
                    · exact pTextStopped_ev _ _ _ hu
                    · split at hu
                      · exact pTextStopped_ev _ _ _ hu
                      · exact loopRun_ev lim _ _ _ _ _ 0 _ _ rest5 code hu
                · exact pTextStopped_ev _ _ _ hw

theorem servedCheck_ev (h : ByteArray → String) (lim : Limits) (a : ProfileCheck.Args) :
    ContFit ProfileAllowed (ServedCheck h lim a) := by
  intro c i s evs code hr
  unfold ServedCheck at hr
  split at hr
  · exact pTextStopped_ev _ _ _ hr
  · split at hr
    · exact pTextStopped_ev _ _ _ hr
    · split at hr
      · exact pTextStopped_ev _ _ _ hr
      · exact chainRun_ev h lim _ s i _ _ evs code hr

theorem profileRun_ev (h : ByteArray → String) (lim : Limits) (a : ProfileCheck.Args) (L : Evs)
    (code : UInt32) (hr : ProfileCheckRun h lim a L code) : ∀ x ∈ L, LEv ProfileAllowed x :=
  selectRun_ev profileR1 pTextStopped_ev (servedCheck_ev h lim a) hr

theorem profile_covered (h : ByteArray → String) (lim : Limits) (a : ProfileCheck.Args) (evs : Evs)
    (r : Option UInt32) (hr : Plan.Runs (ProfileCheck.plan h lim a) evs r) :
    ∃ rest code, ProfileCheckRun h lim a (evs ++ rest) code := by
  cases r with
  | none => exact profile_prefix h lim a evs hr
  | some code => exact ⟨[], code, by simpa using (profile_exact h lim a evs code).mp hr⟩

/-- U10 C5 `profileAllowed`: every effect of every run, completed or interrupted, is one
`ProfileAllowed` names. -/
theorem profile_allowed (h : ByteArray → String) (lim : Limits) (a : ProfileCheck.Args) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (ProfileCheck.plan h lim a) evs r → ∀ x ∈ evs, ProfileAllowed x.1 := by
  intro hr x hx
  obtain ⟨rest, code, hl⟩ := profile_covered h lim a evs r hr
  exact (profileRun_ev h lim a _ code hl x (List.mem_append_left _ hx)).1

/-- Interface §1's line rule for `fvdep profile … --check`. -/
theorem profile_lines (h : ByteArray → String) (lim : Limits) (a : ProfileCheck.Args) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (ProfileCheck.plan h lim a) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  obtain ⟨rest, code, hl⟩ := profile_covered h lim a evs r hr
  exact lines_of_ev (profileRun_ev h lim a _ code hl x (List.mem_append_left _ hx)) s hs

end FvdepAudit.Workflow.ProfileCheck.Proof

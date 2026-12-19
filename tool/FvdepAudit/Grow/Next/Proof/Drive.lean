import FvdepAudit.Grow.Next.Spec
import FvdepAudit.Grow.Select.Proof.Fresh

/-! E5 driven (contract `docs/contracts/U13-growth.md` E2, I5): `drive` over a selection = its
trace under the run's answers — a run's events = each asked request's run in order (`ReqsRun`),
its outcome = the trace's (`drive_complete`); every run of a fresh selection is one under some
answers (`drive_sound`: its requests never repeat, so the answers form a function). -/

namespace FvdepAudit.Grow.Next.Proof

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Next FvdepCore.Index
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Next.Spec FvdepAudit.Grow.Select.Proof

theorem reqs_congr (dir : String) {ans ans' : Req → Answer Registry.Doc} :
    ∀ {rs : List Req} {evs : Evs},
      ReqsRun dir ans rs evs → (∀ x ∈ rs, ans x = ans' x) → ReqsRun dir ans' rs evs
  | [], _, h, _ => h
  | r :: rs, _, ⟨e₁, e₂, he, h₁, h₂⟩, hag => by
    refine ⟨e₁, e₂, he, ?_, reqs_congr dir h₂ fun x hx => hag x (List.mem_cons_of_mem _ hx)⟩
    rw [← hag r List.mem_cons_self]
    exact h₁

/-- A selection driven over the run's answers `ans`: the requests' runs in order, then the
trace's outcome. -/
theorem drive_complete (dir : String) (b : IndexFile) (ans : Req → Answer Registry.Doc) :
    ∀ (s : Sel Registry.Doc) (evs : Evs) (acc : List (Req × Answer Registry.Doc)),
      ReqsRun dir ans (s.trace b ans).1 evs →
        ∃ acc', Plan.Runs (drive dir b s acc) evs (some ((s.trace b ans).2, acc'))
  | .done o, evs, acc, h => by
    have he : evs = [] := h
    subst he
    exact ⟨acc, .done _⟩
  | .base k, evs, acc, h => by
    obtain ⟨acc', hr⟩ := drive_complete dir b ans (k b) evs acc h
    exact ⟨acc', hr⟩
  | .ask r k, evs, acc, h => by
    obtain ⟨e₁, e₂, rfl, h₁, h₂⟩ := h
    obtain ⟨acc', hr⟩ := drive_complete dir b ans (k (ans r)) e₂ ((r, ans r) :: acc) h₂
    refine ⟨acc', ?_⟩
    show
      Plan.Runs ((fetchAnswer dir r).bind fun a => drive dir b (k a) ((r, a) :: acc)) (e₁ ++ e₂) _
    rw [Plan.runs_bind_some]
    exact ⟨e₁, e₂, ans r, rfl, h₁, hr⟩

/-- A run of a fresh selection's drive = its trace under some answers. -/
theorem drive_sound (dir : String) (b : IndexFile) :
    ∀ {seen : List Req} {s : Sel Registry.Doc},
      Fresh seen s →
        ∀ (evs : Evs) (acc : List (Req × Answer Registry.Doc)) (o : Out Registry.Doc)
          (acc' : List (Req × Answer Registry.Doc)),
          Plan.Runs (drive dir b s acc) evs (some (o, acc')) →
            ∃ ans : Req → Answer Registry.Doc,
              ReqsRun dir ans (s.trace b ans).1 evs ∧ (s.trace b ans).2 = o := by
  intro seen s h
  induction h with
  | done seen o' =>
    intro evs acc o acc' hr
    have hr' : Plan.Runs (Plan.pure (o', acc)) evs (some (o, acc')) := hr
    rw [Plan.runs_pure_iff] at hr'
    obtain ⟨rfl, he⟩ := hr'
    cases he
    exact ⟨fun _ => .unavailable, rfl, rfl⟩
  | base seen k _ ih =>
    intro evs acc o acc' hr
    exact ih b evs acc o acc' hr
  | ask seen r k _ hk ih =>
    intro evs acc o acc' hrun
    have hrun' :
      Plan.Runs ((fetchAnswer dir r).bind fun a => drive dir b (k a) ((r, a) :: acc)) evs
        (some (o, acc')) :=
      hrun
    rw [Plan.runs_bind_some] at hrun'
    obtain ⟨e₁, e₂, a, rfl, h₁, h₂⟩ := hrun'
    obtain ⟨ans', hreq, hout⟩ := ih a e₂ ((r, a) :: acc) o acc' h₂
    let ans : Req → Answer Registry.Doc := fun x => if x = r then a else ans' x
    have har : ans r = a := by simp [ans]
    have hoff : ∀ x, x ∉ r :: seen → ans x = ans' x := fun x hx => by
      have hne : x ≠ r := fun e => hx (e ▸ List.mem_cons_self)
      simp [ans, hne]
    have ht : (k a).trace b ans = (k a).trace b ans' := trace_congr (hk a) hoff
    refine ⟨ans, ?_, ?_⟩
    · show ReqsRun dir ans (r :: ((k (ans r)).trace b ans).1) (e₁ ++ e₂)
      rw [har, ht]
      refine ⟨e₁, e₂, rfl, ?_, ?_⟩
      · rw [har]
        exact h₁
      · refine reqs_congr dir hreq fun x hx => (hoff x (fresh_asks (hk a) x hx)).symm
    · show ((k (ans r)).trace b ans).2 = o
      rw [har, ht]
      exact hout

end FvdepAudit.Grow.Next.Proof

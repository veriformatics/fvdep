import FvdepAudit.Admit.Run.Spec
import FvdepCore.Grow.Admission

/-! The admission bridge written apart (contract `docs/contracts/U13-growth.md` A10): a complete run
of `judge` = the admission spec's global stage (`GlobalRun`), then its stop as the result, or B6's
entries with their writes left out — no target; every target idle (each idle result, no build);
else one proof build, then the loop's results (`LoopRun`: outcome i = target i's run, ending at an
infrastructure outcome). The writes' texts = the run's `out` + `err` payloads, each joined in
order. Shared: the admission spec (`FvdepAudit.Admit.Run.Spec`: `GlobalRun`, `targetsS`, `idleS`,
`Asked`, `proj2S`, `causeMsg`, `LoopRun`, `infraS`), itself claimed equal to the shipped
admission (`admitOrder`, `AdmitStageClaims`), and U4's line text `Out`. -/

namespace FvdepAudit.Grow.Admission.Spec

open FvdepCore FvdepCore.Admit FvdepCore.Admit.Plan FvdepAudit.Admit.Run.Spec
open FvdepCore.Grow.Admission

/-- B6 after the global stage, its writes left out. -/
def JudgedRun (h : ByteArray → String) (lim : Plan.Limits) (p : Judge.VProfile) (c : Ctx)
    (evs : Evs) (j : Judged) : Prop :=
  match targetsS c.lists with
  | [] => evs = [] ∧ j = .empty
  | ts =>
    if ∀ t ∈ ts, idleS c.lists t ≠ none then
      evs = [] ∧ j = .results c p.id (ts.filterMap fun t => (idleS c.lists t).map fun o => (o, []))
    else
      Asked (.compile c.view (proj2S c.mods)) Admit.Response.compile evs fun a rest =>
        match a with
        | .error k => rest = [] ∧ j = .build (causeMsg k)
        | .ok cp => ∃ rs, LoopRun h lim p c cp ts rest rs ∧ j = .results c p.id rs

/-- A complete run of `judge`: the global stage, then its stop or the entries. -/
def JudgeRun (h : ByteArray → String) (lim : Plan.Limits) (p : Judge.VProfile) (dir : String)
    (rev : Option String) (evs : Evs) (j : Judged) : Prop :=
  ∃ evs₁ evs₂ r,
    evs = evs₁ ++ evs₂ ∧
      GlobalRun h lim dir rev evs₁ r ∧
      match r with
      | .error g => evs₂ = [] ∧ j = .global g
      | .ok c => JudgedRun h lim p c evs₂ j

/-- An effect's stdout text (none for another effect). -/
def outOf : FvdepCore.Eff → Option String
  | .out s => some s
  | _ => none

/-- An effect's stderr text (none for another effect). -/
def errOf : FvdepCore.Eff → Option String
  | .err s => some s
  | _ => none

/-- What a run wrote to stdout: its `out` payloads, joined in order. -/
def OutS (evs : Evs) : String := String.join (evs.filterMap fun x => outOf x.1)

/-- What a run wrote to stderr: its `err` payloads, joined in order. -/
def ErrS (evs : Evs) : String := String.join (evs.filterMap fun x => errOf x.1)

/-- An output write: stdout or stderr. -/
def WriteS (e : FvdepCore.Eff) : Prop := ∃ s, e = .out s ∨ e = .err s

end FvdepAudit.Grow.Admission.Spec

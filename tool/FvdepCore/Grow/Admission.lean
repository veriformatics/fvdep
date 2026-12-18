import FvdepCore.Admit.Plan

/-! The admission bridge (contract `docs/contracts/U13-growth.md` A10): `fvdep admit`'s own stages
composed unedited — the global stage (`global`), the targets + their idle results, the one proof
build, `loop` — returning the typed result in place of the writes; `writeJudged` = the writes
`plan` + `entries` make (`gstop`, `stop`, `finish`) ⇒ `plan = judge >>= writeJudged` (claim
`admissionBridge`); `Judged.text` = the lines + exit those writes print (R4's record). -/

namespace FvdepCore.Grow.Admission

open FvdepCore FvdepCore.Admit FvdepCore.Admit.Plan
open FvdepCore.Index.Command (stop internal)

/-- What an admission run decided: a global stop; no target; the proof build's failure (its cause's
line, or a response of another kind); or the context, the profile id + each run target's outcome
with its warnings, in target order (`loop` stops after an infrastructure outcome: a prefix). -/
inductive Judged where
  | global (g : GStop)
  | empty
  | build (line : String)
  | results (c : Ctx) (pid : String) (rs : List (Admit.Outcome × List String))

/-- B6's `entries` with each write replaced by the typed result it writes. -/
def judgeEntries (h : ByteArray → String) (lim : Limits) (p : Judge.VProfile) (c : Ctx) :
    Plan Judged :=
  match targets c.lists with
  | [] => .pure .empty
  | ts =>
    if ts.all fun t => (t.idle c.lists).isSome then
      .pure (.results c p.id (ts.filterMap fun t => (t.idle c.lists).map (·, [])))
    else
      ask (.compile c.view (phase2 c.mods)) Admit.Response.compile?
        (.pure (.build (internal "the proof build"))) fun
        | .ok cp => (loop h lim p c cp ts).bind fun rs => .pure (.results c p.id rs)
        | .error k => .pure (.build (causeLine k))

/-- `fvdep admit <dir> [--base <rev>]` up to its writes: the global stage, then its stop or the
entries. -/
def judge (h : ByteArray → String) (lim : Limits) (p : Judge.VProfile) (dir : String)
    (rev : Option String) : Plan Judged :=
  (global h lim dir rev).bind fun
    | .error g => .pure (.global g)
    | .ok c => judgeEntries h lim p c

/-- The writes `fvdep admit` makes for a result: a global stop's, no target's, the build failure's,
the results' (B8). -/
def writeJudged : Judged → Plan UInt32
  | .global g => gstop g
  | .empty => stop [noEntry] 0
  | .build l => stop [l] 2
  | .results c pid rs => finish c.digest pid rs

/-- The stdout lines, stderr lines + exit those writes print. -/
def Judged.text : Judged → List String × List String × UInt32
  | .global (.refused ls) => (ls, [], 1)
  | .global (.fail l) => ([], [l], 2)
  | .empty => ([], [noEntry], 0)
  | .build l => ([], [l], 2)
  | .results c pid rs => render c.digest pid rs

end FvdepCore.Grow.Admission

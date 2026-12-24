import FvdepCore.Admit.Plan
import FvdepCore.Doc.Answer

/-! The admission bridge (contracts `docs/contracts/U13-growth.md` A10, `docs/contracts/U7-judge.md`
Part B B8 `--json`): `fvdep admit`'s own stages composed unedited — the global stage (`global`), the
targets + their idle results, the one proof build, `loop` — returning the typed result in place of
the writes; `writeJudged` = the writes `plan` + `entries` make (`gstop`, `stop`, `finish`) ⇒ `plan =
judge >>= writeJudged` (claim `admissionBridge`); `Judged.text` = the lines + exit those writes
print (R4's record); `jsonPlan` = the same judging, then interface §6's envelope. -/

namespace FvdepCore.Admit.Bridge

open FvdepCore FvdepCore.Admit FvdepCore.Admit.Plan
open FvdepCore.Doc (clip)
open FvdepCore.Doc.Answer (answerOf document sealed stopOf)
open FvdepCore.Index.Command (stop)

/-- What an admission run decided: a global stop; no target; the proof build's failure (its cause,
or a response of another kind); or the context, the profile id + each run target's outcome
with its warnings, in target order (`loop` stops after an infrastructure outcome: a prefix). -/
inductive Judged where
  | global (g : GStop)
  | empty
  | build (st : Workflow.Stop)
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
        (.pure (.build (internalStop "the proof build"))) fun
        | .ok cp => (loop h lim p c cp ts).bind fun rs => .pure (.results c p.id rs)
        | .error k => .pure (.build (causeStop k))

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
  | .build st => stop [st.line] 2
  | .results c pid rs => finish c.digest pid rs

/-- The stdout lines, stderr lines + exit those writes print. -/
def Judged.text : Judged → List String × List String × UInt32
  | .global (.refused ss) => (ss.map fun y => refusedLine y.1 y.2, [], 1)
  | .global (.fail st) => ([], [st.line], 2)
  | .empty => ([], [noEntry], 0)
  | .build st => ([], [st.line], 2)
  | .results c pid rs => render c.digest pid rs

/-! ## `--json` (interface §6) -/

/-- An entry's object: its verdict, a refusal's or an infrastructure stop's reason, the detail
lines, a preview's claims; an identifier (the entry, a claim) whole, a free text by U3 D1's
`clip`. -/
def entryJson (entry verdict : String) (reason : Option String) (details : List String)
    (claims : Option FvdepCore.Json.Value) : FvdepCore.Json.Value :=
  .obj
    [("claims", claims.getD .null), ("details", .arr (details.map fun d => .str (clip d))),
      ("entry", .str entry), ("reason", (reason.map fun r => .str (clip r)).getD .null),
      ("verdict", .str verdict)]

/-- An outcome's object (its text = `outLines`). -/
def outcomeJson : Admit.Outcome → FvdepCore.Json.Value
  | .admitted s => entryJson s "admitted" none [] none
  | .refused s r ds => entryJson s "refused" (some r) ds none
  | .infra s c ds => entryJson s "infrastructure" (some c.detail) ds none
  | .preview s n us =>
    entryJson s "preview" none []
      (some
        (.obj
          [("total", .int n),
            ("unproven",
              .arr (us.map fun u => .obj [("claim", .str u.1), ("reason", .str (clip u.2))]))]))
  | .previewEmpty s => entryJson s "preview" none [] none

/-- Interface §6's `admit` result: the judged entries, the library snapshot's digest (null before
the entries), the verification profile's id. -/
def resultOf (pid : String) (snapshot : Option String) (entries : List FvdepCore.Json.Value) :
    List (String × FvdepCore.Json.Value) :=
  [("entries", .arr entries), ("snapshot", (snapshot.map .str).getD .null),
    ("verification_profile", .str pid)]

/-- The first infrastructure outcome's cause (its line = `infraLineOf`'s). -/
def infraStopOf (rs : List (Admit.Outcome × List String)) : Option Workflow.Stop :=
  rs.findSome? fun r =>
    match r.1 with
    | .infra s c _ =>
      some ⟨Workflow.publicCode c.code, s!"{s}: {c.detail}", infraLine c.code s!"{s}: {c.detail}"⟩
    | _ => none

/-- J2: a result's envelope under the profile id `pid` before its layout check; its exit = the
text's. -/
def envelopeOf (pid : String) : Judged → FvdepCore.Doc.Envelope
  | .global (.refused ss) =>
    answerOf .admit .negative none
      (resultOf pid none (ss.map fun y => entryJson y.1 "refused" (some y.2) [] none))
  | .global (.fail st) | .build st => stopOf .admit (resultOf pid none []) st.code st.detail
  | .empty => answerOf .admit .ok none (resultOf pid none [])
  | .results c id rs =>
    let result := resultOf id (some c.digest) (rs.map fun r => outcomeJson r.1)
    match infraStopOf rs with
    | some st => stopOf .admit result st.code st.detail
    | none => answerOf .admit (if rs.any fun r => r.1.isRefused then .negative else .ok) none result

/-- J2's layout check at the producer. -/
def envelope (pid : String) (j : Judged) : FvdepCore.Doc.Envelope :=
  sealed (resultOf pid none []) (envelopeOf pid j)

/-- `fvdep admit <dir> [--base <rev>] --json`: the same judging (`judge`), then the text's stderr
lines + the envelope. -/
def jsonPlan (h : ByteArray → String) (lim : Limits) (p : Judge.VProfile) (dir : String)
    (rev : Option String) : Plan UInt32 :=
  (judge h lim p dir rev).bind fun j => document j.text.2.1 (envelope p.id j)

end FvdepCore.Admit.Bridge

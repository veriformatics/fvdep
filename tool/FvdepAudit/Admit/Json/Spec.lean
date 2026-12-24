import FvdepAudit.Doc.Answer.Spec
import FvdepAudit.Grow.Admission.Spec
import FvdepAudit.Workflow.Check.Spec
import FvdepCore.Cli

/-! `fvdep admit … --json` written apart (contract `docs/contracts/U7-judge.md` Part B B8, interface
§6): the judging = the text run's (`JudgeRun`), then the text's stderr lines + the envelope of the
result; B1's command line. Shared: the judged result's text (`Judged.text`: claim `textExact`), the
envelope's layout check (`envelope`: claim `admitJsonResults`), U3 D1's `clip`. -/

namespace FvdepAudit.Admit.Json.Spec

open FvdepCore FvdepCore.Admit FvdepCore.Admit.Bridge FvdepCore.Json
open FvdepCore.Doc (clip Envelope)
open FvdepAudit.Admit.Run.Spec (Evs infraS refusedS)
open FvdepAudit.Doc.Answer.Spec (Document JsonTaken answerS stopS)
open FvdepAudit.Grow.Admission.Spec (JudgeRun)

/-- An entry's object: its claims (null: none stated), its detail lines, its subject, its reason
(null: none), its verdict's word; an identifier stands whole, a free text by U3 D1's `clip`. -/
def entryS (entry verdict : String) (reason : Option String) (details : List String)
    (claims : Value) : Value :=
  .obj
    [("claims", claims), ("details", .arr (details.map fun d => .str (clip d))),
      ("entry", .str entry),
      ("reason",
        match reason with
        | some r => .str (clip r)
        | none => .null),
      ("verdict", .str verdict)]

/-- An outcome's object: admitted | refused with its reason + details | infrastructure with its
detail + details | a preview with its claim count + each unproven claim | a preview without an
operation (claims null). -/
def outcomeS : Admit.Outcome → Value
  | .admitted s => entryS s "admitted" none [] .null
  | .refused s r ds => entryS s "refused" (some r) ds .null
  | .infra s c ds => entryS s "infrastructure" (some c.detail) ds .null
  | .preview s n us =>
    entryS s "preview" none []
      (.obj
        [("total", .int n),
          ("unproven",
            .arr (us.map fun u => .obj [("claim", .str u.1), ("reason", .str (clip u.2))]))])
  | .previewEmpty s => entryS s "preview" none [] .null

/-- Interface §6's `admit` result. -/
def resultS (pid : String) (snapshot : Option String) (entries : List Value) :
    List (String × Value) :=
  [("entries", .arr entries),
    ("snapshot",
      match snapshot with
      | some d => .str d
      | none => .null),
    ("verification_profile", .str pid)]

/-- J2 under `admit`: a judged result's envelope — a global refusal = its refused entries, exit 1; a
stop = its cause, exit 2; no entry = exit 0; the results = every judged entry in order + the
snapshot's digest, the first infrastructure outcome as the exit-2 cause, else exit 1 with a refusal,
else 0. -/
def envelopeS (pid : String) : Judged → Envelope
  | .global (.refused ss) =>
    answerS .admit .negative none
      (resultS pid none (ss.map fun y => entryS y.1 "refused" (some y.2) [] .null))
  | .global (.fail st) => stopS .admit (resultS pid none []) st.code st.detail
  | .build st => stopS .admit (resultS pid none []) st.code st.detail
  | .empty => answerS .admit .ok none (resultS pid none [])
  | .results c id rs =>
    match rs.find? fun r => infraS r.1 with
    | some (.infra s k _, _) =>
      stopS .admit (resultS id (some c.digest) (rs.map fun r => outcomeS r.1))
        (FvdepAudit.Workflow.Check.Spec.codeS k.code) (s ++ ": " ++ k.detail)
    | _ =>
      answerS .admit (if rs.any fun r => refusedS r.1 then .negative else .ok) none
        (resultS id (some c.digest) (rs.map fun r => outcomeS r.1))

/-- A complete run of `fvdep admit … --json`: the judging, then the text's stderr lines + the
envelope. -/
def AdmitJsonRun (h : ByteArray → String) (lim : Plan.Limits) (p : Judge.VProfile) (dir : String)
    (rev : Option String) (evs : Evs) (code : UInt32) : Prop :=
  ∃ evs₁ evs₂ j,
    evs = evs₁ ++ evs₂ ∧
      JudgeRun h lim p dir rev evs₁ j ∧ Document j.text.2.1 (envelope p.id j) evs₂ code

/-- An output write of `--json`: escaped stderr lines, or the envelope. -/
def JsonWriteS (e : FvdepCore.Eff) : Prop :=
  (∃ ls, e = .err (FvdepAudit.Index.Command.Spec.Out ls)) ∨ ∃ b, e = .outBytes b

/-- B1's command line: `admit` + its tokens — `--json`, the directory, `--base <rev>` on either side
of it; neither argument starts with `-`. -/
def AdmitLine (args : List String) (d : String) (r : Option String) (j : Bool) : Prop :=
  ∃ ts rest,
    args = "admit" :: ts ∧
      JsonTaken ts j rest ∧
      d.startsWith "-" = false ∧
      (rest = [d] ∧ r = none ∨
        ∃ b,
          r = some b ∧
            b.startsWith "-" = false ∧ (rest = [d, "--base", b] ∨ rest = ["--base", b, d]))

end FvdepAudit.Admit.Json.Spec

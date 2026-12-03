import FvdepCore.Index.Command
import FvdepCore.Oracle.Command
import FvdepCore.Plan
import FvdepCore.Profile.Check
import FvdepCore.Sandbox
import FvdepCore.Workflow.Adapter

/-! A differential module's pure parts (contract `docs/contracts/U8-workflow.md` C7 + C10): the
adapter step's helper arguments + limits, the request batch, and `pair` — the adapter's replies
paired by position with the requests + the pinned oracle's answers, as E7's observations: each
comparison, then the first fault. -/

namespace FvdepCore.Workflow.Differential

open FvdepCore FvdepCore.Protocol FvdepCore.Evidence FvdepCore.Workflow.Adapter

/-- C10: the cap on the adapter's whole stdout (8 MiB). -/
def replyBytes : Nat := 8388608

/-- C10: the adapter step's deadline. -/
def adapterSeconds : Nat := 60

/-- C10: the step helper's arguments — `out/` made, the staged request lines on the child's stdin,
its stdout into `out/replies` (framed whole), `RLIMIT_FSIZE` = `replyBytes` + 1 (a writer past it
dies or fails: the file then holds `replyBytes` + 1 bytes), then `argv`. -/
def helperArgs (argv : List String) : List String :=
  ["--mkdir", "out", "--stdin", "/fvdep/in/requests", "--stdout-file", "out/replies",
      "--file-bytes", toString (replyBytes + 1), "--"] ++
    argv

/-- C10: the adapter step's limits (U5 T3): `adapterSeconds`; the per-file cap one past
`replyBytes` + `/fvdep/work` = 8 × that cap (`Limits.check`: the cap also bounds each file the
adapter writes under `/tmp`); a frame holding the replies + the helper's status; 64 KiB of stderr
kept. -/
def limits : FvdepCore.Sandbox.Limits :=
  { deadline := adapterSeconds
    workBytes := 8 * (replyBytes + 1)
    tmpBytes := 268435456
    diagnosticBytes := 65536
    frameBytes := 16777216
    fileBytes := some (replyBytes + 1) }

/-- C10: a `PATH` entry the adapter step may bind — absolute, every component a plain name (no
empty, `.` or `..` one: a trailing `/` included), not `/`, outside R1's links (`/bin`, `/lib`,
`/lib64`), `/tmp` itself (a bind there would cover the private tmpfs) + every path below `/fvdep`,
`/proc`, `/dev` + `/sys`; the IO keeps those reached through no link. -/
def pathCandidate (d : String) : Bool :=
  match d.splitOn "/" with
  | "" :: c :: cs =>
    (c :: cs).all (fun x => x != "" && x != "." && x != "..") &&
      !(cs.isEmpty && ["bin", "lib", "lib64", "tmp"].contains c) &&
      !["fvdep", "proc", "dev", "sys"].contains c
  | _ => false

/-- C9 → C10: the request batch — each request line + LF, in C9's order. -/
def batch (sig : Sig) (reqs : List (List Val)) : ByteArray :=
  reqs.foldl (fun acc xs => (acc ++ requestBytes sig xs).push 0x0A) .empty

/-- Interface text of fvdep-made or adapter-made text: §1-escaped, J4's cap. -/
def cut (s : String) : String := FvdepCore.Profile.cutDetail (FvdepCore.Doc.escapeControls s)

/-- C10: a value as interface text — its canonical J text. -/
def valText (v : Val) : String :=
  cut (FvdepCore.Index.Command.textOfBytes (Json.print (encodeVal v)))

/-- C10: an input as interface text — its request's `args` as canonical J text. -/
def inputText (xs : List Val) : String :=
  cut (FvdepCore.Index.Command.textOfBytes (Json.print (.arr (xs.map encodeVal))))

/-- A rejection in a comparison (an `err` reply: its text is never compared). -/
def rejection : String := "a rejection"

/-- The oracle's answer as text (a refusal = a rejection). -/
def answerText : Reply → String
  | .ok w => valText w
  | _ => rejection

/-- E7: the adapter's reply to one input against the oracle's answer (an oracle refusal = a
rejection; an `ok` value outside the result type's encoding = its own J text, a mismatch; an
`invalid` reply never reaches it: `pairFrom` stops on one). -/
def compareOne : AdapterReply → Reply → Comparison
  | .ok v, .ok w => if v == w then .matched else .mismatch (valText v) (valText w)
  | .ok v, w => .mismatch (valText v) (answerText w)
  | .foreign v, w =>
    .mismatch (cut (FvdepCore.Index.Command.textOfBytes (Json.print v))) (answerText w)
  | .err, .ok w => .mismatch rejection (valText w)
  | .err, _ => .matched
  | _, _ => .unsupported

/-- C10: how a failed adapter process ended. -/
def endText : Workflow.AdapterEnd → String
  | .exited c => s!"exited with code {c}"
  | .signaled s => s!"was ended by signal {s}"
  | .notStarted r => s!"could not start ({r})"
  | .deadline => s!"passed its deadline of {adapterSeconds} seconds"
  | .overflow => "wrote more output than its step holds"

/-- C10: the reply lines of `b` from offset `i` (LF excluded); a nonempty final fragment = one
more line when `whole` (the process exited 0: a failed one's cut line never counts). -/
def replyLinesFrom (b : ByteArray) (whole : Bool) (i : Nat) : List ByteArray :=
  if h : i < b.size then
    have := Export.le_lineEnd b i (Nat.le_of_lt h)
    let e := Export.lineEnd b i
    if e < b.size then b.extract i e :: replyLinesFrom b whole (e + 1)
    else if whole then [b.extract i b.size] else []
  else []
termination_by b.size - i
decreasing_by omega

/-- C10: the reply lines of the adapter's stdout. -/
def replyLines (b : ByteArray) (whole : Bool) : List ByteArray := replyLinesFrom b whole 0

/-- C10 + E7: the reply lines paired by position with the requests + the oracle's answers —
each line read by `decodeReply` (a line breaking the protocol or an `invalid` reply = the fault
naming its input, nothing later), then the run's end: replies left without a request (a clean run:
`reply <n+1> answers no request`), a request left without a reply (a clean run: no reply; a failed
one: its end, naming the first unanswered input), a failed process with every input answered (its
end). `fault` = infra `adapter` naming argv[0]; `k` = the lines paired so far. -/
def pairFrom (sig : Sig) (fault : String → Obs) (adapter : Digest) (ended : Workflow.AdapterEnd)
    (clean : Bool) : List ByteArray → List (List Val) → List Reply → Nat → List Obs
  | l :: ls, r :: rs, w :: ws, k =>
    match decodeReply sig l with
    | .error .overCap => [fault s!"its reply to input {inputText r} passed {replyLineBytes} bytes"]
    | .error .notJson => [fault s!"its reply to input {inputText r} is not JSON"]
    | .error .notReply =>
      [fault s!"its reply to input {inputText r} is no reply of the adapter protocol"]
    | .ok (.invalid s) => [fault s!"it answered input {inputText r} invalid ({cut s})"]
    | .ok a =>
      .compare adapter sig.op (inputText r) (compareOne a w) ::
        pairFrom sig fault adapter ended clean ls rs ws (k + 1)
  | _ :: _, [], _, k =>
    [if clean then fault s!"reply {k + 1} answers no request" else fault (endText ended)]
  | [], r :: _, _, _ =>
    [if clean then fault s!"it gave no reply to input {inputText r}"
      else fault s!"{endText ended} before replying to input {inputText r}"]
  | _ :: _, _ :: _, [], _ => [.infra .io "the spec oracle answered fewer inputs than it was asked"]
  | [], [], _, _ => if clean then [] else [fault s!"{endText ended} after replying to every input"]

/-- C10 + E7: the adapter's run as E7's observations under its frame's digest — the named files
changed during the run → that fault; replies past `replyBytes` → that fault; else `pairFrom`'s
comparisons + fault, and a clean run without a supported comparison → that fault. Every fault =
infra `adapter` naming argv[0] (+ its stderr's first line, when the process failed); the
comparisons before a fault are kept (E7: negatives). -/
def pair (sig : Sig) (argv : List String) (reqs : List (List Val)) (oracle : List Reply)
    (o : Workflow.AdapterObs) : List Obs :=
  let clean := o.ended == .exited 0
  let tail := if clean || o.diag.isEmpty then "" else s!" (stderr: {cut o.diag})"
  let fault (m : String) : Obs := .infra .adapter s!"adapter {cut (argv.headD "")}: {m}{tail}"
  if o.after != some o.frame then [fault "the adapter's files changed during the check"]
  else
    if replyBytes < o.replies.size then [fault s!"its replies passed {replyBytes} bytes"]
    else
      let os := pairFrom sig fault o.frame o.ended clean (replyLines o.replies clean) reqs oracle 0
      if os.all (fun x => x matches .compare _ _ _ .unsupported) then
        os ++ [fault "it answered no input with a supported reply"]
      else os

end FvdepCore.Workflow.Differential

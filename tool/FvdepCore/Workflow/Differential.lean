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
`invalid` reply never reaches it: `pairedFrom` stops on one). -/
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

/-- C10's faults of the adapter's run, typed (its observation's text = `faultText`: tested
presentation). -/
inductive Fault where
  | changed
  | over
  | line (input : List Val) (why : ReplyFault)
  | invalid (input : List Val) (reason : String)
  | extra (n : Nat)
  | endedAll
  | missing (input : List Val)
  | endedBefore (input : List Val)
  | noneSupported

/-- E7's observations of the adapter's run, typed: a paired position (the request, the adapter's
reply, the oracle's answer), a fault of the adapter, or the oracle answering fewer inputs than a
paired line needs (fvdep's own fault). -/
inductive Paired where
  | cmp (input : List Val) (reply : AdapterReply) (answer : Reply)
  | fault (f : Fault)
  | oracleShort

/-- C10 + E7: the reply lines paired by position with the requests + the oracle's answers — each
line read by `decodeReply` (a line breaking the protocol or an `invalid` reply = the fault naming
its input, nothing later), then the run's end: lines left without a request (a clean run: reply
`k + 1` answers no request; a failed one: its end after replying to every input), a request left
without a line (a clean run: no reply to it; a failed one: its end before it), a failed process
with every input answered (its end after replying to every input). `k` = the lines paired so far.
-/
def pairedFrom (sig : Sig) (clean : Bool) :
    List ByteArray → List (List Val) → List Reply → Nat → List Paired
  | l :: ls, r :: rs, w :: ws, k =>
    match decodeReply sig l with
    | .error e => [.fault (.line r e)]
    | .ok (.invalid s) => [.fault (.invalid r s)]
    | .ok a => .cmp r a w :: pairedFrom sig clean ls rs ws (k + 1)
  | _ :: _, [], _, k => [.fault (if clean then .extra (k + 1) else .endedAll)]
  | [], r :: _, _, _ => [.fault (if clean then .missing r else .endedBefore r)]
  | _ :: _, _ :: _, [], _ => [.oracleShort]
  | [], [], _, _ => if clean then [] else [.fault .endedAll]

/-- C10 + E7: the adapter's run as typed observations — the named files changed → that fault;
replies past `replyBytes` → that fault; else `pairedFrom` over the reply lines, and a run whose
observations are all unsupported comparisons (none included) gets the fault that none is
supported (a failed run always ends on a fault: only a clean run gets it). -/
def paired (sig : Sig) (reqs : List (List Val)) (oracle : List Reply) (o : Workflow.AdapterObs) :
    List Paired :=
  let clean := o.ended == .exited 0
  if o.after != some o.frame then [.fault .changed]
  else
    if replyBytes < o.replies.size then [.fault .over]
    else
      let ps := pairedFrom sig clean (replyLines o.replies clean) reqs oracle 0
      if ps.all (· matches .cmp _ .unsupported _) then ps ++ [.fault .noneSupported] else ps

/-- C10's fault texts (`ended` = how the process ended). -/
def faultText (ended : Workflow.AdapterEnd) : Fault → String
  | .changed => "the adapter's files changed during the check"
  | .over => s!"its replies passed {replyBytes} bytes"
  | .line r .overCap => s!"its reply to input {inputText r} passed {replyLineBytes} bytes"
  | .line r .notJson => s!"its reply to input {inputText r} is not JSON"
  | .line r .notReply => s!"its reply to input {inputText r} is no reply of the adapter protocol"
  | .invalid r s => s!"it answered input {inputText r} invalid ({cut s})"
  | .extra n => s!"reply {n} answers no request"
  | .endedAll => s!"{endText ended} after replying to every input"
  | .missing r => s!"it gave no reply to input {inputText r}"
  | .endedBefore r => s!"{endText ended} before replying to input {inputText r}"
  | .noneSupported => "it answered no input with a supported reply"

/-- C10 + E7: a typed observation as E7's `Obs` under the frame's digest (a comparison's fields
claimed: `renderKind`; the fault texts = tested presentation) — a comparison = `compareOne` naming
its input; a fault = infra `adapter` naming argv[0] (+ its
stderr's first line, when the process failed); the oracle's shortfall = infra `io`. -/
def render (sig : Sig) (argv : List String) (o : Workflow.AdapterObs) : Paired → Obs
  | .cmp r a w => .compare o.frame sig.op (inputText r) (compareOne a w)
  | .fault f =>
    let tail := if o.ended == .exited 0 || o.diag.isEmpty then "" else s!" (stderr: {cut o.diag})"
    .infra .adapter s!"adapter {cut (argv.headD "")}: {faultText o.ended f}{tail}"
  | .oracleShort => .infra .io "the spec oracle answered fewer inputs than it was asked"

/-- C10 + E7: the adapter's run as E7's observations: `paired`'s, each rendered; the comparisons
before a fault are kept (E7: negatives). -/
def pair (sig : Sig) (argv : List String) (reqs : List (List Val)) (oracle : List Reply)
    (o : Workflow.AdapterObs) : List Obs := (paired sig reqs oracle o).map (render sig argv o)

end FvdepCore.Workflow.Differential

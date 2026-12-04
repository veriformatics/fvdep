import FvdepAudit.Protocol.Spec
import FvdepCore.Workflow.Differential

/-! C10 + E7's pairing of the adapter's run, written apart (contract `docs/contracts/U8-workflow.md`
C10): the reply lines (`replyLinesS`), one relation constructor per sentence of C10 (`Pairs`), the
run's checks around them (`PairRun`), an input's display text (`inputTextS`: E7's comparison key);
the rest of a typed observation's text = `Differential.render` (tested presentation). -/

namespace FvdepAudit.Workflow.Differential.Spec

open FvdepCore FvdepCore.Protocol FvdepCore.Workflow.Adapter
open FvdepCore.Workflow.Differential (Fault Paired)

/-- C10's reply lines of the adapter's stdout `b`: the LF-separated segments — each one an LF ends
= a line; the final one (no LF after it) = a line once the process exited 0 + it is not empty. -/
def replyLinesS (b : List UInt8) (whole : Bool) : List (List UInt8) :=
  if whole then FvdepAudit.Protocol.Spec.linesSpec b
  else (FvdepAudit.Protocol.Spec.segments b).dropLast

/-- C10's pairing of reply line `i` with request `i` + the oracle's answer `i` (`clean` = the
process exited 0, `k` = the lines paired before). -/
inductive Pairs (sig : Sig) (clean : Bool) :
    List ByteArray → List (List Val) → List Reply → Nat → List Paired → Prop
  /-- A line read as a reply other than `invalid` = its comparison, then the rest. -/
  |
  cmp (l : ByteArray) (L : List ByteArray) (r : List Val) (R : List (List Val)) (w : Reply)
    (W : List Reply) (k : Nat) (a : AdapterReply) (os : List Paired) :
    decodeReply sig l = .ok a →
      (∀ s, a ≠ .invalid s) →
      Pairs sig clean L R W (k + 1) os →
      Pairs sig clean (l :: L) (r :: R) (w :: W) k (.cmp r a w :: os)
  /-- A line breaking the protocol = its fault naming its input; nothing later. -/
  |
  line (l : ByteArray) (L : List ByteArray) (r : List Val) (R : List (List Val)) (w : Reply)
    (W : List Reply) (k : Nat) (e : ReplyFault) :
    decodeReply sig l = .error e → Pairs sig clean (l :: L) (r :: R) (w :: W) k [.fault (.line r e)]
  /-- An `invalid` reply = its fault naming its input; nothing later. -/
  |
  invalid (l : ByteArray) (L : List ByteArray) (r : List Val) (R : List (List Val)) (w : Reply)
    (W : List Reply) (k : Nat) (s : String) :
    decodeReply sig l = .ok (.invalid s) →
      Pairs sig clean (l :: L) (r :: R) (w :: W) k [.fault (.invalid r s)]
  /-- A line past the requests: a clean run = reply `k + 1` answers no request; a failed one = its
  end after replying to every input. -/
  |
  extra (l : ByteArray) (L : List ByteArray) (W : List Reply) (k : Nat) :
    Pairs sig clean (l :: L) [] W k [.fault (if clean then .extra (k + 1) else .endedAll)]
  /-- A request without a line: a clean run = no reply to it; a failed one = its end before it. -/
  |
  missing (r : List Val) (R : List (List Val)) (W : List Reply) (k : Nat) :
    Pairs sig clean [] (r :: R) W k [.fault (if clean then .missing r else .endedBefore r)]
  /-- A line + its request without an answer of the oracle = fvdep's own fault. -/
  |
  short (l : ByteArray) (L : List ByteArray) (r : List Val) (R : List (List Val)) (k : Nat) :
    Pairs sig clean (l :: L) (r :: R) [] k [.oracleShort]
  /-- Every request answered by a line: a clean run ends there; a failed one = its end after
  every input. -/
  |
  done (W : List Reply) (k : Nat) :
    Pairs sig clean [] [] W k (if clean then [] else [.fault .endedAll])

/-- C10 + E7: the adapter's run `o` as typed observations — the named files changed (their digest
after the run ≠ the frame's) = that fault alone; replies past 8 MiB = that fault alone; else
`Pairs` over the reply lines + the requests + the oracle's answers, and observations that are all
unsupported comparisons (none included) get the fault that no input has a supported reply. -/
def PairRun (sig : Sig) (reqs : List (List Val)) (oracle : List Reply)
    (o : FvdepCore.Workflow.AdapterObs) (ps : List Paired) : Prop :=
  if o.after ≠ some o.frame then ps = [.fault .changed]
  else
    if 8388608 < o.replies.size then ps = [.fault .over]
    else
      ∃ qs,
        Pairs sig (decide (o.ended = .exited 0))
            ((replyLinesS o.replies.data.toList (decide (o.ended = .exited 0))).map fun l =>
              ⟨l.toArray⟩)
            reqs oracle 0 qs ∧
          ps =
            if qs.all fun p => p matches .cmp _ .unsupported _ then qs ++ [.fault .noneSupported]
            else qs

/-- C10 + E7: an input's display text — its request's `args` as canonical J text (the array of the
values' encodings), §1-escaped, cut at J4's cap. E7 keys a comparison by (op, this text, the
comparison) ⇒ two requests share a key only when these texts agree (a cut at the cap can make two
agree). The escape + the cut = the shared helpers `escapeControls` (§1's spelling) + `cutDetail`
(J4's longest prefix; its bound = `detailBytes`): their exact bytes are tested, not restated here.
-/
def inputTextS (xs : List Val) : String :=
  FvdepCore.Profile.cutDetail
    (FvdepCore.Doc.escapeControls
      (FvdepCore.Index.Command.textOfBytes (Json.print (.arr (xs.map encodeVal)))))

end FvdepAudit.Workflow.Differential.Spec

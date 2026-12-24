import FvdepCore.Doc
import FvdepCore.Index.Command

/-! The `--json` writes the reports share (interface §1 + §6; contract
`docs/contracts/U8-workflow.md` J1 + J2): an answer's envelope behind J2's layout check (`sealed`),
a stop's, + the writes that carry either — text (`json` false) or the envelope as the last write. -/

namespace FvdepCore.Doc.Answer

open FvdepCore FvdepCore.Doc
open FvdepCore.Status (Exit)
open FvdepCore.Index.Command (lines)

/-- J1: an envelope on stdout = its canonical J text (U3 J4) + LF. -/
def jsonLine (e : Envelope) : ByteArray := (FvdepCore.Json.print e.toJson).push 0x0A

/-- J2's layout check at the producer: a document outside schema 1's layout = fvdep's own fault —
`internal`, exit 2, the command's default result `empty`, no trusted base, the served commit kept.
-/
def sealed (empty : List (String × FvdepCore.Json.Value)) (e : Envelope) : Envelope :=
  if e.wellFormed then e
  else
    { e with
      exit := .failure
      error := some ⟨.internal, "the --json document does not fit schema 1"⟩
      result := empty
      status := ⟨e.status.commit, none, none⟩
      trusted := [] }

/-- J2: an answer's envelope before its layout check — the served library commit (none = no snapshot
read) as the status snapshot's commit, no trusted base. -/
def answerOf (cmd : Command) (exit : Exit) (commit : Option FvdepCore.Ids.Commit)
    (result : List (String × FvdepCore.Json.Value)) : Envelope :=
  { command := cmd
    exit
    error := none
    result
    status := ⟨commit, none, none⟩
    trusted := [] }

/-- J2: a stop's envelope — its cause, what completed (`result`), no status snapshot. -/
def stopOf (cmd : Command) (result : List (String × FvdepCore.Json.Value)) (code : PublicCode)
    (detail : String) : Envelope :=
  { command := cmd
    exit := .failure
    error := some ⟨code, detail⟩
    result
    status := ⟨none, none, none⟩
    trusted := [] }

/-- J1: `--json`'s writes — the stderr lines (when any), then the envelope (the last write: a failed
stderr write leaves no envelope, interface §2), its exit. -/
def document (err : List String) (e : Envelope) : Plan UInt32 :=
  let doc : Plan UInt32 := .step (.outBytes (jsonLine e)) fun _ => .pure e.exit.code
  if err.isEmpty then doc else .step (.err (lines err)) fun _ => doc

/-- An answer's writes: text = its lines on stdout, exit 0; `json` = its envelope. -/
def write (json : Bool) (e : Envelope) (ls : List String) : Plan UInt32 :=
  if json then document [] e else .step (.out (lines ls)) fun _ => .pure 0

/-- A stop's writes: its line on stderr, exit 2; `json`: then its envelope. -/
def stop (json : Bool) (e : Envelope) (line : String) : Plan UInt32 :=
  if json then document [line] e else FvdepCore.Index.Command.stop [line] 2

end FvdepCore.Doc.Answer

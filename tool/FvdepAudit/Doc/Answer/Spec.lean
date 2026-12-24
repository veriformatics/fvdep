import FvdepAudit.Index.Command.Spec
import FvdepCore.Doc.Answer

/-! `--json` written apart (interface §1 + §6; contract `docs/contracts/U8-workflow.md` J1 + J2):
the option among a command's tokens (`JsonTaken`), the writes that carry an envelope (`Document`,
`Written`, `Stopped`), an answer's + a stop's envelope + the producer's layout check (`SealedS`).
Shared with the shipped code: `jsonLine` (its bytes: claim `jsonLineExact`), `wellFormed` (claim
`envelopeCheck`), the line rule (`Out`). -/

namespace FvdepAudit.Doc.Answer.Spec

open FvdepCore FvdepCore.Doc
open FvdepCore.Doc.Answer (jsonLine)
open FvdepCore.Status (Exit)
open FvdepAudit.Index.Command.Spec (Out)

abbrev Evs := List (FvdepCore.Eff × FvdepCore.Response)

/-- An option that takes the next token as its value. -/
def Valued (o : String) : Prop := o = "--project" ∨ o = "--base"

/-- Interface §1: `--json` read from a command's tokens `ts` — `j` = it occurs before a standalone
`--` as a token of its own (never as an option's value); `r` = the tokens without its first such
occurrence. -/
inductive JsonTaken : List String → Bool → List String → Prop
  | done : JsonTaken [] false []
  | sep (rest : List String) : JsonTaken ("--" :: rest) false ("--" :: rest)
  | json (rest : List String) : JsonTaken ("--json" :: rest) true rest
  |
  valued (o d : String) (rest : List String) (j : Bool) (r : List String) :
    Valued o → JsonTaken rest j r → JsonTaken (o :: d :: rest) j (o :: d :: r)
  | last (o : String) : Valued o → JsonTaken [o] false [o]
  |
  other (x : String) (rest : List String) (j : Bool) (r : List String) :
    x ≠ "--" → x ≠ "--json" → ¬Valued x → JsonTaken rest j r → JsonTaken (x :: rest) j (x :: r)

/-- J1: `--json`'s writes — the stderr lines (when any), then the envelope, the last write; the exit
= the envelope's. -/
def Document (err : List String) (e : Envelope) (evs : Evs) (code : UInt32) : Prop :=
  evs = (if err = [] then [] else [(.err (Out err), .done)]) ++ [(.outBytes (jsonLine e), .done)] ∧
    code = e.exit.code

/-- An answer: text = its lines on stdout, exit 0; `json` = its envelope alone. -/
def Written (json : Bool) (e : Envelope) (ls : List String) (evs : Evs) (code : UInt32) : Prop :=
  if json then Document [] e evs code else evs = [(.out (Out ls), .done)] ∧ code = 0

/-- A stop: its line on stderr, exit 2; `json`: then its envelope. -/
def Stopped (json : Bool) (e : Envelope) (line : String) (evs : Evs) (code : UInt32) : Prop :=
  if json then Document [line] e evs code else evs = [(.err (Out [line]), .done)] ∧ code = 2

/-- J2: an answer's envelope — no error, the served library commit as the status snapshot's (none =
no snapshot read), never fetched, no trusted base. -/
def answerS (cmd : Command) (exit : Exit) (commit : Option FvdepCore.Ids.Commit)
    (result : List (String × FvdepCore.Json.Value)) : Envelope :=
  { command := cmd
    exit
    error := none
    result
    status := ⟨commit, none, none⟩
    trusted := [] }

/-- J2: a stop's envelope — exit 2, its cause, what completed, no status snapshot. -/
def stopS (cmd : Command) (result : List (String × FvdepCore.Json.Value)) (code : PublicCode)
    (detail : String) : Envelope :=
  { command := cmd
    exit := .failure
    error := some ⟨code, detail⟩
    result
    status := ⟨none, none, none⟩
    trusted := [] }

/-- J2's layout check: the printed envelope `e'` is well-formed always, = `e` whenever `e` is, else
fvdep's `internal` fault (exit 2, the default result `empty`, the served commit kept). -/
def SealedS (empty : List (String × FvdepCore.Json.Value)) (e e' : Envelope) : Prop :=
  e'.wellFormed = true ∧
    (e.wellFormed = true → e' = e) ∧
    (e.wellFormed = false →
      e'.command = e.command ∧
        e'.exit = .failure ∧
        e'.error.map (·.code) = some .internal ∧
        e'.result = empty ∧ e'.trusted = [] ∧ e'.status = ⟨e.status.commit, none, none⟩)

end FvdepAudit.Doc.Answer.Spec

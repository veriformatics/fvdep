import FvdepCore.Workflow.Check

/-! `fvdep lock [--json]` as a plan (contract `docs/contracts/U8-workflow.md` K1 + K2, W1, J): Q1's
project, then the writer lock (held through every effect of the plan's rest), then `check`'s chain
over every manifest module (C2 from the project directory on, each entry, the clock once — an
answer outside D2's UTC = `clockStopped`: the loop's exit-2 causes, then `clockStop`), P9's
decision and — every fresh result meeting the saved
policy — the commit step: one receipt per module, the lock's canonical bytes, one `replace` of
`fvdep.lock`, before every result write (stdout, the envelope; Q6's Lake-pin warning precedes it on
stderr). A refusal or a stop before the replace writes nothing; a failed replace leaves the old or
the new bytes (U3 F2). -/

namespace FvdepCore.Workflow.Lock

open FvdepCore FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow.Check
open FvdepCore.Doc.Answer (jsonLine)
open FvdepCore.Project (selectProject)
open FvdepCore.Index.Command (lines)

/-- K1: a parsed `lock` line — `--json`, `--project <dir>`. -/
structure Args where
  json : Bool := false
  project : Option String := none
  deriving DecidableEq, Repr

/-- Interface §2's line while another fvdep command holds the writer lock. -/
def busyLine : String :=
  "Another fvdep command is writing this project. Wait for it to finish, then run the command " ++
    "again."

/-- The writer lock's file in `dir`. -/
def guardFile (dir : String) : String := s!"{dir}/.fvdep-writer.lock"

/-- K1: the guard's answer as a stop (`none` = held): another writer = `busy` + §2's line; a node
that is no regular file (never opened) or a fault = `io` naming the lock file. -/
def guardStop (dir : String) : GuardObs → Option Stop
  | .held => none
  | .busy => some (.plain .busy busyLine)
  | .nonregular k => some (.infra .io (irregular (guardFile dir) k))
  | .fault r => some (.infra .io s!"{guardFile dir}: {r}")

/-- What the commit step did: P9 refused (nothing written), `fvdep.lock` replaced (its module
count), or a stop inside the step (a module without a receipt, a lock outside schema 1 or over
1 MiB, a failed replace). -/
inductive Commit where
  | refused
  | wrote (n : Nat)
  | failed (st : Stop)

/-- Interface §3's last line of a `lock` that wrote. -/
def wroteLine (n : Nat) : String := s!"Wrote fvdep.lock ({n} modules)"

/-- Interface §2's line of a failed commit step. -/
def commitLine (f : ProjectFile) (e : String) : String :=
  s!"Could not finish writing {fileName f}: {e}. Run \"fvdep status\" to see the state."

/-- J2's `wrote`: `fvdep.lock` after an acknowledged replace alone. -/
def wroteJson : Commit → List FvdepCore.Json.Value
  | .wrote _ => [.str "fvdep.lock"]
  | _ => []

/-- J2 under `lock`: the report's envelope before its layout check — `check`'s (each module's
`lock` field null: the report takes no lock) under the command `lock` with J2's `wrote`; a stop
inside the commit step = exit 2 + its cause (a commit step runs only when no module failed, so no
earlier cause stands before it). -/
def envelopeOf (r : Report) (k : Commit) : FvdepCore.Doc.Envelope :=
  let e := Check.envelopeOf r
  let base : FvdepCore.Doc.Envelope :=
    { e with
      command := .lock
      result :=
        [("library", .null), ("modules", .arr (r.modules.map ModReport.toJson)),
          ("wrote", .arr (wroteJson k))] }
  match k with
  | .failed st =>
    { base with
      exit := .failure
      error := some (e.error.getD ⟨st.code, st.detail⟩) }
  | _ => base

/-- J1 + J2 under `lock`: the envelope after J2's layout check. -/
def envelope (r : Report) (k : Commit) : FvdepCore.Doc.Envelope :=
  checked (envelopeOf r k) (receiptsOk r)

/-- J1 under `lock`: a stop's envelope (no status reported). -/
def stopEnvelope (st : Stop) : FvdepCore.Doc.Envelope :=
  { Check.stopEnvelope none st with command := .lock }

/-- A stop: its line on stderr, exit 2; `--json` (J1): then its envelope, the last write. -/
def stopped (json : Bool) (st : Stop) : Plan UInt32 :=
  if json then
    .step (.err (lines [st.line])) fun _ =>
      .step (.outBytes (jsonLine (stopEnvelope st))) fun _ => .pure 2
  else FvdepCore.Index.Command.stop [st.line] 2

/-- O2 + J2 under `lock`: the clock's refusal after the loop keeps the loop's exit-2 causes `errs`
(manifest order): each one's line, then the clock's, on stderr, exit 2, no replace; `--json` (J1):
then the stop envelope of the earliest cause (J2), the last write. -/
def clockStopped (json : Bool) (errs : List Stop) : Plan UInt32 :=
  let ls := (errs ++ [clockStop]).map (·.line)
  if json then
    .step (.err (lines ls)) fun _ =>
      .step (.outBytes (jsonLine (stopEnvelope (errs.headD clockStop)))) fun _ => .pure 2
  else FvdepCore.Index.Command.stop ls 2

/-- The text a `lock` writes after its commit step: stdout = the blocks (+ §3's `Wrote` line
after a commit), stderr = the exit-2 causes (+ a failed step's line), the exit (2 after a failed
step, else the report's). -/
def texts (r : Report) (k : Commit) : List String × List String × UInt32 :=
  match k with
  | .refused => present r
  | .wrote n => ((present r).1 ++ [wroteLine n], (present r).2.1, (present r).2.2)
  | .failed st => ((present r).1, (present r).2.1 ++ [st.line], 2)

/-- K1 + K2's writes, after the commit step (the lock's bytes land before any of them): text —
stdout, then stderr when it holds a line; `--json` (J1) — that stderr, then the envelope, the
last write. -/
def finish (json : Bool) (r : Report) (k : Commit) : Plan UInt32 :=
  if json then
    let last : Plan UInt32 :=
      .step (.outBytes (jsonLine (envelope r k))) fun _ => .pure (envelope r k).exit.code
    if (texts r k).2.1.isEmpty then last else .step (.err (lines (texts r k).2.1)) fun _ => last
  else
    .step (.out (lines (texts r k).1)) fun _ =>
      FvdepCore.Index.Command.stop (texts r k).2.1 (texts r k).2.2

/-- K1: the lock a commit writes — the pin + each module's fresh receipt (U2 P3), ids ascending
(D4); `none` = a module without a receipt. -/
def lockOf (c : Ctx) (t : String) (outs : List (FvdepCore.Manifest.Entry × ModOut)) : Option Lock :=
  (outs.mapM fun x => freshOf c t x.2).map fun rs => (⟨c.mf.library, rs⟩ : Lock).normalize

/-- K1 + K2 after the clock: P9's decision over the fresh results, then the commit step — the
receipts, the lock within schema 1 + 1 MiB, one `replace` (U2 X2) — then the writes. No write
precedes the decision; a refusal or a stop before the replace writes nothing (a failed replace: U3
F2's old or new bytes); a clock answer outside D2's UTC = `clockStopped` over the loop's exit-2
causes. -/
def commit (json : Bool) (c : Ctx) (t : String) (outs : List (FvdepCore.Manifest.Entry × ModOut)) :
    Plan UInt32 :=
  if !FvdepCore.Doc.isUtc t then clockStopped json (outs.filterMap fun x => errOf x.1 x.2)
  else
    let r := report { c with lock := none } t outs
    let rs := outs.map fun x => (resultOf x.2, retraction c.status x.1.decl.module x.1.decl.version)
    match lockDecision c.mf.policy rs with
    | .refuse _ => finish json r .refused
    | .commit =>
      match lockOf c t outs with
      | none =>
        finish json r
          (.failed (.plain .internal "internal: a module that meets the policy has no receipt"))
      | some lk =>
        if !lk.wellFormed then
          finish json r (.failed (.plain .internal "internal: the lock does not fit schema 1"))
        else
          if lockBytes < (FvdepCore.Doc.encodeLock lk).size then
            finish json r (.failed (.infra .schema "fvdep.lock would pass 1 MiB"))
          else
            (commitFiles [(.lock, FvdepCore.Doc.encodeLock lk)]).bind fun
              | none => finish json r (.wrote lk.entries.length)
              | some (f, e) =>
                finish json r (.failed ⟨.commitIo, s!"{fileName f}: {e}", commitLine f e⟩)

/-- After the guard: C2 from the project directory over every manifest module, each entry, the
clock once (the receipts' check time), then the commit step. -/
def body (h : ByteArray → String) (lim : Limits) (a : Args) (dir : String) : Plan UInt32 :=
  (fromDir lim
        { ids := []
          json := a.json
          project := a.project } dir).bind
    fun
    | .error st => stopped a.json st
    | .ok c =>
      (loop h lim c 0 c.entries).bind fun outs =>
        ask .clock Workflow.Response.clock? (stopped a.json (internalStop "the clock"))
          (commit a.json c · outs)

/-- `fvdep lock [--json]` (`h` = the digest function; IO: SHA-256 hex): Q1's project, K1's guard
(its refusal = a stop, before the manifest is read), then `body`. -/
def plan (h : ByteArray → String) (lim : Limits) (a : Args) : Plan UInt32 :=
  .step (.project a.project) fun
    | .project seen =>
      match projectDir (selectProject seen) with
      | .error st => stopped a.json st
      | .ok dir =>
        ask (.guard dir) Workflow.Response.guard? (stopped a.json (internalStop "the writer lock"))
          fun g =>
          match guardStop dir g with
          | some st => stopped a.json st
          | none => body h lim a dir
    | _ => stopped a.json (internalStop "the project observation")

/-- Human-facing usage text of `fvdep lock`. -/
def usage : String :=
  "Usage: fvdep lock [--json] [--project <dir>]\n\n" ++
    "Checks every module of fvdep.toml against the library commit that it pins.\n" ++
    "If every module meets the proof policy of fvdep.toml, writes fvdep.lock.\n" ++
    "If a module does not meet the policy, fvdep.lock does not change.\n\n" ++
    "Options:\n" ++
    "  --json           Print the result as one JSON document (schema 1).\n" ++
    "  --project <dir>  Use the project in <dir> (before or after the command).\n" ++
    "  --help           Show this help.\n"

end FvdepCore.Workflow.Lock

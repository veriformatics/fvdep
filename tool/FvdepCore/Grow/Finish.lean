import FvdepCore.Grow.Download
import FvdepCore.Grow.Drop

/-! `fvdep-grow finish <n> --decline <reason>` | `--abandon <reason>` (A6) + `fvdep-grow attach <n>`
(A8) = one plan over the mode (contract `docs/contracts/U13-growth.md` A2, A4, A6, A8, B6, F1, F3,
R3, S7): S1's root (created when absent); the preflight — S4's state (damaged = `io`; absent = the
empty state), S5's settings, the clock (B6), then attempt `n` past A4's fence at that reading
(`attach`: A8's exception, an ended attempt other than `superseded`; a refusal reads no drop) —;
F3's listings of the attempt's `inputs/`, `record/` + `record/files/`; R3's intake (`Drop`); then
A2's commit (F1's floor there: no staging): under the lock A4 again at the commit's clock reading,
R3's comparison with the re-read attempt's recorded files, `step`'s change (`.close` | `.attach`:
the 64 files), the attempt's unnamed files removed (F3, judged against the next state's attempt),
the new files copied into `record/files/`, the state, then the lines. An `attach` recording no new
file writes nothing (A8: the state only when a file is new). -/

namespace FvdepCore.Grow.Finish

open FvdepCore FvdepCore.Grow

/-- A6's two ends (their reasons) + A8. -/
inductive Mode where
  | decline (reason : String)
  | abandon (reason : String)
  | attach

/-- A4 + A8: `attach` passes the fence on an ended attempt other than `superseded`. -/
def Mode.attaches : Mode → Bool
  | .attach => true
  | _ => false

/-- The mode's change of attempt `n` with the new files `fs`. -/
def Mode.move (n : Nat) (fs : List Rec) : Mode → Move
  | .decline why => .close n (.declined why) fs
  | .abandon why => .close n (.abandoned why) fs
  | .attach => .attach n fs

/-- S7 + A8: the 65th `files` entry. -/
def filesText (n : Nat) : String := s!"io: attempt {n} holds 64 files"

/-- The mode's lines: A6's one line (the attempt's key, the end + its reason), A8's one per new
file. -/
def lines (n : Nat) (key : String) (new : List Drop.Item) : Mode → List String
  | .decline why => [s!"ATTEMPT {n} {key} declined: {why}"]
  | .abandon why => [s!"ATTEMPT {n} {key} abandoned: {why}"]
  | .attach => new.map Drop.line

/-- At the commit (the re-read state `st`, B6's reading `now`): A4 for the mode, R3's comparison
with attempt `n`'s recorded files, then `step`'s change; the write = the attempt's unnamed files
removed (judged against the next state's attempt: the new copies named), the new copies, the
state + the lines — an `attach` with no new file keeps everything. -/
def decide (cfg : Config) (m : Mode) (n : Nat) (items : List Drop.Item) (d : Overview.Dirs)
    (st : State) (now : Nat) : Choice :=
  match fence m.attaches st.attempts n now with
  | .error s => .stop [fenceText n s] 2
  | .ok a =>
    match Drop.fresh a.files items with
    | .error l => .stop [l] 2
    | .ok new =>
      match step cfg st now (m.move n (Drop.recs new)) with
      | .error (.fenced _ s) => .stop [fenceText n s] 2
      | .error (.files _) => .stop [filesText n] 2
      | .error _ => .stop [internalText "the change"] 2
      | .ok next =>
        if m.attaches && new.isEmpty then .keep []
        else
          match next.attempts.find? (·.n == n) with
          | some a' =>
            .write next (Download.removals a' d ++ Drop.copies n new) [] (lines n a.target new m)
          | none => .stop [internalText "the attempt"] 2

/-! ## The plan -/

/-- Past the preflight: F3's listings of attempt `n`'s directories, R3's intake, then A2's commit
(every read its premise; F1's floor at the commit) deciding `decide`. -/
def admitted (sha : ByteArray → String) (root : String) (cfg : Config) (m : Mode) (n : Nat) :
    Plan Outcome :=
  Overview.dirsOf root n fun d =>
    Drop.intake sha root n fun items =>
      commitOn root ⟨some cfg.minFree, true⟩ (fun _ => true)
        (.pure (refusal [internalText "the state's read"])) (decide cfg m n items d)

/-- The preflight over the state `st`: S5's settings, the clock (B6), A4's fence for the mode at
its reading (a refusal = its line), then `admitted`. -/
def fromState (sha : ByteArray → String) (root : String) (m : Mode) (n : Nat) (st : State) :
    Plan Outcome :=
  withConfig root .pure fun cfg =>
    ask .now Response.now? (.pure (refusal [internalText "the clock"])) fun now =>
      match clockStop st now with
      | some l => .pure (refusal [l])
      | none =>
        match fence m.attaches st.attempts n now with
        | .error s => .pure (refusal [fenceText n s])
        | .ok _ => admitted sha root cfg m n

/-- Over the state root: S4's state (damaged = `io`; absent = the empty state), then
`fromState`. -/
def run (sha : ByteArray → String) (root : String) (m : Mode) (n : Nat) : Plan Outcome :=
  .step (.file root "state.json" stateCap) fun
    | .file o =>
      match readState o with
      | .damaged why => .pure (refusal [damagedText root why])
      | .absent => fromState sha root m n State.empty
      | .valid st => fromState sha root m n st
    | _ => .pure (refusal [internalText "the state's read"])

/-- `fvdep-grow finish` | `attach` (A6, A8): S1's root (created when absent), `run`, the writes. -/
def plan (sha : ByteArray → String) (m : Mode) (n : Nat) : Plan UInt32 :=
  (rooted true).bind fun
    | .dir root => (run sha root m n).bind emit
    | .absent _ => emit (refusal [internalText "the root"])
    | .stop o => emit o

end FvdepCore.Grow.Finish

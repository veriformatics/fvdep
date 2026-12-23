import FvdepAudit.Grow.Download.Spec
import FvdepAudit.Grow.Drop.Spec
import FvdepCore.Grow.Finish

/-! `fvdep-grow finish <n> --decline <reason>` | `--abandon <reason>` (A6) + `fvdep-grow attach <n>`
(A8) written apart, one relation over the mode (contract `docs/contracts/U13-growth.md` A2, A4,
A6, A8, B6, F1, F3, R3, S1, S4, S5, S7): S1's root (created when absent); S4's state read (damaged
= `io`; absent = the empty state); S5's settings; the clock (B6); A4's fence for the mode at that
reading (`FenceS`; `attach`: A8's exception, an ended attempt other than `superseded`; a refusal
= its line, no other effect); F3's three listings of the attempt (`ListRun`); R3's intake
(`DropS`); then A2's commit (`CommitOnRun`, every read its premise; F1's floor there: no staging)
deciding `decideS` — A4 again at the commit's reading, R3's comparison with the re-read attempt's
recorded files (`freshS`), the mode's change (`stepS`: `finish` ends the attempt, `attach`
records the new files; the 65th file refused), an `attach` with no new file writing nothing (A8:
the state only when a file is new), else the next state's attempt's unnamed entries removed
(`removalsS`) + the new files copied (`copiesS`). Shared with the shipped code: the fence at the
commit (`fence`: `fenceDecision`), the texts + the lines (tested presentation). -/

namespace FvdepAudit.Grow.Finish.Spec

open FvdepCore FvdepCore.Grow
open FvdepCore.Grow.Finish (Mode filesText lines)
open FvdepCore.Grow.Overview (Dirs)
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Move.Spec FvdepAudit.Grow.Overview.Spec
  FvdepAudit.Grow.Download.Spec FvdepAudit.Grow.Drop.Spec

/-! ## The mode -/

/-- A4 + A8: the fence's mode — `attach` alone passes an ended attempt other than
`superseded`. -/
def attachesS : Mode → Bool
  | .attach => true
  | .decline _ => false
  | .abandon _ => false

/-- A6 + A8: the mode's change of attempt `n` with the new files `fs` — `finish` ends it
(`declined` | `abandoned`, the reason whole), `attach` records them. -/
def moveS (n : Nat) (fs : List Rec) : Mode → Move
  | .decline why => .close n (.declined why) fs
  | .abandon why => .close n (.abandoned why) fs
  | .attach => .attach n fs

/-! ## The commit -/

/-- A6 + A8 at the commit (the re-read state `st`, B6's reading `now`): A4 for the mode (`fence`:
a refusal = its line), R3's comparison of the items with the attempt's recorded files (`freshS`: a
changed file = its line), the mode's change over the new files (`stepS`: the fence's line, the
65th file = `holds 64 files`, else internal); an `attach` with no new file = nothing written;
else the next state, its attempt `n`'s unnamed entries removed (`removalsS`) + the new files
copied (`copiesS`), no ref, the mode's lines. -/
noncomputable def decideS (cfg : Config) (m : Mode) (n : Nat) (items : List Drop.Item) (d : Dirs)
    (st : State) (now : Nat) : Choice :=
  match fence (attachesS m) st.attempts n now with
  | .error s => .stop [fenceText n s] 2
  | .ok a =>
    match freshS a.files items with
    | .error l => .stop [l] 2
    | .ok new =>
      match stepS cfg st now (moveS n (recsS new) m) with
      | .error (.fenced _ s) => .stop [fenceText n s] 2
      | .error (.files _) => .stop [filesText n] 2
      | .error _ => .stop [internalText "the change"] 2
      | .ok next =>
        if attachesS m && new.isEmpty then .keep []
        else
          match next.attempts.find? (·.n == n) with
          | some a' => .write next (removalsS a' d ++ copiesS n new) [] (lines n a.target new m)
          | none => .stop [internalText "the attempt"] 2

/-- A6 + A8 at the commit, as a write: the first attempt numbered `n` (`a`) passing A4 for the
mode at the commit's reading `now` (`FenceS`), the items' new files `new` against its recorded
ones (`freshS`), not an `attach` without a new file; the next state = the mode's change over them
(`stepS`), its first attempt numbered `n` (`a'`); the files = `a'`'s unnamed entries removed +
the new files copied; no ref; the mode's lines. -/
def FinishCommitS (cfg : Config) (m : Mode) (n : Nat) (items : List Drop.Item) (d : Dirs)
    (st : State) (now : Nat) (next : State) (ops : List Op) (refs : List RefOp)
    (out : List String) : Prop :=
  ∃ a new a',
    FenceS (attachesS m) st.attempts n now (.ok a) ∧
      freshS a.files items = .ok new ∧
      (attachesS m = false ∨ new ≠ []) ∧
      stepS cfg st now (moveS n (recsS new) m) = .ok next ∧
      FirstN next.attempts n a' ∧
      ops = removalsS a' d ++ copiesS n new ∧ refs = [] ∧ out = lines n a.target new m

/-- A8 at the commit, as nothing written: an `attach` whose items name no new file (`freshS`) of
the attempt passing A4's `attach` exception at `now`; no line. -/
def KeepS (m : Mode) (n : Nat) (items : List Drop.Item) (st : State) (now : Nat)
    (out : List String) : Prop :=
  attachesS m = true ∧
    out = [] ∧ ∃ a, FenceS true st.attempts n now (.ok a) ∧ freshS a.files items = .ok []

/-! ## The relations -/

/-- A6 + A8 past the preflight: attempt `n`'s `inputs/`, `record/` + `record/files/` listed
(4,096 entries each), R3's intake (`DropS`), then A2's commit (every read its premise; F1's floor
there) deciding `decideS` over the items + the listings. -/
def AdmittedS (sha : ByteArray → String) (root : String) (cfg : Config) (m : Mode) (n : Nat)
    (evs : Evs) (res : Outcome) : Prop :=
  ListRun root ["attempts", toString n, "inputs"] 4096 evs res fun i rest =>
    ListRun root ["attempts", toString n, "record"] 4096 rest res fun r rest2 =>
      ListRun root ["attempts", toString n, "record", "files"] 4096 rest2 res fun f rest3 =>
        DropS sha root n rest3 res fun items rest4 =>
          CommitOnRun root ⟨some cfg.minFree, true⟩ (fun _ => true)
            (fun rest5 => rest5 = [] ∧ res = refusal [internalText "the state's read"])
            (decideS cfg m n items ⟨i, r, f⟩) rest4 res

/-- The preflight over the state `st`: S5's settings (a refusal ends the run), the clock (B6:
`clockStop`), A4's fence for the mode at its reading (`FenceS`: a refusal = its line, no other
effect), then `AdmittedS`. -/
def FromS (sha : ByteArray → String) (root : String) (m : Mode) (n : Nat) (st : State) (evs : Evs)
    (res : Outcome) : Prop :=
  ConfigRun root evs (fun x rest => rest = [] ∧ res = x) fun cfg rest =>
    Asked .now Grow.Response.now rest fun now rest2 =>
      match clockStop st now with
      | some l => rest2 = [] ∧ res = refusal [l]
      | none =>
        ∃ r,
          FenceS (attachesS m) st.attempts n now r ∧
            match r with
            | .error s => rest2 = [] ∧ res = refusal [fenceText n s]
            | .ok _ => AdmittedS sha root cfg m n rest2 res

/-- Over the root: `state.json` read once (S4: damaged = `io`; absent = the empty state), then
`FromS`. -/
def RunS (sha : ByteArray → String) (root : String) (m : Mode) (n : Nat) (evs : Evs)
    (res : Outcome) : Prop :=
  ∃ o rest,
    evs = (.file root "state.json" stateCap, .file o) :: rest ∧
      match readState o with
      | .damaged why => rest = [] ∧ res = refusal [damagedText root why]
      | .absent => FromS sha root m n State.empty rest res
      | .valid st => FromS sha root m n st rest res

/-- A complete run of `finish <n> …` | `attach <n>`: S1's root (created when absent), `RunS`, then
the writes. -/
def FinishRun (sha : ByteArray → String) (m : Mode) (n : Nat) (evs : Evs) (code : UInt32) : Prop :=
  ∃ evs₁ evs₂ r,
    evs = evs₁ ++ evs₂ ∧
      RootedRun true evs₁ r ∧
      match r with
      | .dir root =>
        ∃ evs₃ evs₄ o, evs₂ = evs₃ ++ evs₄ ∧ RunS sha root m n evs₃ o ∧ Emitted o evs₄ code
      | .absent _ => Emitted (refusal [internalText "the root"]) evs₂ code
      | .stop o => Emitted o evs₂ code

/-! ## The effects -/

/-- The effects a `finish <n> …` or `attach <n>` run may issue: the setting, the root's `lstat` +
`mkdir`, `state.json`'s + the settings' reads under a root, the clock, attempt `n`'s four
listings (`inputs/`, `record/`, `record/files/`, `drop/`: 4,096 entries each), a read of one
file in its `drop/` (64 MiB), `statvfs`, the state lock + its release, `state.json`'s replace,
F3's sweep, a removal of one name in attempt `n`'s `inputs/`, `record/` or `record/files/`, its
`record/files/` ensured + a file put there, an output. No request, staging or git. -/
def FinishAllowed (n : Nat) (e : FvdepCore.Eff) : Prop :=
  e = .grow .setting ∨
    (∃ r, e = .grow (.examine r)) ∨
    (∃ r, e = .grow (.mkroot r)) ∨
    (∃ r, e = .file r "state.json" stateCap) ∨
    (∃ r, e = .file r "config.toml" configCap) ∨
    e = .grow .now ∨
    (∃ r, e = .grow (.list r ["attempts", toString n, "inputs"] 4096)) ∨
    (∃ r, e = .grow (.list r ["attempts", toString n, "record"] 4096)) ∨
    (∃ r, e = .grow (.list r ["attempts", toString n, "record", "files"] 4096)) ∨
    (∃ r, e = .grow (.list r ["attempts", toString n, "drop"] 4096)) ∨
    (∃ r x, e = .file (String.intercalate "/" [r, "attempts", toString n, "drop"]) x 67108864) ∨
    (∃ r, e = .grow (.free r)) ∨
    (∃ r, e = .grow (.lock (lockPath r))) ∨
    (∃ r, e = .grow (.unlock (lockPath r))) ∨
    (∃ r b, e = .grow (.putState r b)) ∨
    (∃ r, e = .grow (.sweep r)) ∨
    (∃ r rel, e = .grow (.remove r rel) ∧ StrayPathS n rel) ∨
    (∃ r, e = .grow (.mkdir r ["attempts", toString n, "record", "files"])) ∨
    (∃ (r x : String) (b : ByteArray),
      e = .grow (.put r ["attempts", toString n, "record", "files"] x b)) ∨
    (∃ s, e = .out s) ∨ ∃ s, e = .err s

end FvdepAudit.Grow.Finish.Spec

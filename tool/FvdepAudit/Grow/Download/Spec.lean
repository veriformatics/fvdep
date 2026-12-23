import FvdepAudit.Grow.Move.Spec
import FvdepAudit.Grow.Overview.Spec
import FvdepAudit.Grow.Rank.Spec
import FvdepCore.Grow.Download

/-! `fvdep-grow input <n> <url>` written apart (contract `docs/contracts/U13-growth.md` A2, A4, A7,
B6, F1–F3, I4, I7): S1's root (created when absent); S4's state read (damaged = `io`; absent = the
empty state); S5's settings; the clock (B6); attempt `n` open + live at that reading with fewer than
16 inputs (`AdmitsS`: else its line, no other effect); F3's three listings of the attempt
(`ListRun`); F1's floor; one staging directory; I4's request (`Rank.request` at I4's bounds:
`inputRequest`, `requestShape`); the staging's removal issued; then A2's commit (`CommitOnRun`,
every read its premise) deciding `decideS` — A7's change (`stepS`) at the commit's reading, the next
state's attempt's unnamed entries removed (`attemptStraysS`), `inputs/` ensured, the input put.
Shared with the shipped code: the request, the name (`Download.nameOf`: data tier, tested), the
texts (tested presentation). -/

namespace FvdepAudit.Grow.Download.Spec

open FvdepCore FvdepCore.Grow
open FvdepCore.Grow.Download (nameOf slotsText namedText line)
open FvdepCore.Grow.Overview (Dirs)
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Rank.Spec FvdepAudit.Grow.Move.Spec
  FvdepAudit.Grow.Overview.Spec FvdepAudit.Grow.State.Spec

/-! ## The checks + the commit -/

/-- A4's first check + A7's slots at the preflight's reading `now`: attempt `n` refused by the fence
(`FenceS`) = its line; accepted with 16 inputs = `holds 16 inputs`; accepted with fewer =
admitted. -/
def AdmitsS (st : State) (n now : Nat) (r : Except String Unit) : Prop :=
  (∃ s, FenceS false st.attempts n now (.error s) ∧ r = .error (fenceText n s)) ∨
    ∃ a,
      FenceS false st.attempts n now (.ok a) ∧
        (a.inputs.length < 16 ∧ r = .ok () ∨ 16 ≤ a.inputs.length ∧ r = .error (slotsText n))

/-- A7: the next input's position in attempt `n` (the first attempt so numbered; none = 1). -/
def nextPosS (as : List Attempt) (n : Nat) : Nat :=
  match as.find? (·.n == n) with
  | some a => a.inputs.length + 1
  | none => 1

/-- F3 at the commit: attempt `a`'s orphans over the listings `d` (`attemptStraysS`), each one
removal of its name below its directory when the name is UTF-8 text; another name stays. -/
def removalsS (a : Attempt) (d : Dirs) : List Op :=
  (attemptStraysS a d).filterMap fun o =>
    match o with
    | .path dir name => (String.fromUTF8? ⟨name.toArray⟩).map fun s => .remove (dir ++ [s])
    | .ref _ => none

/-- A7's files for the input `name` of attempt `n` (bytes `b`): the unnamed entries of the next
attempt `a` removed (`removalsS`), `inputs/` ensured, the input put. -/
def opsS (n : Nat) (a : Attempt) (d : Dirs) (name : String) (b : ByteArray) : List Op :=
  removalsS a d ++
    [.mkdir ["attempts", toString n, "inputs"], .put ["attempts", toString n, "inputs"] name b]

/-- A7 at the commit (the re-read state `st`, B6's reading `now`): A7's change (`stepS`) for the
input named `nameOf k url` (k = `nextPosS`) stored at `now` (its size, its SHA-256 `h`, the URL) —
the fence's line, `holds 16 inputs`, a name already held, else internal —; a write = the next state,
`opsS` over its first attempt numbered `n`, no ref, A7's line. -/
noncomputable def decideS (cfg : Config) (n : Nat) (url : String) (b : ByteArray) (h : String)
    (d : Dirs) (st : State) (now : Nat) : Choice :=
  match
    stepS cfg st now
      (.input n (.stored now b.size (nameOf (nextPosS st.attempts n) url) h url)) with
  | .error (.fenced _ s) => .stop [fenceText n s] 2
  | .error (.inputs _) => .stop [slotsText n] 2
  | .error (.names _) => .stop [namedText n (nameOf (nextPosS st.attempts n) url)] 2
  | .error _ => .stop [internalText "the input"] 2
  | .ok next =>
    match next.attempts.find? (·.n == n) with
    | some a =>
      .write next (opsS n a d (nameOf (nextPosS st.attempts n) url) b) []
        [line (nameOf (nextPosS st.attempts n) url) h b.size]
    | none => .stop [internalText "the attempt"] 2

/-- A7 at the commit, as a write: the first attempt numbered `n` (`a`) open + live at the commit's
reading `now` (`FenceS`), fewer than 16 inputs, the name `nameOf k url` (k = its inputs + 1) new
to them; the next state = every attempt numbered `n` with the input appended, stored at `now` (its
size, its SHA-256 `h`, the URL); its files = `opsS` over `a` with the input; no ref; A7's line. -/
def InputCommitS (n : Nat) (url : String) (b : ByteArray) (h : String) (d : Dirs) (st : State)
    (now : Nat) (next : State) (ops : List Op) (refs : List RefOp) (out : List String) : Prop :=
  ∃ a,
    FenceS false st.attempts n now (.ok a) ∧
      a.inputs.length < 16 ∧
      nameOf (a.inputs.length + 1) url ∉ a.inputs.map inputNameS ∧
      next =
        { st with
          attempts :=
            atS n
              (fun x =>
                { x with
                  inputs :=
                    x.inputs ++ [.stored now b.size (nameOf (a.inputs.length + 1) url) h url] })
              st.attempts } ∧
      ops =
        opsS n
          { a with
            inputs := a.inputs ++ [.stored now b.size (nameOf (a.inputs.length + 1) url) h url] }
          d (nameOf (a.inputs.length + 1) url) b ∧
      refs = [] ∧ out = [line (nameOf (a.inputs.length + 1) url) h b.size]

/-! ## The relations -/

/-- A7 past I4's request outcome `r` in the staging `dir`: the staging's removal issued (whatever it
answers), then a failure = its `fetch` line; else A2's commit (every read its premise) deciding
`decideS` over the bytes + their SHA-256 (`sha`). -/
def FetchedS (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat) (url : String)
    (d : Dirs) (dir : String) (r : Except String ByteArray) (evs : Evs) (res : Outcome) : Prop :=
  ∃ w rest,
    evs = (.grow (.unstage dir), .grow (.written w)) :: rest ∧
      match r with
      | .error c => rest = [] ∧ res = refusal [Rank.fetchLine url c]
      | .ok b =>
        CommitOnRun root ⟨some cfg.minFree, true⟩ (fun _ => true)
          (fun rest2 => rest2 = [] ∧ res = refusal [internalText "the state's read"])
          (decideS cfg n url b (sha b) d) rest res

/-- A7 past the staging's answer `s`: its fault = `io`; an answer outside `PlainS` = internal; else
I4's request in `<root>/stage/<u>` (`Rank.request`: 64 MiB, 300 s, 200 alone), then `FetchedS`. -/
def StagingS (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat) (url : String)
    (d : Dirs) (s : Except String String) (evs : Evs) (res : Outcome) : Prop :=
  match s with
  | .error why => evs = [] ∧ res = refusal [Rank.stageText root why]
  | .ok u =>
    ¬PlainS u ∧ evs = [] ∧ res = refusal [internalText "the staging"] ∨
      PlainS u ∧
        ∃ evsR rest r,
          evs = evsR ++ rest ∧
            Plan.Runs (Rank.request 67108864 300 [200] (root ++ "/stage/" ++ u) url) evsR (some r) ∧
            FetchedS sha root cfg n url d (root ++ "/stage/" ++ u) r rest res

/-- A7 past the preflight: attempt `n`'s `inputs/`, `record/` + `record/files/` listed (4,096
entries each), F1's floor (unread or below it = its refusal), one staging directory under
`<root>/stage`, then `StagingS`. -/
def AdmittedS (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat) (url : String)
    (evs : Evs) (res : Outcome) : Prop :=
  ListRun root ["attempts", toString n, "inputs"] 4096 evs res fun i rest =>
    ListRun root ["attempts", toString n, "record"] 4096 rest res fun r rest2 =>
      ListRun root ["attempts", toString n, "record", "files"] 4096 rest2 res fun f rest3 =>
        FloorRun root cfg.minFree rest3 (fun x rest4 => rest4 = [] ∧ res = x) fun rest4 =>
          Asked (.stage root) Grow.Response.staged rest4 fun s rest5 =>
            StagingS sha root cfg n url ⟨i, r, f⟩ s rest5 res

/-- A7's preflight over the state `st`: S5's settings (a refusal ends the run), the clock (B6:
`clockStop`), `AdmitsS` at its reading (a refusal = its line, no other effect), then `AdmittedS`. -/
def FromS (sha : ByteArray → String) (root : String) (n : Nat) (url : String) (st : State)
    (evs : Evs) (res : Outcome) : Prop :=
  ConfigRun root evs (fun x rest => rest = [] ∧ res = x) fun cfg rest =>
    Asked .now Grow.Response.now rest fun now rest2 =>
      match clockStop st now with
      | some m => rest2 = [] ∧ res = refusal [m]
      | none =>
        ∃ r,
          AdmitsS st n now r ∧
            match r with
            | .error l => rest2 = [] ∧ res = refusal [l]
            | .ok () => AdmittedS sha root cfg n url rest2 res

/-- A7 over the root: `state.json` read once (S4: damaged = `io`; absent = the empty state), then
`FromS`. -/
def RunS (sha : ByteArray → String) (root : String) (n : Nat) (url : String) (evs : Evs)
    (res : Outcome) : Prop :=
  ∃ o rest,
    evs = (.file root "state.json" stateCap, .file o) :: rest ∧
      match readState o with
      | .damaged why => rest = [] ∧ res = refusal [damagedText root why]
      | .absent => FromS sha root n url State.empty rest res
      | .valid st => FromS sha root n url st rest res

/-- A complete run of `input <n> <url>`: S1's root (created when absent), `RunS`, then the
writes. -/
def InputRun (sha : ByteArray → String) (n : Nat) (url : String) (evs : Evs) (code : UInt32) :
    Prop :=
  ∃ evs₁ evs₂ r,
    evs = evs₁ ++ evs₂ ∧
      RootedRun true evs₁ r ∧
      match r with
      | .dir root =>
        ∃ evs₃ evs₄ o, evs₂ = evs₃ ++ evs₄ ∧ RunS sha root n url evs₃ o ∧ Emitted o evs₄ code
      | .absent _ => Emitted (refusal [internalText "the root"]) evs₂ code
      | .stop o => Emitted o evs₂ code

/-! ## The effects -/

/-- A7: a removal's path below the root = one name in attempt `n`'s `inputs/`, `record/` or
`record/files/`. -/
def StrayPathS (n : Nat) (rel : List String) : Prop :=
  ∃ (sub : List String) (x : String),
    rel = ["attempts", toString n] ++ sub ++ [x] ∧
      (sub = ["inputs"] ∨ sub = ["record"] ∨ sub = ["record", "files"])

/-- The effects an `input <n> <url>` run may issue: the setting, the root's `lstat` + `mkdir`,
`state.json`'s + the settings' reads under a root, the clock, attempt `n`'s three listings (4,096
entries each), `statvfs`, the staging + its removal under a root's `stage/` (a plain name), the one
request to `url` (64 MiB, 300 s) into a staging directory + its answer's read there (64 MiB), the
state lock + its release, `state.json`'s replace, F3's sweep, a removal of one name in attempt `n`'s
`inputs/`, `record/` or `record/files/`, its `inputs/` ensured + a file put there, an output. -/
def InputAllowed (n : Nat) (url : String) (e : FvdepCore.Eff) : Prop :=
  e = .grow .setting ∨
    (∃ r, e = .grow (.examine r)) ∨
    (∃ r, e = .grow (.mkroot r)) ∨
    (∃ r, e = .file r "state.json" stateCap) ∨
    (∃ r, e = .file r "config.toml" configCap) ∨
    e = .grow .now ∨
    (∃ r, e = .grow (.list r ["attempts", toString n, "inputs"] 4096)) ∨
    (∃ r, e = .grow (.list r ["attempts", toString n, "record"] 4096)) ∨
    (∃ r, e = .grow (.list r ["attempts", toString n, "record", "files"] 4096)) ∨
    (∃ r, e = .grow (.free r)) ∨
    (∃ r, e = .grow (.stage r)) ∨
    (∃ r u, e = .grow (.unstage (r ++ "/stage/" ++ u)) ∧ PlainS u) ∨
    (∃ r u, e = .grow (.http url 67108864 300 (r ++ "/stage/" ++ u)) ∧ PlainS u) ∨
    (∃ r u, e = .file (r ++ "/stage/" ++ u) "answer" 67108864 ∧ PlainS u) ∨
    (∃ r, e = .grow (.lock (lockPath r))) ∨
    (∃ r, e = .grow (.unlock (lockPath r))) ∨
    (∃ r b, e = .grow (.putState r b)) ∨
    (∃ r, e = .grow (.sweep r)) ∨
    (∃ r rel, e = .grow (.remove r rel) ∧ StrayPathS n rel) ∨
    (∃ r, e = .grow (.mkdir r ["attempts", toString n, "inputs"])) ∨
    (∃ (r x : String) (b : ByteArray), e = .grow (.put r ["attempts", toString n, "inputs"] x b)) ∨
    (∃ s, e = .out s) ∨ ∃ s, e = .err s

end FvdepAudit.Grow.Download.Spec

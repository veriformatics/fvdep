import FvdepAudit.Index.Command.Spec
import FvdepCore.Grow.Run

/-! `fvdep-grow`'s shared plan pieces written apart (contract `docs/contracts/U13-growth.md` S1, S3,
S4, S7, A2, B6, C5): S1's root form (`RootS`), B6's clock rule (`ClockOkS` over every recorded
time, `timesS`), S7's capacity rule (`CapOkS`), the root's examination (`RootedRun`), A2's commit
step as a relation over the answers (`CommitRun`: the lock, the re-read state, the clock, the
decision, S7, the replace, the unlock once held), a command's writes (`Emitted`). Shared with the
shipped code: S4's `readState` + `encodeState` (`GrowCodecClaims`), the deciders `rootOk`,
`clockStop` + `capacityStop` (each claimed against its rule here: `GrowRunClaims`), the texts
(tested presentation). -/

namespace FvdepAudit.Grow.Run.Spec

open FvdepCore FvdepCore.Grow
open FvdepAudit.Index.Command.Spec (Out)

abbrev Evs := List (FvdepCore.Eff × FvdepCore.Response)

/-- One growth effect + its answer of kind `inj`, then `P`. -/
def Asked {β : Type} (e : Grow.Eff) (inj : β → Grow.Response) (evs : Evs) (P : β → Evs → Prop) :
    Prop := ∃ x rest, evs = (.grow e, .grow (inj x)) :: rest ∧ P x rest

/-! ## The rules -/

/-- S1: an absolute path of plain components — at most 1,024 bytes; `/` before each of one or more
components, each nonempty, without `/`, neither `.` nor `..`. -/
def RootS (s : String) : Prop :=
  s.utf8ByteSize ≤ 1024 ∧
    ∃ cs : List (List Char),
      cs ≠ [] ∧
        (∀ c ∈ cs, c ≠ [] ∧ '/' ∉ c ∧ c ≠ ['.'] ∧ c ≠ ['.', '.']) ∧
        s.toList = cs.flatMap fun c => '/' :: c

/-- An input's recorded time. -/
def inputTimeS : Input → Nat
  | .stored t _ _ _ _ => t
  | .absent _ t _ _ => t

/-- S4 (B6): every time the state records — each queue entry's `added`; each attempt's `started`,
its end's `at`, each stop's + each input's `at`. -/
def timesS (st : State) : List Nat :=
  st.queue.map (·.added) ++
    st.attempts.flatMap fun a =>
      a.started ::
        ((a.ended.map (·.time)).toList ++ a.stops.map (·.time) ++ a.inputs.map inputTimeS)

/-- B6: a commit's clock reading holds — no recorded time after it, and S4's last `<t>`
(9999-12-31T23:59:59Z) not before it. -/
def ClockOkS (st : State) (now : Nat) : Prop := (∀ t ∈ timesS st, t ≤ now) ∧ now ≤ 253402300799

/-- S7: the next state's encoding of `size` bytes fits — at most 16 MiB, and at most 15 MiB while
an attempt of the next state is open (its end keeps 1 MiB). -/
def CapOkS (next : State) (size : Nat) : Prop :=
  size ≤ 16777216 ∧ ∀ a ∈ next.attempts, a.ended = none → size ≤ 16777216 - 1048576

/-! ## The relations -/

/-- C5: an outcome's writes — stdout's lines (when any), then stderr's (when any), then its exit. -/
def Emitted (o : Outcome) (evs : Evs) (code : UInt32) : Prop :=
  evs =
      (if o.out = [] then [] else [(.out (Out o.out), .done)]) ++
        (if o.err = [] then [] else [(.err (Out o.err), .done)]) ∧
    code = o.code

/-- S1: the setting (unset = `defaultRoot`), outside `RootS` = the usage refusal; else one
`lstat`: a directory; anything else = `io`; absent = created (`writing`; a failed `mkdir` = `io`)
or the empty state (nothing created). -/
def RootedRun (writing : Bool) (evs : Evs) (r : Rooted) : Prop :=
  Asked .setting Grow.Response.setting evs fun v rest =>
    (¬RootS (v.getD defaultRoot) ∧ rest = [] ∧ r = .stop (refusal [rootUsage])) ∨
      RootS (v.getD defaultRoot) ∧
        Asked (.examine (v.getD defaultRoot)) Grow.Response.examine rest fun k rest2 =>
          match k with
          | .dir => rest2 = [] ∧ r = .dir (v.getD defaultRoot)
          | .other => rest2 = [] ∧ r = .stop (refusal [notDirText (v.getD defaultRoot)])
          | .fault why => rest2 = [] ∧ r = .stop (refusal [examineText (v.getD defaultRoot) why])
          | .absent =>
            if writing then
              Asked (.mkroot (v.getD defaultRoot)) Grow.Response.written rest2 fun w rest3 =>
                rest3 = [] ∧
                  match w with
                  | .ok () => r = .dir (v.getD defaultRoot)
                  | .error why => r = .stop (refusal [createText (v.getD defaultRoot) why])
            else rest2 = [] ∧ r = .absent (v.getD defaultRoot)

/-- S3: the state lock's release issued (whatever it answers), then the outcome `o`. -/
def Unlocked (root : String) (evs : Evs) (res o : Outcome) : Prop :=
  ∃ u, evs = [(.grow (.unlock (lockPath root)), .grow (.written u))] ∧ res = o

/-- A2 after a `write` decision: the encoding (a refusal = internal), S7 (`capacityStop`), the
replace (a fault = `io`), the release; `out` on stdout after the replace alone. -/
def WriteRun (root : String) (next : State) (out : List String) (evs : Evs) (res : Outcome) :
    Prop :=
  match encodeState next with
  | .error e => Unlocked root evs res (refusal [encodeText e])
  | .ok b =>
    match capacityStop next b.size with
    | some m => Unlocked root evs res (refusal [m])
    | none =>
      Asked (.putState root b) Grow.Response.written evs fun w rest =>
        match w with
        | .ok () => Unlocked root rest res ⟨out, [], 0⟩
        | .error why => Unlocked root rest res (refusal [writeText root why])

/-- A2 under the lock with the re-read state `st`: the clock (B6: `clockStop`), the decision, then
its write or its outcome; the lock released on every path. -/
def DecideRun (root : String) (decide : State → Nat → Decision) (st : State) (evs : Evs)
    (res : Outcome) : Prop :=
  Asked .now Grow.Response.now evs fun now rest =>
    match clockStop st now with
    | some m => Unlocked root rest res (refusal [m])
    | none =>
      match decide st now with
      | .stop ls code => Unlocked root rest res (refusal ls code)
      | .keep out => Unlocked root rest res ⟨out, [], 0⟩
      | .write next out => WriteRun root next out rest res

/-- A2's commit step: the state lock (held elsewhere = `busy`, a fault = `io`: nothing to release);
held = `state.json` re-read (U5 S1: damaged = `io`; absent = the empty state), then `DecideRun`. -/
def CommitRun (root : String) (decide : State → Nat → Decision) (evs : Evs) (res : Outcome) :
    Prop :=
  Asked (.lock (lockPath root)) Grow.Response.lock evs fun l rest =>
    match l with
    | .busy => rest = [] ∧ res = refusal [busyText (lockPath root)]
    | .fault why => rest = [] ∧ res = refusal [lockText (lockPath root) why]
    | .held =>
      ∃ o rest2,
        rest = (.file root "state.json" stateCap, .file o) :: rest2 ∧
          match readState o with
          | .damaged why => Unlocked root rest2 res (refusal [damagedText root why])
          | .absent => DecideRun root decide State.empty rest2 res
          | .valid st => DecideRun root decide st rest2 res

end FvdepAudit.Grow.Run.Spec

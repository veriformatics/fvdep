import FvdepAudit.Doc.Answer.Spec
import FvdepAudit.Index.Command.Spec
import FvdepCore.Grow.Run

/-! `fvdep-grow`'s shared plan pieces written apart (contract `docs/contracts/U13-growth.md` S1,
S3–S5, S7, A2, B6, C5, F1, F3): S1's root form (`RootS`), B6's clock rule (`ClockOkS` over every
recorded time, `timesS`), S7's capacity rule (`CapOkS`), F1's floor (`FloorOkS`), the root's
examination (`RootedRun`), S5's read (`ConfigRun`), F1's step (`FloorRun`), A2's commit step as a
relation over the answers (`CommitRun`: the lock, the re-read state, the clock, the decision, F1's
floor, S7, the publish phase, the replace, F3's sweep, the unlock once held), a command's writes
(`Emitted`). Shared with the shipped code: S4's `readState` + `encodeState` (`GrowCodecClaims`),
S5's `readConfig` (`GrowConfigClaims`), the deciders `rootOk`, `clockStop` + `capacityStop` (each
claimed against its rule here: `GrowRunClaims`), the texts (tested presentation). -/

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

/-- F1: free bytes `f` at the floor of `m` MiB (1 MiB = 1,048,576 bytes). -/
def FloorOkS (m f : Nat) : Prop := m * 1048576 ≤ f

/-! ## The relations -/

/-- C5: an outcome's writes — stdout's lines (when any), then stderr's (when any), then its exit. -/
def Emitted (o : Outcome) (evs : Evs) (code : UInt32) : Prop :=
  evs =
      (if o.out = [] then [] else [(.out (Out o.out), .done)]) ++
        (if o.err = [] then [] else [(.err (Out o.err), .done)]) ∧
    code = o.code

/-- C2's class words + interface §6's code of each. -/
def classesS : List (String × FvdepCore.Doc.PublicCode) :=
  [("config: ", .schema), ("fetch: ", .fetchFailed), ("busy: ", .busy), ("internal: ", .internal),
    ("Usage: ", .usage)]

/-- A stop line's code: its class word's; a line without one names a file = `io`. -/
def stopCodeS (l : String) : FvdepCore.Doc.PublicCode :=
  match classesS.find? fun p => l.startsWith p.1 with
  | some p => p.2
  | none => .io

/-- Interface §6: a report command's outcome as an envelope — exit 2 = a stop, its cause = the first
stderr line (its class as a code: `stopCodeS`; its text clipped: U3 D1), the report kept; else an
answer of that exit; no report = the command's default result. -/
def envelopeS (j : JsonAs) (o : Outcome) : FvdepCore.Doc.Envelope :=
  let result := if o.facts = [] then j.empty else o.facts
  let line := o.err.head?.getD ""
  if o.code = 0 then FvdepAudit.Doc.Answer.Spec.answerS j.cmd .ok none result
  else
    if o.code = 1 then FvdepAudit.Doc.Answer.Spec.answerS j.cmd .negative none result
    else FvdepAudit.Doc.Answer.Spec.stopS j.cmd result (stopCodeS line) (FvdepCore.Doc.clip line)

/-- C5: an outcome's writes — the text's (`Emitted`), or with `--json` stderr's lines (when any),
then the envelope behind J2's layout check (`sealed`), its exit. -/
def EmittedAs (json : Option JsonAs) (o : Outcome) (evs : Evs) (code : UInt32) : Prop :=
  match json with
  | none => Emitted o evs code
  | some j =>
    FvdepAudit.Doc.Answer.Spec.Document o.err (FvdepCore.Doc.Answer.sealed j.empty (envelopeS j o))
      evs code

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

/-- S5: `config.toml` read once (U5 S1, at most 64 KiB) — the settings to `P`, else its refusal
(`io: …` | `config: …`) to `Stop`. -/
def ConfigRun (root : String) (evs : Evs) (Stop : Outcome → Evs → Prop) (P : Config → Evs → Prop) :
    Prop :=
  ∃ o rest,
    evs = (.file root "config.toml" configCap, .file o) :: rest ∧
      match readConfig (root ++ "/config.toml") o with
      | .ok c => P c rest
      | .io d => Stop (refusal [s!"io: {d}"]) rest
      | .refused d => Stop (refusal [s!"config: {d}"]) rest

/-- F1 as one step: the free space of `root` asked; unread, or below the floor of `m` MiB =
`Stop`'s refusal; else `P`. -/
def FloorRun (root : String) (m : Nat) (evs : Evs) (Stop : Outcome → Evs → Prop) (P : Evs → Prop) :
    Prop :=
  Asked (.free root) Grow.Response.free evs fun r rest =>
    match r with
    | .error why => Stop (refusal [freeText root why]) rest
    | .ok f =>
      FloorOkS m f ∧ P rest ∨ ¬FloorOkS m f ∧ Stop (refusal [floorText root (f / 1048576) m]) rest

/-- A2's publish phase: each file in order — created, or present with exactly its bytes (nothing
written) → the next; present with anything else, or a fault = the refusal, the lock released; then
`P`. -/
def PublishRun (root : String) (res : Outcome) (P : Evs → Prop) : List Publish → Evs → Prop
  | [], evs => P evs
  | .file d n b :: ps, evs =>
    Asked (.publish d n b) Grow.Response.published evs fun y rest =>
      match y with
      | .created => PublishRun root res P ps rest
      | .present fo =>
        fo = .bytes b ∧ PublishRun root res P ps rest ∨
          fo ≠ .bytes b ∧ Unlocked root rest res (refusal [otherBytesText d n])
      | .fault why => Unlocked root rest res (refusal [publishText d n why])

/-- F3 after the replace: the sweep (`sweep`; whatever it answers), then the release. -/
def SweptRun (root : String) (sweep : Bool) (evs : Evs) (res o : Outcome) : Prop :=
  if sweep then
    ∃ w rest, evs = (.grow (.sweep root), .grow (.written w)) :: rest ∧ Unlocked root rest res o
  else Unlocked root evs res o

/-- A2 after a `write` past F1: the encoding (a refusal = internal), S7 (`capacityStop`), the
publish phase, the replace (a fault = `io`), F3's sweep, the release; `out` on stdout after the
replace alone. -/
def PutRun (root : String) (sweep : Bool) (next : State) (pubs : List Publish) (out : List String)
    (evs : Evs) (res : Outcome) : Prop :=
  match encodeState next with
  | .error e => Unlocked root evs res (refusal [encodeText e])
  | .ok b =>
    match capacityStop next b.size with
    | some m => Unlocked root evs res (refusal [m])
    | none =>
      PublishRun root res
        (fun rest =>
          Asked (.putState root b) Grow.Response.written rest fun w rest2 =>
            match w with
            | .ok () => SweptRun root sweep rest2 res ⟨out, [], 0, []⟩
            | .error why => Unlocked root rest2 res (refusal [writeText root why]))
        pubs evs

/-- A2 after a `write` decision: F1's floor at the commit (`g.floor`; unread or below it = the
refusal, the lock released), then `PutRun`. -/
def WriteRun (root : String) (g : Guard) (next : State) (pubs : List Publish) (out : List String)
    (evs : Evs) (res : Outcome) : Prop :=
  match g.floor with
  | none => PutRun root g.sweep next pubs out evs res
  | some m =>
    FloorRun root m evs (fun o rest => Unlocked root rest res o) fun rest =>
      PutRun root g.sweep next pubs out rest res

/-- A2 under the lock with the re-read state `st`: the clock (B6: `clockStop`), the decision, then
its write or its outcome; the lock released on every path. -/
def DecideRun (root : String) (g : Guard) (decide : State → Nat → Decision) (st : State) (evs : Evs)
    (res : Outcome) : Prop :=
  Asked .now Grow.Response.now evs fun now rest =>
    match clockStop st now with
    | some m => Unlocked root rest res (refusal [m])
    | none =>
      match decide st now with
      | .stop ls code => Unlocked root rest res (refusal ls code)
      | .keep out => Unlocked root rest res ⟨out, [], 0, []⟩
      | .write next pubs out => WriteRun root g next pubs out rest res

/-- A2's commit step: the state lock (held elsewhere = `busy`, a fault = `io`: nothing to release);
held = `state.json` re-read (U5 S1: damaged = `io`; absent = the empty state), then `DecideRun`. -/
def CommitRun (root : String) (g : Guard) (decide : State → Nat → Decision) (evs : Evs)
    (res : Outcome) : Prop :=
  Asked (.lock (lockPath root)) Grow.Response.lock evs fun l rest =>
    match l with
    | .busy => rest = [] ∧ res = refusal [busyText (lockPath root)]
    | .fault why => rest = [] ∧ res = refusal [lockText (lockPath root) why]
    | .held =>
      ∃ o rest2,
        rest = (.file root "state.json" stateCap, .file o) :: rest2 ∧
          match readState o with
          | .damaged why => Unlocked root rest2 res (refusal [damagedText root why])
          | .absent => DecideRun root g decide State.empty rest2 res
          | .valid st => DecideRun root g decide st rest2 res

/-! ## A2's commit step, every kind (U13-P4b: `commitOn`) -/

/-- A2's publish phase, every kind: each op in order — a publish as `PublishRun`'s; a removal, a
directory or a put answered `ok` → the next; a fault = its refusal, the lock released; then `P`. -/
def OpsRun (root : String) (res : Outcome) (P : Evs → Prop) : List Op → Evs → Prop
  | [], evs => P evs
  | .pub (.file d n b) :: ops, evs =>
    Asked (.publish d n b) Grow.Response.published evs fun y rest =>
      match y with
      | .created => OpsRun root res P ops rest
      | .present fo =>
        fo = .bytes b ∧ OpsRun root res P ops rest ∨
          fo ≠ .bytes b ∧ Unlocked root rest res (refusal [otherBytesText d n])
      | .fault why => Unlocked root rest res (refusal [publishText d n why])
  | .remove rel :: ops, evs =>
    Asked (.remove root rel) Grow.Response.written evs fun w rest =>
      match w with
      | .ok () => OpsRun root res P ops rest
      | .error why => Unlocked root rest res (refusal [removeText (pathOf root rel) why])
  | .mkdir rel :: ops, evs =>
    Asked (.mkdir root rel) Grow.Response.written evs fun w rest =>
      match w with
      | .ok () => OpsRun root res P ops rest
      | .error why => Unlocked root rest res (refusal [mkdirText (pathOf root rel) why])
  | .put rel n b :: ops, evs =>
    Asked (.put root rel n b) Grow.Response.written evs fun w rest =>
      match w with
      | .ok () => OpsRun root res P ops rest
      | .error why => Unlocked root rest res (refusal [publishText (pathOf root rel) n why])

/-- G1: one git run of the commit step (G1's argv, `cap`, G1's time) answered `o`, then `P`. -/
def GitAsked (root : String) (sub : List String) (cap : Nat) (evs : Evs)
    (P : Grow.GitObs → Evs → Prop) : Prop :=
  Asked (.git (Base.repo root) (Base.args root sub) cap Base.secs) Grow.Response.git evs P

/-- A refs-phase run's verdict: exit 0 → `P` with its stdout; else the refusal `text why` (git's
first stderr line, else its exit; a run that did not end by itself = why), the lock released. -/
def GitOkRun (root : String) (text : String → String) (o : Grow.GitObs) (res : Outcome) (evs : Evs)
    (P : ByteArray → Evs → Prop) : Prop :=
  match Base.ended o with
  | .error why => Unlocked root evs res (refusal [text why])
  | .ok (0, out, _) => P out evs
  | .ok (n, _, err) => Unlocked root evs res (refusal [text (Base.exitText n err)])

/-- G1 + A2's refs phase: each ref in order — its name listed (`refListArgs`; read by G4's
`Refs.read`, another listing = `io`), a leftover at exactly that name deleted at its listed value,
then the ref created at its object with the expected old value none; a failed git run = its
refusal, the lock released; then `P`. -/
def RefsRun (root : String) (res : Outcome) (P : Evs → Prop) : List RefOp → Evs → Prop
  | [], evs => P evs
  | .create name oid :: rs, evs =>
    let Create : Evs → Prop := fun evs2 =>
      GitAsked root (refCreateArgs name oid) updateCap evs2 fun o rest =>
        GitOkRun root (Base.writeText root) o res rest fun _ rest2 => RefsRun root res P rs rest2
    GitAsked root (refListArgs name) refCap evs fun o rest =>
      GitOkRun root (Base.readText root) o res rest fun out rest2 =>
        match Refs.read out with
        | none => Unlocked root rest2 res (refusal [Base.readText root listingText])
        | some listed =>
          match listed.find? (·.name == name.toUTF8.data.toList) with
          | some r =>
            GitAsked root (refDeleteArgs name (String.ofList (r.oid.map Library.charOf))) updateCap
              rest2 fun o3 rest3 =>
              GitOkRun root (Base.writeText root) o3 res rest3 fun _ rest4 => Create rest4
          | none => Create rest2

/-- A2 after a `write` past F1: the encoding (a refusal = internal), S7 (`capacityStop`), the
publish phase, the refs phase, the replace (a fault = `io`), F3's sweep, the release; `out` on
stdout after the replace alone. -/
def PutOnRun (root : String) (sweep : Bool) (next : State) (ops : List Op) (refs : List RefOp)
    (out : List String) (evs : Evs) (res : Outcome) : Prop :=
  match encodeState next with
  | .error e => Unlocked root evs res (refusal [encodeText e])
  | .ok b =>
    match capacityStop next b.size with
    | some m => Unlocked root evs res (refusal [m])
    | none =>
      OpsRun root res
        (RefsRun root res
          (fun rest =>
            Asked (.putState root b) Grow.Response.written rest fun w rest2 =>
              match w with
              | .ok () => SweptRun root sweep rest2 res ⟨out, [], 0, []⟩
              | .error why => Unlocked root rest2 res (refusal [writeText root why]))
          refs)
        ops evs

/-- A2 after a `write` choice: F1's floor at the commit (`g.floor`), then `PutOnRun`. -/
def WriteOnRun (root : String) (g : Guard) (next : State) (ops : List Op) (refs : List RefOp)
    (out : List String) (evs : Evs) (res : Outcome) : Prop :=
  match g.floor with
  | none => PutOnRun root g.sweep next ops refs out evs res
  | some m =>
    FloorRun root m evs (fun o rest => Unlocked root rest res o) fun rest =>
      PutOnRun root g.sweep next ops refs out rest res

/-- A2 under the lock with the re-read state `st`: the clock (B6), the choice, then its write or
its outcome; the lock released on every path. -/
def DecideOnRun (root : String) (g : Guard) (decide : State → Nat → Choice) (st : State) (evs : Evs)
    (res : Outcome) : Prop :=
  Asked .now Grow.Response.now evs fun now rest =>
    match clockStop st now with
    | some m => Unlocked root rest res (refusal [m])
    | none =>
      match decide st now with
      | .stop ls code => Unlocked root rest res (refusal ls code)
      | .keep out => Unlocked root rest res ⟨out, [], 0, []⟩
      | .write next ops refs out => WriteOnRun root g next ops refs out rest res

/-- A2's commit step over a premise (`same`): the state lock (held elsewhere = `busy`, a fault =
`io`: nothing to release); held = `state.json` re-read, judged by `same` first — another read =
the lock released, then `Changed` (A3's redo), unless S4's read finds it damaged (`io`) —, else
S4's read (damaged = `io`; absent = the empty state), then `DecideOnRun`. -/
def CommitOnRun (root : String) (g : Guard) (same : FvdepCore.Project.FileObs → Bool)
    (Changed : Evs → Prop) (decide : State → Nat → Choice) (evs : Evs) (res : Outcome) : Prop :=
  Asked (.lock (lockPath root)) Grow.Response.lock evs fun l rest =>
    match l with
    | .busy => rest = [] ∧ res = refusal [busyText (lockPath root)]
    | .fault why => rest = [] ∧ res = refusal [lockText (lockPath root) why]
    | .held =>
      ∃ o rest2,
        rest = (.file root "state.json" stateCap, .file o) :: rest2 ∧
          (same o = true ∧
              (match readState o with
              | .damaged why => Unlocked root rest2 res (refusal [damagedText root why])
              | .absent => DecideOnRun root g decide State.empty rest2 res
              | .valid st => DecideOnRun root g decide st rest2 res) ∨
            same o = false ∧
              match readState o with
              | .damaged why => Unlocked root rest2 res (refusal [damagedText root why])
              | _ =>
                ∃ u rest3,
                  rest2 = (.grow (.unlock (lockPath root)), .grow (.written u)) :: rest3 ∧
                    Changed rest3)

end FvdepAudit.Grow.Run.Spec

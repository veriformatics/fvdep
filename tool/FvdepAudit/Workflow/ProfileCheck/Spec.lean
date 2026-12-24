import FvdepAudit.Workflow.Report.Spec
import FvdepCore.Workflow.ProfileCheck

/-! `fvdep profile … --check` written apart (contract `docs/contracts/U10-profiles.md` C5 + C6):
`ProfileCheckRun` = the plan's trace as a relation over the observation answers — R1's snapshot
(`SelectRun`), C1's single entry, the emptied + no-adapter stops, K2's discovery + E2's coherence,
T1 without kernel pins, the view, E3's export + entry, the plain references, the models' export,
then per operation the sample step, the reader, the requests, the adapter step + `pair` folded,
the final writes (`--json`: the envelope in place of the lines). The shipped helpers it names carry
their own claims (`checkTarget` ↔ `TargetS`, `opOut` ↔ `OpOutS`, `plainRefs` ↔ `PlainRefsS`,
`requests` ↔ `RequestsS`, `SampleRead.read` = `sampleReadExact`, `Differential.pair` = `pairExact`,
C4's helpers = `ResolveClaims`); the lines' texts = tested presentation. -/

namespace FvdepAudit.Workflow.ProfileCheck.Spec

open FvdepCore FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Limits)
open FvdepCore.Index (ProfileRow Area)
open FvdepCore.Package (ProfileRef)
open FvdepAudit.Workflow.Check.Spec (Evs Asked internalS publicS)
open FvdepAudit.Workflow.Report.Spec (StopRel ContRel SelectRun stageStopS)
open FvdepAudit.Doc.Answer.Spec (Document JsonTaken answerS stopS)
open FvdepAudit.Index.Command.Spec (Out)

/-! ## The pure parts, written apart -/

/-- C1's single entry: a version = a row of that id + version (either area: the first such row);
none = the id's latest published row when it lists an operation, else the id's latest preview row
when it lists one, else none. -/
def TargetS (rs : List ProfileRow) (r : ProfileRef) (x : Option ProfileRow) : Prop :=
  match r.version with
  | some v => x = rs.find? fun y => y.id == r.id && y.version == v
  | none =>
    let lastIn (a : Area) := (rs.filter fun y => y.id = r.id ∧ y.area = a).getLast?
    match lastIn .published with
    | some p =>
      if p.operations = [] then
        (match lastIn .preview with
        | some q => x = if q.operations = [] then none else some q
        | none => x = none)
      else x = some p
    | none =>
      match lastIn .preview with
      | some q => x = if q.operations = [] then none else some q
      | none => x = none

/-- C5's supported comparison: `matched` or `mismatch`. -/
def supportedS : Evidence.Obs → Bool
  | .compare _ _ _ .matched => true
  | .compare _ _ _ (.mismatch _ _) => true
  | _ => false

/-- An infrastructure observation's code + detail. -/
def infraS : Evidence.Obs → Option (Evidence.Infra × String)
  | .infra k d => some (k, d)
  | _ => none

/-- C5: a mismatch comparison of operation `op` — its input, the package's reply, the model's. -/
def mismatchS (op : String) : Evidence.Obs → Option ProfileCheck.Mismatch
  | .compare _ _ x (.mismatch got want) =>
    some
      { operation := op
        input := x
        package := got
        model := want }
  | _ => none

/-- C5's lines of the mismatches. -/
def mismatchLinesS (subject : String) (ms : List ProfileCheck.Mismatch) : List String :=
  ms.map fun m =>
    s!"MODEL DIFFERS {subject} {m.operation}: input {m.input}: package {m.package}, model {m.model}"

/-- C5 (`profileVerdict`): one operation's outcome over its observations — the observations before
the first infrastructure one, their supported comparisons counted (positions), their first
mismatch; the first infrastructure observation. -/
def OpOutS (op : String) (obs : List Evidence.Obs) (o : ProfileCheck.OpOut) : Prop :=
  o.count = ((obs.takeWhile fun x => (infraS x).isNone).filter supportedS).length ∧
    o.differs = (obs.takeWhile fun x => (infraS x).isNone).findSome? (mismatchS op) ∧
    o.infra = obs.findSome? infraS

/-- C6 + P6: every operation's samples name + each deviation's witness name plain. -/
def PlainRefsS (ops : List FvdepCore.Index.Registry.ProfileOp) : Prop :=
  ∀ o ∈ ops,
    FvdepCore.Package.Grammar.isPlainName o.samples = true ∧
      ∀ d ∈ o.deviations, FvdepCore.Package.Grammar.isPlainName d.witness = true

/-- A request line read back to its values by `decodeRequest` (interface §8's request profile). -/
def ReadsBack (sig : Protocol.Sig) (xs : List Protocol.Val) : Prop :=
  Protocol.decodeRequest sig (Workflow.Adapter.requestBytes sig xs) = .ok xs

/-- The adapter's request stream, written apart from `Differential.batch` + `requestBytes`: each
record's request = §8's object (`args` = its values' layouts `valSpec`, then `op`) as J's canonical
text (`canonical`: no formatting whitespace, each C0 control + DEL inside a string escaped — J4;
C1 controls stay raw UTF-8 —, so no raw LF), then LF (byte 10), in record order — every record,
a repeat included (no deduplication). -/
def StreamS (sig : Protocol.Sig) (reqs : List (List Protocol.Val)) : List UInt8 :=
  reqs.flatMap fun xs =>
    FvdepAudit.Json.Spec.canonical
        (.obj [("args", .arr (xs.map FvdepAudit.Protocol.Spec.valSpec)), ("op", .str sig.op)]) ++
      [10]

/-- C5's request check: accepted = every record's request line reads back + the stream's bytes
(`StreamS`) within `cap`; refused = the first record whose line does not read back (its 1-based
rank), else the stream past `cap`. -/
def RequestsS (sig : Protocol.Sig) (cap : Nat) (reqs : List (List Protocol.Val))
    (r : Except ProfileCheck.ReqFault ByteArray) : Prop :=
  match r with
  | .ok b => (∀ xs ∈ reqs, ReadsBack sig xs) ∧ b.data.toList = StreamS sig reqs ∧ b.size ≤ cap
  | .error (.outside k) =>
    ∃ xs,
      reqs[k - 1]? = some xs ∧
        1 ≤ k ∧ ¬ReadsBack sig xs ∧ ∀ j < k - 1, ∀ ys, reqs[j]? = some ys → ReadsBack sig ys
  | .error .over => (∀ xs ∈ reqs, ReadsBack sig xs) ∧ cap < (StreamS sig reqs).length

/-! ## The run -/

/-- C5's final writes: stdout's lines (when any), then stderr's (when any), then the exit. -/
def Finished (out err : List String) (code : UInt32) (evs : Evs) (c : UInt32) : Prop :=
  evs =
      (if out = [] then [] else [(.out (Out out), .done)]) ++
        (if err = [] then [] else [(.err (Out err), .done)]) ∧
    c = code

/-- C5: the scope line (its text = tested presentation) once an adapter step was asked. -/
def scopeS (acc : ProfileCheck.Acc) : List String :=
  if acc.asked then [ProfileCheck.scopeLine] else []

/-- Interface §6's `profile` result written apart (keys ascending; each free text by U3 D1's
`clip`): the inputs compared, whether the model matches the package (null without a complete check),
the mismatches so far, the entry checked (null before it is known). -/
def resultS (profile : Option String) (agrees : Option Bool) (acc : ProfileCheck.Acc) :
    List (String × FvdepCore.Json.Value) :=
  [("inputs", .int acc.count),
    ("matches",
      match agrees with
      | some b => .bool b
      | none => .null),
    ("mismatches",
      .arr
        (acc.differs.map fun m =>
          .obj
            [("input", .str (Doc.clip m.input)), ("model", .str (Doc.clip m.model)),
              ("operation", .str (Doc.clip m.operation)), ("package", .str (Doc.clip m.package))])),
    ("profile",
      match profile with
      | some p => .str p
      | none => .null)]

/-- J2's default `profile` result written apart. -/
def emptyS : List (String × FvdepCore.Json.Value) :=
  [("inputs", .int 0), ("matches", .null), ("mismatches", .arr []), ("profile", .null)]

/-- C5's stop before the loop: its line on stderr, exit 2; `--json`: then its envelope — no
comparison made, the entry named once the target resolved (`subject`). -/
def StartStopped (json : Bool) (subject : Option String) (st : Stop) (evs : Evs) (code : UInt32) :
    Prop :=
  FvdepAudit.Doc.Answer.Spec.Stopped json
    (ProfileCheck.sealedCheck
      (stopS .profile (resultS subject none ⟨[], 0, false⟩) st.code st.detail))
    st.line evs code

/-- C5's stop inside the loop: the mismatches so far, the scope line + the stop's line, exit 2;
`--json`: the stderr lines, then the envelope. -/
def StoppedS (w : ProfileCheck.Sink) (subject : String) (acc : ProfileCheck.Acc) (st : Stop)
    (evs : Evs) (code : UInt32) : Prop :=
  if w.json then
    Document (scopeS acc ++ [st.line])
      (ProfileCheck.sealedCheck
        (stopS .profile (resultS (some subject) none acc) st.code st.detail))
      evs code
  else Finished (mismatchLinesS subject acc.differs) (scopeS acc ++ [st.line]) 2 evs code

/-- C5's result after the last operation; `--json`: the scope line, then the envelope over the
served commit, its exit (1 = a mismatch). -/
def DoneS (w : ProfileCheck.Sink) (subject : String) (acc : ProfileCheck.Acc) (evs : Evs)
    (code : UInt32) : Prop :=
  if w.json then
    Document (scopeS acc)
      (ProfileCheck.sealedCheck
        (answerS .profile (if acc.differs = [] then .ok else .negative) (some w.commit)
          (resultS (some subject) (some (decide (acc.differs = []))) acc)))
      evs code
  else
    if acc.differs = [] then
      Finished [s!"MODEL MATCHES {subject} ({acc.count} inputs)"] (scopeS acc) 0 evs code
    else Finished (mismatchLinesS subject acc.differs) (scopeS acc) 1 evs code

/-- C5 per operation from rank `k`: the sample step (the driver over the decoded names, empty
requests, `oracleSeconds`), the reader (`w` = its deviations), the requests, the adapter step over
their batch, `pair` over the same Sig + records + the answered observation, folded. -/
def LoopRun (w : ProfileCheck.Sink) (lim : Limits) (subject : String) (M : Lean.Name)
    (view dir : String) (argv : List String) :
    Nat →
      ProfileCheck.Acc →
      List (FvdepCore.Index.Registry.ProfileOp × FvdepCore.Oracle.Part) → Evs → UInt32 → Prop
  | _, acc, [], evs, code => DoneS w subject acc evs code
  | k, acc, (o, p) :: rest, evs, code =>
    Asked
      (.evaluate k view
        (FvdepCore.Oracle.Driver.sampleText M o.model o.samples (o.deviations.map (·.witness)))
        .empty lim.oracle.oracleSeconds)
      Workflow.Response.evaluate evs fun x rest1 =>
      match x with
      | .error c =>
        StoppedS w subject acc
          (.infra (FvdepCore.Workflow.Check.stepCode c.code) s!"{subject} {o.name}: {c.detail}")
          rest1 code
      | .ok b =>
        match FvdepCore.Oracle.SampleRead.read p.sig o.deviations.length b with
        | .error f =>
          StoppedS w subject acc
            (.infra .io s!"{subject} {o.name}: the sample step's output {f.text}") rest1 code
        | .ok recs =>
          match ProfileCheck.requests p.sig lim.oracle.requestBytes (recs.map (·.1)) with
          | .error q =>
            StoppedS w subject acc
              (.infra .io s!"{subject} {o.name}: {ProfileCheck.reqText lim.oracle.requestBytes q}")
              rest1 code
          | .ok batch =>
            Asked (.adapter k dir argv batch) Workflow.Response.adapter rest1 fun y rest2 =>
              match y with
              | .error c =>
                StoppedS w subject { acc with asked := true }
                  (.infra (FvdepCore.Workflow.Check.stepCode c.code)
                    s!"{subject} {o.name}: {c.detail}")
                  rest2 code
              | .ok ob =>
                let r :=
                  ProfileCheck.opOut o.name
                    (Differential.pair p.sig argv (recs.map (·.1)) (recs.map (·.2)) ob)
                let next : ProfileCheck.Acc :=
                  { differs := acc.differs ++ r.differs.toList
                    count := acc.count + r.count
                    asked := true }
                match r.infra with
                | some (cd, d) =>
                  StoppedS w subject next (.infra (publicS cd) s!"{subject} {o.name}: {d}") rest2
                    code
                | none => LoopRun w lim subject M view dir argv (k + 1) next rest rest2 code

/-- C4 after the models' export: each operation's partition, then the loop from rank 0. -/
def ModelsRun (w : ProfileCheck.Sink) (lim : Limits) (t : FvdepCore.Oracle.Target) (c : String)
    (M : Lean.Name) (view dir : String) (argv : List String)
    (ops : List FvdepCore.Index.Registry.ProfileOp) (r : Except FvdepCore.Oracle.Cause ByteArray)
    (evs : Evs) (code : UInt32) : Prop :=
  match r with
  | .error e => StartStopped w.json (some t.text) (stageStopS t.text e) evs code
  | .ok b =>
    match FvdepCore.Export.read Lean.githash Lean.versionString b with
    | .error x =>
      StartStopped w.json (some t.text)
        (.infra .io s!"{t.text}: the models export is unreadable at line {x.line}: {x.reason}") evs
        code
    | .ok ds =>
      match FvdepCore.Oracle.modelParts ds ops with
      | .error y =>
        StartStopped w.json (some t.text)
          (.plain .schema (FvdepCore.Oracle.Command.profileWhyLine t c lim.decodeNodes y)) evs code
      | .ok parts =>
        -- The run's start, spelled here (the code's `Acc` defaults are not read): no mismatch,
        -- no comparison counted, no adapter step asked.
        LoopRun w lim t.text M view dir argv 0 ⟨[], 0, false⟩ (ops.zip parts) evs code

/-- C4's E3 after the entry's export: the entry (= the row), the plain references, then one export
of the models. -/
def EntryRun (w : ProfileCheck.Sink) (lim : Limits) (t : FvdepCore.Oracle.Target) (x : ProfileRow)
    (c : String) (M : Lean.Name) (view dir : String) (argv : List String)
    (r : Except FvdepCore.Oracle.Cause ByteArray) (evs : Evs) (code : UInt32) : Prop :=
  match r with
  | .error e => StartStopped w.json (some t.text) (stageStopS t.text e) evs code
  | .ok b =>
    match FvdepCore.Export.read Lean.githash Lean.versionString b with
    | .error y =>
      StartStopped w.json (some t.text)
        (.infra .io s!"{t.text}: the registry export is unreadable at line {y.line}: {y.reason}")
        evs code
    | .ok ds =>
      match FvdepCore.Oracle.profileEntry lim.decodeNodes x M ds with
      | .error y =>
        StartStopped w.json (some t.text)
          (.plain .schema (FvdepCore.Oracle.Command.profileWhyLine t c lim.decodeNodes y)) evs code
      | .ok e =>
        if ProfileCheck.plainRefs e.operations then
          Asked
            (.leanexport 0 view [FvdepCore.Oracle.Command.dotted M]
              ((FvdepCore.Oracle.modelRoots e.operations).map FvdepCore.Oracle.Command.dotted))
            Workflow.Response.leanexport evs fun y rest =>
            ModelsRun w lim t c M view dir argv e.operations y rest code
        else
          StartStopped w.json (some t.text)
            (.plain .schema
              (FvdepCore.Oracle.Command.inconsistentLine c
                s!"{t.text}'s entry names a samples or witness constant outside P6's plain names"))
            evs code

/-- C4's chain after the target: K2's discovery of [M, W's version module
`Fvdep.Semver.Version.V1_0_0`, spelled here] (index 0) + E2's coherence, T1 without kernel pins,
the view (same roots, index 0), E3's export of `M.entry`. -/
def ChainRun (w : ProfileCheck.Sink) (h : ByteArray → String) (lim : Limits) (x : ProfileRow)
    (s : FvdepCore.Oracle.Snap) (i : FvdepCore.Index.IndexFile) (dir : String) (argv : List String)
    (evs : Evs) (code : UInt32) : Prop :=
  let t : FvdepCore.Oracle.Target := .profile x.id x.version
  let M := FvdepCore.Oracle.nameOf x.module
  let MT := FvdepCore.Oracle.Command.dotted M
  let roots := [MT, "Fvdep.Semver.Version.V1_0_0"]
  Asked (.closure 0 s.tree roots) Workflow.Response.closure evs fun y rest =>
    match y with
    | .error why =>
      StartStopped w.json (some t.text) (.infra .io s!"{t.text}: the library: {why}") rest code
    | .ok srcs =>
      match
        FvdepCore.Oracle.profileCoherence h (FvdepCore.Index.Command.textOfBytes s.toolchain) i x M
          srcs with
      | some why =>
        StartStopped w.json (some t.text)
          (.plain .schema (FvdepCore.Oracle.Command.inconsistentLine s.commit why)) rest code
      | none =>
        Asked (.tools false) Workflow.Response.tools rest fun z rest2 =>
          match z with
          | .error e => StartStopped w.json (some t.text) (stageStopS t.text e) rest2 code
          | .ok _ =>
            Asked (.view 0 s.tree roots) Workflow.Response.view rest2 fun v rest3 =>
              match v with
              | .error e => StartStopped w.json (some t.text) (stageStopS t.text e) rest3 code
              | .ok view =>
                Asked (.leanexport 0 view [MT] [MT ++ ".entry"]) Workflow.Response.leanexport rest3
                  fun y rest4 => EntryRun w lim t x s.commit M view dir argv y rest4 code

/-- C5 after R1: C1's single entry (`TargetS`'s, the shipped `checkTarget`), the emptied + the
no-adapter stops (before any discovery), then the chain (`dir` = `--project`'s, else `.`). -/
def ServedCheck (h : ByteArray → String) (lim : Limits) (a : ProfileCheck.Args) : ContRel :=
  fun c i s evs code =>
  match ProfileCheck.checkTarget (i.profiles.getD []) a.target with
  | none =>
    StartStopped a.json none
      (.plain .usage s!"unknown target {a.target}: the library snapshot {c} does not list it") evs
      code
  | some x =>
    if x.operations = [] then
      StartStopped a.json (some (FvdepCore.Oracle.Target.profile x.id x.version).text)
        (.plain .usage
          s!"{(FvdepCore.Oracle.Target.profile x.id x.version).text} lists no operations")
        evs code
    else
      match a.argv with
      | none =>
        StartStopped a.json (some (FvdepCore.Oracle.Target.profile x.id x.version).text)
          (.plain .usage "Give the package's adapter after \"--\".") evs code
      | some argv => ChainRun ⟨a.json, c⟩ h lim x s i (a.project.getD ".") argv evs code

/-- C5: a complete run of `fvdep profile … --check` = R1, then `ServedCheck`. -/
def ProfileCheckRun (h : ByteArray → String) (lim : Limits) (a : ProfileCheck.Args) (evs : Evs)
    (code : UInt32) : Prop :=
  SelectRun (StartStopped a.json none) (ServedCheck h lim a) lim a.project evs code

/-- An effect `fvdep profile … --check` may issue: R1's, T1 without kernel pins, K2's discovery,
the view, an export, a sample step, an adapter step, a text write, `--json`'s envelope. -/
def ProfileAllowed (e : FvdepCore.Eff) : Prop :=
  (∃ x, e = .project x) ∨
    (∃ d c, e = .file d "fvdep.toml" c) ∨
    (∃ t, e = .parse t) ∨
    (∃ p l, e = .snapshot p l) ∨
    e = .workflow (.tools false) ∨
    (∃ t rs, e = .workflow (.closure 0 t rs)) ∨
    (∃ t rs, e = .workflow (.view 0 t rs)) ∨
    (∃ v im rs, e = .workflow (.leanexport 0 v im rs)) ∨
    (∃ k v d r s, e = .workflow (.evaluate k v d r s)) ∨
    (∃ k d a b, e = .workflow (.adapter k d a b)) ∨
    (∃ s, e = .out s) ∨ (∃ s, e = .err s) ∨ ∃ b, e = .outBytes b

/-! ## The command line -/

/-- C5's tokens after the command, read from (target, check seen, project) to the result: before
`--` one target (no leading `--`), one `--check`, at most one `--project <dir>` (`<dir>` ≠ `--`: the
first standalone `--` = the separator), any order; the line's end = no argv; `--` + ≥ 1 token =
the argv, verbatim. -/
inductive ProfileTokens :
    Option String →
      Bool → Option String → List String → String × Option String × Option (List String) → Prop
  | done (t : String) (p : Option String) : ProfileTokens (some t) true p [] (t, p, none)
  |
  argv (t : String) (p : Option String) (a : String) (as : List String) :
    ProfileTokens (some t) true p ("--" :: a :: as) (t, p, some (a :: as))
  |
  check (t : Option String) (p : Option String) (rest : List String)
    (r : String × Option String × Option (List String)) :
    ProfileTokens t true p rest r → ProfileTokens t false p ("--check" :: rest) r
  |
  project (t : Option String) (c : Bool) (d : String) (rest : List String)
    (r : String × Option String × Option (List String)) :
    d ≠ "--" →
      ProfileTokens t c (some d) rest r → ProfileTokens t c none ("--project" :: d :: rest) r
  |
  target (c : Bool) (p : Option String) (x : String) (rest : List String)
    (r : String × Option String × Option (List String)) :
    x.startsWith "--" = false →
      ProfileTokens (some x) c p rest r → ProfileTokens none c p (x :: rest) r

/-- C5 + A3: a well-formed `profile` line — `profile` + its tokens (`--json` among them before `--`;
the target read by C1's `ProfileRef`), or a leading `--project <dir>` + `profile` + tokens holding
no command-local `--project`. -/
def ProfileLine (args : List String) (a : ProfileCheck.Args) : Prop :=
  (∃ ts rest t,
      args = "profile" :: ts ∧
        JsonTaken ts a.json rest ∧
        ProfileTokens none false none rest (t, a.project, a.argv) ∧
        ProfileRef.parse t = some a.target) ∨
    ∃ d ts rest t,
      args = "--project" :: d :: "profile" :: ts ∧
        JsonTaken ts a.json rest ∧
        ProfileTokens none false none rest (t, none, a.argv) ∧
        ProfileRef.parse t = some a.target ∧ a.project = some d

end FvdepAudit.Workflow.ProfileCheck.Spec

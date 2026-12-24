import FvdepCore.Oracle.SampleRead
import FvdepCore.Package.Grammar
import FvdepCore.Workflow.Differential
import FvdepCore.Workflow.Report

/-! `fvdep profile <profile>[@<ver>] --check` as a plan (contract `docs/contracts/U10-profiles.md`
C5 + C6): R1's snapshot (`select`), C1's single-entry resolution (`checkTarget`), the emptied +
no-adapter stops, then C4's E2 + T1 + the view + E3 + the models' export, then per operation (record
order) C6's sample step + its reader, the requests' bounds, U8-E's contained adapter step over the
same inputs + `pair`; the result = `verdict` over every operation's observations. Read-only: no
project file written, no writer lock, no receipt (development evidence) — fvdep's own cache + step
files aside (the snapshot's store, the views, the steps' run directories). -/

namespace FvdepCore.Workflow.ProfileCheck

open FvdepCore FvdepCore.Workflow.Check FvdepCore.Workflow.Report
open FvdepCore.Index.Command (lines textOfBytes)

/-- C5: a parsed `profile … --check` line — the target (C1), `--project <dir>`, the adapter's argv
after `--` (none = no `--`), `--json`. -/
structure Args where
  target : FvdepCore.Package.ProfileRef
  project : Option String := none
  argv : Option (List String) := none
  json : Bool := false

/-- C5's evidence-scope line (the first line of the final stderr write once an adapter step was
asked). -/
def scopeLine : String :=
  "Evidence scope: development evidence (the model against the package as run), never a proof; " ++
    "trusted: the adapter + the package's runtime."

/-- C5's usage line when no adapter follows a known target. -/
def noAdapter : String := "Give the package's adapter after \"--\"."

/-- C1's single-entry resolution (`checkTarget`): a version = that (id, version) row (either
area); none = the id's current published entry, else its current preview (`currentIn`: never an
earlier version past an emptied latest one). -/
def checkTarget (rs : List FvdepCore.Index.ProfileRow) (r : FvdepCore.Package.ProfileRef) :
    Option FvdepCore.Index.ProfileRow :=
  match r.version with
  | some v => rs.find? fun x => x.id == r.id && x.version == v
  | none =>
    match currentIn .published (rs.filter fun x => x.id == r.id) with
    | some x => some x
    | none => currentIn .preview (rs.filter fun x => x.id == r.id)

/-! ## The result (`profileVerdict`) -/

/-- C5: a mismatch — the operation, the input, the package's reply + the model's (each as printed).
-/
structure Mismatch where
  operation : String
  input : String
  package : String
  model : String
  deriving DecidableEq, Repr

/-- C5: one operation's observations folded — its supported comparisons (`matched` | `mismatch`),
its first mismatch, the infrastructure observation ending it (code + detail). -/
structure OpOut where
  count : Nat
  differs : Option Mismatch
  infra : Option (FvdepCore.Evidence.Infra × String)

/-- C5's line of a mismatch. -/
def Mismatch.line (subject : String) (m : Mismatch) : String :=
  s!"MODEL DIFFERS {subject} {m.operation}: input {m.input}: package {m.package}, model {m.model}"

/-- C5: one operation's observations in order (`pair`'s): a `matched` or `mismatch` comparison
counted, the first mismatch kept, an `unsupported` one skipped; an `infra`
observation ends the operation (nothing after it read). -/
def opOut (op : String) : List FvdepCore.Evidence.Obs → OpOut
  | [] => ⟨0, none, none⟩
  | .infra k d :: _ => ⟨0, none, some (k, d)⟩
  | .compare _ _ x c :: rest =>
    let o := opOut op rest
    match c with
    | .matched => { o with count := o.count + 1 }
    | .mismatch got want =>
      { o with
        count := o.count + 1
        differs := some ⟨op, x, got, want⟩ }
    | .unsupported => o
  | _ :: rest => opOut op rest

/-- C5: the run so far — every finished operation's mismatch (record order), the supported
comparisons counted, whether an adapter step was asked. -/
structure Acc where
  differs : List Mismatch := []
  count : Nat := 0
  asked : Bool := false

/-- Where the report goes: `--json` + the served library commit. -/
structure Sink where
  json : Bool
  commit : Ids.Commit

/-- Interface §6's `profile` result: the entry checked (null before it is known), whether the model
matches the package (null without a complete check), the inputs compared, the mismatches. -/
def resultOf (profile : Option String) (agrees : Option Bool) (acc : Acc) :
    List (String × FvdepCore.Json.Value) :=
  [("inputs", .int acc.count), ("matches", (agrees.map .bool).getD .null),
    ("mismatches",
      .arr
        (acc.differs.map fun m =>
          .obj
            [("input", .str (Doc.clip m.input)), ("model", .str (Doc.clip m.model)),
              ("operation", .str (Doc.clip m.operation)), ("package", .str (Doc.clip m.package))])),
    ("profile", (profile.map .str).getD .null)]

/-- J2's layout check over a `profile` envelope. -/
def sealedCheck (e : FvdepCore.Doc.Envelope) : FvdepCore.Doc.Envelope :=
  FvdepCore.Doc.Answer.sealed (resultOf none none {}) e

/-- C5's final text writes: stdout's lines (one write, when any), then stderr's (one write, when
any), then the exit. -/
def finish (out err : List String) (code : UInt32) : Plan UInt32 :=
  let tail : Plan UInt32 :=
    if err.isEmpty then .pure code else .step (.err (lines err)) fun _ => .pure code
  if out.isEmpty then tail else .step (.out (lines out)) fun _ => tail

/-- C5: the scope line once an adapter step was asked. -/
def scopeOf (acc : Acc) : List String := if acc.asked then [scopeLine] else []

/-- C5's stop before the loop: its line on stderr, exit 2; `--json`: then its envelope, naming the
entry once the target resolved (`subject`). -/
def startStop (json : Bool) (subject : Option String) (st : Stop) : Plan UInt32 :=
  FvdepCore.Doc.Answer.stop json
    (sealedCheck
      (FvdepCore.Doc.Answer.stopOf .profile (resultOf subject none {}) st.code st.detail))
    st.line

/-- C5's stop inside the loop: the mismatches so far on stdout, the scope line (when an adapter step
was asked) + the stop's line on stderr, exit 2; `--json`: the stderr lines, then the envelope. -/
def stopped (w : Sink) (subject : String) (acc : Acc) (st : Stop) : Plan UInt32 :=
  if w.json then
    FvdepCore.Doc.Answer.document (scopeOf acc ++ [st.line])
      (sealedCheck
        (FvdepCore.Doc.Answer.stopOf .profile (resultOf (some subject) none acc) st.code st.detail))
  else finish (acc.differs.map (Mismatch.line subject)) (scopeOf acc ++ [st.line]) 2

/-- C5's result after the last operation: a mismatch anywhere = its lines, exit 1; else `MODEL
MATCHES` with the supported comparisons counted, exit 0; `--json`: the scope line, then the
envelope. -/
def done (w : Sink) (subject : String) (acc : Acc) : Plan UInt32 :=
  if w.json then
    FvdepCore.Doc.Answer.document (scopeOf acc)
      (sealedCheck
        (FvdepCore.Doc.Answer.answerOf .profile (if acc.differs.isEmpty then .ok else .negative)
          (some w.commit) (resultOf (some subject) (some acc.differs.isEmpty) acc)))
  else
    if acc.differs.isEmpty then
      finish [s!"MODEL MATCHES {subject} ({acc.count} inputs)"] (scopeOf acc) 0
    else finish (acc.differs.map (Mismatch.line subject)) (scopeOf acc) 1

/-! ## Per operation (C6, C10, E7) -/

/-- C5's stop of a step's own fault (the sample step's, the adapter step's) in U5's classes
(`stepCode`), naming the operation. -/
def stepStop (subject op : String) (k : FvdepCore.Oracle.Cause) : Stop :=
  .infra (stepCode k.code) s!"{subject} {op}: {k.detail}"

/-- C6: the sample step's output refused by the reader. -/
def sampleStop (subject op : String) (f : FvdepCore.Oracle.SampleRead.Fault) : Stop :=
  .infra .io s!"{subject} {op}: the sample step's output {f.text}"

/-- C5: why the records' requests cannot go to the adapter — a record whose request line does not
read back to its values (interface §8's request profile; its 1-based rank), the batch past the
cap. -/
inductive ReqFault where
  | outside (k : Nat)
  | over
  deriving DecidableEq, Repr

/-- C5: the first record (rank from `k`) whose request line `decodeRequest` does not read back to
its values. -/
def firstOutside (sig : FvdepCore.Protocol.Sig) :
    Nat → List (List FvdepCore.Protocol.Val) → Option Nat
  | _, [] => none
  | k, xs :: rest =>
    if Workflow.Adapter.decodesBack sig xs then firstOutside sig (k + 1) rest else some k

/-- C5 (`requestsBound`): the adapter's batch for the records' values (each request line + LF, in
order: `Differential.batch`), or the first refusal — a record outside the request profile, then the
batch past `cap` (V1's `requestBytes`). -/
def requests (sig : FvdepCore.Protocol.Sig) (cap : Nat)
    (reqs : List (List FvdepCore.Protocol.Val)) : Except ReqFault ByteArray :=
  match firstOutside sig 1 reqs with
  | some k => .error (.outside k)
  | none =>
    let b := Differential.batch sig reqs
    if cap < b.size then .error .over else .ok b

/-- C5's text of a request refusal. -/
def reqText (cap : Nat) : ReqFault → String
  | .outside k => s!"sample input {k} is outside the adapter protocol's request profile"
  | .over => s!"the requests pass {cap} bytes"

/-- C5 per operation from rank `k` (record order): C6's sample step + its reader, every request
within the adapter protocol's bounds + the batch within `requestBytes`, U8-E's adapter step over
the same inputs, `pair` folded into `acc`; a stop = the lines so far + its line, exit 2. -/
def loop (w : Sink) (lim : Limits) (subject : String) (M : Lean.Name) (view dir : String)
    (argv : List String) :
    Nat → Acc → List (FvdepCore.Index.Registry.ProfileOp × FvdepCore.Oracle.Part) → Plan UInt32
  | _, acc, [] => done w subject acc
  | k, acc, (o, p) :: rest =>
    ask
      (.evaluate k view
        (FvdepCore.Oracle.Driver.sampleText M o.model o.samples (o.deviations.map (·.witness)))
        .empty lim.oracle.oracleSeconds)
      Workflow.Response.evaluate? (stopped w subject acc (internalStop "the sample step")) fun
      | .error c => stopped w subject acc (stepStop subject o.name c)
      | .ok b =>
        match FvdepCore.Oracle.SampleRead.read p.sig o.deviations.length b with
        | .error f => stopped w subject acc (sampleStop subject o.name f)
        | .ok recs =>
          let reqs := recs.map (·.1)
          match requests p.sig lim.oracle.requestBytes reqs with
          | .error q =>
            stopped w subject acc
              (.infra .io s!"{subject} {o.name}: {reqText lim.oracle.requestBytes q}")
          | .ok batch =>
            let asked := { acc with asked := true }
            ask (.adapter k dir argv batch) Workflow.Response.adapter?
              (stopped w subject asked (internalStop "the adapter step")) fun
              | .error c => stopped w subject asked (stepStop subject o.name c)
              | .ok obs =>
                let r := opOut o.name (Differential.pair p.sig argv reqs (recs.map (·.2)) obs)
                let next :=
                  { asked with
                    differs := asked.differs ++ r.differs.toList
                    count := asked.count + r.count }
                match r.infra with
                | some (code, d) =>
                  stopped w subject next (.infra (publicOf code) s!"{subject} {o.name}: {d}")
                | none => loop w lim subject M view dir argv (k + 1) next rest

/-! ## Before the loop (C4's chain) -/

/-- C4's E3 refusals over the profile entry (`oracle`'s texts, naming `t`). -/
def whyStop (t : FvdepCore.Oracle.Target) (c : String) (budget : Nat)
    (w : FvdepCore.Oracle.ProfileWhy) : Stop :=
  .plain .schema (FvdepCore.Oracle.Command.profileWhyLine t c budget w)

/-- C6 (consultant-24 R4): every operation's `samples` + each deviation's `witness` = a plain name
(P6) before a generated program names it (E3's `sameEntry` checks the represented names alone). -/
def plainRefs (ops : List FvdepCore.Index.Registry.ProfileOp) : Bool :=
  ops.all fun o =>
    FvdepCore.Package.Grammar.isPlainName o.samples &&
      o.deviations.all fun d => FvdepCore.Package.Grammar.isPlainName d.witness

/-- C4 after the models' export: each operation's partition (`modelParts`: its Sig + model), then
the loop from rank 0. -/
def onModels (w : Sink) (lim : Limits) (t : FvdepCore.Oracle.Target) (c : String) (M : Lean.Name)
    (view dir : String) (argv : List String) (ops : List FvdepCore.Index.Registry.ProfileOp) :
    Except FvdepCore.Oracle.Cause ByteArray → Plan UInt32
  | .error k => startStop w.json (some t.text) (causeStop t.text k)
  | .ok b =>
    match Export.read Lean.githash Lean.versionString b with
    | .error r =>
      startStop w.json (some t.text)
        (.infra .io s!"{t.text}: the models export is unreadable at line {r.line}: {r.reason}")
    | .ok ds =>
      match FvdepCore.Oracle.modelParts ds ops with
      | .error y => startStop w.json (some t.text) (whyStop t c lim.decodeNodes y)
      | .ok parts => loop w lim t.text M view dir argv 0 {} (ops.zip parts)

/-- C4's E3 after the entry's export: `profileEntry` (the decoded record = the row), the plain
references (`plainRefs`), then one export of the models (`modelRoots`). -/
def onEntry (w : Sink) (lim : Limits) (t : FvdepCore.Oracle.Target) (x : FvdepCore.Index.ProfileRow)
    (c : String) (M : Lean.Name) (view dir : String) (argv : List String) :
    Except FvdepCore.Oracle.Cause ByteArray → Plan UInt32
  | .error k => startStop w.json (some t.text) (causeStop t.text k)
  | .ok b =>
    match Export.read Lean.githash Lean.versionString b with
    | .error r =>
      startStop w.json (some t.text)
        (.infra .io s!"{t.text}: the registry export is unreadable at line {r.line}: {r.reason}")
    | .ok ds =>
      match FvdepCore.Oracle.profileEntry lim.decodeNodes x M ds with
      | .error y => startStop w.json (some t.text) (whyStop t c lim.decodeNodes y)
      | .ok e =>
        if plainRefs e.operations then
          let MT := FvdepCore.Oracle.Command.dotted M
          ask
            (.leanexport 0 view [MT]
              ((FvdepCore.Oracle.modelRoots e.operations).map FvdepCore.Oracle.Command.dotted))
            Workflow.Response.leanexport?
            (startStop w.json (some t.text) (internalStop "the models export"))
            (onModels w lim t c M view dir argv e.operations)
        else
          startStop w.json (some t.text)
            (.plain .schema
              (FvdepCore.Oracle.Command.inconsistentLine c
                s!"{t.text}'s entry names a samples or witness constant outside P6's plain names"))

/-- C4's chain after the target: K2's discovery of [M, W's version module] + E2's coherence (before
T1: an inconsistent snapshot never runs bwrap), T1 without kernel pins, the view, E3's export of
`M.entry` (module index 0). -/
def chain (w : Sink) (h : ByteArray → String) (lim : Limits) (x : FvdepCore.Index.ProfileRow)
    (s : FvdepCore.Oracle.Snap) (i : FvdepCore.Index.IndexFile) (dir : String)
    (argv : List String) : Plan UInt32 :=
  let t : FvdepCore.Oracle.Target := .profile x.id x.version
  let M := FvdepCore.Oracle.nameOf x.module
  let MT := FvdepCore.Oracle.Command.dotted M
  let roots := [MT, FvdepCore.Oracle.Command.versionModule]
  ask (.closure 0 s.tree roots) Workflow.Response.closure?
    (startStop w.json (some t.text) (internalStop "the library discovery")) fun
    | .error why => startStop w.json (some t.text) (.infra .io s!"{t.text}: the library: {why}")
    | .ok srcs =>
      match FvdepCore.Oracle.profileCoherence h (textOfBytes s.toolchain) i x M srcs with
      | some why =>
        startStop w.json (some t.text)
          (.plain .schema (FvdepCore.Oracle.Command.inconsistentLine s.commit why))
      | none =>
        ask (.tools false) Workflow.Response.tools?
          (startStop w.json (some t.text) (internalStop "the tools")) fun
          | .error k => startStop w.json (some t.text) (causeStop t.text k)
          | .ok _ =>
            ask (.view 0 s.tree roots) Workflow.Response.view?
              (startStop w.json (some t.text) (internalStop "the library view")) fun
              | .error k => startStop w.json (some t.text) (causeStop t.text k)
              | .ok view =>
                ask (.leanexport 0 view [MT] [MT ++ ".entry"]) Workflow.Response.leanexport?
                  (startStop w.json (some t.text) (internalStop "the registry export"))
                  (onEntry w lim t x s.commit M view dir argv)

/-- C5 after R1: C1's single entry (unknown = C1's line), an emptied entry, no adapter — each a
`usage` stop before any discovery — then the chain (the adapter's directory = `--project`'s, else
the working directory). -/
def served (h : ByteArray → String) (lim : Limits) (a : Args) (c : Ids.Commit)
    (i : FvdepCore.Index.IndexFile) (s : FvdepCore.Oracle.Snap) : Plan UInt32 :=
  match checkTarget (i.profiles.getD []) a.target with
  | none =>
    startStop a.json none
      (.plain .usage s!"unknown target {a.target}: the library snapshot {c} does not list it")
  | some x =>
    if x.operations.isEmpty then
      startStop a.json (some (FvdepCore.Oracle.Target.profile x.id x.version).text)
        (.plain .usage
          s!"{(FvdepCore.Oracle.Target.profile x.id x.version).text} lists no operations")
    else
      match a.argv with
      | none =>
        startStop a.json (some (FvdepCore.Oracle.Target.profile x.id x.version).text)
          (.plain .usage noAdapter)
      | some argv => chain ⟨a.json, c⟩ h lim x s i (a.project.getD ".") argv

/-- `fvdep profile <profile>[@<ver>] --check [--project <dir>] -- <argv…>` (`h` = the digest
function; IO: SHA-256 hex): R1's snapshot, then `served`. -/
def plan (h : ByteArray → String) (lim : Limits) (a : Args) : Plan UInt32 :=
  select (startStop a.json none) (served h lim a) lim a.project

/-- Human-facing usage text of `fvdep profile`. -/
def usage : String :=
  "Usage: fvdep profile <profile>[@<version>] --check [--json] [--project <dir>]\n" ++
    "                     -- <adapter> [<argument>...]\n\n" ++
    "Checks the model of one package profile against the real package. For each\n" ++
    "operation, fvdep evaluates the model at the profile's samples and at the\n" ++
    "witness of each deviation. Then it sends the same inputs to the adapter, which\n" ++
    "runs the package, and compares the replies with the model's.\n\n" ++
    "The result is development evidence, not a proof. It trusts the adapter and the\n" ++
    "package's runtime. fvdep writes no receipt and does not change your project\n" ++
    "files; it can write its cache and temporary files.\n\n" ++
    "Without a version, it checks the current published entry, else the current\n" ++
    "preview. The adapter speaks adapter protocol v1 on its standard input and\n" ++
    "output. It runs contained, in <dir> when you give --project, else in the\n" ++
    "current directory.\n\n" ++
    "Inside a project, it reads the library commit that fvdep.toml pins; outside one,\n" ++
    "the current head of the library source (FVDEP_LIBRARY_URL).\n\n" ++
    "Options:\n" ++
    "  --check          Compare the model with the package (required).\n" ++
    "  --json           Print the result as one JSON document (schema 1).\n" ++
    "  --project <dir>  Use the project in <dir> (before or after the command).\n" ++
    "  --help           Show this help.\n"

end FvdepCore.Workflow.ProfileCheck

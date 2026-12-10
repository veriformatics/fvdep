import FvdepCore.Index.Command
import FvdepCore.Library
import FvdepCore.Oracle
import FvdepCore.Oracle.Driver
import FvdepCore.Oracle.Resolve

/-! `fvdep oracle <target>` as a plan (contract `docs/contracts/U5b-oracle.md` E1–E5, V1–V5,
O1–O3; a profile target: `docs/contracts/U10-profiles.md` C4): the observation effects answer; the
pure stages decide in E1's order — project, manifest, snapshot, toolchain, index row, discovery +
coherence, view, export 1 + the entry, export 2 + the signature(s), stdin, staging over the
partitions (one per operation), one evaluation per partition with a valid request, merge, the batch
budget — and the replies leave in one stdout write after every check (I5). Every message = one line
through interface §1's line rule; each refusal exits 2. -/

namespace FvdepCore.Oracle.Command

open Lean FvdepCore.Ids FvdepCore.Index FvdepCore.Protocol FvdepCore.Index.Command
open FvdepCore.Index.Rules (entryModule closure)

/-- T's oracle limits (L's five + E5 + V's; the dev seam overrides them, `fvdep oracle` takes the
defaults). -/
structure Limits where
  library : FvdepCore.Library.Limits := {}
  decodeNodes : Nat := 1000000
  requestBytes : Nat := 67108864
  stagingBytes : Nat := 268435456
  batchBytes : Nat := 134217728
  oracleSeconds : Nat := 300
  deriving DecidableEq, Repr

/-- One `--limit <name>=<n>` of the dev seam (Q3): `none` = no limit of that name. -/
def Limits.set (l : Limits) (name : String) (n : Nat) : Option Limits :=
  match name with
  | "decodeNodes" => some { l with decodeNodes := n }
  | "requestBytes" => some { l with requestBytes := n }
  | "stagingBytes" => some { l with stagingBytes := n }
  | "batchBytes" => some { l with batchBytes := n }
  | "oracleSeconds" => some { l with oracleSeconds := n }
  | _ => (l.library.set name n).map fun x => { l with library := x }

/-! ## Texts (presentation) -/

def infraWord : FvdepCore.Evidence.Infra → String
  | .sandboxSetup => "sandbox_setup"
  | .toolMissing => "tool_missing"
  | .adapter => "adapter"
  | .fetchFailed => "fetch_failed"
  | .io => "io"

def causeLine (stage : String) (c : Cause) : String :=
  s!"infra {infraWord c.code}: oracle, {stage}: {c.detail}"

def manifestLine (dir : String) (e : FvdepCore.Manifest.ReadError) : String :=
  s!"infra {e.code.spelling}: {dir}/fvdep.toml: {e.detail}"

/-- A manifest found where a regular file must be (P1's `lstat`, Q2's read). -/
def irregularLine (dir : String) (link : Bool) : String :=
  if link then s!"infra io: {dir}/fvdep.toml is a link (never followed)"
  else s!"infra io: {dir}/fvdep.toml is not a regular file (special file)"

/-- P3's refusal (U8 Q1's typed cause) as `oracle` prints it. -/
def refusedLine : FvdepCore.Project.Refused → String
  | .notFound d => s!"No fvdep.toml found in {d}."
  | .irregular d f => irregularLine d (f == .link)
  | .fault d r => s!"infra io: {d}/fvdep.toml could not be examined: {r}"

def unknownLine (t : Target) (commit : String) : String :=
  s!"unknown target {t.text}: the library snapshot {commit} does not list it"

def indexLine (commit : String) (e : IndexError) : String :=
  s!"the library snapshot {commit} holds an index.json outside schemas 1 and 2: {e.render}"

def inconsistentLine (commit why : String) : String :=
  s!"the library snapshot {commit} is inconsistent: {why}"

def whyLine (t : Target) (commit : String) (budget : Nat) : Why → String
  | .inconsistent r => inconsistentLine commit r
  | .budget => s!"infra io: the registry entry of {t.text} exceeds {budget} nodes"
  | .cannotCarry => s!"the spec of {t.text} has a type the adapter protocol cannot carry"

/-- U10 C4's refusal texts over a profile entry. -/
def profileWhyLine (t : Target) (commit : String) (budget : Nat) : ProfileWhy → String
  | .why w => whyLine t commit budget w
  | .incoherent =>
    s!"the library snapshot {commit} is incoherent: {t.text}'s entry differs from its index row"
  | .cannotServe m => s!"the model {m} of {t.text} has a type the adapter protocol cannot carry"

def exportLine (k : Nat) (r : Export.Refusal) : String :=
  match r.cls with
  | .malformed =>
    s!"infra io: oracle, export {k}: the export is malformed at line {r.line}: " ++ r.reason
  | .profile =>
    s!"infra io: oracle, export {k}: the export is outside the reader's profile at line " ++
      s!"{r.line}: {r.reason}"

/-! ## V1–V2 staging -/

/-- The module W's `Val.version` needs in every view (W0). -/
def versionModule : String := "Fvdep.Semver.Version.V1_0_0"

/-- A name with plain components as K + the steps spell it. -/
def dotted (n : Name) : String := ".".intercalate (Driver.parts n)

/-- V2's state: the requests so far (reversed), the staged W1 text + its bytes, the bytes charged
to the batch budget (each refused request's encoded reply). -/
structure Staging where
  reqs : List Req := []
  staged : String := ""
  stagedBytes : Nat := 0
  charged : Nat := 0

/-- Which budget V2 passed. -/
inductive Over where
  | staging
  | batch
  deriving DecidableEq, Repr

/-- V1 + V2 from byte offset `i`: each LF-ended line (a final fragment without LF = one more line;
`Protocol.lines`' reading) through `decodeRequest`; a refused one = its `invalid` reply, charged to
the batch budget at once; a valid one = its W1 line staged for `requests.txt`. The first budget
passed stops. -/
def stageFrom (lim : Limits) (sig : Sig) (b : ByteArray) (i : Nat) (st : Staging) :
    Except Over Staging :=
  if h : i < b.size then
    have := Export.le_lineEnd b i (Nat.le_of_lt h)
    let e := Export.lineEnd b i
    match decodeRequest sig (b.extract i e) with
    | .error r =>
      let c := st.charged + (encodeReply (.invalid r)).size
      if lim.batchBytes < c then .error .batch
      else
        stageFrom lim sig b (e + 1)
          { st with
            reqs := .invalid r :: st.reqs, charged := c }
    | .ok xs =>
      let w := Wire.encodeArgs xs ++ "\n"
      let n := st.stagedBytes + w.utf8ByteSize
      if lim.stagingBytes < n then .error .staging
      else
        stageFrom lim sig b (e + 1)
          { st with
            reqs := .valid :: st.reqs
            staged := st.staged ++ w
            stagedBytes := n }
  else .ok st
termination_by b.size - i
decreasing_by all_goals omega

/-- V4: the replies' encoded bytes in order, counted while encoding: `none` once past `cap`. -/
def encodeAll (cap : Nat) : List Reply → ByteArray → Option ByteArray
  | [], acc => some acc
  | r :: rest, acc =>
    let acc := acc ++ encodeReply r
    if cap < acc.size then none else encodeAll cap rest acc

/-! ## U10 C4: a batch over a profile entry's operations -/

/-- V2's state over the partitions (one per operation, record order): the requests so far
(reversed: each refused (its reason) or valid for its partition), each valid request's partition +
W1 line (reversed), the staged bytes, the bytes charged to the batch budget (each refused request's
encoded reply). -/
structure Batch where
  slots : List Slot := []
  staged : List (Nat × String) := []
  stagedBytes : Nat := 0
  charged : Nat := 0

/-- V1 + V2 over the partitions from byte offset `i` (`stageFrom`'s walk): each line dispatched
among the partitions' signatures (`decodeAmong`); a refused one = its `invalid` reply, charged to
the batch budget at once; a valid one = its W1 line staged for its partition. Both budgets cover the
whole batch: the first line passing one stops. -/
def stageAll (lim : Limits) (sigs : List Sig) (b : ByteArray) (i : Nat) (st : Batch) :
    Except Over Batch :=
  if h : i < b.size then
    have := Export.le_lineEnd b i (Nat.le_of_lt h)
    let e := Export.lineEnd b i
    match decodeAmong sigs (b.extract i e) with
    | .error r =>
      let c := st.charged + (encodeReply (.invalid r)).size
      if lim.batchBytes < c then .error .batch
      else
        stageAll lim sigs b (e + 1)
          { st with
            slots := .invalid r :: st.slots, charged := c }
    | .ok (k, xs) =>
      let w := Wire.encodeArgs xs ++ "\n"
      let n := st.stagedBytes + w.utf8ByteSize
      if lim.stagingBytes < n then .error .staging
      else
        stageAll lim sigs b (e + 1)
          { st with
            slots := .valid k :: st.slots
            staged := (k, w) :: st.staged
            stagedBytes := n }
  else .ok st
termination_by b.size - i
decreasing_by all_goals omega

/-- Partition `k`'s `requests.txt`: its requests' W1 lines in input order (`staged` in input
order). -/
def textOf (staged : List (Nat × String)) (k : Nat) : String :=
  String.join ((staged.filter (·.1 == k)).map (·.2))

/-! ## The plan -/

/-- A refusal: its lines on stderr, exit 2. -/
def refuse (ms : List String) : Plan UInt32 := stop ms 2

/-- After every check: the encoded replies on stdout (no write for none), exit 0 — or the batch
budget's refusal. -/
def reply (lim : Limits) (rs : List Reply) : Plan UInt32 :=
  match encodeAll lim.batchBytes rs .empty with
  | none => refuse [s!"infra io: oracle, output: the encoded batch exceeds {lim.batchBytes} bytes"]
  | some b => if b.size == 0 then .pure 0 else .step (.outBytes b) fun _ => .pure 0

/-- V3 → V4: the step's reply lines merged with the refused requests. -/
def onEvaluate (lim : Limits) (sig : Sig) (reqs : List Req) : Response → Plan UInt32
  | .evaluate (.ok b) =>
    match merge sig.result reqs b with
    | .ok rs => reply lim rs
    | .error k => refuse [s!"infra io: oracle, evaluate: the driver's reply {k} is malformed"]
  | .evaluate (.error c) => refuse [causeLine "evaluate" c]
  | _ => refuse [internal "the evaluation"]

/-- V1–V3 after stdin: staging + budgets; no valid request ⇒ no step. -/
def onStdin (lim : Limits) (M spec : Name) (sig : Sig) (view : String) : Response → Plan UInt32
  | .stdin (.bytes b) =>
    if lim.requestBytes < b.size then
      refuse [s!"infra io: oracle, input: the batch exceeds {lim.requestBytes} bytes"]
    else
      match stageFrom lim sig b 0 {} with
      | .error .batch =>
        refuse [s!"infra io: oracle, output: the encoded batch exceeds {lim.batchBytes} bytes"]
      | .error .staging =>
        refuse
          [s!"infra io: oracle, input: the staged requests.txt exceeds {lim.stagingBytes} bytes"]
      | .ok st =>
        let reqs := st.reqs.reverse
        if reqs.all (· != .valid) then
          match merge sig.result reqs .empty with
          | .ok rs => reply lim rs
          | .error k => refuse [s!"infra io: oracle, evaluate: the driver's reply {k} is malformed"]
        else
          .step (.evaluate view (Driver.driverText M spec) st.staged.toUTF8 lim.oracleSeconds)
            (onEvaluate lim sig reqs)
  | .stdin .tooLarge =>
    refuse [s!"infra io: oracle, input: the batch exceeds {lim.requestBytes} bytes"]
  | .stdin (.failed r) => refuse [s!"infra io: oracle, input: {r}"]
  | _ => refuse [internal "the input read"]

/-- U10 C4: V3–V4 over the partitions from `k` (record order): a partition with a valid request =
one evaluation step over its staged lines (the driver applying its model), its reply lines read
(`merge`: one per valid request, in order) + their bytes charged to the batch budget before the next
step; a partition without one = no step; none left → the replies merged in request order
(`interleave`) + written (`reply`). Any refusal ends the command before any reply. -/
def evalFrom (lim : Limits) (M : Name) (view : String) (slots : List Slot)
    (staged : List (Nat × String)) : Nat → List Part → List (List Reply) → Nat → Plan UInt32
  | _, [], done, _ => reply lim (interleave slots done.reverse)
  | k, p :: ps, done, charged =>
    if slots.count (.valid k) = 0 then
      evalFrom lim M view slots staged (k + 1) ps ([] :: done) charged
    else
      .step (.evaluate view (Driver.driverText M p.fn) (textOf staged k).toUTF8 lim.oracleSeconds)
        fun
        | .evaluate (.ok b) =>
          match merge p.sig.result (List.replicate (slots.count (.valid k)) .valid) b with
          | .error j =>
            refuse [s!"infra io: oracle, {p.stage}: the driver's reply {j} is malformed"]
          | .ok rs =>
            let c := charged + (rs.map fun x => (encodeReply x).size).sum
            if lim.batchBytes < c then
              refuse
                [s!"infra io: oracle, output: the encoded batch exceeds {lim.batchBytes} bytes"]
            else evalFrom lim M view slots staged (k + 1) ps (rs :: done) c
        | .evaluate (.error c) => refuse [causeLine p.stage c]
        | _ => refuse [internal "the evaluation"]

/-- U10 C4: V1–V4 after stdin over a profile entry's partitions: the batch cap, the staging over
every partition's signature, then one evaluation per partition with a valid request. -/
def onBatch (lim : Limits) (M : Name) (parts : List Part) (view : String) : Response → Plan UInt32
  | .stdin (.bytes b) =>
    if lim.requestBytes < b.size then
      refuse [s!"infra io: oracle, input: the batch exceeds {lim.requestBytes} bytes"]
    else
      match stageAll lim (parts.map (·.sig)) b 0 {} with
      | .error .batch =>
        refuse [s!"infra io: oracle, output: the encoded batch exceeds {lim.batchBytes} bytes"]
      | .error .staging =>
        refuse
          [s!"infra io: oracle, input: the staged requests.txt exceeds {lim.stagingBytes} bytes"]
      | .ok st => evalFrom lim M view st.slots.reverse st.staged.reverse 0 parts [] st.charged
  | .stdin .tooLarge =>
    refuse [s!"infra io: oracle, input: the batch exceeds {lim.requestBytes} bytes"]
  | .stdin (.failed r) => refuse [s!"infra io: oracle, input: {r}"]
  | _ => refuse [internal "the input read"]

/-- E4 after export 2: the signature, then stdin. -/
def onExport2 (lim : Limits) (t : Target) (commit : String) (M spec : Name) (view : String) :
    Response → Plan UInt32
  | .leanexport (.ok b) =>
    match Export.read Lean.githash Lean.versionString b with
    | .error r => refuse [exportLine 2 r]
    | .ok ds =>
      match specSig spec ds with
      | .error w => refuse [whyLine t commit lim.decodeNodes w]
      | .ok sig => .step (.stdin lim.requestBytes) (onStdin lim M spec sig view)
  | .leanexport (.error c) => refuse [causeLine "export 2" c]
  | _ => refuse [internal "export 2"]

/-- E3 + E5 after export 1: the spec constant, then export 2. -/
def onExport1 (lim : Limits) (t : Target) (m : ModuleId) (v : EntryVersion) (commit : String)
    (mods : List Name) (view : String) : Response → Plan UInt32
  | .leanexport (.ok b) =>
    match Export.read Lean.githash Lean.versionString b with
    | .error r => refuse [exportLine 1 r]
    | .ok ds =>
      match entrySpec lim.decodeNodes m v mods ds with
      | .error w => refuse [whyLine t commit lim.decodeNodes w]
      | .ok spec =>
        let S := FvdepCore.Ids.leanModule m v
        .step (.leanexport view [dotted S] [dotted spec])
          (onExport2 lim t commit (entryModule m v) spec view)
  | .leanexport (.error c) => refuse [causeLine "export 1" c]
  | _ => refuse [internal "export 1"]

/-- K after the coherence check: the view, then export 1. -/
def onView (lim : Limits) (t : Target) (m : ModuleId) (v : EntryVersion) (commit : String)
    (mods : List Name) : Response → Plan UInt32
  | .view (.ok view) =>
    let M := entryModule m v
    .step (.leanexport view [dotted M] [dotted M ++ ".entry"])
      (onExport1 lim t m v commit mods view)
  | .view (.error c) => refuse [causeLine "the library build" c]
  | _ => refuse [internal "the library view"]

/-- E2 after K's discovery: the coherence of the target's row, then the view. -/
def onClosure (h : ByteArray → String) (lim : Limits) (t : Target) (m : ModuleId) (v : EntryVersion)
    (s : Snap) (i : IndexFile) (o : Operation) : Response → Plan UInt32
  | .closure (.ok srcs) =>
    let M := entryModule m v
    match coherence h (textOfBytes s.toolchain) i o M srcs with
    | some why => refuse [inconsistentLine s.commit why]
    | none =>
      .step (.view s.tree [dotted M, versionModule])
        (onView lim t m v s.commit (closure (factsOf srcs) M))
  | .closure (.error r) => refuse [s!"infra io: oracle, the library: {r}"]
  | _ => refuse [internal "the library discovery"]

/-- U10 C4 after the models' export: each operation's partition, then stdin. -/
def onModels (lim : Limits) (t : Target) (commit : String) (M : Name)
    (ops : List Registry.ProfileOp) (view : String) : Response → Plan UInt32
  | .leanexport (.ok b) =>
    match Export.read Lean.githash Lean.versionString b with
    | .error r => refuse [exportLine 2 r]
    | .ok ds =>
      match modelParts ds ops with
      | .error w => refuse [profileWhyLine t commit lim.decodeNodes w]
      | .ok parts => .step (.stdin lim.requestBytes) (onBatch lim M parts view)
  | .leanexport (.error c) => refuse [causeLine "export 2" c]
  | _ => refuse [internal "export 2"]

/-- U10 C4's E3 after export 1: the profile entry (coherent with its row), then one export of its
models. -/
def onProfileEntry (lim : Limits) (t : Target) (commit : String) (r : ProfileRow) (M : Name)
    (view : String) : Response → Plan UInt32
  | .leanexport (.ok b) =>
    match Export.read Lean.githash Lean.versionString b with
    | .error x => refuse [exportLine 1 x]
    | .ok ds =>
      match profileEntry lim.decodeNodes r M ds with
      | .error w => refuse [profileWhyLine t commit lim.decodeNodes w]
      | .ok e =>
        .step (.leanexport view [dotted M] ((modelRoots e.operations).map dotted))
          (onModels lim t commit M e.operations view)
  | .leanexport (.error c) => refuse [causeLine "export 1" c]
  | _ => refuse [internal "export 1"]

/-- K after the profile's coherence check: the view, then export 1 of `M.entry`. -/
def onProfileView (lim : Limits) (t : Target) (commit : String) (r : ProfileRow) (M : Name) :
    Response → Plan UInt32
  | .view (.ok view) =>
    .step (.leanexport view [dotted M] [dotted M ++ ".entry"])
      (onProfileEntry lim t commit r M view)
  | .view (.error c) => refuse [causeLine "the library build" c]
  | _ => refuse [internal "the library view"]

/-- U10 C4's E2 after K's discovery: the profile row's coherence, then the view. -/
def onProfileClosure (h : ByteArray → String) (lim : Limits) (t : Target) (s : Snap) (i : IndexFile)
    (r : ProfileRow) (M : Name) : Response → Plan UInt32
  | .closure (.ok srcs) =>
    match profileCoherence h (textOfBytes s.toolchain) i r M srcs with
    | some why => refuse [inconsistentLine s.commit why]
    | none => .step (.view s.tree [dotted M, versionModule]) (onProfileView lim t s.commit r M)
  | .closure (.error x) => refuse [s!"infra io: oracle, the library: {x}"]
  | _ => refuse [internal "the library discovery"]

/-- L7 → E1 over the served snapshot: the toolchain, `index.json`, the target's row (a profile's:
U10 C4, an emptied entry refused), then K's discovery of the entry module + W's version module. -/
def served (h : ByteArray → String) (lim : Limits) (t : Target) (s : Snap) : Plan UInt32 :=
  match
    FvdepCore.Library.toolchainRefusal s.commit (textOfBytes s.toolchain)
      Index.Command.toolchain with
  | some r => refuse [r]
  | none =>
    match decodeIndex s.index with
    | .error e => refuse [indexLine s.commit e]
    | .ok i =>
      match t with
      | .profile p v =>
        match profileRowOf i p v with
        | none => refuse [unknownLine t s.commit]
        | some r =>
          if r.operations.isEmpty then refuse [t.text ++ " lists no operations"]
          else
            let M := nameOf r.module
            .step (.closure s.tree [dotted M, versionModule]) (onProfileClosure h lim t s i r M)
      | .op m v =>
        match rowOf i m v with
        | none => refuse [unknownLine t s.commit]
        | some o =>
          .step (.closure s.tree [dotted (entryModule m v), versionModule])
            (onClosure h lim t m v s i o)

/-- L: the snapshot (its notice first, on stderr), then the rest. -/
def onSnapshot (h : ByteArray → String) (lim : Limits) (t : Target) : Response → Plan UInt32
  | .snapshot (.ok s) =>
    match s.notice with
    | some n => .step (.err (lines [n])) fun _ => served h lim t s
    | none => served h lim t s
  | .snapshot (.error r) => refuse [r.line]
  | _ => refuse [internal "the library snapshot"]

/-- L for the pin (a project's) or the head. -/
def fetch (h : ByteArray → String) (lim : Limits) (t : Target) (pin : Option String) :
    Plan UInt32 := .step (.snapshot pin lim.library) (onSnapshot h lim t)

/-- P2 after Lake's parse: `validate` → the pin. -/
def onParse (h : ByteArray → String) (lim : Limits) (t : Target) (dir : String) :
    Response → Plan UInt32
  | .parse (.ok tree) =>
    match FvdepCore.Manifest.validate tree with
    | .ok mf => fetch h lim t (some (toString mf.library))
    | .error e => refuse [manifestLine dir (.schema e)]
  | .parse (.error e) => refuse [manifestLine dir (.parse e)]
  | _ => refuse [internal "the manifest parse"]

/-- P2 after the read: the text stage, then Lake's parse. -/
def onManifest (h : ByteArray → String) (lim : Limits) (t : Target) (dir : String) :
    Response → Plan UInt32
  | .file (.bytes b) =>
    match FvdepCore.Manifest.textStage b with
    | .ok text => .step (.parse text) (onParse h lim t dir)
    | .error e => refuse [manifestLine dir (.text e)]
  | .file .tooLarge => refuse [manifestLine dir (.text .tooLarge)]
  | .file .absent => refuse [s!"No fvdep.toml found in {dir}."]
  | .file (.nonregular k) => refuse [irregularLine dir (k == .link)]
  | .file (.fault r) => refuse [s!"infra io: {dir}/fvdep.toml could not be read: {r}"]
  | _ => refuse [internal "the manifest read"]

/-- P1–P3: the project (its pin) or none (the head). -/
def onProject (h : ByteArray → String) (lim : Limits) (t : Target) : Response → Plan UInt32
  | .project seen =>
    match FvdepCore.Project.selectProject seen with
    | .none => fetch h lim t none
    | .project dir =>
      .step (.file dir "fvdep.toml" (FvdepCore.Manifest.maxBytes + 1)) (onManifest h lim t dir)
    | .refuse r => refuse [refusedLine r]
  | _ => refuse [internal "the project observation"]

/-- `fvdep oracle <target> [--project <dir>]` (`h` = the digest function; IO: SHA-256 hex). -/
def plan (h : ByteArray → String) (lim : Limits) (t : Target) (explicit : Option String) :
    Plan UInt32 := .step (.project explicit) (onProject h lim t)

/-! ## The command line -/

/-- Human-facing usage text of `fvdep oracle` (CLI help). -/
def usage : String :=
  "Usage: fvdep oracle <id>@<version> [--project <dir>]\n\n" ++
    "Answers adapter protocol v1 requests with the spec of one library operation,\n" ++
    "or with the models of one profile entry (<id> = a profile, <version> = its\n" ++
    "entry version).\n" ++
    "Reads JSON request lines on stdin until the end of the input. Then writes one\n" ++
    "JSON reply line per request on stdout, in request order.\n\n" ++
    "The library snapshot is the commit that fvdep.toml pins. Outside a project,\n" ++
    "it is the head of the library source (FVDEP_LIBRARY_URL).\n\n" ++
    "Options:\n" ++
    "  --project <dir>  Use the project in <dir> (before or after the command).\n" ++
    "  --help           Show this help.\n"

/-- `oracle`'s arguments: one target + at most one `--project <dir>`, on either side of it (a first
`--project` = the option; an option-shaped target fails E1's grammar, so it needs no check here). -/
def parseArgs : List String → Option (String × Option String)
  | [t] => some (t, none)
  | [a, b, c] =>
    if a == "--project" then some (c, some b)
    else if b == "--project" then some (a, some c) else none
  | _ => none

end FvdepCore.Oracle.Command

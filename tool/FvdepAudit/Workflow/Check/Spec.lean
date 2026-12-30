import FvdepAudit.Index.Command.Spec
import FvdepAudit.Lifecycle.Transport.Spec
import FvdepAudit.Workflow.Differential.Spec
import FvdepCore.Workflow.Check

/-! `fvdep check [<id>…]` written apart (contract `docs/contracts/U8-workflow.md` C1–C11 +
Q1–Q6, W1): a complete run as a relation over the observation answers, in C2's order — the project
(Q1), the manifest (Q3: Q2's read, the text stage, Lake's parse, `validate`), C1's requested ids,
the lock (Q4), W1's cache check, the pinned snapshot (Q5: its notice, the toolchain, `index.json`),
the library source's lifecycle record (U11 S1 + S3: the store, L3's read; damaged = `io`), the
consumer's Lake pin (Q6: its line), the one capture + T1 (+ K4) + the library's rows (none for a
request without a proof entry) — then each requested entry in manifest order (C3: the index row,
K's discovery + E2's coherence, the digests, the projection; C4: the barrier; C5: the view, E3's
export + the entry's spec + ABI shape, the shape + trusted-root checks, the key; C6: the phases,
the exports re-hashed, J's S → G → A, K once, E5; a differential entry, C7: the row + discovery,
the view, E3's + E4's exports, C9's requests, the oracle's evaluation, the adapter step, E7 over
`pair`'s observations), the clock once, then the report (R8's typed
selection `reportS`: C8 + C11; `--json`: J's envelope `envelopeS`, the last write).
This unit's decisions are restated here from the contract (Q's maps + their messages, C1's
membership, the capture's module list, C3–C5's stops, the key, the phases' request, the
attribution check, C11's exit). Shared with the shipped code: the claimed functions
(`selectProject`, `textStage`, `validate`, `decodeLock`, `toolchainRefusal`, `decodeIndex`,
`rowOf`, `coherence`, `entrySpec`, `entryAbi`, `requestOf` + `verdictOf` (U6), `Export.read`,
`stages` + `judgeObs` (U7 J), `result` (U2 E5), `statementDigest` (U7 S0), `frame` (U3 H3),
`specSig` (U5b E4), `stageFrom` (U5b V2), `merge` (U5b V4), `Adapter.of` + `requestBytes` (C9:
`requestsExact`), `driverText` (U5b W5), `Differential.render` (C10: `AdapterRun` reads `PairRun`
for the typed pairing + `render` for each observation, `renderKind`; its fault texts = tested
presentation),
`closureFiles` + `closure` (U4 C4), `receiptOf`, `lockState`, `entriesFor`, `agreement`,
`retraction`, `checkExit` (U2 P3–P9), `overlap` (U7 B10)), Q6's reading of Lake's lock
(`lakeRev`), C4's reason text + cause (`refusedReason`'s object + location, `refusalCause`:
tested presentation; its code = `refusalCodeS`, written apart), the data adapters (`factsOf`,
`sourceFiles`, `kresults`, `kernelLines`, `modulePath`, `cutDetail`, `dotted`, `nameOf`,
`leanModule`, `entryModule`), the grammar + presentation (`escapeControls`, the U3/U4 refusal
renderings, `codeWord`, `PublicCode.spelling`, `Trust.residues`, the report's text `present` +
`block`, the reason texts `retractedText` + `proofRequiredText`), the effect vocabulary; the run
relation's writes (`Stopped`, `Finished`) name the plan's `report`, `envelope` + `stopEnvelope` —
each equal to its layout written apart below (`reportS`: claim `checkResults`; `envelopeS`,
`stopEnvelopeS`: claim `jsonResults`) — + `jsonLine` (U3 J4's canonical text of U3 D6's
`Envelope.toJson`, then LF). U11 S1–S3 adds the store + L3's record read (`readRecord`: claim
`recordReadExact`; the damage text `Library.damaged` = tested presentation), the status snapshot
(`snapshotS`: claim `snapshotExact`) + its head (`statusHeadS`, `headStateS`; J2's fallback keeps a
UTC fetch time: `isUtc`, U3 D2). -/

namespace FvdepAudit.Workflow.Check.Spec

open Lean FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Judge
open FvdepCore.Doc.Answer (jsonLine)
open FvdepCore.Index FvdepCore.Workflow FvdepCore.Workflow.Check
open FvdepCore.Project (Choice FileObs selectProject)
open FvdepCore.Oracle (Cause Snap Src)
open FvdepCore.Doc (PublicCode)
open FvdepAudit.Index.Command.Spec (Out)

abbrev Evs := List (FvdepCore.Eff × FvdepCore.Response)

/-! ## Q's maps + messages (Q1–Q6, C1) -/

/-- A stop whose line is its detail. -/
def plainS (c : PublicCode) (d : String) : Stop := ⟨c, d, d⟩

/-- An infrastructure stop: `infra <code>: <detail>`. -/
def infraS (c : PublicCode) (d : String) : Stop := ⟨c, d, s!"infra {c.spelling}: {d}"⟩

def noProjectS : String := "No fvdep.toml found. Run \"fvdep init\" in your project directory."

/-- A project file found where a regular file must be. -/
def irregularS (file : String) (link : Bool) : String :=
  if link then s!"{file} is a link (never followed)" else s!"{file} is not a regular file"

/-- Q1: none found (search or `--project`) = `no_project`; a link or special file, an `lstat`
fault = `io` naming the manifest. -/
def projectS : Choice → Except Stop String
  | .project d => .ok d
  | .none => .error (plainS .noProject noProjectS)
  | .refuse (.notFound _) => .error (plainS .noProject noProjectS)
  | .refuse (.irregular d f) => .error (infraS .io (irregularS s!"{d}/fvdep.toml" (f == .link)))
  | .refuse (.fault d r) => .error (infraS .io s!"{d}/fvdep.toml could not be examined: {r}")

/-- Q3's public code, written apart from `ReadError.code`: Lake's tree under another key shape (U3
T1: `ofLake`'s key refusal) = `internal`; every other refusal (the text stage, Lake's syntax,
validation) = `schema`. -/
def manifestCodeS : FvdepCore.Manifest.ReadError → PublicCode
  | .text _ => .schema
  | .parse (.key _) => .internal
  | .parse _ => .schema
  | .schema _ => .schema

/-- U3 T's refusal naming the manifest (its detail = U3 T's tested presentation, shared). -/
def manifestS (dir : String) (e : FvdepCore.Manifest.ReadError) : Stop :=
  infraS (manifestCodeS e) s!"{dir}/fvdep.toml: {e.detail}"

/-- Q3 before Lake's parse. -/
def manifestTextS (dir : String) : FileObs → Except Stop String
  | .bytes b =>
    match FvdepCore.Manifest.textStage b with
    | .ok t => .ok t
    | .error e => .error (manifestS dir (.text e))
  | .tooLarge => .error (manifestS dir (.text .tooLarge))
  | .absent => .error (plainS .noProject noProjectS)
  | .nonregular k => .error (infraS .io (irregularS s!"{dir}/fvdep.toml" (k == .link)))
  | .fault r => .error (infraS .io s!"{dir}/fvdep.toml could not be read: {r}")

/-- Q3 after Lake's parse. -/
def manifestOfS (dir : String) :
    Except FvdepCore.Manifest.ParseError FvdepCore.Manifest.Tree →
      Except Stop FvdepCore.Manifest.ManifestFile
  | .ok t =>
    match FvdepCore.Manifest.validate t with
    | .ok m => .ok m
    | .error e => .error (manifestS dir (.schema e))
  | .error e => .error (manifestS dir (.parse e))

/-- C1: the first requested id outside the manifest = `usage`; else the requested entries in
manifest order (none requested = all). -/
def requestedS (mf : FvdepCore.Manifest.ManifestFile) (ids : List ModuleId) :
    Except Stop (List FvdepCore.Manifest.Entry) :=
  match ids.find? fun m => !mf.modules.any (·.decl.module == m) with
  | some m => .error (plainS .usage s!"{m} is not a module of fvdep.toml")
  | none =>
    .ok (if ids = [] then mf.modules else mf.modules.filter fun e => ids.contains e.decl.module)

/-- Q4: absent = no lock; a link or special file, a fault = `io`; over 1 MiB = `schema`
`too_large`; D4's refusal = `schema` + its pointer. -/
def lockOfS (dir : String) : FileObs → Except Stop (Option Lock)
  | .absent => .ok none
  | .nonregular k => .error (infraS .io (irregularS s!"{dir}/fvdep.lock" (k == .link)))
  | .fault r => .error (infraS .io s!"{dir}/fvdep.lock could not be read: {r}")
  | .tooLarge => .error (infraS .schema s!"{dir}/fvdep.lock: too_large")
  | .bytes b =>
    match FvdepCore.Doc.decodeLock b with
    | .ok l => .ok (some l)
    | .error e => .error (infraS .schema s!"{dir}/fvdep.lock: {e.render}")

/-- Q5: §1's toolchain message (`toolchain`), then `index.json` (outside schemas 1 and 2 =
`schema`). -/
def libraryOfS (s : Snap) : Except Stop IndexFile :=
  match
    FvdepCore.Library.toolchainRefusal s.commit (FvdepCore.Index.Command.textOfBytes s.toolchain)
      FvdepCore.Index.Command.toolchain with
  | some r => .error (plainS .toolchain r)
  | none =>
    match FvdepCore.Index.decodeIndex s.index with
    | .ok i => .ok i
    | .error e =>
      .error
        (infraS .schema
          (s!"the library snapshot {s.commit} holds an index.json outside schemas 1 and 2: " ++
            e.render))

/-- Q6's stderr line (`none` = no line): never an exit change. -/
def lakeLineS (pin : String) : FileObs → Option String
  | .absent => none
  | .nonregular _ => some "lake-manifest.json is not a regular file; the Lake pin was not compared."
  | .fault r => some s!"lake-manifest.json could not be read: {r}; the Lake pin was not compared."
  | .tooLarge =>
    some "lake-manifest.json could not be read: it passes 1 MiB; the Lake pin was not compared."
  | .bytes b =>
    match FvdepCore.Json.decode b with
    | .error _ =>
      some "lake-manifest.json could not be read: it is not JSON; the Lake pin was not compared."
    | .ok v =>
      match lakeRev v with
      | some x =>
        if x = pin then none
        else
          some
            (s!"Your Lake package requires fvdep at {x}; fvdep checks {pin}. " ++
              s!"Update the requirement to {pin}.")
      | none => none

/-- C2's one capture: the requested proof entries' implementation + proof modules, the first
occurrence of each, in manifest order. -/
def captureModsS (es : List FvdepCore.Manifest.Entry) : List String :=
  (((es.filter fun e => e.decl.kind = .proof).flatMap fun e =>
        e.implModules ++ e.proofModules).foldl
    (fun acc m => if m ∈ acc then acc else acc ++ [m]) [])

/-- Interface §6's code of an infrastructure cause. -/
def publicS : Infra → PublicCode
  | .sandboxSetup => .sandboxSetup
  | .toolMissing => .toolMissing
  | .adapter => .adapter
  | .fetchFailed => .fetchFailed
  | .io => .io

/-- C7 + C10: a fault of fvdep's own step — the oracle's evaluation, the adapter step's setup —
in U5's classes: a refused start = `sandbox_setup`, anything else = `io`; never `adapter`. -/
def stepS : Infra → PublicCode
  | .sandboxSetup => .sandboxSetup
  | .toolMissing => .io
  | .adapter => .io
  | .fetchFailed => .io
  | .io => .io

/-- A response of another kind (no fitting run gets one). -/
def internalS (what : String) : Stop :=
  plainS .internal s!"internal: {what} got another effect's response"

/-- O2: the clock's failure, apart — an answer outside D2's UTC = `io`, before any receipt carries
it. -/
def clockStopS : Stop := infraS .io "the clock gave no UTC time"

/-! ## The preflight (C2 through the rows) -/

/-- The preflight's end: no further effect, its value. -/
def Ends (evs : Evs) (r v : Except Stop Ctx) : Prop := evs = [] ∧ r = v

/-- One workflow effect + its answer of kind `inj`, then `P`. -/
def Asked {β : Type} (e : Workflow.Eff) (inj : β → Workflow.Response) (evs : Evs)
    (P : β → Evs → Prop) : Prop :=
  ∃ x rest, evs = (.workflow e, .workflow (inj x)) :: rest ∧ P x rest

/-- C2: the one capture, T1 (+ K4), the rows (a request holding a proof entry); T1 alone, without
kernel pins (differential entries alone: C7's views + steps); none for an empty request. -/
def CaptureRun (c : Ctx) (evs : Evs) (r : Except Stop Ctx) : Prop :=
  if c.entries.any (fun e => e.decl.kind = .proof) then
    Asked (.capture c.dir (captureModsS c.entries)) Workflow.Response.capture evs fun fs rest =>
      match fs with
      | .error d => Ends rest r (.error (infraS .io d))
      | .ok files =>
        Asked (.tools true) Workflow.Response.tools rest fun t rest2 =>
          match t with
          | .error k => Ends rest2 r (.error (infraS (publicS k.code) k.detail))
          | .ok fp =>
            Asked (.rows c.snap.tree) Workflow.Response.rows rest2 fun rw rest3 =>
              match rw with
              | .error why => Ends rest3 r (.error (infraS .io why))
              | .ok rows =>
                Ends rest3 r
                  (.ok
                    { c with
                      files
                      fp
                      rows })
  else
    if c.entries = [] then Ends evs r (.ok c)
    else
      Asked (.tools false) Workflow.Response.tools evs fun t rest =>
        match t with
        | .error k => Ends rest r (.error (infraS (publicS k.code) k.detail))
        | .ok fp => Ends rest r (.ok { c with fp })

/-- Q6: the consumer's Lake pin read (its line on stderr when Lake's lock pins another commit),
then `Tail`. -/
def LakeRun (Tail : Ctx → Evs → Except Stop Ctx → Prop) (c : Ctx) (evs : Evs)
    (r : Except Stop Ctx) : Prop :=
  ∃ o rest,
    evs = (.file c.dir "lake-manifest.json" lockBytes, .file o) :: rest ∧
      match lakeLineS (toString c.mf.library) o with
      | some l => ∃ rest2, rest = (.err (Out [l]), .done) :: rest2 ∧ Tail c rest2 r
      | none => Tail c rest r

/-- U11 S1 + S3 after Q5: the library source's store, L3's read of its record (`readRecord`: absent
= never fetched, damaged = `io` before any module, valid = the context's record), then Q6. -/
def RecordRun (Tail : Ctx → Evs → Except Stop Ctx → Prop) (c : Ctx) (evs : Evs)
    (r : Except Stop Ctx) : Prop :=
  Asked .store Workflow.Response.store evs fun sid rest =>
    match sid with
    | .error why => Ends rest r (.error (infraS .io why))
    | .ok id =>
      ∃ o rest2,
        rest = (.file id.dir "lifecycle.json" FvdepCore.Lifecycle.recordCap, .file o) :: rest2 ∧
          match FvdepCore.Lifecycle.readRecord id.key o with
          | .damaged why =>
            Ends rest2 r (.error (infraS .io (FvdepCore.Library.damaged id.source why)))
          | .absent => LakeRun Tail c rest2 r
          | .valid rec => LakeRun Tail { c with record := some rec } rest2 r

/-- Q5 after the snapshot: the toolchain + `index.json`, U11 S1's record, Q6's read + line, then
`Tail` (`check` + `lock`: the capture). The context starts with no record (`RecordRun` sets the
store's) + no prior notices (`upgrade` sets the original pin's after a move). -/
def ServedRun (Tail : Ctx → Evs → Except Stop Ctx → Prop) (g : Got) (s : Snap) (evs : Evs)
    (r : Except Stop Ctx) : Prop :=
  match libraryOfS s with
  | .error st => Ends evs r (.error st)
  | .ok i =>
    RecordRun Tail
      { dir := g.dir
        mf := g.mf
        lock := g.lock
        snap := s
        index := i
        record := none
        prior := []
        entries := g.entries } evs r

/-- Q5: L's typed refusal — every `Fetch failed` refusal = `fetch_failed` (its line, L6's text,
the detail), a store fault = `io` (`infra io: <detail>`). -/
def snapStopS : FvdepCore.Library.Refusal → Stop
  | .failed r => plainS .fetchFailed s!"Fetch failed: {r}."
  | .never r => plainS .fetchFailed s!"Fetch failed: {r}. Last successful fetch: never."
  | .store d => infraS .io d

/-- Q5: the pinned snapshot (L's typed refusal = its stop), its notice first on stderr. -/
def SnapRun (Tail : Ctx → Evs → Except Stop Ctx → Prop) (g : Got)
    (sr : Except FvdepCore.Library.Refusal Snap) (evs : Evs) (r : Except Stop Ctx) : Prop :=
  match sr with
  | .error x => Ends evs r (.error (snapStopS x))
  | .ok s =>
    match s.notice with
    | some n => ∃ rest, evs = (.err (Out [n]), .done) :: rest ∧ ServedRun Tail g s rest r
    | none => ServedRun Tail g s evs r

/-- W1: the cache inside the project or holding it = `io`; then Q5's snapshot of the pin. -/
def DestRun (Tail : Ctx → Evs → Except Stop Ctx → Prop) (lim : Limits) (g : Got)
    (d : Except String FvdepCore.Admit.Dest) (evs : Evs) (r : Except Stop Ctx) : Prop :=
  match d with
  | .error why => Ends evs r (.error (infraS .io why))
  | .ok dd =>
    match FvdepCore.Admit.Plan.overlap dd with
    | some x =>
      Ends evs r (.error (infraS .io s!"the cache directory {x} overlaps the project {dd.library}"))
    | none =>
      ∃ sr rest,
        evs = (.snapshot (some (toString g.mf.library)) lim.library, .snapshot sr) :: rest ∧
          SnapRun Tail g sr rest r

/-- Q3 → C1 → Q4 → W1 → Q5 → Q6, then `Tail`. -/
def ManifestRunWith (Tail : Ctx → Evs → Except Stop Ctx → Prop) (lim : Limits) (a : Args)
    (dir : String) (o : FileObs) (evs : Evs) (r : Except Stop Ctx) : Prop :=
  match manifestTextS dir o with
  | .error st => Ends evs r (.error st)
  | .ok text =>
    ∃ pr rest,
      evs = (.parse text, .parse pr) :: rest ∧
        match manifestOfS dir pr with
        | .error st => Ends rest r (.error st)
        | .ok mf =>
          match requestedS mf a.ids with
          | .error st => Ends rest r (.error st)
          | .ok es =>
            ∃ lo rest2,
              rest = (.file dir "fvdep.lock" lockBytes, .file lo) :: rest2 ∧
                match lockOfS dir lo with
                | .error st => Ends rest2 r (.error st)
                | .ok lock =>
                  Asked (.dest dir) Workflow.Response.dest rest2 fun d rest3 =>
                    DestRun Tail lim ⟨dir, mf, lock, es⟩ d rest3 r

/-- `check`'s + `lock`'s chain from the manifest read on: through Q6, then the capture. -/
def ManifestRun (lim : Limits) (a : Args) (dir : String) (o : FileObs) (evs : Evs)
    (r : Except Stop Ctx) : Prop := ManifestRunWith CaptureRun lim a dir o evs r

/-- Q1 → Q3 → … → Q6 (the chain `check`, `lock` + `status` share), then `Tail`. -/
def PreflightRunWith (Tail : Ctx → Evs → Except Stop Ctx → Prop) (lim : Limits) (a : Args)
    (evs : Evs) (r : Except Stop Ctx) : Prop :=
  ∃ seen rest,
    evs = (.project a.project, .project seen) :: rest ∧
      match projectS (selectProject seen) with
      | .error st => Ends rest r (.error st)
      | .ok dir =>
        ∃ o rest2,
          rest = (.file dir "fvdep.toml" (FvdepCore.Manifest.maxBytes + 1), .file o) :: rest2 ∧
            ManifestRunWith Tail lim a dir o rest2 r

/-- C2 through the rows: Q1 → Q3 → … (its first stop, or what the entries need). -/
def PreflightRun (lim : Limits) (a : Args) (evs : Evs) (r : Except Stop Ctx) : Prop :=
  PreflightRunWith CaptureRun lim a evs r

/-! ## Each entry (C3–C6) -/

def subjectS (e : FvdepCore.Manifest.Entry) : String := s!"{e.decl.module}@{e.decl.version}"

/-- C3: the frozen bytes of `ms` from the capture's answer (`none` = a module it lacks). -/
def projS (files : List (String × ByteArray)) (ms : List String) :
    Option (List (String × ByteArray)) := ms.mapM fun m => (files.lookup m).map fun b => (m, b)

/-- C5's refusals of the snapshot's entry. -/
def whyS (c : Ctx) (s : String) : FvdepCore.Oracle.Why → Stop
  | .inconsistent r => infraS .schema s!"{s} is inconsistent in library commit {c.mf.library}: {r}"
  | .budget => infraS .io s!"{s}: the registry entry passes its decode budget"
  | .cannotCarry => infraS .schema s!"{s}: the spec has a type the adapter protocol cannot carry"

/-- C6: each failed phase's recorded cause (J4's cap). -/
def phaseCausesS (os : List Obs) : List String :=
  os.filterMap fun o =>
    match o with
    | .phase1 (.failed r) => some (FvdepCore.Profile.cutDetail r)
    | .phase2 _ (.failed r) => some (FvdepCore.Profile.cutDetail r)
    | _ => none

/-- C6: phase 1's `ok d1` (the handoff), then the first phase-2 export built on that `d1`. -/
def builtS (os : List Obs) : Option (Digest × Digest) :=
  (os.findSome? fun o =>
        match o with
        | .phase1 (.ok d1) => some d1
        | _ => none).bind
    fun d1 =>
    os.findSome? fun o =>
      match o with
      | .phase2 d (.ok d2) => if d = d1 then some (d1, d2) else none
      | _ => none

/-- U2 E5 over every observation, attributed to `key`. -/
def judgedS (key : ChallengeKey) (os : List Obs) (ds : List String)
    (ex : Option (Digest × Digest)) : ModOut :=
  .judged key (result key (os.map fun x => ⟨key, x⟩)) ds ex

/-- C6 after the phases: both exports built → each re-hashed against its observation (else
infrastructure), S → G → A (`stages` under `verification`), then — reached — K once on e2 (its own
infrastructure kept beside the stages' observations); else E5 over what the phases observed. -/
def JudgeRun (h : ByteArray → String) (key : ChallengeKey) (jr : FvdepCore.Judge.Request) (i : Nat)
    (s : String) (pr : Except Cause PhaseOut) (evs : Evs) (o : ModOut) : Prop :=
  match pr with
  | .error k => evs = [] ∧ o = .stop (infraS (publicS k.code) s!"{s}: {k.detail}")
  | .ok out =>
    let base := Obs.implProfile none :: out.obs
    match builtS out.obs, out.e1, out.e2 with
    | some (d1, d2), some e1, some e2 =>
      if h e1 ≠ d1 ∨ h e2 ≠ d2 then
        evs = [] ∧
          o =
            judgedS key
              (base ++ [.infra .io "the frozen exports differ from their phases' digests"]) [] none
      else
        let pre := stages verification Lean.githash Lean.versionString jr d1 d2 (.ok e1) (.ok e2)
        let ds := pre.details.map FvdepCore.Profile.cutDetail
        if pre.kernels then
          Asked (.kernels i e2 d2) Workflow.Response.kernels evs fun ks rest =>
            rest = [] ∧
              o =
                match ks with
                | .ok ks =>
                  judgedS key (base ++ judgeObs pre d2 (FvdepCore.Admit.kresults ks))
                    (ds ++ FvdepCore.Admit.kernelLines ks) (some (d1, d2))
                | .error (k, d) => judgedS key (base ++ pre.obs ++ [.infra k d]) ds (some (d1, d2))
        else evs = [] ∧ o = judgedS key (base ++ pre.obs) ds (some (d1, d2))
    | some _, _, _ =>
      evs = [] ∧
        o = judgedS key (base ++ [.infra .io "the phases returned no frozen export"]) [] none
    | none, _, _ => evs = [] ∧ o = judgedS key base (phaseCausesS out.obs) none

/-- U11 T5 + T6: the theorem the judge checks + phase 2's extra sources — without a transport the
manifest's proof, none; with one: the first of spec_v + the ABI shape in use that is no plain name
= `schema`, else `FvdepTransport.proof` + the selected library proof sources + `FvdepTransport`
(T5's text over the descriptor, the manifest's names + E3's). -/
def transportedS (tr : Option FvdepCore.Lifecycle.Transport) (implC proofC : String) (spec : Name)
    (shape : Option Name) : Except Stop (String × List (String × ByteArray)) :=
  match tr with
  | none => .ok (proofC, [])
  | some t =>
    match (spec :: shape.toList).find? fun n => !FvdepCore.Package.Grammar.isPlainName n with
    | some n => .error (infraS .schema s!"{n} is no plain name: proof_for cannot transport it")
    | none =>
      .ok
        ("FvdepTransport.proof",
          t.library ++
            [("FvdepTransport",
                (FvdepCore.Lifecycle.transportSource t.descriptor implC proofC
                    (FvdepCore.Package.Grammar.nameText spec)
                    (shape.map FvdepCore.Package.Grammar.nameText)).toUTF8)])

/-- C5 after E3: `abi` over an entry without an ABI shape = `schema`; a manifest constant naming a
trusted root (J3: the mandatory inventory, `Eq`, the spec, the ABI shape in use) = `schema`; the
transport's theorem + extra sources (`transportedS`: its stop = `schema`); else the key (S0's
template over the manifest's + the registry's names — the transport's theorem in place of the
manifest's proof —, the pin, `verification`) + the phases (the proof projection + the extra
sources). -/
def ResolvedRun (h : ByteArray → String) (c : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry)
    (s specClosure implD proofD : String) (impl proof : List (String × ByteArray))
    (tr : Option FvdepCore.Lifecycle.Transport) (spec : Name) (abi : Option (Name × Name))
    (evs : Evs) (o : ModOut) : Prop :=
  match e.decl.impl, e.decl.proof, e.decl.shape with
  | some implC, some proofC, some shape =>
    if shape = .abi ∧ abi = none then
      evs = [] ∧ o = .stop (infraS .schema s!"{s} declares no ABI shape")
    else
      let used := if shape = .abi then abi else none
      let trusted := FvdepCore.Judge.mandatory ++ [`Eq, spec] ++ (used.map (·.2)).toList
      let implN := FvdepCore.Oracle.nameOf implC
      let proofN := FvdepCore.Oracle.nameOf proofC
      let named (cn role : String) :=
        evs = [] ∧
          o =
            .stop
              (infraS .schema
                s!"fvdep.toml's {e.decl.module} names the trusted constant {cn} as its {role}")
      if implN ∈ trusted then named implC "impl"
      else
        if proofN ∈ trusted then named proofC "proof"
        else
          match transportedS tr implC proofC spec (used.map (·.2)) with
          | .error st => evs = [] ∧ o = .stop st
          | .ok (proofT, extra) =>
            let jr : FvdepCore.Judge.Request :=
              ⟨implN, spec, FvdepCore.Oracle.nameOf proofT, used.map (·.2), .eq⟩
            let key : ChallengeKey :=
              ⟨⟨e.decl, specClosure, some implD, some proofD, none⟩, c.mf.library,
                verification.evidence,
                statementDigest h
                  ⟨shape, implC, toString spec, proofT, used.map (toString ·.2), .eq, none⟩⟩
            let req : Workflow.PhaseReq :=
              ⟨c.snap.tree, impl, proof ++ extra,
                FvdepCore.Oracle.Command.dotted (leanModule e.decl.module e.decl.version),
                toString spec,
                used.map fun x => (FvdepCore.Oracle.Command.dotted x.1, toString x.2),
                (exportRoots1 jr).map toString, (exportRoots2 jr).map toString,
                (trustedRoots jr).map toString⟩
            Asked (.phases i req) Workflow.Response.phases evs fun pr rest =>
              JudgeRun h key jr i s pr rest o
  | _, _, _ => evs = [] ∧ o = .stop (internalS "the manifest entry")

/-- U11 T3 + T4 (C3 amended, after the index row): an entry without `proof_for` = no event, no
transport; else T3's origin (unlisted = its stop, no event), the pinned tree's `lifecycle-v1.json`
read under the feed cap, the descriptor over that observation (its stops), K2's discovery over the
steps' proof registry modules (`regsS`, written apart over U2 I3's shared module-form helpers
`Seg.camel`, `camelAll`, `vPart`; its failure = `io`), T4's selection over them (its stops), then
`k` with the transport — a stop to `stop`. -/
def TransportRun (c : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry) (s : String) (evs : Evs)
    (stop : Stop → Evs → Prop) (k : Option FvdepCore.Lifecycle.Transport → Evs → Prop) : Prop :=
  match e.proofFor with
  | none => k none evs
  | some u =>
    match FvdepCore.Lifecycle.originStop c.index c.mf.library e.decl.module u with
    | some st => stop st evs
    | none =>
      ∃ fo rest,
        evs =
            (.file c.snap.tree "lifecycle-v1.json" FvdepCore.Index.Command.feedCap, .file fo) ::
              rest ∧
          match FvdepCore.Lifecycle.descriptorOf c.index c.mf.library c.snap.tree e u fo with
          | .error st => stop st rest
          | .ok d =>
            let roots := FvdepAudit.Lifecycle.Transport.Spec.regsS d
            Asked (.closure i c.snap.tree roots) Workflow.Response.closure rest fun cl rest2 =>
              match cl with
              | .error why => stop (infraS .io s!"{s}: the library: {why}") rest2
              | .ok srcs =>
                match FvdepCore.Lifecycle.selection c.mf.library roots srcs with
                | .error st => stop st rest2
                | .ok lib => k (some ⟨d, lib⟩) rest2

/-- C3 → C4 → C5 for a proof entry (U11 T: the transport stage after the index row). -/
def ProofRun (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (evs : Evs) (o : ModOut) : Prop :=
  let s := subjectS e
  let m := e.decl.module
  let v := e.decl.version
  match FvdepCore.Oracle.rowOf c.index m v with
  | none =>
    evs = [] ∧
      o =
        .stop
          (infraS .schema
            (if c.index.removed.any fun r => r.id == .operation m && r.version == v then
              s!"{s} was removed from library commit {c.mf.library}"
            else s!"{s} is no operation of library commit {c.mf.library}"))
  | some row =>
    TransportRun c i e s evs (fun st rest => rest = [] ∧ o = .stop st) fun tr evs0 =>
      let M := FvdepCore.Index.Rules.entryModule m v
      let Md := FvdepCore.Oracle.Command.dotted M
      Asked (.closure i c.snap.tree [Md]) Workflow.Response.closure evs0 fun cl rest =>
        match cl with
        | .error why => rest = [] ∧ o = .stop (infraS .io s!"{s}: the library: {why}")
        | .ok srcs =>
          match
            FvdepCore.Oracle.coherence h (FvdepCore.Index.Command.textOfBytes c.snap.toolchain)
              c.index row M srcs with
          | some why =>
            rest = [] ∧
              o =
                .stop
                  (infraS .schema s!"{s} is inconsistent in library commit {c.mf.library}: {why}")
          | none =>
            match projS c.files e.implModules, projS c.files e.proofModules with
            | some impl, some proof =>
              let F := FvdepCore.Oracle.factsOf srcs
              let specClosure :=
                h
                  (FvdepCore.Hash.frame FvdepCore.Hash.Tag.specClosure.spelling
                    (FvdepCore.Index.Statuses.closureFiles F M))
              let implD :=
                h
                  (FvdepCore.Hash.frame FvdepCore.Hash.Tag.implSources.spelling
                    (FvdepCore.Phase.sourceFiles impl))
              let proofD :=
                h
                  (FvdepCore.Hash.frame FvdepCore.Hash.Tag.proofSources.spelling
                    (FvdepCore.Lifecycle.proofFiles proof tr))
              let req :=
                FvdepCore.Profile.requestOf .consumer c.rows lim.profile
                  (impl.map fun y => (y.1, h y.2)) c.fp
              let rb := FvdepCore.Json.print req.toJson
              Asked (.barrier i rb impl) Workflow.Response.barrier rest fun bv rest2 =>
                match bv with
                | .error (k, d) => rest2 = [] ∧ o = .stop (infraS (publicS k) s!"{s}: {d}")
                | .ok b =>
                  match FvdepCore.Profile.verdictOf req (h rb) b with
                  | .refused _ f =>
                    rest2 = [] ∧ o = .refused (refusedReason impl f) [refusalCause f]
                  | .infra k d => rest2 = [] ∧ o = .stop (infraS (publicS k) s!"{s}: {d}")
                  | .accepted _ =>
                    Asked (.view i c.snap.tree [Md]) Workflow.Response.view rest2 fun vw rest3 =>
                      match vw with
                      | .error k =>
                        rest3 = [] ∧ o = .stop (infraS (publicS k.code) s!"{s}: {k.detail}")
                      | .ok view =>
                        Asked (.leanexport i view [Md] [Md ++ ".entry"])
                          Workflow.Response.leanexport rest3 fun ex rest4 =>
                          match ex with
                          | .error k =>
                            rest4 = [] ∧ o = .stop (infraS (publicS k.code) s!"{s}: {k.detail}")
                          | .ok b3 =>
                            match Export.read Lean.githash Lean.versionString b3 with
                            | .error r =>
                              rest4 = [] ∧
                                o =
                                  .stop
                                    (infraS .io
                                      (s!"{s}: the registry export is unreadable at line " ++
                                        s!"{r.line}: {r.reason}"))
                            | .ok ds =>
                              let mods := FvdepCore.Index.Rules.closure F M
                              match FvdepCore.Oracle.entrySpec lim.decodeNodes m v mods ds,
                                FvdepCore.Oracle.entryAbi lim.decodeNodes m v mods ds with
                              | .ok spec, .ok abi =>
                                ResolvedRun h c i e s specClosure implD proofD impl proof tr spec
                                  abi rest4 o
                              | .error w, _ => rest4 = [] ∧ o = .stop (whyS c s w)
                              | _, .error w => rest4 = [] ∧ o = .stop (whyS c s w)
            | _, _ => rest = [] ∧ o = .stop (infraS .io s!"{s}: a module the capture lacks")

/-- C7 after the oracle's answers: the adapter step on the same request lines, then E7 over the
run's typed observations (C10 written apart: `PairRun`), each as `Differential.render` prints it
(a comparison's fields claimed: `renderKind`; the fault texts tested), under the key — the
declaration, `spec_closure`, the adapter frame's digest, the pin, `verification`, statement `""` (E7
judges comparisons). -/
def AdapterRun (c : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry) (s specClosure : String)
    (argv : List String) (sig : FvdepCore.Protocol.Sig) (reqs : List (List FvdepCore.Protocol.Val))
    (ws : List FvdepCore.Protocol.Reply) (lines : ByteArray) (evs : Evs) (o : ModOut) : Prop :=
  Asked (.adapter i c.dir argv lines) Workflow.Response.adapter evs fun ad rest =>
    rest = [] ∧
      match ad with
      | .error k => o = .stop (infraS (stepS k.code) s!"{s}: {k.detail}")
      | .ok ob =>
        ∃ ps,
          FvdepAudit.Workflow.Differential.Spec.PairRun sig reqs ws ob ps ∧
            o =
              judgedS
                ⟨⟨e.decl, specClosure, none, none, some ob.frame⟩, c.mf.library,
                  verification.evidence, ""⟩
                (ps.map (Differential.render sig argv ob)) [] none

/-- C7 after the entry's spec: the spec's export (U5b E4) + its signature, C9's requests (each
line + LF), the oracle's staging of those lines (U5b V2; past its budget = `io`), its evaluation
over the view (a failure = the step's cause; an answer U5b V4's merge refuses = `io`: fvdep's own
step, never the adapter's), then `AdapterRun`. -/
def OracleRun (lim : Limits) (c : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry)
    (s specClosure : String) (argv : List String) (spec : Name) (view : String) (evs : Evs)
    (o : ModOut) : Prop :=
  let M := FvdepCore.Index.Rules.entryModule e.decl.module e.decl.version
  Asked
    (.diffExport i view [FvdepCore.Oracle.Command.dotted (leanModule e.decl.module e.decl.version)]
      [toString spec])
    Workflow.Response.leanexport evs fun sx rest =>
    match sx with
    | .error k => rest = [] ∧ o = .stop (infraS (publicS k.code) s!"{s}: {k.detail}")
    | .ok b =>
      match Export.read Lean.githash Lean.versionString b with
      | .error r =>
        rest = [] ∧
          o = .stop (infraS .io s!"{s}: the spec export is unreadable at line {r.line}: {r.reason}")
      | .ok ds =>
        match FvdepCore.Oracle.specSig spec ds with
        | .error w => rest = [] ∧ o = .stop (whyS c s w)
        | .ok sig =>
          let reqs := FvdepCore.Workflow.Adapter.of sig
          let lines :=
            reqs.foldl
              (fun acc xs => (acc ++ FvdepCore.Workflow.Adapter.requestBytes sig xs).push 0x0A)
              .empty
          match FvdepCore.Oracle.Command.stageFrom lim.oracle sig lines 0 {} with
          | .error _ =>
            rest = [] ∧
              o = .stop (infraS .io s!"{s}: the requests pass the spec oracle's staging budget")
          | .ok st =>
            Asked
              (.evaluate i view (FvdepCore.Oracle.Driver.driverText M spec) st.staged.toUTF8
                lim.oracle.oracleSeconds)
              Workflow.Response.evaluate rest fun ev rest2 =>
              match ev with
              | .error k => rest2 = [] ∧ o = .stop (infraS (stepS k.code) s!"{s}: {k.detail}")
              | .ok out =>
                match FvdepCore.Oracle.merge sig.result st.reqs.reverse out with
                | .error k =>
                  rest2 = [] ∧
                    o = .stop (infraS .io s!"{s}: the spec oracle's reply {k} is malformed")
                | .ok ws => AdapterRun c i e s specClosure argv sig reqs ws lines rest2 o

/-- C7 for a differential entry (development evidence; no barrier: no consumer Lean runs): C3's
active index row (absent, removed), K's discovery of the entry closure + E2's coherence,
`spec_closure` over the same files, the view, E3's export + the entry's spec, then `OracleRun`. -/
def DiffRun (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (evs : Evs) (o : ModOut) : Prop :=
  let s := subjectS e
  let m := e.decl.module
  let v := e.decl.version
  match e.decl.adapter, FvdepCore.Oracle.rowOf c.index m v with
  | none, _ => evs = [] ∧ o = .stop (internalS "the manifest entry")
  | some _, none =>
    evs = [] ∧
      o =
        .stop
          (infraS .schema
            (if c.index.removed.any fun r => r.id == .operation m && r.version == v then
              s!"{s} was removed from library commit {c.mf.library}"
            else s!"{s} is no operation of library commit {c.mf.library}"))
  | some argv, some row =>
    let M := FvdepCore.Index.Rules.entryModule m v
    let Md := FvdepCore.Oracle.Command.dotted M
    Asked (.closure i c.snap.tree [Md, "Fvdep.Semver.Version.V1_0_0"]) Workflow.Response.closure evs
      fun cl rest =>
      match cl with
      | .error why => rest = [] ∧ o = .stop (infraS .io s!"{s}: the library: {why}")
      | .ok srcs =>
        match
          FvdepCore.Oracle.coherence h (FvdepCore.Index.Command.textOfBytes c.snap.toolchain)
            c.index row M srcs with
        | some why =>
          rest = [] ∧
            o =
              .stop (infraS .schema s!"{s} is inconsistent in library commit {c.mf.library}: {why}")
        | none =>
          let F := FvdepCore.Oracle.factsOf srcs
          let specClosure :=
            h
              (FvdepCore.Hash.frame "fvdep/spec-closure/1"
                (FvdepCore.Index.Statuses.closureFiles F M))
          Asked (.diffView i c.snap.tree [Md, "Fvdep.Semver.Version.V1_0_0"]) Workflow.Response.view
            rest fun vw rest2 =>
            match vw with
            | .error k => rest2 = [] ∧ o = .stop (infraS (publicS k.code) s!"{s}: {k.detail}")
            | .ok view =>
              Asked (.diffExport i view [Md] [Md ++ ".entry"]) Workflow.Response.leanexport rest2
                fun ex rest3 =>
                match ex with
                | .error k => rest3 = [] ∧ o = .stop (infraS (publicS k.code) s!"{s}: {k.detail}")
                | .ok b3 =>
                  match Export.read Lean.githash Lean.versionString b3 with
                  | .error r =>
                    rest3 = [] ∧
                      o =
                        .stop
                          (infraS .io
                            (s!"{s}: the registry export is unreadable at line " ++
                              s!"{r.line}: {r.reason}"))
                  | .ok ds =>
                    match
                      FvdepCore.Oracle.entrySpec lim.decodeNodes m v
                        (FvdepCore.Index.Rules.closure F M) ds with
                    | .error w => rest3 = [] ∧ o = .stop (whyS c s w)
                    | .ok spec => OracleRun lim c i e s specClosure argv spec view rest3 o

/-- C2's per-entry dispatch: proof = C3–C6; differential = C7. -/
def EntryRun (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (evs : Evs) (o : ModOut) : Prop :=
  if e.decl.kind = .proof then ProofRun h lim c i e evs o else DiffRun h lim c i e evs o

/-- Each requested entry in manifest order, `i` its run namespace; every entry runs (C6). -/
def LoopRun (h : ByteArray → String) (lim : Limits) (c : Ctx) :
    Nat → List FvdepCore.Manifest.Entry → Evs → List (FvdepCore.Manifest.Entry × ModOut) → Prop
  | _, [], evs, outs => evs = [] ∧ outs = []
  | i, e :: es, evs, outs =>
    ∃ evs₁ evs₂ o rest,
      evs = evs₁ ++ evs₂ ∧
        EntryRun h lim c i e evs₁ o ∧ LoopRun h lim c (i + 1) es evs₂ rest ∧ outs = (e, o) :: rest

/-- C2's stop: its line on stderr, exit 2; `--json` (J1): then its envelope (no status: a stop
judges no module, also after U11 S1's read — contract S2), the last write. -/
def Stopped (json : Bool) (st : Stop) (evs : Evs) : Prop :=
  if json then
    evs = [(.err (Out [st.line]), .done), (.outBytes (jsonLine (stopEnvelope none st)), .done)]
  else evs = [(.err (Out [st.line]), .done)]

/-- Interface §6's code of each U2 reason code, by its name. -/
def codeS : Code → PublicCode
  | .profileConstruct => .profileConstruct
  | .importNotAllowed => .importNotAllowed
  | .reservedModule => .reservedModule
  | .buildFailed => .buildFailed
  | .statementMismatch => .statementMismatch
  | .graphMismatch => .graphMismatch
  | .axiom => .axiom
  | .kernelReject => .kernelReject
  | .kernelCrash => .kernelCrash
  | .kernelTimeout => .kernelTimeout
  | .kernelDecline => .kernelDecline
  | .sandboxSetup => .sandboxSetup
  | .toolMissing => .toolMissing
  | .adapter => .adapter
  | .fetchFailed => .fetchFailed
  | .io => .io
  | .internal => .internal
  | .mismatch => .mismatch

/-- C8: an exit-2 module's cause — its stop, or its infrastructure reason (its code, the detail
naming the module; the line `infra <code>: <detail>` = tested presentation). -/
def errS (e : FvdepCore.Manifest.Entry) : ModOut → Option Stop
  | .stop s => some s
  | .judged _ (.infra k _) _ _ =>
    some
      ⟨codeS k.code, s!"{subjectS e}: {k.detail}",
        s!"infra {codeWord k.code}: {subjectS e}: {k.detail}"⟩
  | _ => none

/-- O2 + J2: the clock's refusal after the loop — the loop's exit-2 causes `errs` (manifest order),
then the clock's (`clockStopS`): their lines on stderr, exit 2; `--json` (J1): then the stop
envelope (no status: a stop judges no module) of the earliest cause, the last write. -/
def ClockStopped (json : Bool) (errs : List Stop) (evs : Evs) : Prop :=
  if json then
    evs =
      [(.err (Out ((errs ++ [clockStopS]).map (·.line))), .done),
        (.outBytes (jsonLine (stopEnvelope none (errs.headD clockStopS))), .done)]
  else evs = [(.err (Out ((errs ++ [clockStopS]).map (·.line))), .done)]

/-- C8's writes after the clock, over the report (R8): text — its stdout, then its stderr when it
holds a line, exit = its exit; `--json` (J1) — its stderr when it holds a line, then its envelope
(the last write), exit = the envelope's; a clock answer outside D2's UTC (`UtcText`, written apart)
= the clock's refusal after the loop's exit-2 causes (O2 + J2: `ClockStopped` over `errS`, exit
2). -/
def Finished (json : Bool) (c : Ctx) (t : String) (outs : List (FvdepCore.Manifest.Entry × ModOut))
    (evs : Evs) (code : UInt32) : Prop :=
  let r := report c t outs
  let errs := if (present r).2.1 = [] then [] else [(.err (Out (present r).2.1), .done)]
  ¬FvdepAudit.Doc.Spec.UtcText t ∧
      ClockStopped json (outs.filterMap fun x => errS x.1 x.2) evs ∧ code = 2 ∨
    FvdepAudit.Doc.Spec.UtcText t ∧
      if json then
        evs = errs ++ [(.outBytes (jsonLine (envelope r)), .done)] ∧ code = (envelope r).exit.code
      else evs = (.out (Out (present r).1), .done) :: errs ∧ code = (present r).2.2

/-- C2 → C11: a complete run of `fvdep check` — the preflight, then its stop (`Stopped`, exit 2) or
every requested entry, the clock once, the report (`Finished`). -/
def CheckRun (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs) (code : UInt32) :
    Prop :=
  ∃ evs₁ evs₂ r,
    evs = evs₁ ++ evs₂ ∧
      PreflightRun lim a evs₁ r ∧
      match r with
      | .error st => Stopped a.json st evs₂ ∧ code = 2
      | .ok c =>
        ∃ evs₃ evs₄ outs,
          evs₂ = evs₃ ++ evs₄ ∧
            LoopRun h lim c 0 c.entries evs₃ outs ∧
            ∃ t rest,
              evs₄ = (.workflow .clock, .workflow (.clock t)) :: rest ∧
                Finished a.json c t outs rest code

/-! ## The trace claims' vocabulary (C2, C3) -/

/-- A workflow effect `fvdep check` issues (C2–C10 + U11 S1): W1's destinations, the library
store's query, the one capture, T1's tools, the rows, K2's discovery, a view, an export, a barrier,
the phases, the kernels, a differential view + export, the oracle's evaluation, the adapter step,
the clock. None writes a project file: no writer lock's guard (K1: `lock`'s alone), no adapter
frame (`status`'s), no `build-lib` effect (`outDir`, `outMake`, `outGuard`, `outRemove`,
`outPut`, `natives`, `sysview`, `phase1`, `cbuild`), no store lock or unlock, feed or record
replace (`fetch`'s). -/
def checkWf : FvdepCore.Workflow.Eff → Bool
  | .dest _ | .store | .capture _ _ | .tools _ | .rows _ | .closure _ _ _ | .view _ _ _ |
    .leanexport _ _ _ _ | .barrier _ _ _ | .phases _ _ | .kernels _ _ _ | .diffView _ _ _ |
    .diffExport _ _ _ _ | .evaluate _ _ _ _ _ | .adapter _ _ _ _ | .clock => true
  | _ => false

/-- An effect `fvdep check` may issue: the project's selection, a file read (a project file, the
library store's `lifecycle.json`: U11 S1, or the pinned tree's `lifecycle-v1.json`: U11 T3), Lake's
parse, the snapshot, a workflow effect `checkWf` names, an output (text lines, `--json`'s envelope
bytes). -/
def Allowed (e : FvdepCore.Eff) : Prop :=
  (∃ x, e = .project x) ∨
    (∃ d n c, e = .file d n c) ∨
    (∃ t, e = .parse t) ∨
    (∃ p l, e = .snapshot p l) ∨
    (∃ w, e = .workflow w ∧ checkWf w = true) ∨
    (∃ s, e = .out s) ∨ (∃ b, e = .outBytes b) ∨ ∃ s, e = .err s

/-- A later effect of entry `i` (C3: after its barrier): its view, export, phases or kernels. -/
def EntryLater (i : Nat) (e : FvdepCore.Eff) : Prop :=
  (∃ t rs, e = .workflow (.view i t rs)) ∨
    (∃ v im rs, e = .workflow (.leanexport i v im rs)) ∨
    (∃ q, e = .workflow (.phases i q)) ∨ ∃ e2 d, e = .workflow (.kernels i e2 d)

/-- Entry `i`'s barrier answered accepted: P5a's request bytes of some request, U6's verdict over
the answer = accepted. -/
def BarrierOk (h : ByteArray → String) (y : FvdepCore.Eff × FvdepCore.Response) (i : Nat) : Prop :=
  ∃ rb fs b req r,
    y = (.workflow (.barrier i rb fs), .workflow (.barrier (.ok b))) ∧
      rb = FvdepCore.Json.print req.toJson ∧ FvdepCore.Profile.verdictOf req (h rb) b = .accepted r

/-- C4's reason code (reviewer-29 R5.3), from U6's typed refusal apart: I1's header import rule
(`header` + `import …`) = `import_not_allowed`, I2's header name rule (`header` + `name …`) =
`reserved_module`, any other rule = `profile_construct`. -/
def refusalCodeS (f : FvdepCore.Profile.Refusal) : Code :=
  if f.rule = "header" ∧ f.detail.head? = some "import" then .importNotAllowed
  else
    if f.rule = "header" ∧ f.detail.head? = some "name" then .reservedModule else .profileConstruct

/-! ## C8 + C11 + R8 (`checkResults`) -/

/-- C11: a module's result for the exit — a stop = infrastructure, the barrier's refusal = NOT
PROVEN, a judged module = its U2 result. -/
def resultS : ModOut → Result
  | .stop s => .infra ⟨.internal, s.detail⟩ []
  | .refused r _ => .verdict .notProven [r]
  | .judged _ r _ _ => r

/-- A notice's operation form (U11 B1: a profile notice never enters `Status.Snapshot`). -/
def opNoticeS (id : EntryId) (v : EntryVersion) (reason : String) (rep : Option EntryVersion) :
    Option FvdepCore.Status.Notice :=
  match id with
  | .operation m => some ⟨m, v, reason, rep⟩
  | .profile _ => none

/-- U11 S1 (`snapshotExact`): the command's status snapshot — the record's observed operation
notices (none without a record: never fetched), then the pinned snapshot's (P8 reads the first
match). -/
def snapshotS (rec : Option FvdepCore.Lifecycle.Record) (i : IndexFile) : Snapshot :=
  ⟨(match rec with
      | some r => r.observed.filterMap fun n => opNoticeS n.id n.version n.reason n.replacement
      | none => []) ++
      i.notices.filterMap fun n => opNoticeS n.id n.version n.reason n.replacement⟩

/-- U11 S1 (`snapshotExact`): a context's status snapshot — the record's observed operation notices
(none without a record: never fetched), then the context's `prior` notices (`upgrade`: the
original pin's after the pin moved; none for every other command), then the pinned snapshot's (P8
reads the first match). -/
def ctxSnapshotS (c : Ctx) : Snapshot :=
  ⟨(match c.record with
      | some r => r.observed.filterMap fun n => opNoticeS n.id n.version n.reason n.replacement
      | none => []) ++
      c.prior ++
      c.index.notices.filterMap fun n => opNoticeS n.id n.version n.reason n.replacement⟩

/-- U11 S2: the status snapshot's head — the record's head commit + its fetch time, else the pin
(never fetched). -/
def statusHeadS (c : Ctx) : StatusHead :=
  match c.record with
  | some r => .fetched r.commit r.fetched
  | none => .pinned c.mf.library

/-- U11 S2: the head's status line. -/
def headLineS : StatusHead → String
  | .fetched c t => s!"Status as of {t} ({c})"
  | .pinned p => s!"Status as of library commit {p} (never fetched)"

/-- U11 S2 + U3 D6: the head's envelope state (`{commit, fetched, null}`; never fetched =
`{pin, null, null}`). -/
def headStateS : StatusHead → FvdepCore.Doc.SnapshotState
  | .fetched c t => ⟨some c, some t, none⟩
  | .pinned p => ⟨some p, none, none⟩

/-- J2's layout fallback: the head's state, a fetch time outside D2's UTC (`isUtc`) dropped. -/
def fallbackS : StatusHead → FvdepCore.Doc.SnapshotState
  | .fetched c t => ⟨some c, if FvdepCore.Doc.isUtc t then some t else none, none⟩
  | .pinned p => ⟨some p, none, none⟩

/-- U2 P3: a judged module's fresh receipt (its key's request, the pin, `verification`, the saved
policy, the clock's `t`). -/
def freshS (c : Ctx) (t : String) : ModOut → Option Receipt
  | .judged key r _ ex =>
    receiptOf ⟨key.request, c.mf.library, verification.id, c.mf.policy, t⟩ r ex
  | _ => none

/-- Interface §5 (J2's policy reasons): the clauses `required` adds beside the verdict — not
retracted (a PROVEN or MATCHED result), a proof (a MATCHED result); `development` adds none. -/
def policyS (p : Policy) (v : Verdict) (ret : Option Retraction) : List PolicyReason :=
  (if p = .required ∧ (v = .proven ∨ v = .matched) then ret.toList.map .retracted else []) ++
    if p = .required ∧ v = .matched then [.proofRequired] else []

/-- J4's causes a module records (its text block's `  detail:` lines). -/
def detailsS : ModOut → List String
  | .stop _ => []
  | .refused _ ds => ds
  | .judged _ _ ds _ => ds

/-- C8 + J2: a module's block + object — none for an exit-2 module without negatives (a stop, an
infrastructure result keeping none); else its U2 result's verdict + reasons (an infrastructure
result with negatives: NOT PROVEN over a proof entry, MISMATCH over a differential one, its
negatives as the reasons), §5's failed clauses, U2 P1 over the saved policy, P8's retraction (the
status snapshot: `ctxSnapshotS`), P9's lock state (the lock's first entry for the module vs the
fresh receipt, when both are present), the fresh receipt, its recorded causes. -/
def modReportS (c : Ctx) (t : String) (e : FvdepCore.Manifest.Entry) (o : ModOut) :
    Option ModReport :=
  let ret := retraction (ctxSnapshotS c) e.decl.module e.decl.version
  let fresh := freshS c t o
  let lk := c.lock.bind fun l => fresh.map fun f => lockState (entriesFor l e.decl.module).head? f
  match resultS o with
  | .verdict v rs =>
    some
      { decl := e.decl
        verdict := v
        reasons := rs
        policy := policyS c.mf.policy v ret
        policyMet := meets c.mf.policy (resultS o) ret
        retracted := ret
        lock := lk
        receipt := fresh
        details := detailsS o }
  | .infra _ ns =>
    if ns = [] then none
    else
      some
        { decl := e.decl
          verdict := if e.decl.kind = .proof then .notProven else .mismatch
          reasons := ns
          policy := []
          policyMet := false
          retracted := ret
          lock := lk
          receipt := fresh
          details := detailsS o }

/-- R8: the report written apart — C8's blocks + exit-2 causes in manifest order, P5's first
disagreement over a present lock, whether a block is PROVEN (the trusted base's line + field), the
status snapshot's head (U11 S2: `statusHeadS`), C11's exit (U2 P2/P9 over the fresh results + P8).
-/
def reportS (c : Ctx) (t : String) (outs : List (FvdepCore.Manifest.Entry × ModOut)) : Report :=
  { modules := outs.filterMap fun x => modReportS c t x.1 x.2
    errs := outs.filterMap fun x => errS x.1 x.2
    disagreement :=
      match c.lock with
      | some lk => (agreement c.mf.manifest lk).head?
      | none => none
    proven :=
      (outs.filterMap fun x => modReportS c t x.1 x.2).any fun r => decide (r.verdict = .proven)
    head := statusHeadS c
    exit :=
      checkExit c.mf.policy
        (outs.map fun x =>
          (resultS x.2, retraction (ctxSnapshotS c) x.1.decl.module x.1.decl.version)) }

/-! ## J (`jsonResults`) -/

/-- §6's verdict spellings. -/
def verdictS : Verdict → String
  | .proven => "proven"
  | .notProven => "not_proven"
  | .matched => "matched"
  | .mismatch => "mismatch"

/-- §6's lock-state spellings. -/
def lockS : LockState → String
  | .current => "current"
  | .noEntry => "no_entry"
  | .outOfDate _ => "out_of_date"

/-- §6's evidence spellings. -/
def evidenceS : FvdepCore.Evidence.Kind → String
  | .proof => "proof"
  | .differential => "differential"

/-- A string or `null`. -/
def optS : Option String → FvdepCore.Json.Value
  | some s => .str s
  | none => .null

/-- §6's reason object of a verdict reason: its code + its D1-clipped detail. -/
def reasonS (x : Reason) : FvdepCore.Json.Value :=
  .obj [("code", .str (codeWord x.code)), ("detail", .str (FvdepCore.Doc.clip x.detail))]

/-- §6's reason object of a failed policy clause (§5's codes; the detail = tested presentation). -/
def policyJsonS : PolicyReason → FvdepCore.Json.Value
  | .retracted x =>
    .obj [("code", .str "retracted"), ("detail", .str (FvdepCore.Doc.clip (retractedText x)))]
  | .proofRequired =>
    .obj [("code", .str "policy_proof_required"), ("detail", .str proofRequiredText)]

/-- §6's module object, its members in ascending key order: `evidence` (the entry's kind),
`impl`, `lock` (P9's state), `module`, `policy_met`, `reasons` (each verdict reason, then each
failed policy clause), `receipt` (U3 D3's object), `retracted` (the notice's reason +
replacement), `verdict`, `version`. -/
def moduleS (r : ModReport) : FvdepCore.Json.Value :=
  .obj
    [("evidence", .str (evidenceS r.decl.kind)), ("impl", optS r.decl.impl),
      ("lock", optS (r.lock.map lockS)), ("module", .str (toString r.decl.module)),
      ("policy_met", .bool r.policyMet),
      ("reasons", .arr (r.reasons.map reasonS ++ r.policy.map policyJsonS)),
      ("receipt",
        match r.receipt with
        | some x => x.toJson
        | none => .null),
      ("retracted",
        match r.retracted with
        | some x =>
          .obj [("reason", .str x.reason), ("replacement", optS (x.replacement.map toString))]
        | none => .null),
      ("verdict", .str (verdictS r.verdict)), ("version", .str (toString r.decl.version))]

/-- J2's `result` with no module object: `{"library":null,"modules":[],"wrote":[]}`. -/
def emptyResultS : List (String × FvdepCore.Json.Value) :=
  [("library", .null), ("modules", .arr []), ("wrote", .arr [])]

/-- J2: every receipt of the report within D2 + D3 (`ReceiptWF`, written apart). -/
def ReceiptsWF (r : Report) : Prop :=
  ∀ m ∈ r.modules, ∀ rc, m.receipt = some rc → FvdepAudit.Doc.Spec.ReceiptWF rc

/-- J2: a report's envelope — `check`, the report's exit, the first exit-2 cause (code + detail) as
`error`, `result` = the module objects in order + nothing written + no pin move, the status
snapshot = its head (U11 S2: `headStateS`), `trusted` = the trusted base's ids with a PROVEN block.
-/
def envelopeS (r : Report) : FvdepCore.Doc.Envelope :=
  { command := .check
    exit := r.exit
    error :=
      match r.errs with
      | s :: _ => some ⟨s.code, s.detail⟩
      | [] => none
    result := [("library", .null), ("modules", .arr (r.modules.map moduleS)), ("wrote", .arr [])]
    status := headStateS r.head
    trusted :=
      if r.proven then
        (FvdepCore.Trust.residues.map (·.1)).filter fun x =>
          x != "lock-receipts" && x != "oracle-driver" && x != "adapter-step" && x != "c-shim" &&
            x != "c-build" &&
            x != "bindings" &&
            x != "growth-io" &&
            x != "http" &&
            x != "verdict-store" &&
            x != "wasm-build" &&
            x != "wasm-runtime" &&
            x != "wasm-loader"
      else [] }

/-- J1 + J2: a stop's envelope — exit 2, the stop's code + detail, the default `result`, the status
snapshot's commit as given (none before one is reached), no trusted base. -/
def stopEnvelopeS (pin : Option Commit) (st : Stop) : FvdepCore.Doc.Envelope :=
  { command := .check
    exit := .failure
    error := some ⟨st.code, st.detail⟩
    result := emptyResultS
    status := ⟨pin, none, none⟩
    trusted := [] }

/-! ## C1's command line (claim `cliCheckArgs`) -/

/-- C1 + A3: `check`'s tokens read from `a` to `b` — an id appends to the requested ids, `--json`
sets the flag once, one command-local `--project <dir>`. -/
inductive TokensFrom : Args → List String → Args → Prop
  | done (a : Args) : TokensFrom a [] a
  |
  json (a b : Args) (rest : List String) :
    a.json = false → TokensFrom { a with json := true } rest b → TokensFrom a ("--json" :: rest) b
  |
  project (a b : Args) (d : String) (rest : List String) :
    a.project = none →
      TokensFrom { a with project := some d } rest b → TokensFrom a ("--project" :: d :: rest) b
  |
  id (a b : Args) (s : String) (m : ModuleId) (rest : List String) :
    s ≠ "--json" →
      s ≠ "--project" →
      ModuleId.parse s = some m →
      TokensFrom { a with ids := a.ids ++ [m] } rest b → TokensFrom a (s :: rest) b

/-- C1 + A3: a well-formed `check` line — `check` + its tokens from the empty request (no id, no
`--json`, no `--project`), or a leading `--project <dir>` + `check` + tokens holding no
command-local `--project`. -/
def CheckLine (args : List String) (a : Args) : Prop :=
  (∃ rest, args = "check" :: rest ∧ TokensFrom ⟨[], false, none⟩ rest a) ∨
    ∃ d rest b,
      args = "--project" :: d :: "check" :: rest ∧
        TokensFrom ⟨[], false, none⟩ rest b ∧ b.project = none ∧ a = { b with project := some d }

end FvdepAudit.Workflow.Check.Spec

import FvdepCore.Admit.Plan
import FvdepCore.Lifecycle.Record
import FvdepCore.Lifecycle.Transport
import FvdepCore.Oracle.Command
import FvdepCore.Trust
import FvdepCore.Workflow.Differential
import FvdepCore.Workflow.Files

/-! `fvdep check [<id>…] [--json]` as a plan (contract `docs/contracts/U8-workflow.md` C1–C11): the
effects answer raw observations; the pure stages decide in C2's order — the project (Q1), the
manifest (Q3) + the requested ids (C1), the lock (Q4), W1's cache check, the pinned snapshot + its
toolchain + `index.json` (Q5), the library source's lifecycle record (U11 S1: the one status
snapshot; damaged = `io`), the consumer's Lake pin (Q6), one capture of every requested proof
module's files + T1 (+ K4) + the library's rows (T1 alone for a request without a proof entry,
nothing for an empty one) — then each requested entry in manifest order (a proof entry: C3 → C4's
barrier → C5's resolution + key → C6's phases + judge; a differential one: C7's row, view + exports,
the oracle's answers, the adapter step, E7), the clock once, and the report (R8: the typed
selection; C8: the blocks on stdout, the infrastructure lines + the disagreement on stderr; C11's
exit; `--json` = J's envelope in place of the blocks, the last write). Every text message = one line
through interface §1's line rule. -/

namespace FvdepCore.Workflow.Check

open Lean FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Judge
open FvdepCore.Index
open FvdepCore.Index.Rules (entryModule)
open FvdepCore.Project (Choice FileObs selectProject)
open FvdepCore.Oracle (Cause Snap Src)
open FvdepCore.Doc (PublicCode)
open FvdepCore.Index.Command (lines internal textOfBytes)

/-- C1: a parsed `check` line — the requested ids (none = every manifest module), `--json`,
`--project <dir>`. -/
structure Args where
  ids : List ModuleId := []
  json : Bool := false
  project : Option String := none
  deriving DecidableEq, Repr

/-- T's check limits (the dev seam overrides them; `fvdep check` takes the defaults). -/
structure Limits where
  library : FvdepCore.Library.Limits := {}
  decodeNodes : Nat := 1000000
  profile : FvdepCore.Profile.Limits := {}
  oracle : FvdepCore.Oracle.Command.Limits := {}
  deriving DecidableEq, Repr

/-- One workflow effect + its response's payload (`proj`); a response of another kind (no fitting
run gets one) = `other`. -/
def ask {α β : Type} (e : Workflow.Eff) (proj : Workflow.Response → Option β) (other : Plan α)
    (k : β → Plan α) : Plan α :=
  .step (.workflow e) fun
    | .workflow r =>
      match proj r with
      | some x => k x
      | none => other
    | _ => other

/-- Interface §6's code of an infrastructure cause. -/
def publicOf : Infra → PublicCode
  | .sandboxSetup => .sandboxSetup
  | .toolMissing => .toolMissing
  | .adapter => .adapter
  | .fetchFailed => .fetchFailed
  | .io => .io

/-- A response of another kind (no fitting run gets one). -/
def internalStop (what : String) : Stop := .plain .internal (internal what)

/-- O2: the clock's failure — an answer outside D2's UTC (the interpreter answers `""` when the
host's clock fails) — refused before any receipt carries it. -/
def clockStop : Stop := .infra .io "the clock gave no UTC time"

/-! ## The preflight (C2 through the rows) -/

/-- What the entries need: the project, its manifest + lock, the pinned snapshot + its index, the
library source's lifecycle record (U11 S1; none = never fetched), the notices S1 reads between the
record's + the pinned snapshot's (`upgrade`: the original pin's after the pin moved; none for every
other command), the requested entries (manifest order), the capture, T1's fingerprint, the library's
rows. -/
structure Ctx where
  dir : String
  mf : FvdepCore.Manifest.ManifestFile
  lock : Option Lock
  snap : Snap
  index : IndexFile
  record : Option FvdepCore.Lifecycle.Record := none
  prior : List FvdepCore.Status.Notice := []
  entries : List FvdepCore.Manifest.Entry
  files : List (String × ByteArray) := []
  fp : String := ""
  rows : List FvdepCore.Profile.LibModule := []

/-- U11 B1: an operation notice as P8 reads it (a profile notice never enters `Status.Snapshot`). -/
def opNotice (id : EntryId) (v : EntryVersion) (reason : String) (rep : Option EntryVersion) :
    Option FvdepCore.Status.Notice :=
  match id with
  | .operation m => some ⟨m, v, reason, rep⟩
  | .profile _ => none

/-- U11 S1: a status snapshot = the record's observed notices, then the pinned snapshot's (P8 reads
the first match), each operation notice in that order. -/
def snapshotOf (r : Option FvdepCore.Lifecycle.Record) (i : IndexFile) : Snapshot :=
  ⟨((r.map FvdepCore.Lifecycle.Record.observed).getD []).filterMap
        (fun n => opNotice n.id n.version n.reason n.replacement) ++
      i.notices.filterMap fun n => opNotice n.id n.version n.reason n.replacement⟩

/-- U11 S1: the command's one status snapshot (P8, P9 + the report read it alone) — the record's
observed notices, then `prior`, then the pinned snapshot's, each operation notice in that order. -/
def Ctx.status (c : Ctx) : Snapshot :=
  ⟨((c.record.map FvdepCore.Lifecycle.Record.observed).getD []).filterMap
        (fun n => opNotice n.id n.version n.reason n.replacement) ++
      c.prior ++
      c.index.notices.filterMap fun n => opNotice n.id n.version n.reason n.replacement⟩

/-- U11 S2: the status snapshot's head — a record's last fetch (its head commit + UTC time), else
the pin (never fetched). -/
inductive StatusHead where
  | fetched (commit : Commit) (time : String)
  | pinned (pin : Commit)
  deriving DecidableEq

/-- U11 S2: the context's head. -/
def Ctx.head (c : Ctx) : StatusHead :=
  match c.record with
  | some r => .fetched r.commit r.fetched
  | none => .pinned c.mf.library

/-- U11 S2: the status line. -/
def StatusHead.line : StatusHead → String
  | .fetched c t => s!"Status as of {t} ({c})"
  | .pinned p => s!"Status as of library commit {p} (never fetched)"

/-- U11 S2 + U3 D6: the envelope's status state (no fetch error: a judged result's head = a
successful refresh's record or the stored one — `upgrade`'s failed refresh stops before any
judging). -/
def StatusHead.state : StatusHead → FvdepCore.Doc.SnapshotState
  | .fetched c t => ⟨some c, some t, none⟩
  | .pinned p => ⟨some p, none, none⟩

/-- J2's layout fallback keeps the status state, a fetch time outside D2's UTC dropped (D6: a
well-formed envelope's `fetched` is UTC). -/
def keptState (s : FvdepCore.Doc.SnapshotState) : FvdepCore.Doc.SnapshotState :=
  ⟨s.commit, s.fetched.filter FvdepCore.Doc.isUtc, none⟩

abbrev P := Plan (Except Stop Ctx)

def pstop (s : Stop) : P := .pure (.error s)

/-- A proof entry (U8-B's slice; U8-E adds the differential arm). -/
def isProof (e : FvdepCore.Manifest.Entry) : Bool := e.decl.kind == .proof

/-- C2's one capture: every requested proof entry's implementation + proof modules, the first
occurrence of each, in manifest order. -/
def captureMods (es : List FvdepCore.Manifest.Entry) : List String :=
  ((es.filter isProof).flatMap fun e => e.implModules ++ e.proofModules).foldl
    (fun acc m => if acc.contains m then acc else acc ++ [m]) []

/-- C2 after T1: the pinned tree's library rows (P5a's consumer request). -/
def onTools (c : Ctx) : Except Cause String → P
  | .ok fp =>
    ask (.rows c.snap.tree) Workflow.Response.rows? (pstop (internalStop "the library rows")) fun
      | .ok rows =>
        .pure
          (.ok
            { c with
              fp
              rows })
      | .error why => pstop (.infra .io why)
  | .error k => pstop (.infra (publicOf k.code) k.detail)

/-- C2 after the capture (a request holding a proof entry): T1 + K4, then the rows. -/
def onCapture (c : Ctx) : Except String (List (String × ByteArray)) → P
  | .ok fs =>
    ask (.tools true) Workflow.Response.tools? (pstop (internalStop "the tools"))
      (onTools { c with files := fs })
  | .error d => pstop (.infra .io d)

/-- C2: the one capture + T1 + the rows (a request holding a proof entry); T1 alone without kernel
pins (differential entries alone: C7's views + steps); none for an empty request. -/
def captureStage (c : Ctx) : P :=
  if c.entries.any isProof then
    ask (.capture c.dir (captureMods c.entries)) Workflow.Response.capture?
      (pstop (internalStop "the capture")) (onCapture c)
  else
    if c.entries.isEmpty then .pure (.ok c)
    else
      ask (.tools false) Workflow.Response.tools? (pstop (internalStop "the tools")) fun
        | .ok fp => .pure (.ok { c with fp })
        | .error k => pstop (.infra (publicOf k.code) k.detail)

/-- Q6: the consumer's Lake pin (its line on stderr, before the first block), then `tail` (`check`
+ `lock`: the capture stage; `status`: none). -/
def onLake (tail : Ctx → P) (c : Ctx) : FvdepCore.Response → P
  | .file o =>
    match lakeLine (toString c.mf.library) o with
    | some l => .step (.err (lines [l])) fun _ => tail c
    | none => tail c
  | _ => pstop (internalStop "the Lake manifest read")

/-- C2 after Q4: the project, its manifest + lock, the requested entries. -/
structure Got where
  dir : String
  mf : FvdepCore.Manifest.ManifestFile
  lock : Option Lock
  entries : List FvdepCore.Manifest.Entry

/-- Q6's read, then `tail`. -/
def lakeStep (tail : Ctx → P) (c : Ctx) : P :=
  .step (.file c.dir "lake-manifest.json" lockBytes) (onLake tail c)

/-- U11 S1 + S3 after the store: L3's read of its record (no lock: a replace renames a whole file)
— absent = the pinned snapshot's notices alone, damaged = `io` before any module (a preflight
stop), valid = its observed notices first — then Q6. -/
def onRecord (tail : Ctx → P) (c : Ctx) (id : Workflow.StoreId) : FvdepCore.Response → P
  | .file o =>
    match FvdepCore.Lifecycle.readRecord id.key o with
    | .damaged why => pstop (.infra .io (FvdepCore.Library.damaged id.source why))
    | .absent => lakeStep tail c
    | .valid r => lakeStep tail { c with record := some r }
  | _ => pstop (internalStop "the lifecycle record")

/-- U11 S1: the library source's store (the pinned snapshot's source), then its record. -/
def onStore (tail : Ctx → P) (c : Ctx) : Except String Workflow.StoreId → P
  | .ok id =>
    .step (.file id.dir "lifecycle.json" FvdepCore.Lifecycle.recordCap) (onRecord tail c id)
  | .error why => pstop (.infra .io why)

/-- Q5 after the snapshot: the toolchain + `index.json`, then U11 S1's record, then Q6. -/
def served (tail : Ctx → P) (g : Got) (s : Snap) : P :=
  match libraryOf s with
  | .error st => pstop st
  | .ok i =>
    ask .store Workflow.Response.store? (pstop (internalStop "the library store"))
      (onStore tail
        { dir := g.dir
          mf := g.mf
          lock := g.lock
          snap := s
          index := i
          entries := g.entries })

/-- Q5: the pinned snapshot (never the head; L's typed refusal = its stop), its notice first on
stderr. -/
def onSnapshot (tail : Ctx → P) (g : Got) : FvdepCore.Response → P
  | .snapshot (.ok s) =>
    match s.notice with
    | some n => .step (.err (lines [n])) fun _ => served tail g s
    | none => served tail g s
  | .snapshot (.error r) => pstop (snapStop r)
  | _ => pstop (internalStop "the library snapshot")

/-- W1 (U7 B10's check): fvdep's cache inside the project directory or holding it → `io`, before
the first cache write; then Q5. -/
def onDest (tail : Ctx → P) (lim : Limits) (g : Got) : Except String FvdepCore.Admit.Dest → P
  | .ok d =>
    match FvdepCore.Admit.Plan.overlap d with
    | some x => pstop (.infra .io s!"the cache directory {x} overlaps the project {d.library}")
    | none => .step (.snapshot (some (toString g.mf.library)) lim.library) (onSnapshot tail g)
  | .error why => pstop (.infra .io why)

/-- Q4: the lock (absent = none), then W1. -/
def onLock (tail : Ctx → P) (lim : Limits) (mf : FvdepCore.Manifest.ManifestFile) (dir : String)
    (es : List FvdepCore.Manifest.Entry) : FvdepCore.Response → P
  | .file o =>
    match lockOf dir o with
    | .error st => pstop st
    | .ok lock =>
      ask (.dest dir) Workflow.Response.dest? (pstop (internalStop "the destinations"))
        (onDest tail lim ⟨dir, mf, lock, es⟩)
  | _ => pstop (internalStop "the lock read")

/-- C1 after Q3: every requested id a manifest module (the first that is not → `usage`); the
requested entries in manifest order, repeats collapsed; none requested = every module. -/
def requested (mf : FvdepCore.Manifest.ManifestFile) (ids : List ModuleId) :
    Except Stop (List FvdepCore.Manifest.Entry) :=
  match ids.find? fun m => !mf.modules.any (·.decl.module == m) with
  | some m => .error (.plain .usage s!"{m} is not a module of fvdep.toml")
  | none =>
    .ok (if ids.isEmpty then mf.modules else mf.modules.filter fun e => ids.contains e.decl.module)

/-- Q3 after Lake's parse: `validate`, C1's membership, then Q4. -/
def onParse (tail : Ctx → P) (lim : Limits) (a : Args) (dir : String) : FvdepCore.Response → P
  | .parse r =>
    match manifestOf dir r with
    | .error st => pstop st
    | .ok mf =>
      match requested mf a.ids with
      | .error st => pstop st
      | .ok es => .step (.file dir "fvdep.lock" lockBytes) (onLock tail lim mf dir es)
  | _ => pstop (internalStop "the manifest parse")

/-- Q3: the manifest's text (Q2's read), then Lake's parse. -/
def onManifest (tail : Ctx → P) (lim : Limits) (a : Args) (dir : String) : FvdepCore.Response → P
  | .file o =>
    match manifestText dir o with
    | .error st => pstop st
    | .ok text => .step (.parse text) (onParse tail lim a dir)
  | _ => pstop (internalStop "the manifest read")

/-- C2 from the project directory on through Q6 (`lock` takes K1's guard before it): Q3's read,
then the rest, then `tail`. -/
def fromDirWith (tail : Ctx → P) (lim : Limits) (a : Args) (dir : String) : P :=
  .step (.file dir "fvdep.toml" (FvdepCore.Manifest.maxBytes + 1)) (onManifest tail lim a dir)

/-- C2 from the project directory on (`lock`'s chain): through Q6, then the capture stage. -/
def fromDir (lim : Limits) (a : Args) (dir : String) : P := fromDirWith captureStage lim a dir

/-- Q1: the project, then its manifest. -/
def onProject (tail : Ctx → P) (lim : Limits) (a : Args) : FvdepCore.Response → P
  | .project seen =>
    match projectDir (selectProject seen) with
    | .error st => pstop st
    | .ok dir => fromDirWith tail lim a dir
  | _ => pstop (internalStop "the project observation")

/-- Q1 through Q6 (the chain `check`, `lock` + `status` share), then `tail`: its first stop, or
the context `tail` reached. -/
def preflightWith (tail : Ctx → P) (lim : Limits) (a : Args) : P :=
  .step (.project a.project) (onProject tail lim a)

/-- C2 through the rows: its first stop, or what the entries need. -/
def preflight (lim : Limits) (a : Args) : P := preflightWith captureStage lim a

/-! ## Each entry (C3–C6) -/

/-- A module's outcome: a pre-template stop (exit 2: its line; C3, C4's infrastructure, C5), the
barrier's refusal (NOT PROVEN: its reason + U6's typed cause), or U2's result under the module's
challenge key (+ J4's causes, the exports its phases froze). -/
inductive ModOut where
  | stop (s : Stop)
  | refused (r : Reason) (details : List String)
  |
  judged (key : ChallengeKey) (r : Result) (details : List String)
    (exports : Option (Digest × Digest))

abbrev E := Plan ModOut

/-- A module's subject: `<id>@<version>`. -/
def subjectOf (e : FvdepCore.Manifest.Entry) : String := s!"{e.decl.module}@{e.decl.version}"

/-- An effect's infrastructure cause naming the module. -/
def causeOut (s : String) (k : Cause) : ModOut :=
  .stop (.infra (publicOf k.code) s!"{s}: {k.detail}")

/-- C7 + C10: a fault of fvdep's own step — the oracle's evaluation, the adapter step's setup — in
U5's classes, as every step's: a refused start = `sandbox_setup`, anything else = `io`; never
`adapter` (that code names the adapter's own protocol faults: `pair`). -/
def stepCode : Infra → PublicCode
  | .sandboxSetup => .sandboxSetup
  | _ => .io

/-- `stepCode`'s stop, naming the module. -/
def stepOut (s : String) (k : Cause) : ModOut :=
  .stop (.infra (stepCode k.code) s!"{s}: {k.detail}")

/-- A response of another kind, naming the module. -/
def internalOut (what : String) : ModOut := .stop (internalStop what)

/-- C3: the frozen bytes of `ms` from the one capture (`none` = a module it lacks). -/
def projection (files : List (String × ByteArray)) (ms : List String) :
    Option (List (String × ByteArray)) := ms.mapM fun m => (files.lookup m).map (m, ·)

/-- C4's `<cause>`: the frozen source at the refusal's location (never a re-read) up to the next
whitespace, at most 64 characters; `?` outside the text. -/
def fragment (src : ByteArray) (line col : Nat) : String :=
  match ((textOfBytes src).splitOn "\n")[line - 1]? with
  | some l =>
    let w := (l.toList.drop col).takeWhile fun c => !c.isWhitespace
    if w.isEmpty then "?" else String.ofList (w.take 64)
  | none => "?"

/-- C4's `<cause>`: the import a header may not name = `import <M>` (I1; at most 64 characters of
`M`), a reserved module name = `a reserved module name` (I2: the file beside it names the module),
any other rule = the frozen source at the refusal's location (`fragment`). -/
def refusalObject (impl : List (String × ByteArray)) (f : FvdepCore.Profile.Refusal) : String :=
  match f.rule, f.detail with
  | "header", "import" :: m :: _ => s!"import {String.ofList (m.toList.take 64)}"
  | "header", "name" :: _ => "a reserved module name"
  | _, _ =>
    match impl.lookup f.module with
    | some b => fragment b f.line f.column
    | none => "?"

/-- C4: U6's refusal as U2's reason (I1's import rule = `import_not_allowed`, I2's module name =
`reserved_module`, any other rule = `profile_construct`): `implementation uses <cause>
(<file>:<line>)`. -/
def refusedReason (impl : List (String × ByteArray)) (f : FvdepCore.Profile.Refusal) : Reason :=
  let code :=
    match f.rule, f.detail with
    | "header", "import" :: _ => Code.importNotAllowed
    | "header", "name" :: _ => .reservedModule
    | _, _ => .profileConstruct
  ⟨code,
    s!"implementation uses {refusalObject impl f} " ++
      s!"({FvdepCore.Profile.modulePath f.module}:{f.line})"⟩

/-- C4's `  detail:` line: U6's typed cause (rule + detail), J4's cap. -/
def refusalCause (f : FvdepCore.Profile.Refusal) : String :=
  FvdepCore.Profile.cutDetail (" ".intercalate (f.rule :: f.detail))

/-- What C6 needs of a resolved entry: its subject, index, key, J's request, the phases' request. -/
structure Job where
  s : String
  i : Nat
  key : ChallengeKey
  jr : FvdepCore.Judge.Request
  req : Workflow.PhaseReq

/-- C6 after K: the kernel phase's observations + lines, then E5 over every observation. -/
def onKernels (j : Job) (pre : Pre) (d1 d2 : Digest) (obs : List Obs) :
    Except (Infra × String) (List (Kernel × Except (Infra × String) KernelStatus × String)) → E
  | .ok ks =>
    let all := obs ++ judgeObs pre d2 (FvdepCore.Admit.kresults ks)
    .pure
      (.judged j.key (result j.key (all.map (⟨j.key, ·⟩)))
        (pre.details.map FvdepCore.Profile.cutDetail ++ FvdepCore.Admit.kernelLines ks)
        (some (d1, d2)))
  | .error (c, d) =>
    let all := obs ++ pre.obs ++ [.infra c d]
    .pure
      (.judged j.key (result j.key (all.map (⟨j.key, ·⟩)))
        (pre.details.map FvdepCore.Profile.cutDetail) (some (d1, d2)))

/-- C6: phase 2's built export on phase 1's own export — phase 1 observed `ok d1` (U5 P6's
handoff), then a phase-2 export built on that very `d1`; any other phase-1 outcome = none (no
phase-2 pair counts without its handoff). -/
def built2 (os : List Obs) : Option (Digest × Digest) :=
  (os.findSome? fun o =>
        match o with
        | .phase1 (.ok d1) => some d1
        | _ => none).bind
    fun d1 =>
    os.findSome? fun o =>
      match o with
      | .phase2 d (.ok d2) => if d = d1 then some (d1, d2) else none
      | _ => none

/-- C6: each failed phase's recorded cause (J4's cap). -/
def phaseCauses (os : List Obs) : List String :=
  os.filterMap fun o =>
    match o with
    | .phase1 (.failed r) => some (FvdepCore.Profile.cutDetail r)
    | .phase2 _ (.failed r) => some (FvdepCore.Profile.cutDetail r)
    | _ => none

/-- C6 after the phases: both exports built → each re-hashed against its observation (receipt
attribution: a mismatch or a missing export = infrastructure), J's S → G → A over the two, then —
reached — K once; else E5 over what the phases observed. -/
def onPhases (h : ByteArray → String) (j : Job) : Except Cause Workflow.PhaseOut → E
  | .ok out =>
    let base := Obs.implProfile none :: out.obs
    let judged (os : List Obs) (ds : List String) (ex : Option (Digest × Digest)) : E :=
      .pure (.judged j.key (result j.key (os.map (⟨j.key, ·⟩))) ds ex)
    match built2 out.obs, out.e1, out.e2 with
    | some (d1, d2), some e1, some e2 =>
      if h e1 != d1 || h e2 != d2 then
        judged (base ++ [.infra .io "the frozen exports differ from their phases' digests"]) [] none
      else
        let pre :=
          stages FvdepCore.Judge.verification Lean.githash Lean.versionString j.jr d1 d2 (.ok e1)
            (.ok e2)
        if pre.kernels then
          ask (.kernels j.i e2 d2) Workflow.Response.kernels? (.pure (internalOut "the kernels"))
            (onKernels j pre d1 d2 base)
        else judged (base ++ pre.obs) (pre.details.map FvdepCore.Profile.cutDetail) (some (d1, d2))
    | some _, _, _ => judged (base ++ [.infra .io "the phases returned no frozen export"]) [] none
    | none, _, _ => judged base (phaseCauses out.obs) none
  | .error k => .pure (causeOut j.s k)

/-- J3's trusted roots a manifest constant may not name (C5: the spec, the ABI shape, `Eq` + the
mandatory inventory). -/
def trustedNames (spec : Name) (abi : Option Name) : List Name :=
  FvdepCore.Judge.mandatory ++ [`Eq, spec] ++ abi.toList

/-- U11 T5 + T6 (C5 amended): with a transport, the theorem the judge checks + phase 2's extra
sources — spec_v + the ABI shape in use plain (else `schema`), `FvdepTransport.lean` =
`transportSource` over the descriptor + the manifest's + E3's names, the extra sources = the
selected library proof sources + it, the theorem = `FvdepTransport.proof`; without one, the
manifest's proof + no extra source. -/
def transported (tr : Option FvdepCore.Lifecycle.Transport) (implC proofC : String) (spec : Name)
    (shape : Option Name) : Except Stop (String × List (String × ByteArray)) :=
  match tr with
  | none => .ok (proofC, [])
  | some t =>
    match (spec :: shape.toList).find? fun n => !FvdepCore.Package.Grammar.isPlainName n with
    | some n => .error (.infra .schema s!"{n} is no plain name: proof_for cannot transport it")
    | none =>
      let src :=
        FvdepCore.Lifecycle.transportSource t.descriptor implC proofC
          (FvdepCore.Package.Grammar.nameText spec) (shape.map FvdepCore.Package.Grammar.nameText)
      .ok ("FvdepTransport.proof", t.library ++ [("FvdepTransport", src.toUTF8)])

/-- C5 after E3: the shape against the entry's ABI shape (`abi` over none = `schema`; `fn` over one
= the native equality), the trusted-root naming check (the manifest's names: U11 T8), the
transport's theorem + extra sources (`transported`), the challenge key (S0's template digest),
then C6's phases. -/
def resolved (h : ByteArray → String) (c : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry)
    (s specClosure implD proofD : String) (impl proof : List (String × ByteArray))
    (tr : Option FvdepCore.Lifecycle.Transport) (spec : Name) (abi : Option (Name × Name)) : E :=
  match e.decl.impl, e.decl.proof, e.decl.shape with
  | some implC, some proofC, some shape =>
    if shape = .abi ∧ abi = none then .pure (.stop (.infra .schema s!"{s} declares no ABI shape"))
    else
      let used := if shape = .abi then abi else none
      let implN := FvdepCore.Oracle.nameOf implC
      let proofN := FvdepCore.Oracle.nameOf proofC
      let trusted := trustedNames spec (used.map (·.2))
      let named (cn role : String) : E :=
        .pure
          (.stop
            (.infra .schema
              s!"fvdep.toml's {e.decl.module} names the trusted constant {cn} as its {role}"))
      if implN ∈ trusted then named implC "impl"
      else
        if proofN ∈ trusted then named proofC "proof"
        else
          match transported tr implC proofC spec (used.map (·.2)) with
          | .error st => .pure (.stop st)
          | .ok (proofT, extra) =>
            let jr : FvdepCore.Judge.Request :=
              { impl := implN
                spec
                proof := FvdepCore.Oracle.nameOf proofT
                abi := used.map (·.2) }
            let tpl : Template :=
              { shape
                impl := implC
                spec := toString spec
                proof := proofT
                abi := used.map fun x => toString x.2 }
            let key : ChallengeKey :=
              { request :=
                  { decl := e.decl
                    specClosure
                    implSources := some implD
                    proofSources := some proofD
                    adapter := none }
                library := c.mf.library
                profile := FvdepCore.Judge.verification.evidence
                statement := statementDigest h tpl }
            let req : Workflow.PhaseReq :=
              { tree := c.snap.tree
                impl
                proof := proof ++ extra
                specModule :=
                  FvdepCore.Oracle.Command.dotted
                    (FvdepCore.Ids.leanModule e.decl.module e.decl.version)
                spec := toString spec
                abi := used.map fun x => (FvdepCore.Oracle.Command.dotted x.1, toString x.2)
                roots1 := (exportRoots1 jr).map toString
                roots2 := (exportRoots2 jr).map toString
                trusted := (trustedRoots jr).map toString }
            ask (.phases i req) Workflow.Response.phases? (.pure (internalOut "the phases"))
              (onPhases h ⟨s, i, key, jr, req⟩)
  | _, _, _ => .pure (internalOut "the manifest entry")

/-- C5's refusal of the snapshot's entry (U5b E3 + E5). -/
def whyStop (c : Ctx) (s : String) : FvdepCore.Oracle.Why → Stop
  | .inconsistent r => .infra .schema s!"{s} is inconsistent in library commit {c.mf.library}: {r}"
  | .budget => .infra .io s!"{s}: the registry entry passes its decode budget"
  | .cannotCarry => .infra .schema s!"{s}: the spec has a type the adapter protocol cannot carry"

/-- C5 after E3's export: the spec (`entrySpec`) + the ABI shape (`entryAbi`), then `resolved`. -/
def onEntryExport (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (s specClosure implD proofD : String)
    (impl proof : List (String × ByteArray)) (tr : Option FvdepCore.Lifecycle.Transport)
    (mods : List Name) : Except Cause ByteArray → E
  | .ok b =>
    match Export.read Lean.githash Lean.versionString b with
    | .error r =>
      .pure
        (.stop
          (.infra .io
            (s!"{s}: the registry export is unreadable at line " ++ s!"{r.line}: {r.reason}")))
    | .ok ds =>
      match FvdepCore.Oracle.entrySpec lim.decodeNodes e.decl.module e.decl.version mods ds,
        FvdepCore.Oracle.entryAbi lim.decodeNodes e.decl.module e.decl.version mods ds with
      | .ok spec, .ok abi => resolved h c i e s specClosure implD proofD impl proof tr spec abi
      | .error w, _ => .pure (.stop (whyStop c s w))
      | _, .error w => .pure (.stop (whyStop c s w))
  | .error k => .pure (causeOut s k)

/-- C5 after the barrier accepted: the fills of the entry closure + one view, then E3's export of
`M.entry`. -/
def afterBarrier (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (s specClosure implD proofD : String)
    (impl proof : List (String × ByteArray)) (tr : Option FvdepCore.Lifecycle.Transport)
    (mods : List Name) : E :=
  let M := FvdepCore.Oracle.Command.dotted (entryModule e.decl.module e.decl.version)
  ask (.view i c.snap.tree [M]) Workflow.Response.view? (.pure (internalOut "the library view")) fun
    | .ok view =>
      ask (.leanexport i view [M] [M ++ ".entry"]) Workflow.Response.leanexport?
        (.pure (internalOut "the registry export"))
        (onEntryExport h lim c i e s specClosure implD proofD impl proof tr mods)
    | .error k => .pure (causeOut s k)

/-- C4: P5b's intake + U6 B3 over the disposition — accepted → C5; refused → NOT PROVEN (no later
effect for this module); infrastructure → the module's. -/
def onBarrier (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (s specClosure implD proofD : String)
    (impl proof : List (String × ByteArray)) (tr : Option FvdepCore.Lifecycle.Transport)
    (mods : List Name) (req : FvdepCore.Profile.Request) (rd : String) :
    Except (Infra × String) ByteArray → E
  | .ok b =>
    match FvdepCore.Profile.verdictOf req rd b with
    | .accepted _ => afterBarrier h lim c i e s specClosure implD proofD impl proof tr mods
    | .refused _ f => .pure (.refused (refusedReason impl f) [refusalCause f])
    | .infra k d => .pure (.stop (.infra (publicOf k) s!"{s}: {d}"))
  | .error (k, d) => .pure (.stop (.infra (publicOf k) s!"{s}: {d}"))

/-- U11 T3 + T4 (C3 amended, after the index row; one stage for `check`, `status` + `build-lib`):
an entry's transport — none without `proof_for`; else T3's origin, the pinned tree's
`lifecycle-v1.json` (one Q2 read under the feed cap), the descriptor, K2's discovery over the
steps' proof registry modules (before the entry closure's: a view reuses the entry closure's
discovery), T4's selection; a stop to `stop`. -/
def transportWith {α : Type} (c : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry) (s : String)
    (stop : Stop → Plan α) (k : Option FvdepCore.Lifecycle.Transport → Plan α) : Plan α :=
  match e.proofFor with
  | none => k none
  | some u =>
    match FvdepCore.Lifecycle.originStop c.index c.mf.library e.decl.module u with
    | some st => stop st
    | none =>
      .step (.file c.snap.tree "lifecycle-v1.json" FvdepCore.Index.Command.feedCap) fun
        | .file obs =>
          match FvdepCore.Lifecycle.descriptorOf c.index c.mf.library c.snap.tree e u obs with
          | .error st => stop st
          | .ok d =>
            let roots := FvdepCore.Lifecycle.registryModules d.id (d.steps.map (·.1))
            ask (.closure i c.snap.tree roots) Workflow.Response.closure?
              (stop (internalStop "the library discovery")) fun
              | .error why => stop (.infra .io s!"{s}: the library: {why}")
              | .ok srcs =>
                match FvdepCore.Lifecycle.selection c.mf.library roots srcs with
                | .error st => stop st
                | .ok lib => k (some ⟨d, lib⟩)
        | _ => stop (internalStop "the lifecycle feed")

/-- C3 → C4 for a proof entry: the active index row (absent, removed), K's discovery of the entry
closure + E2's coherence (`fvdep/entry/1` = the row's digest), `spec_closure` over the same files,
the module's projection of the capture + its digests (U5 S2), then the barrier over its frozen
implementation files + the pinned library's rows. -/
def entryProof (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (e : FvdepCore.Manifest.Entry) : E :=
  let s := subjectOf e
  let m := e.decl.module
  let v := e.decl.version
  match FvdepCore.Oracle.rowOf c.index m v with
  | none =>
    if c.index.removed.any fun r => r.id == .operation m && r.version == v then
      .pure (.stop (.infra .schema s!"{s} was removed from library commit {c.mf.library}"))
    else .pure (.stop (.infra .schema s!"{s} is no operation of library commit {c.mf.library}"))
  | some o =>
    transportWith c i e s (fun st => .pure (.stop st)) fun tr =>
      let M := entryModule m v
      ask (.closure i c.snap.tree [FvdepCore.Oracle.Command.dotted M]) Workflow.Response.closure?
        (.pure (internalOut "the library discovery")) fun
        | .error why => .pure (.stop (.infra .io s!"{s}: the library: {why}"))
        | .ok srcs =>
          match FvdepCore.Oracle.coherence h (textOfBytes c.snap.toolchain) c.index o M srcs with
          | some why =>
            .pure
              (.stop
                (.infra .schema s!"{s} is inconsistent in library commit {c.mf.library}: {why}"))
          | none =>
            match projection c.files e.implModules, projection c.files e.proofModules with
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
              ask (.barrier i rb impl) Workflow.Response.barrier?
                (.pure (internalOut "the profile check"))
                (onBarrier h lim c i e s specClosure implD proofD impl proof tr
                  (FvdepCore.Index.Rules.closure F M) req (h rb))
            | _, _ => .pure (.stop (.infra .io s!"{s}: a module the capture lacks"))

/-! ### A differential entry (C7, C9, C10; E7) -/

/-- C7 after the adapter step: E7 over `pair`'s observations under the module's key — the adapter
frame's digest + `spec_closure`, statement `""` (E7 judges comparisons). -/
def onAdapter (c : Ctx) (e : FvdepCore.Manifest.Entry) (s specClosure : String) (argv : List String)
    (sig : FvdepCore.Protocol.Sig) (reqs : List (List FvdepCore.Protocol.Val))
    (oracle : List FvdepCore.Protocol.Reply) : Except Cause Workflow.AdapterObs → E
  | .ok o =>
    let key : ChallengeKey :=
      { request :=
          { decl := e.decl
            specClosure
            implSources := none
            proofSources := none
            adapter := some o.frame }
        library := c.mf.library
        profile := FvdepCore.Judge.verification.evidence
        statement := "" }
    .pure
      (.judged key (result key ((Differential.pair sig argv reqs oracle o).map (⟨key, ·⟩))) [] none)
  | .error k => .pure (stepOut s k)

/-- C7 after the oracle's step: its answers (U5b V4's merge; a malformed one = fvdep's
infrastructure), then the adapter step on the same request lines. -/
def onEvaluate (c : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry) (s specClosure : String)
    (argv : List String) (sig : FvdepCore.Protocol.Sig) (reqs : List (List FvdepCore.Protocol.Val))
    (staged : List FvdepCore.Oracle.Req) (b : ByteArray) : Except Cause ByteArray → E
  | .ok out =>
    match FvdepCore.Oracle.merge sig.result staged out with
    | .ok ws =>
      ask (.adapter i c.dir argv b) Workflow.Response.adapter?
        (.pure (internalOut "the adapter step")) (onAdapter c e s specClosure argv sig reqs ws)
    | .error k => .pure (.stop (.infra .io s!"{s}: the spec oracle's reply {k} is malformed"))
  | .error k => .pure (stepOut s k)

/-- C7 after the spec's export: its signature (U5b E's `specSig`), C9's requests, the oracle's
staging of the same request lines (U5b V2), then its evaluation step over the view. -/
def onSpecExport (lim : Limits) (c : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry)
    (s specClosure : String) (argv : List String) (M spec : Name) (view : String) :
    Except Cause ByteArray → E
  | .ok b =>
    match Export.read Lean.githash Lean.versionString b with
    | .error r =>
      .pure (.stop (.infra .io s!"{s}: the spec export is unreadable at line {r.line}: {r.reason}"))
    | .ok ds =>
      match FvdepCore.Oracle.specSig spec ds with
      | .error w => .pure (.stop (whyStop c s w))
      | .ok sig =>
        let reqs := Workflow.Adapter.of sig
        let lines := Differential.batch sig reqs
        match FvdepCore.Oracle.Command.stageFrom lim.oracle sig lines 0 {} with
        | .error _ =>
          .pure (.stop (.infra .io s!"{s}: the requests pass the spec oracle's staging budget"))
        | .ok st =>
          ask
            (.evaluate i view (FvdepCore.Oracle.Driver.driverText M spec) st.staged.toUTF8
              lim.oracle.oracleSeconds)
            Workflow.Response.evaluate? (.pure (internalOut "the evaluation"))
            (onEvaluate c i e s specClosure argv sig reqs st.reqs.reverse lines)
  | .error k => .pure (causeOut s k)

/-- C7 after E3's export of `M.entry`: the spec (`entrySpec`), then an export of it (U5b E4). -/
def onDiffEntry (lim : Limits) (c : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry)
    (s specClosure : String) (argv : List String) (mods : List Name) (view : String) :
    Except Cause ByteArray → E
  | .ok b =>
    match Export.read Lean.githash Lean.versionString b with
    | .error r =>
      .pure
        (.stop
          (.infra .io
            (s!"{s}: the registry export is unreadable at line " ++ s!"{r.line}: {r.reason}")))
    | .ok ds =>
      match FvdepCore.Oracle.entrySpec lim.decodeNodes e.decl.module e.decl.version mods ds with
      | .ok spec =>
        let S :=
          FvdepCore.Oracle.Command.dotted (FvdepCore.Ids.leanModule e.decl.module e.decl.version)
        ask (.diffExport i view [S] [toString spec]) Workflow.Response.leanexport?
          (.pure (internalOut "the spec export"))
          (onSpecExport lim c i e s specClosure argv (entryModule e.decl.module e.decl.version) spec
            view)
      | .error w => .pure (.stop (whyStop c s w))
  | .error k => .pure (causeOut s k)

/-- C7: a differential entry (development evidence; no barrier: no consumer Lean runs) — C3's
active index row, K's discovery of the entry closure + E2's coherence, `spec_closure` over the same
files, the view, E3's export of `M.entry`, then the chain above. -/
def entryDiff (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (e : FvdepCore.Manifest.Entry) : E :=
  let s := subjectOf e
  let m := e.decl.module
  let v := e.decl.version
  match e.decl.adapter, FvdepCore.Oracle.rowOf c.index m v with
  | none, _ => .pure (internalOut "the manifest entry")
  | some _, none =>
    if c.index.removed.any fun r => r.id == .operation m && r.version == v then
      .pure (.stop (.infra .schema s!"{s} was removed from library commit {c.mf.library}"))
    else .pure (.stop (.infra .schema s!"{s} is no operation of library commit {c.mf.library}"))
  | some argv, some o =>
    let M := entryModule m v
    let MT := FvdepCore.Oracle.Command.dotted M
    ask (.closure i c.snap.tree [MT, FvdepCore.Oracle.Command.versionModule])
      Workflow.Response.closure? (.pure (internalOut "the library discovery")) fun
      | .error why => .pure (.stop (.infra .io s!"{s}: the library: {why}"))
      | .ok srcs =>
        match FvdepCore.Oracle.coherence h (textOfBytes c.snap.toolchain) c.index o M srcs with
        | some why =>
          .pure
            (.stop (.infra .schema s!"{s} is inconsistent in library commit {c.mf.library}: {why}"))
        | none =>
          let F := FvdepCore.Oracle.factsOf srcs
          let specClosure :=
            h
              (FvdepCore.Hash.frame FvdepCore.Hash.Tag.specClosure.spelling
                (FvdepCore.Index.Statuses.closureFiles F M))
          ask (.diffView i c.snap.tree [MT, FvdepCore.Oracle.Command.versionModule])
            Workflow.Response.view? (.pure (internalOut "the library view")) fun
            | .ok view =>
              ask (.diffExport i view [MT] [MT ++ ".entry"]) Workflow.Response.leanexport?
                (.pure (internalOut "the registry export"))
                (onDiffEntry lim c i e s specClosure argv (FvdepCore.Index.Rules.closure F M) view)
            | .error k => .pure (causeOut s k)

/-- C2's per-entry dispatch by kind: proof = C3–C6; differential = C7. -/
def entryOut (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (e : FvdepCore.Manifest.Entry) : E :=
  if isProof e then entryProof h lim c i e else entryDiff h lim c i e

/-- Each requested entry in manifest order (`i` = its run namespace); an infrastructure outcome
ends no loop (C6: the other modules continue). -/
def loop (h : ByteArray → String) (lim : Limits) (c : Ctx) :
    Nat → List FvdepCore.Manifest.Entry → Plan (List (FvdepCore.Manifest.Entry × ModOut))
  | _, [] => .pure []
  | i, e :: es =>
    (entryOut h lim c i e).bind fun o =>
      (loop h lim c (i + 1) es).bind fun rest => .pure ((e, o) :: rest)

/-! ## The report (C8, C11; R8's typed selection; J's envelope) -/

/-- U2 P4's changed field, as `out of date (<what changed>)` names it. -/
def changeText : Change → String
  | .declaration => "the declaration"
  | .specClosure => "the spec closure"
  | .implSources => "the implementation sources"
  | .proofSources => "the proof sources"
  | .adapter => "the adapter"
  | .library => "the library commit"
  | .profile => "the verification profile"
  | .policy => "the policy"
  | .exports => "the exports"

/-- U2 P5's disagreement, as `disagree (<what>)` names it. -/
def disagreementText : Disagreement → String
  | .library => "the library commits differ"
  | .missing m => s!"{m} has no lock entry"
  | .duplicate m => s!"{m} has two lock entries"
  | .declaration m => s!"the declaration of {m} changed"
  | .extra m => s!"fvdep.lock lists {m}, which fvdep.toml does not"

/-- C11: a module's result for the exit (a stop = infrastructure; the barrier's refusal = NOT
PROVEN). -/
def resultOf : ModOut → Result
  | .stop s => .infra ⟨.internal, s.detail⟩ []
  | .refused r _ => .verdict .notProven [r]
  | .judged _ r _ _ => r

/-- U2 P3: a judged module's fresh receipt (PROVEN with its exports; MATCHED = U8-E), checked at
`t`. -/
def freshOf (c : Ctx) (t : String) : ModOut → Option Receipt
  | .judged key r _ ex =>
    receiptOf ⟨key.request, c.mf.library, FvdepCore.Judge.verification.id, c.mf.policy, t⟩ r ex
  | _ => none

/-- J2 + interface §5: a clause the saved policy adds beside the verdict, failed. -/
inductive PolicyReason where
  | retracted (r : Retraction)
  | proofRequired
  deriving DecidableEq, Repr

/-- §5's clauses beside the verdict: `required` = not retracted (a PROVEN or MATCHED result) + a
proof (a MATCHED result); `development` adds none (a retraction stays its own field). -/
def policyReasons : Policy → Verdict → Option Retraction → List PolicyReason
  | .required, .proven, ret => (ret.map .retracted).toList
  | .required, .matched, ret => (ret.map .retracted).toList ++ [.proofRequired]
  | _, _, _ => []

/-- R8: one module's block (§4) = its §6 module object — the declaration, the verdict, its
reasons + the failed policy clauses, U2 P1's policy, P8's retraction, P9's lock state (a present
lock + a fresh receipt), the fresh receipt, J4's causes (text only). -/
structure ModReport where
  decl : Decl
  verdict : Verdict
  reasons : List Reason
  policy : List PolicyReason
  policyMet : Bool
  retracted : Option Retraction
  lock : Option LockState
  receipt : Option Receipt
  details : List String

/-- R8: the command's report — the modules with a block (manifest order), the exit-2 causes
(manifest order), P5's first disagreement over a present lock, whether a block is PROVEN, the status
snapshot's head (U11 S2), C11's exit. -/
structure Report where
  modules : List ModReport
  errs : List Stop
  disagreement : Option Disagreement
  proven : Bool
  head : StatusHead
  exit : Exit

/-- Interface §6's code of a reason code (the spelling = `codeWord`'s). -/
def publicCode : Code → PublicCode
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

/-- C8: an exit-2 module's typed cause — its stop, or its infrastructure reason naming the module
(`infra <code>: <id>@<ver>: <detail>`). -/
def errOf (e : FvdepCore.Manifest.Entry) : ModOut → Option Stop
  | .stop s => some s
  | .judged _ (.infra k _) _ _ =>
    some
      ⟨publicCode k.code, s!"{subjectOf e}: {k.detail}",
        s!"infra {codeWord k.code}: {subjectOf e}: {k.detail}"⟩
  | _ => none

/-- R8 + J2: a module's report — none for a stop or an infrastructure result without negatives;
an infrastructure result with negatives = NOT PROVEN (MISMATCH: differential) over them. -/
def modReport (c : Ctx) (t : String) (e : FvdepCore.Manifest.Entry) (o : ModOut) :
    Option ModReport :=
  let ret := retraction c.status e.decl.module e.decl.version
  let fresh := freshOf c t o
  let lk := c.lock.bind fun l => fresh.map fun f => lockState (entriesFor l e.decl.module).head? f
  let mk (v : Verdict) (rs : List Reason) (ds : List String) : ModReport :=
    ⟨e.decl, v, rs, policyReasons c.mf.policy v ret, meets c.mf.policy (resultOf o) ret, ret, lk,
      fresh, ds⟩
  match o with
  | .stop _ => none
  | .refused r ds => some (mk .notProven [r] ds)
  | .judged _ (.verdict v rs) ds _ => some (mk v rs ds)
  | .judged _ (.infra _ []) _ _ => none
  | .judged _ (.infra _ ns) ds _ => some (mk (if isProof e then .notProven else .mismatch) ns ds)

/-- R8: the report of a finished check (C8's selection + C11's exit). -/
def report (c : Ctx) (t : String) (outs : List (FvdepCore.Manifest.Entry × ModOut)) : Report :=
  let ms := outs.filterMap fun x => modReport c t x.1 x.2
  { modules := ms
    errs := outs.filterMap fun x => errOf x.1 x.2
    disagreement := c.lock.bind fun lk => (agreement c.mf.manifest lk).head?
    proven := ms.any fun r => r.verdict == .proven
    head := c.head
    exit :=
      checkExit c.mf.policy
        (outs.map fun x => (resultOf x.2, retraction c.status x.1.decl.module x.1.decl.version)) }

/-! ### Text (tested presentation over the report) -/

/-- C8's lock line. -/
def lockText : LockState → String
  | .current => "  fvdep.lock: current"
  | .noEntry => "  fvdep.lock: no entry"
  | .outOfDate cs =>
    s!"  fvdep.lock: out of date ({", ".intercalate (cs.map changeText)}); run \"fvdep lock\""

/-- P8's retraction as §4's `not delivered` line + J2's `retracted` reason name it. -/
def retractedText (r : Retraction) : String :=
  match r.replacement with
  | some v => s!"retracted ({r.reason}); replacement {v}"
  | none => s!"retracted ({r.reason}); no replacement"

/-- §4's proof-policy reason (MATCHED under `required`). -/
def proofRequiredText : String := "proof required by fvdep.toml"

/-- §4's MISMATCH line names no operation (a module has one): E7's `<op>: ` dropped from its reason;
`--json`'s `detail` keeps it. -/
def mismatchText (detail : String) : String := ": ".intercalate ((detail.splitOn ": ").drop 1)

/-- C8: a module's block (§4): line 1 by verdict (`<impl>` = the adapter's argv for differential
evidence), then a positive verdict's retraction + policy + lock lines, a negative one's J4
causes. -/
def block (r : ModReport) : List String :=
  let s := s!"{r.decl.module}@{r.decl.version}"
  let argv := " ".intercalate (r.decl.adapter.getD [])
  let first := (r.reasons.head?.map (·.detail)).getD ""
  let ret := (r.retracted.map fun x => "  not delivered: " ++ retractedText x).toList
  let req :=
    if r.policy.contains .proofRequired then ["  not delivered: " ++ proofRequiredText] else []
  let lk := (r.lock.map lockText).toList
  let ds := r.details.map ("  detail: " ++ ·)
  match r.verdict with
  | .proven => s!"PROVEN {s} {r.decl.impl.getD ""}" :: ret ++ lk
  | .notProven => s!"NOT PROVEN {s}: {first}" :: ds
  | .matched => s!"MATCHED {s} {argv} (test evidence, not delivered)" :: ret ++ req ++ lk
  | .mismatch => s!"MISMATCH {s} {argv}: {mismatchText first}" :: ds

/-- The trusted base beside a PROVEN block (`fvdep trust` prints each id with its reason): every
residue but `lock-receipts` (`status`'s alone: S3), the differential arm's `oracle-driver` +
`adapter-step` (development evidence, never a delivery: C8) + the C arm's `c-shim`, `c-build` +
`bindings` (C-ABI delivery's own: contract U9 L) + `growth-io` (`fvdep-grow`'s own: contract U13
N1). -/
def trustedIds : List String :=
  (FvdepCore.Trust.residues.map (·.1)).filter fun x =>
    x != "lock-receipts" && x != "oracle-driver" && x != "adapter-step" && x != "c-shim" &&
      x != "c-build" &&
      x != "bindings" &&
      x != "growth-io" &&
      x != "http"

/-- C8 + C11 as text: stdout = each block in manifest order, then `Trusted base: …` (a PROVEN
block) + the status line; stderr = each exit-2 cause's line, then P5's disagreement; the exit. -/
def present (r : Report) : List String × List String × UInt32 :=
  (r.modules.flatMap block ++
      (if r.proven then [s!"Trusted base: {", ".intercalate trustedIds}"] else []) ++
      [r.head.line],
    r.errs.map (·.line) ++
      (r.disagreement.map fun d =>
          s!"fvdep.lock and fvdep.toml disagree ({disagreementText d})").toList,
    r.exit.code)

/-- C8 + C11: the text of a finished check = its report presented. -/
def render (c : Ctx) (t : String) (outs : List (FvdepCore.Manifest.Entry × ModOut)) :
    List String × List String × UInt32 := present (report c t outs)

/-! ### `--json` (J1 + J2) -/

/-- §6's lock state. -/
def lockWord : LockState → String
  | .current => "current"
  | .noEntry => "no_entry"
  | .outOfDate _ => "out_of_date"

/-- §6's verdict. -/
def verdictWord : Verdict → String
  | .proven => "proven"
  | .notProven => "not_proven"
  | .matched => "matched"
  | .mismatch => "mismatch"

/-- §6's evidence. -/
def evidenceWord (k : FvdepCore.Evidence.Kind) : String :=
  match k with
  | .proof => "proof"
  | .differential => "differential"

/-- §6's reason object of a verdict reason (D1 clipping on the detail). -/
def reasonJson (x : Reason) : FvdepCore.Json.Value :=
  .obj [("code", .str (codeWord x.code)), ("detail", .str (FvdepCore.Doc.clip x.detail))]

/-- §6's reason object of a failed policy clause. -/
def PolicyReason.toJson : PolicyReason → FvdepCore.Json.Value
  | .retracted r =>
    .obj [("code", .str "retracted"), ("detail", .str (FvdepCore.Doc.clip (retractedText r)))]
  | .proofRequired =>
    .obj [("code", .str "policy_proof_required"), ("detail", .str proofRequiredText)]

/-- §6's module object (keys ascending). -/
def ModReport.toJson (r : ModReport) : FvdepCore.Json.Value :=
  .obj
    [("evidence", .str (evidenceWord r.decl.kind)), ("impl", FvdepCore.Doc.optStr r.decl.impl),
      ("lock", FvdepCore.Doc.optStr (r.lock.map lockWord)),
      ("module", .str (toString r.decl.module)), ("policy_met", .bool r.policyMet),
      ("reasons", .arr (r.reasons.map reasonJson ++ r.policy.map PolicyReason.toJson)),
      ("receipt",
        match r.receipt with
        | some x => x.toJson
        | none => .null),
      ("retracted",
        match r.retracted with
        | some x =>
          .obj
            [("reason", .str x.reason),
              ("replacement", FvdepCore.Doc.optStr (x.replacement.map toString))]
        | none => .null),
      ("verdict", .str (verdictWord r.verdict)), ("version", .str (toString r.decl.version))]

/-- J2's default `result` (no module reached the report). -/
def emptyResult : List (String × FvdepCore.Json.Value) :=
  [("library", .null), ("modules", .arr []), ("wrote", .arr [])]

/-- J2: the report's envelope before its layout check — the first exit-2 cause as `error`, the
module objects, nothing written, the status snapshot's head (U11 S2), the trusted base with a
PROVEN block. -/
def envelopeOf (r : Report) : FvdepCore.Doc.Envelope :=
  { command := .check
    exit := r.exit
    error := r.errs.head?.map fun s => ⟨s.code, s.detail⟩
    result :=
      [("library", .null), ("modules", .arr (r.modules.map ModReport.toJson)), ("wrote", .arr [])]
    status := r.head.state
    trusted := if r.proven then trustedIds else [] }

/-- J1 + J2: a stop's envelope (no module reached the report; `pin` = the status commit it states:
none from every stop — a stop judges no module, also after U11 S1's read: contract S2). -/
def stopEnvelope (pin : Option Commit) (st : Stop) : FvdepCore.Doc.Envelope :=
  { command := .check
    exit := .failure
    error := some ⟨st.code, st.detail⟩
    result := emptyResult
    status := ⟨pin, none, none⟩
    trusted := [] }

/-- J2's layout check at the producer, over the envelope + `receipts` (each receipt it carries
within D3): a document outside schema 1's layout = fvdep's own fault — `internal`, exit 2, the
default result, the status snapshot's commit + a UTC fetch time kept (`keptState`, no fetch
error). Unreached in
every tested run: D1 + the manifest's + the index's caps bound its strings, the clock's answer is
refused outside D2's UTC (`clockStop`), the digests = SHA-256 hex. -/
def checked (e : FvdepCore.Doc.Envelope) (receipts : Bool) : FvdepCore.Doc.Envelope :=
  if e.wellFormed && receipts then e
  else
    { e with
      exit := .failure
      error := some ⟨.internal, "the --json document does not fit schema 1"⟩
      result := emptyResult
      status := keptState e.status
      trusted := [] }

/-- J2: every receipt of the report within D3 (`Receipt.wellFormed`). -/
def receiptsOk (r : Report) : Bool := r.modules.all fun m => m.receipt.all (·.wellFormed)

/-- J1 + J2: the report's envelope. -/
def envelope (r : Report) : FvdepCore.Doc.Envelope := checked (envelopeOf r) (receiptsOk r)

/-- J1: an envelope on stdout = its canonical J text (U3 J4) + LF. -/
def jsonLine (e : FvdepCore.Doc.Envelope) : ByteArray := (FvdepCore.Json.print e.toJson).push 0x0A

/-! ### The writes -/

/-- C2's stop (its line on stderr, exit 2); `--json` (J1): then its envelope, the last write (a
failed stderr write leaves no envelope: interface §2). -/
def stopped (json : Bool) (st : Stop) : Plan UInt32 :=
  if json then
    .step (.err (lines [st.line])) fun _ =>
      .step (.outBytes (jsonLine (stopEnvelope none st))) fun _ => .pure 2
  else FvdepCore.Index.Command.stop [st.line] 2

/-- O2 + J2: the clock's refusal after the loop keeps the loop's exit-2 causes `errs` (manifest
order): each one's line, then the clock's, on stderr, exit 2 (no receipt carries the time); `--json`
(J1): then the stop envelope of the earliest cause (J2), the last write. -/
def clockStopped (json : Bool) (errs : List Stop) : Plan UInt32 :=
  let ls := (errs ++ [clockStop]).map (·.line)
  if json then
    .step (.err (lines ls)) fun _ =>
      .step (.outBytes (jsonLine (stopEnvelope none (errs.headD clockStop)))) fun _ => .pure 2
  else FvdepCore.Index.Command.stop ls 2

/-- C8's writes: text — stdout, then stderr when it holds a line; `--json` (J1) — stderr when it
holds a line, then the envelope, the last write; a clock answer outside D2's UTC = `clockStopped`
over the loop's exit-2 causes (O2: no receipt carries it). -/
def finish (json : Bool) (c : Ctx) (t : String) (outs : List (FvdepCore.Manifest.Entry × ModOut)) :
    Plan UInt32 :=
  if !FvdepCore.Doc.isUtc t then clockStopped json (outs.filterMap fun x => errOf x.1 x.2)
  else
    let r := report c t outs
    let e := (present r).2.1
    if json then
      let last : Plan UInt32 :=
        .step (.outBytes (jsonLine (envelope r))) fun _ => .pure (envelope r).exit.code
      if e.isEmpty then last else .step (.err (lines e)) fun _ => last
    else .step (.out (lines (present r).1)) fun _ => FvdepCore.Index.Command.stop e (present r).2.2

/-- `fvdep check [<id>…] [--json]` (`h` = the digest function; IO: SHA-256 hex): the preflight's
stop, else each entry, the clock once, the report. -/
def plan (h : ByteArray → String) (lim : Limits) (a : Args) : Plan UInt32 :=
  (preflight lim a).bind fun
    | .error st => stopped a.json st
    | .ok c =>
      (loop h lim c 0 c.entries).bind fun outs =>
        ask .clock Workflow.Response.clock? (stopped a.json (internalStop "the clock"))
          (finish a.json c · outs)

/-- Human-facing usage text of `fvdep check`. -/
def usage : String :=
  "Usage: fvdep check [<id>...] [--json] [--project <dir>]\n\n" ++
    "Checks the modules of fvdep.toml against the library commit that it pins.\n" ++
    "Prints one verdict block for each module: PROVEN, or NOT PROVEN with the reason.\n" ++
    "With no <id>, checks every module of fvdep.toml.\n" ++
    "fvdep.toml and fvdep.lock do not change. fvdep's own cache can change.\n\n" ++
    "Options:\n" ++
    "  --json           Print the result as one JSON document (schema 1).\n" ++
    "  --project <dir>  Use the project in <dir> (before or after the command).\n" ++
    "  --help           Show this help.\n"

end FvdepCore.Workflow.Check

import FvdepCore.Admit.Plan
import FvdepCore.Oracle.Command
import FvdepCore.Trust
import FvdepCore.Workflow.Files

/-! `fvdep check [<id>…] [--json]` as a plan (contract `docs/contracts/U8-workflow.md` C1–C6, C8,
C11): the effects answer raw observations; the pure stages decide in C2's order — the project (Q1),
the manifest (Q3) + the requested ids (C1), the lock (Q4), W1's cache check, the pinned snapshot +
its toolchain + `index.json` (Q5), the consumer's Lake pin (Q6), one capture of every requested
proof module's files + T1 (+ K4) + the library's rows (none for a request without one) — then each
requested entry in manifest order (C3 → C4's barrier → C5's resolution + key → C6's phases +
judge), the clock once, and the report (C8: the blocks on stdout, the infrastructure lines + the
disagreement on stderr; C11's exit). Every message = one line through interface §1's line rule. -/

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

/-! ## The preflight (C2 through the rows) -/

/-- What the entries need: the project, its manifest + lock, the pinned snapshot + its index, the
requested entries (manifest order), the capture, T1's fingerprint, the library's rows. -/
structure Ctx where
  dir : String
  mf : FvdepCore.Manifest.ManifestFile
  lock : Option Lock
  snap : Snap
  index : IndexFile
  entries : List FvdepCore.Manifest.Entry
  files : List (String × ByteArray) := []
  fp : String := ""
  rows : List FvdepCore.Profile.LibModule := []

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

/-- C2: the one capture + T1 + the rows — none for a request without a proof entry. -/
def captureStage (c : Ctx) : P :=
  if c.entries.any isProof then
    ask (.capture c.dir (captureMods c.entries)) Workflow.Response.capture?
      (pstop (internalStop "the capture")) (onCapture c)
  else .pure (.ok c)

/-- Q6: the consumer's Lake pin (its line on stderr, before the first block), then the capture. -/
def onLake (c : Ctx) : FvdepCore.Response → P
  | .file o =>
    match lakeLine (toString c.mf.library) o with
    | some l => .step (.err (lines [l])) fun _ => captureStage c
    | none => captureStage c
  | _ => pstop (internalStop "the Lake manifest read")

/-- C2 after Q4: the project, its manifest + lock, the requested entries. -/
structure Got where
  dir : String
  mf : FvdepCore.Manifest.ManifestFile
  lock : Option Lock
  entries : List FvdepCore.Manifest.Entry

/-- Q5 after the snapshot: the toolchain + `index.json`, then Q6. -/
def served (g : Got) (s : Snap) : P :=
  match libraryOf s with
  | .error st => pstop st
  | .ok i =>
    .step (.file g.dir "lake-manifest.json" lockBytes)
      (onLake
        { dir := g.dir
          mf := g.mf
          lock := g.lock
          snap := s
          index := i
          entries := g.entries })

/-- Q5: the pinned snapshot (never the head; L's failure = its line), its notice first on stderr. -/
def onSnapshot (g : Got) : FvdepCore.Response → P
  | .snapshot (.ok s) =>
    match s.notice with
    | some n => .step (.err (lines [n])) fun _ => served g s
    | none => served g s
  | .snapshot (.error r) => pstop ⟨.fetchFailed, r, r⟩
  | _ => pstop (internalStop "the library snapshot")

/-- W1 (U7 B10's check): fvdep's cache inside the project directory or holding it → `io`, before
the first cache write; then Q5. -/
def onDest (lim : Limits) (g : Got) : Except String FvdepCore.Admit.Dest → P
  | .ok d =>
    match FvdepCore.Admit.Plan.overlap d with
    | some x => pstop (.infra .io s!"the cache directory {x} overlaps the project {d.library}")
    | none => .step (.snapshot (some (toString g.mf.library)) lim.library) (onSnapshot g)
  | .error why => pstop (.infra .io why)

/-- Q4: the lock (absent = none), then W1. -/
def onLock (lim : Limits) (mf : FvdepCore.Manifest.ManifestFile) (dir : String)
    (es : List FvdepCore.Manifest.Entry) : FvdepCore.Response → P
  | .file o =>
    match lockOf dir o with
    | .error st => pstop st
    | .ok lock =>
      ask (.dest dir) Workflow.Response.dest? (pstop (internalStop "the destinations"))
        (onDest lim ⟨dir, mf, lock, es⟩)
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
def onParse (lim : Limits) (a : Args) (dir : String) : FvdepCore.Response → P
  | .parse r =>
    match manifestOf dir r with
    | .error st => pstop st
    | .ok mf =>
      match requested mf a.ids with
      | .error st => pstop st
      | .ok es => .step (.file dir "fvdep.lock" lockBytes) (onLock lim mf dir es)
  | _ => pstop (internalStop "the manifest parse")

/-- Q3: the manifest's text (Q2's read), then Lake's parse. -/
def onManifest (lim : Limits) (a : Args) (dir : String) : FvdepCore.Response → P
  | .file o =>
    match manifestText dir o with
    | .error st => pstop st
    | .ok text => .step (.parse text) (onParse lim a dir)
  | _ => pstop (internalStop "the manifest read")

/-- Q1: the project, then its manifest. -/
def onProject (lim : Limits) (a : Args) : FvdepCore.Response → P
  | .project seen =>
    match projectDir (selectProject seen) with
    | .error st => pstop st
    | .ok dir =>
      .step (.file dir "fvdep.toml" (FvdepCore.Manifest.maxBytes + 1)) (onManifest lim a dir)
  | _ => pstop (internalStop "the project observation")

/-- C2 through the rows: its first stop, or what the entries need. -/
def preflight (lim : Limits) (a : Args) : P := .step (.project a.project) (onProject lim a)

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

/-- C4: U6's refusal as U2's reason (I1's import rule = `import_not_allowed`, I2's module name =
`reserved_module`, any other rule = `profile_construct`): `implementation uses <cause>
(<file>:<line>)`. -/
def refusedReason (impl : List (String × ByteArray)) (f : FvdepCore.Profile.Refusal) : Reason :=
  let code :=
    match f.rule, f.detail with
    | "header", "import" :: _ => Code.importNotAllowed
    | "header", "name" :: _ => .reservedModule
    | _, _ => .profileConstruct
  let frag :=
    match impl.lookup f.module with
    | some b => fragment b f.line f.column
    | none => "?"
  ⟨code, s!"implementation uses {frag} ({FvdepCore.Profile.modulePath f.module}:{f.line})"⟩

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
          stages FvdepCore.Judge.v1 Lean.githash Lean.versionString j.jr d1 d2 (.ok e1) (.ok e2)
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

/-- C5 after E3: the shape against the entry's ABI shape (`abi` over none = `schema`; `fn` over one
= the native equality), the trusted-root naming check, the challenge key (S0's template digest),
then C6's phases. -/
def resolved (h : ByteArray → String) (c : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry)
    (s specClosure implD proofD : String) (impl proof : List (String × ByteArray)) (spec : Name)
    (abi : Option (Name × Name)) : E :=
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
          let jr : FvdepCore.Judge.Request :=
            { impl := implN
              spec
              proof := proofN
              abi := used.map (·.2) }
          let tpl : Template :=
            { shape
              impl := implC
              spec := toString spec
              proof := proofC
              abi := used.map fun x => toString x.2 }
          let key : ChallengeKey :=
            { request :=
                { decl := e.decl
                  specClosure
                  implSources := some implD
                  proofSources := some proofD
                  adapter := none }
              library := c.mf.library
              profile := FvdepCore.Judge.v1.evidence
              statement := statementDigest h tpl }
          let req : Workflow.PhaseReq :=
            { tree := c.snap.tree
              impl
              proof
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
    (impl proof : List (String × ByteArray)) (mods : List Name) : Except Cause ByteArray → E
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
      | .ok spec, .ok abi => resolved h c i e s specClosure implD proofD impl proof spec abi
      | .error w, _ => .pure (.stop (whyStop c s w))
      | _, .error w => .pure (.stop (whyStop c s w))
  | .error k => .pure (causeOut s k)

/-- C5 after the barrier accepted: the fills of the entry closure + one view, then E3's export of
`M.entry`. -/
def afterBarrier (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (s specClosure implD proofD : String)
    (impl proof : List (String × ByteArray)) (mods : List Name) : E :=
  let M := FvdepCore.Oracle.Command.dotted (entryModule e.decl.module e.decl.version)
  ask (.view i c.snap.tree [M]) Workflow.Response.view? (.pure (internalOut "the library view")) fun
    | .ok view =>
      ask (.leanexport i view [M] [M ++ ".entry"]) Workflow.Response.leanexport?
        (.pure (internalOut "the registry export"))
        (onEntryExport h lim c i e s specClosure implD proofD impl proof mods)
    | .error k => .pure (causeOut s k)

/-- C4: P5b's intake + U6 B3 over the disposition — accepted → C5; refused → NOT PROVEN (no later
effect for this module); infrastructure → the module's. -/
def onBarrier (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (s specClosure implD proofD : String)
    (impl proof : List (String × ByteArray)) (mods : List Name) (req : FvdepCore.Profile.Request)
    (rd : String) : Except (Infra × String) ByteArray → E
  | .ok b =>
    match FvdepCore.Profile.verdictOf req rd b with
    | .accepted _ => afterBarrier h lim c i e s specClosure implD proofD impl proof mods
    | .refused _ f => .pure (.refused (refusedReason impl f) [refusalCause f])
    | .infra k d => .pure (.stop (.infra (publicOf k) s!"{s}: {d}"))
  | .error (k, d) => .pure (.stop (.infra (publicOf k) s!"{s}: {d}"))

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
    if c.index.removed.any fun r => r.id == m && r.version == v then
      .pure (.stop (.infra .schema s!"{s} was removed from library commit {c.mf.library}"))
    else .pure (.stop (.infra .schema s!"{s} is no operation of library commit {c.mf.library}"))
  | some o =>
    let M := entryModule m v
    ask (.closure i c.snap.tree [FvdepCore.Oracle.Command.dotted M]) Workflow.Response.closure?
      (.pure (internalOut "the library discovery")) fun
      | .error why => .pure (.stop (.infra .io s!"{s}: the library: {why}"))
      | .ok srcs =>
        match FvdepCore.Oracle.coherence h (textOfBytes c.snap.toolchain) c.index o M srcs with
        | some why =>
          .pure
            (.stop (.infra .schema s!"{s} is inconsistent in library commit {c.mf.library}: {why}"))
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
                  (FvdepCore.Phase.sourceFiles proof))
            let req :=
              FvdepCore.Profile.requestOf .consumer c.rows lim.profile
                (impl.map fun y => (y.1, h y.2)) c.fp
            let rb := FvdepCore.Json.print req.toJson
            ask (.barrier i rb impl) Workflow.Response.barrier?
              (.pure (internalOut "the profile check"))
              (onBarrier h lim c i e s specClosure implD proofD impl proof
                (FvdepCore.Index.Rules.closure F M) req (h rb))
          | _, _ => .pure (.stop (.infra .io s!"{s}: a module the capture lacks"))

/-- C2's per-entry dispatch by kind: proof = C3–C6; differential = U8-E's (until then an explicit
infrastructure stop: never skipped, never MATCHED). -/
def entryOut (h : ByteArray → String) (lim : Limits) (c : Ctx) (i : Nat)
    (e : FvdepCore.Manifest.Entry) : E :=
  if isProof e then entryProof h lim c i e
  else
    .pure
      (.stop
        (.infra .internal s!"{subjectOf e}: differential checks are not available in this fvdep"))

/-- Each requested entry in manifest order (`i` = its run namespace); an infrastructure outcome
ends no loop (C6: the other modules continue). -/
def loop (h : ByteArray → String) (lim : Limits) (c : Ctx) :
    Nat → List FvdepCore.Manifest.Entry → Plan (List (FvdepCore.Manifest.Entry × ModOut))
  | _, [] => .pure []
  | i, e :: es =>
    (entryOut h lim c i e).bind fun o =>
      (loop h lim c (i + 1) es).bind fun rest => .pure ((e, o) :: rest)

/-! ## The report (C8, C11) -/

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

/-- P8's status snapshot = the pinned snapshot's notices (U11 adds the fetched one). -/
def statusOf (i : IndexFile) : Snapshot :=
  ⟨i.notices.map fun n => ⟨n.id, n.version, n.reason, n.replacement⟩⟩

/-- U2 P3: a judged module's fresh receipt (PROVEN with its exports; MATCHED = U8-E), checked at
`t`. -/
def freshOf (c : Ctx) (t : String) : ModOut → Option Receipt
  | .judged key r _ ex =>
    receiptOf ⟨key.request, c.mf.library, FvdepCore.Judge.v1.id, c.mf.policy, t⟩ r ex
  | _ => none

/-- C8's lock line: a present lock + a fresh receipt → P9's `lockState`. -/
def lockLine (lk : Lock) (m : ModuleId) (fresh : Receipt) : String :=
  match lockState (entriesFor lk m).head? fresh with
  | .current => "  fvdep.lock: current"
  | .noEntry => "  fvdep.lock: no entry"
  | .outOfDate cs =>
    s!"  fvdep.lock: out of date ({", ".intercalate (cs.map changeText)}); run \"fvdep lock\""

/-- C8: P8's line for a retracted module. -/
def retractedLine (r : Retraction) : String :=
  match r.replacement with
  | some v => s!"  not delivered: retracted ({r.reason}); replacement {v}"
  | none => s!"  not delivered: retracted ({r.reason}); no replacement"

/-- C8: a module's stdout block (§4): line 1 by verdict, then its detail lines — a stop = no block;
an infrastructure result = its NOT PROVEN block when it holds negatives. -/
def blockLines (c : Ctx) (t : String) (e : FvdepCore.Manifest.Entry) (o : ModOut) : List String :=
  let s := subjectOf e
  let ret := retraction (statusOf c.index) e.decl.module e.decl.version
  let details (ds : List String) := ds.map ("  detail: " ++ ·)
  let lockL :=
    match c.lock, freshOf c t o with
    | some lk, some f => [lockLine lk e.decl.module f]
    | _, _ => []
  match o with
  | .stop _ => []
  | .refused r ds => s!"NOT PROVEN {s}: {r.detail}" :: details ds
  | .judged _ (.verdict .proven _) _ _ =>
    s!"PROVEN {s} {e.decl.impl.getD ""}" :: (ret.map retractedLine).toList ++ lockL
  | .judged _ (.verdict _ rs) ds _ =>
    s!"NOT PROVEN {s}: {(rs.head?.map (·.detail)).getD ""}" :: details ds
  | .judged _ (.infra _ ns) ds _ =>
    match ns.head? with
    | some n => s!"NOT PROVEN {s}: {n.detail}" :: details ds
    | none => []

/-- C8: a module's stderr line (an exit-2 module: its stop or its infrastructure cause). -/
def errLines (e : FvdepCore.Manifest.Entry) : ModOut → List String
  | .stop s => [s.line]
  | .judged _ (.infra k _) _ _ => [s!"infra {codeWord k.code}: {subjectOf e}: {k.detail}"]
  | _ => []

/-- The trusted base's ids (`fvdep trust` prints each with its reason). -/
def trustedIds : List String := FvdepCore.Trust.residues.map (·.1)

/-- C8 + C11: stdout = each block in manifest order, then `Trusted base: …` (any PROVEN) + the
status line; stderr = each exit-2 module's line, then the document-level disagreement (a present
lock); the exit = U2's `checkExit` over the fresh results alone. -/
def render (c : Ctx) (t : String) (outs : List (FvdepCore.Manifest.Entry × ModOut)) :
    List String × List String × UInt32 :=
  let proven := outs.any fun x => x.2 matches .judged _ (.verdict .proven _) _ _
  let agreeL :=
    match c.lock with
    | some lk =>
      match (agreement c.mf.manifest lk).head? with
      | some d => [s!"fvdep.lock and fvdep.toml disagree ({disagreementText d})"]
      | none => []
    | none => []
  (outs.flatMap (fun x => blockLines c t x.1 x.2) ++
      (if proven then [s!"Trusted base: {", ".intercalate trustedIds}"] else []) ++
      [s!"Status as of library commit {c.mf.library} (never fetched)"],
    outs.flatMap (fun x => errLines x.1 x.2) ++ agreeL,
    (checkExit c.mf.policy
        (outs.map fun x =>
          (resultOf x.2, retraction (statusOf c.index) x.1.decl.module x.1.decl.version))).code)

/-- C8's writes: stdout, then stderr (when it holds a line), then the exit. -/
def finish (c : Ctx) (t : String) (outs : List (FvdepCore.Manifest.Entry × ModOut)) : Plan UInt32 :=
  let (o, e, code) := render c t outs
  .step (.out (lines o)) fun _ => FvdepCore.Index.Command.stop e code

/-- `fvdep check [<id>…]` (`h` = the digest function; IO: SHA-256 hex): the preflight's stop (its
line, exit 2), else each entry, the clock once, the report. `--json` = U8-B4. -/
def plan (h : ByteArray → String) (lim : Limits) (a : Args) : Plan UInt32 :=
  (preflight lim a).bind fun
    | .error st => FvdepCore.Index.Command.stop [st.line] 2
    | .ok c =>
      (loop h lim c 0 c.entries).bind fun outs =>
        ask .clock Workflow.Response.clock? (FvdepCore.Index.Command.stop [internal "the clock"] 2)
          (finish c · outs)

/-- Human-facing usage text of `fvdep check` (`--json` = U8-B4). -/
def usage : String :=
  "Usage: fvdep check [<id>...] [--project <dir>]\n\n" ++
    "Checks the modules of fvdep.toml against the library commit that it pins.\n" ++
    "Prints one verdict block for each module: PROVEN, or NOT PROVEN with the reason.\n" ++
    "With no <id>, checks every module of fvdep.toml.\n" ++
    "fvdep.toml and fvdep.lock do not change. fvdep's own cache can change.\n\n" ++
    "Options:\n" ++
    "  --project <dir>  Use the project in <dir> (before or after the command).\n" ++
    "  --help           Show this help.\n"

end FvdepCore.Workflow.Check

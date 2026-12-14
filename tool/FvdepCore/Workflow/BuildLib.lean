import FvdepCore.CLib.Native
import FvdepCore.CLib.Recipe
import FvdepCore.Workflow.Status

/-! `fvdep build-lib <id> [--out <dir>] [--project <dir>]` as a plan (contract
`docs/contracts/U9-clib.md` B, D, R, Q, C, O, H, E): the effects answer raw observations; the pure
stages decide in B2's order — the project (Q1), the manifest (Q3) + the id's membership, D1 (the
entry), the lock (Q4), W1's cache + O1's `--out`, the pin's snapshot (Q5) + the Lake pin (Q6), D2
(`status`'s judgment of the module alone: the absent lock, the agreement, the receipt's profile, one
capture, C3's inputs, U2 P6), P1 (T1's fingerprint), P2 (the native pins, the closed view), U6's
barrier, C5 (the view, E3's registry entry), R (phase 1, its e1 against the receipt), Q4's result
class, R3 (each `.c` against its record), Q (the binding), C (the step + C3's verdict), the clock, H
(the header + the record), O2 (the output directory, its lock, the old record removed, the payload,
the record), O5's lines. Every eligibility check precedes O2's first effect (O2's own checks follow
its `mkdir`); `fvdep.toml`, `fvdep.lock` + the project's sources are never written. Every text
message = one line through interface §1's line rule. -/

namespace FvdepCore.Workflow.BuildLib

open Lean FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow.Check
open FvdepCore.CLib
open FvdepCore.Index.Rules (entryModule)
open FvdepCore.Project (selectProject)
open FvdepCore.Index.Command (lines)
open FvdepCore.Oracle (Cause)

/-- B1: a parsed `build-lib` line — the module id, `--out <dir>` (`none` = `fvdep-build` in the
project directory); `project` = `--project`'s directory (U11 P1; `none` = the nearest
`fvdep.toml`). -/
structure Args where
  id : ModuleId
  out : Option String := none
  project : Option String := none
  deriving DecidableEq, Repr

/-- E: a stop — its line (+ the `  detail:` lines) on stderr, exit 2. -/
def halt (st : Stop) (details : List String := []) : Plan UInt32 :=
  FvdepCore.Index.Command.stop (st.line :: details) 2

/-- E: exit 1 — the `NOT BUILT` line (+ its `  detail:` lines) on stdout, `--out` untouched. -/
def notBuilt (s reason : String) (details : List String := []) : Plan UInt32 :=
  .step (.out (lines (s!"NOT BUILT {s}: {reason}" :: details.map ("  detail: " ++ ·)))) fun _ =>
    .pure 1

/-- D1: the manifest entry's refusal (`none` = a proof entry of shape `abi`). -/
def entryRefusal (e : FvdepCore.Manifest.Entry) : Option String :=
  let gives (g : String) : Option String :=
    some s!"build-lib builds a proof module of shape abi; fvdep.toml gives {e.decl.module} {g}"
  match e.decl.kind, e.decl.shape with
  | .proof, some .abi => none
  | .proof, some .fn => gives "shape fn"
  | .proof, none => gives "no shape"
  | .differential, _ => gives "test evidence"

/-- D2: a status reason as the `NOT BUILT` reason (§3's text). -/
def notDelivered (r : StatusReason) : String :=
  s!"not delivered ({FvdepCore.Workflow.Status.reasonText r})"

/-- O1: `--out` against the cache root (resolved forms, component-wise), then `--out`'s own
kind; the given forms named (`out` = the plan's spelling). -/
def outStop (out : String) (o : Workflow.OutObs) : Option Stop :=
  if
      FvdepCore.Admit.Plan.inside o.outPath o.cachePath ||
        FvdepCore.Admit.Plan.inside o.cachePath o.outPath then
    some (.infra .io s!"the output directory {out} overlaps the cache directory {o.cache}")
  else
    match o.kind with
    | .link => some (.infra .io s!"the output directory {out} is a link (never followed)")
    | .other => some (.infra .io s!"the output directory {out} is not a directory")
    | .absent | .directory => none

/-- O1: a fault examining `--out` (`why` = its raw reason), `--out` named by the plan's spelling. -/
def examineLine (out why : String) : String :=
  s!"the output directory {out} could not be examined: {why}"

/-- O2's line while another `build-lib` holds `--out`'s lock. -/
def busyLine (out : String) : String :=
  s!"Another fvdep build-lib is writing {out}. Wait for it to finish, then run the command again."

/-- R3: each `.c` file's bytes = its record (size + SHA-256) + its path a module's (`A/B.c`) →
(the module's components, its bytes); else the first mismatch (`internal`). -/
def lineage (h : ByteArray → String) (fs : List Workflow.CFile) :
    Except String (List (List String × ByteArray)) :=
  fs.mapM fun f =>
    if f.bytes.size == f.record.size && h f.bytes == f.record.sha256 then
      match cModule f.record.path with
      | some cs => .ok (cs, f.bytes)
      | none => .error s!"the C file {f.record.path} is no module's"
    else .error s!"the C file {f.record.path} differs from its record"

/-- H2: an ABI shape constant's last component (`encoder`, `decoder`). -/
def shapeWord (abi : Name) :
    String := match abi with
  | .str _ s => s
  | _ => toString abi

/-- What the stages after D2 carry: the context, `--out` as given (O1: `--out`, else
`<project>/fvdep-build`), the entry, its delivered receipt (+ its phase-1 export digest), D2's
discovery + implementation projection. -/
structure Job where
  c : Ctx
  out : String
  e : FvdepCore.Manifest.Entry
  receipt : Receipt
  d1 : Digest
  srcs : List FvdepCore.Oracle.Src
  impl : List (String × ByteArray)

/-! ## O: the writes (after the eligibility checks) -/

/-- O2 (2) + (3): `name` in the guarded `out` (U3 F2), then `k`; a failure = `io` naming it. -/
def put (out name : String) (b : ByteArray) (k : Plan UInt32) : Plan UInt32 :=
  ask (.outPut out name b) Workflow.Response.written? (halt (internalStop "the output write")) fun
    | .error why => halt (.infra .io s!"{out}/{name} could not be written: {why}")
    | .ok () => k

/-- O5: the lines after the record's replace, exit 0. -/
def built (j : Job) (shape root : String) : Plan UInt32 :=
  .step
    (.out
      (lines
        [s!"Built {j.out}/{libraryFile j.e.decl.module} for {subjectOf j.e} ({shape})",
          s!"Trusted base: {", ".intercalate FvdepCore.Workflow.Status.trustedIds}",
          s!"C-ABI delivery also trusts: c-shim ({shimId}), c-build, your binding glue",
          s!"Loading needs the Lean runtime {root}/lib/lean/libleanshared.so beside the library " ++
            "or on the loader path",
          "Supported hosts: the normal loader only (no dlmopen, no replaced helper or runtime), " ++
            "exactly that runtime file, and no Lean code in the process except fvdep C libraries",
          j.c.head.line]))
    fun _ => .pure 0

/-- O2: `--out` created when absent, its lock held (another holder = `busy`), the old record
removed + the directory synced, then the header, the module library, the helper + the record (each
U3 F2's replace), then O5. -/
def publish (j : Job) (shape root : String) (header lib helper record : ByteArray) : Plan UInt32 :=
  let out := j.out
  ask (.outMake out) Workflow.Response.written? (halt (internalStop "the output directory")) fun
    | .error why => halt (.infra .io s!"the output directory {out} could not be created: {why}")
    | .ok () =>
      ask (.outGuard out) Workflow.Response.guard? (halt (internalStop "the output lock")) fun
        | .busy => halt (.plain .busy (busyLine out))
        | .nonregular k => halt (.infra .io (irregular s!"{out}/{lockFile}" k))
        | .fault r => halt (.infra .io r)
        | .held =>
          ask (.outRemove out) Workflow.Response.written?
            (halt (internalStop "the old record's removal")) fun
            | .error why => halt (.infra .io s!"{out}/{recordFile} could not be removed: {why}")
            | .ok () =>
              put out (headerFile j.e.decl.module) header <|
                put out (libraryFile j.e.decl.module) lib <|
                put out helperFile helper <| put out recordFile record <| built j shape root

/-- The clock, then H1's header + H2's record over the built bytes (every digest + the record's
bytes before O2's first write). -/
def stamp (h : ByteArray → String) (j : Job) (abi : Name) (root : String) (lib helper : ByteArray) :
    Plan UInt32 :=
  ask .clock Workflow.Response.clock? (halt (internalStop "the clock")) fun t =>
    if !FvdepCore.Doc.isUtc t then halt clockStop
    else
      let shape := shapeWord abi
      let header := (headerText j.e.decl.module (toString j.e.decl.version) shape).toUTF8
      let r : FvdepCore.CLib.Record :=
        { built := t
          header := h header
          library := h lib
          module := toString j.e.decl.module
          receipt := h (FvdepCore.Json.print j.receipt.toJson)
          shape
          verificationProfile := j.receipt.common.profile
          version := toString j.e.decl.version }
      publish j shape root header lib helper (encodeRecord r)

/-! ## C: the C step -/

/-- C1 + C3: the step over the closed view → C3's verdict over P5's observation + the framed paths
(exactly the helper + the module library = built; a compile or link failure = `internal` + its
first diagnostic line; another frame = `internal`; a step fault = U5's class), then the clock. -/
def cStep (h : ByteArray → String) (j : Job) (abi : Name) (root view : String)
    (files : List (String × ByteArray)) (cmds : List (List String)) : Plan UInt32 :=
  let lib := libraryFile j.e.decl.module
  ask (.cbuild 0 view files cmds) Workflow.Response.cbuild? (halt (internalStop "the C build")) fun
    | .error k => halt (.infra (stepCode k.code) s!"the C build step: {k.detail}")
    | .ok cb =>
      match Recipe.verdict [helperFile, lib] (cb.framed.map (·.1)) cb.result with
      | some (.failed d) =>
        halt (.infra .internal "the C build step failed")
          ["  detail: " ++ FvdepCore.Profile.cutDetail d]
      | some (.internal d) => halt (.infra .internal d)
      | some (.infra code d) => halt (.infra (stepCode code) s!"the C build step: {d}")
      | some (.toolchain d) => halt (.infra .toolchain d)
      | none =>
        match cb.framed.lookup helperFile, cb.framed.lookup lib with
        | some helper, some l => stamp h j abi root l helper
        | _, _ => halt (internalStop "the C build's frame")

/-! ## R: phase 1, its export against the receipt, the frozen C -/

/-- R2 + Q4 + R3 + Q after phase 1: e1 = the receipt's (`the implementation changed`), the ABI
shape's result class, each `.c` against its record, the binding over the implementation's `.c`,
then C's commands over the closure (the implementation's `.c` + the view's library entries'). -/
def afterPhase1 (h : ByteArray → String) (j : Job) (implC : String) (abi : Name)
    (root view : String) : Except Cause Workflow.Phase1Out → Plan UInt32
  | .error k => halt (.infra (publicOf k.code) s!"{subjectOf j.e}: {k.detail}")
  | .ok out =>
    let s := subjectOf j.e
    match out.obs with
    | .phase1 (.ok d1) =>
      if d1 != j.d1 then notBuilt s "the implementation changed"
      else
        match resultClass abi with
        | none => notBuilt s s!"build-lib has no C binding for the shape {abi}"
        | some cls =>
          match lineage h out.impl, lineage h out.library with
          | .error w, _ | _, .error w => halt (.infra .internal w)
          | .ok implFs, .ok libFs =>
            let name (cs : List String) : Name := cs.foldl Name.str .anonymous
            match qualify (FvdepCore.Oracle.nameOf implC) (implFs.map fun f => (name f.1, f.2)) with
            | .error w =>
              halt
                (.infra .internal
                  s!"the compiled implementation {implC} has no form fvdep can bind: {w}")
            | .ok b =>
              let files := (implFs ++ libFs).map fun f => (".".intercalate f.1, f.2)
              cStep h j abi root view files
                (Recipe.commands (files.map (·.1)) j.e.decl.module b cls shimId)
    | .phase1 (.failed r) => notBuilt s r [FvdepCore.Profile.cutDetail r]
    | .infra code d => halt (.infra (publicOf code) s!"{s}: {d}")
    | _ => halt (internalStop "the phase-1 observation")

/-! ## C5: the afterResolve entry → phase 1's request -/

/-- C5 after E3: the ABI shape (none = `schema`), the trusted-root naming check, then R1's phase 1
(J3's phase-1 roots; no phase 2, no judge). -/
def afterResolve (h : ByteArray → String) (j : Job) (root view : String) (spec : Name)
    (abi : Option (Name × Name)) : Plan UInt32 :=
  let s := subjectOf j.e
  match j.e.decl.impl, j.e.decl.proof, abi with
  | some implC, some proofC, some (abiM, abiC) =>
    let implN := FvdepCore.Oracle.nameOf implC
    let proofN := FvdepCore.Oracle.nameOf proofC
    let trusted := trustedNames spec (some abiC)
    let named (cn role : String) : Plan UInt32 :=
      halt
        (.infra .schema
          s!"fvdep.toml's {j.e.decl.module} names the trusted constant {cn} as its {role}")
    if implN ∈ trusted then named implC "impl"
    else
      if proofN ∈ trusted then named proofC "proof"
      else
        let jr : FvdepCore.Judge.Request :=
          { impl := implN
            spec
            proof := proofN
            abi := some abiC }
        let req : Workflow.PhaseReq :=
          { tree := j.c.snap.tree
            impl := j.impl
            proof := []
            specModule :=
              FvdepCore.Oracle.Command.dotted
                (FvdepCore.Ids.leanModule j.e.decl.module j.e.decl.version)
            spec := toString spec
            abi := some (FvdepCore.Oracle.Command.dotted abiM, toString abiC)
            roots1 := (FvdepCore.Judge.exportRoots1 jr).map toString
            roots2 := []
            trusted := (FvdepCore.Judge.trustedRoots jr).map toString }
        ask (.phase1 0 req) Workflow.Response.phase1? (halt (internalStop "phase 1"))
          (afterPhase1 h j implC abiC root view)
  | _, _, none => halt (.infra .schema s!"{s} declares no ABI shape")
  | _, _, _ => halt (internalStop "the manifest entry")

/-- C5: the fills of the entry closure + one view, E3's export of `M.entry`, the spec + the ABI
shape (U5b E3 under the decode budget), then `afterResolve`. -/
def resolve (h : ByteArray → String) (lim : Limits) (j : Job) (root view : String) : Plan UInt32 :=
  let s := subjectOf j.e
  let M := entryModule j.e.decl.module j.e.decl.version
  let Md := FvdepCore.Oracle.Command.dotted M
  ask (.view 0 j.c.snap.tree [Md]) Workflow.Response.view? (halt (internalStop "the library view"))
    fun
    | .error k => halt (.infra (publicOf k.code) s!"{s}: {k.detail}")
    | .ok lv =>
      ask (.leanexport 0 lv [Md] [Md ++ ".entry"]) Workflow.Response.leanexport?
        (halt (internalStop "the registry export")) fun
        | .error k => halt (.infra (publicOf k.code) s!"{s}: {k.detail}")
        | .ok b =>
          match Export.read Lean.githash Lean.versionString b with
          | .error r =>
            halt
              (.infra .io s!"{s}: the registry export is unreadable at line {r.line}: {r.reason}")
          | .ok ds =>
            let mods := FvdepCore.Index.Rules.closure (FvdepCore.Oracle.factsOf j.srcs) M
            match
              FvdepCore.Oracle.entrySpec lim.decodeNodes j.e.decl.module j.e.decl.version mods ds,
              FvdepCore.Oracle.entryAbi lim.decodeNodes j.e.decl.module j.e.decl.version mods
                ds with
            | .ok spec, .ok abi => afterResolve h j root view spec abi
            | .error w, _ => halt (whyStop j.c s w)
            | _, .error w => halt (whyStop j.c s w)

/-! ## P1, P2 + the barrier -/

/-- U6's barrier over the implementation's frozen files (P5a's request over the pinned library's
rows): accepted → C5; refused → `NOT BUILT` with `check`'s reason + cause; infrastructure = its
line. -/
def barrier (h : ByteArray → String) (lim : Limits) (j : Job) (fp root view : String) :
    Plan UInt32 :=
  let s := subjectOf j.e
  ask (.rows j.c.snap.tree) Workflow.Response.rows? (halt (internalStop "the library rows")) fun
    | .error why => halt (.infra .io why)
    | .ok rows =>
      let req :=
        FvdepCore.Profile.requestOf .consumer rows lim.profile (j.impl.map fun y => (y.1, h y.2)) fp
      let rb := FvdepCore.Json.print req.toJson
      ask (.barrier 0 rb j.impl) Workflow.Response.barrier?
        (halt (internalStop "the profile check")) fun
        | .ok b =>
          match FvdepCore.Profile.verdictOf req (h rb) b with
          | .accepted _ => resolve h lim j root view
          | .refused _ f => notBuilt s (refusedReason j.impl f).detail [refusalCause f]
          | .infra k d => halt (.infra (publicOf k) s!"{s}: {d}")
        | .error (k, d) => halt (.infra (publicOf k) s!"{s}: {d}")

/-- P1 (T1's fingerprint = `verification`'s) → P2 (each native pin observed afresh = its digest,
then the closed view) → the barrier. -/
def pins (h : ByteArray → String) (lim : Limits) (j : Job) : Plan UInt32 :=
  ask (.tools false) Workflow.Response.tools? (halt (internalStop "the tools")) fun
    | .error k => halt (.infra (publicOf k.code) k.detail)
    | .ok fp =>
      match fingerprintStop FvdepCore.Judge.verification fp with
      | some why => halt (.infra .toolchain why)
      | none =>
        ask .natives Workflow.Response.natives? (halt (internalStop "the native pins")) fun
          | .error k => halt (.infra (publicOf k.code) k.detail)
          | .ok (root, obs) =>
            match nativeStop Native.manifest obs with
            | some p => halt (.infra .toolchain s!"{p} differs from the pinned toolchain file")
            | none =>
              ask .sysview Workflow.Response.sysview? (halt (internalStop "the closed view")) fun
                | .view v => barrier h lim j fp root v
                | .toolchain d => halt (.infra .toolchain d)
                | .fault k => halt (.infra (publicOf k.code) k.detail)

/-! ## D2 -/

/-- D2: `status`'s judgment of the module alone — no lock (`no lock entry`), P5's disagreement, an
older receipt (no source read), then the capture of its sources (once, all-or-nothing) + C3's inputs
(`entryWith`: with `proof_for`, the pinned feed's read + the transport discovery, U11 T3 + T4,
then one entry discovery) + U2 P6's reason; delivered → P1. -/
def delivery (h : ByteArray → String) (lim : Limits) (c : Ctx) (out : String)
    (e : FvdepCore.Manifest.Entry) : Plan UInt32 :=
  let s := subjectOf e
  match c.lock with
  | none => notBuilt s (notDelivered .noEntry)
  | some lk =>
    match agreement c.mf.manifest lk with
    | [] =>
      if !FvdepCore.Workflow.Status.needs lk e then notBuilt s (notDelivered .olderProfile)
      else
        ask (.capture c.dir (captureMods [e])) Workflow.Response.capture?
          (halt (internalStop "the capture")) fun
          | .error d => halt (.infra .io d)
          | .ok files =>
            FvdepCore.Workflow.Status.entryWith h c files 0 e (halt ·) fun x srcs impl =>
              match statusReason c.mf.manifest lk c.status x with
              | some r => notBuilt s (notDelivered r)
              | none =>
                match (entriesFor lk e.decl.module).head? with
                | some (.proof cm d1 d2) => pins h lim ⟨c, out, e, .proof cm d1 d2, d1, srcs, impl⟩
                | _ => halt (internalStop "the delivered receipt")
    | ds => notBuilt s (notDelivered (.disagree ds))

/-! ## The preflight (Q1 → Q6, D1, W1 + O1) -/

/-- Q5 + Q6 after O1: the pin's snapshot (its notice first), the toolchain + `index.json`, the
Lake pin's line, then D2. -/
def snapStage (h : ByteArray → String) (lim : Limits) (g : Got) (out : String)
    (e : FvdepCore.Manifest.Entry) (r : FvdepCore.Response) : Plan UInt32 :=
  (onSnapshot (fun c => .pure (.ok c)) g r).bind fun
    | .error st => halt st
    | .ok c => delivery h lim c out e

/-- O1: `--out` (as given: `out`) + the cache root, before any cache write (`outStop`; a fault =
`io` before it — no cache root = its message, an examination fault = `examineLine`: the decision
needs the observation), then Q5. -/
def outStage (h : ByteArray → String) (lim : Limits) (g : Got) (e : FvdepCore.Manifest.Entry)
    (out : String) : Except Workflow.OutFault Workflow.OutObs → Plan UInt32
  | .ok o =>
    match outStop out o with
    | some st => halt st
    | none => .step (.snapshot (some (toString g.mf.library)) lim.library) (snapStage h lim g out e)
  | .error (.cache why) => halt (.infra .io why)
  | .error (.examine why) => halt (.infra .io (examineLine out why))

/-- W1: the cache outside the project, then O1. -/
def destStage (h : ByteArray → String) (lim : Limits) (a : Args) (g : Got)
    (e : FvdepCore.Manifest.Entry) : Except String FvdepCore.Admit.Dest → Plan UInt32
  | .ok d =>
    match FvdepCore.Admit.Plan.overlap d with
    | some x => halt (.infra .io s!"the cache directory {x} overlaps the project {d.library}")
    | none =>
      let out := a.out.getD (g.dir ++ "/fvdep-build")
      ask (.outDir out) Workflow.Response.outDir? (halt (internalStop "the output"))
        (outStage h lim g e out)
  | .error why => halt (.infra .io why)

/-- Q4: the lock (absent = none), then W1. -/
def lockStage (h : ByteArray → String) (lim : Limits) (a : Args) (dir : String)
    (mf : FvdepCore.Manifest.ManifestFile) (e : FvdepCore.Manifest.Entry) :
    FvdepCore.Response → Plan UInt32
  | .file o =>
    match lockOf dir o with
    | .error st => halt st
    | .ok lock =>
      ask (.dest dir) Workflow.Response.dest? (halt (internalStop "the destinations"))
        (destStage h lim a ⟨dir, mf, lock, [e]⟩ e)
  | _ => halt (internalStop "the lock read")

/-- Q3 after Lake's parse: `validate`, the id's membership (`check`'s), D1, then Q4. -/
def parseStage (h : ByteArray → String) (lim : Limits) (a : Args) (dir : String) :
    FvdepCore.Response → Plan UInt32
  | .parse r =>
    match manifestOf dir r with
    | .error st => halt st
    | .ok mf =>
      match requested mf [a.id] with
      | .error st => halt st
      | .ok [e] =>
        match entryRefusal e with
        | some why => notBuilt (subjectOf e) why
        | none => .step (.file dir "fvdep.lock" lockBytes) (lockStage h lim a dir mf e)
      | .ok _ => halt (internalStop "the manifest entry")
  | _ => halt (internalStop "the manifest parse")

/-- Q3: the manifest's text, then Lake's parse. -/
def manifestStage (h : ByteArray → String) (lim : Limits) (a : Args) (dir : String) :
    FvdepCore.Response → Plan UInt32
  | .file o =>
    match manifestText dir o with
    | .error st => halt st
    | .ok text => .step (.parse text) (parseStage h lim a dir)
  | _ => halt (internalStop "the manifest read")

/-- `fvdep build-lib <id> [--out <dir>] [--project <dir>]` (`h` = the digest function; IO: SHA-256
hex): Q1's project (`--project`, else the nearest `fvdep.toml`), then the manifest on. -/
def plan (h : ByteArray → String) (lim : Limits) (a : Args) : Plan UInt32 :=
  .step (.project a.project) fun
    | .project seen =>
      match projectDir (selectProject seen) with
      | .error st => halt st
      | .ok dir =>
        .step (.file dir "fvdep.toml" (FvdepCore.Manifest.maxBytes + 1)) (manifestStage h lim a dir)
    | _ => halt (internalStop "the project observation")

/-- Human-facing usage text of `fvdep build-lib`. -/
def usage : String :=
  "Usage: fvdep build-lib <id> [--out <dir>] [--project <dir>]\n\n" ++
    "Builds the C library of one module of fvdep.toml from its proven implementation.\n" ++
    "The module must have shape abi and must be delivered: run \"fvdep lock\" first.\n" ++
    "Writes the library, its C header, the shared helper library and a build record.\n" ++
    "fvdep.toml and fvdep.lock do not change. fvdep's own cache can change.\n\n" ++
    "Options:\n" ++
    "  --out <dir>      Write to <dir> (default: fvdep-build in the project\n" ++
    "                   directory). A relative <dir> starts at the current directory.\n" ++
    "  --project <dir>  Use the project in <dir> (before or after the command).\n" ++
    "  --help           Show this help.\n"

end FvdepCore.Workflow.BuildLib

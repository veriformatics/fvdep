import FvdepCore.CLib.Native
import FvdepCore.CLib.Recipe
import FvdepCore.Workflow.Status

/-! What the commands that build from a delivered implementation share (contracts
`docs/contracts/U9-clib.md` B, D, P, R, Q, O + `docs/contracts/U21-wasm.md` B3, D, R, Q, O): the
effects answer raw observations; the pure stages decide in one order — the project (Q1), the
manifest (Q3) + the ids' membership, D1 (each entry), the lock (Q4), W1's cache + O1's `--out`, the
pin's snapshot (Q5) + the Lake pin (Q6); then for a module D2 (`status`'s judgment of it alone: the
absent lock, the agreement, the receipt's profile, one capture, C3's inputs, U2 P6); P1 (T1's
fingerprint) + P2 (the native pins, the closed view); for a module U6's barrier, C5 (the view, E3's
registry entry), R (phase 1, its e1 against the receipt), the form of its ABI shape, R3 (each `.c`
against its record), Q (the binding); O2 (the output directory, its lock, the old record removed,
the files, the record). A module's effects carry its place `i` among the command's modules; what
follows a stage = its continuation. Every text message = one line through interface §1's line rule.
-/

namespace FvdepCore.Workflow.Deliver

open Lean FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow.Check
open FvdepCore.CLib
open FvdepCore.Index.Rules (entryModule)
open FvdepCore.Index.Command (lines)
open FvdepCore.Oracle (Cause)

/-- E: a stop — its line (+ the `  detail:` lines) on stderr, exit 2. -/
def halt (st : Stop) (details : List String := []) : Plan UInt32 :=
  FvdepCore.Index.Command.stop (st.line :: details) 2

/-- E: exit 1 — the `NOT BUILT` line (+ its `  detail:` lines) on stdout, `--out` untouched. -/
def notBuilt (s reason : String) (details : List String := []) : Plan UInt32 :=
  .step (.out (lines (s!"NOT BUILT {s}: {reason}" :: details.map ("  detail: " ++ ·)))) fun _ =>
    .pure 1

/-- D1: the manifest entry's refusal by the command `word` (`none` = a proof entry of shape `abi`).
-/
def entryRefusal (word : String) (e : FvdepCore.Manifest.Entry) : Option String :=
  let gives (g : String) : Option String :=
    some s!"{word} builds a proof module of shape abi; fvdep.toml gives {e.decl.module} {g}"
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

/-- O2's line while another run of the command `word` holds `--out`'s lock. -/
def busyLine (word out : String) : String :=
  s!"Another fvdep {word} is writing {out}. Wait for it to finish, then run the command again."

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

/-- What the stages after D2 carry for a module: the context, the entry, its delivered receipt (+
its phase-1 export digest), D2's discovery + implementation projection. -/
structure Delivered where
  c : Ctx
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

/-- Each file in its order. -/
def puts (out : String) : List (String × ByteArray) → Plan UInt32 → Plan UInt32
  | [], k => k
  | f :: fs, k => put out f.1 f.2 (puts out fs k)

/-- O2: `--out` created when absent, its lock `lock` held (another holder = `busy`), the old
`record` removed + the directory synced, then each file + the new record last (each U3 F2's
replace), then `k`. -/
def publish (word out lock record : String) (files : List (String × ByteArray)) (bytes : ByteArray)
    (k : Plan UInt32) : Plan UInt32 :=
  ask (.outMake out) Workflow.Response.written? (halt (internalStop "the output directory")) fun
    | .error why => halt (.infra .io s!"the output directory {out} could not be created: {why}")
    | .ok () =>
      ask (.outGuard out lock) Workflow.Response.guard? (halt (internalStop "the output lock")) fun
        | .busy => halt (.plain .busy (busyLine word out))
        | .nonregular k => halt (.infra .io (irregular s!"{out}/{lock}" k))
        | .fault r => halt (.infra .io r)
        | .held =>
          ask (.outRemove out record) Workflow.Response.written?
            (halt (internalStop "the old record's removal")) fun
            | .error why => halt (.infra .io s!"{out}/{record} could not be removed: {why}")
            | .ok () => puts out files (put out record bytes k)

/-- The clock in UTC, then `k`. -/
def clocked (k : String → Plan UInt32) : Plan UInt32 :=
  ask .clock Workflow.Response.clock? (halt (internalStop "the clock")) fun t =>
    if !FvdepCore.Doc.isUtc t then halt clockStop else k t

/-! ## R + Q: phase 1, its export against the receipt, the frozen C, the binding -/

/-- What a command makes of an ABI shape: the form it has for the shape's constant, + the words
before the constant where it has none. -/
structure Forms (α : Type) where
  of : Name → Option α
  none : String

/-- A module's compiled implementation: its shape's constant + form, the binding, its C files (the
implementation's, then the library's of its closure) by their module's components. -/
structure Bound (α : Type) where
  abi : Name
  form : α
  binding : Binding
  files : List (List String × ByteArray)

/-- R2 + Q4 + R3 + Q after phase 1: e1 = the receipt's (`the implementation changed`), the ABI
shape's form, each `.c` against its record, the binding over the implementation's `.c`, then `k`. -/
def afterPhase1 {α : Type} (h : ByteArray → String) (F : Forms α) (j : Delivered) (implC : String)
    (abi : Name) (k : Bound α → Plan UInt32) : Except Cause Workflow.Phase1Out → Plan UInt32
  | .error c => halt (.infra (publicOf c.code) s!"{subjectOf j.e}: {c.detail}")
  | .ok out =>
    let s := subjectOf j.e
    match out.obs with
    | .phase1 (.ok d1) =>
      if d1 != j.d1 then notBuilt s "the implementation changed"
      else
        match F.of abi with
        | none => notBuilt s s!"{F.none} {abi}"
        | some form =>
          match lineage h out.impl, lineage h out.library with
          | .error w, _ | _, .error w => halt (.infra .internal w)
          | .ok implFs, .ok libFs =>
            let name (cs : List String) : Name := cs.foldl Name.str .anonymous
            match qualify (FvdepCore.Oracle.nameOf implC) (implFs.map fun f => (name f.1, f.2)) with
            | .error w =>
              halt
                (.infra .internal
                  s!"the compiled implementation {implC} has no form fvdep can bind: {w}")
            | .ok binding => k ⟨abi, form, binding, implFs ++ libFs⟩
    | .phase1 (.failed r) => notBuilt s r [FvdepCore.Profile.cutDetail r]
    | .infra code d => halt (.infra (publicOf code) s!"{s}: {d}")
    | _ => halt (internalStop "the phase-1 observation")

/-! ## C5: the afterResolve entry → phase 1's request -/

/-- C5 after E3: the ABI shape (none = `schema`), the trusted-root naming check, then R1's phase 1
(J3's phase-1 roots; no phase 2, no judge). -/
def afterResolve {α : Type} (h : ByteArray → String) (F : Forms α) (i : Nat) (j : Delivered)
    (spec : Name) (abi : Option (Name × Name)) (k : Bound α → Plan UInt32) : Plan UInt32 :=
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
        ask (.phase1 i req) Workflow.Response.phase1? (halt (internalStop "phase 1"))
          (afterPhase1 h F j implC abiC k)
  | _, _, none => halt (.infra .schema s!"{s} declares no ABI shape")
  | _, _, _ => halt (internalStop "the manifest entry")

/-- C5: the fills of the entry closure + one view, E3's export of `M.entry`, the spec + the ABI
shape (U5b E3 under the decode budget), then `afterResolve`. -/
def resolve {α : Type} (h : ByteArray → String) (lim : Limits) (F : Forms α) (i : Nat)
    (j : Delivered) (k : Bound α → Plan UInt32) : Plan UInt32 :=
  let s := subjectOf j.e
  let M := entryModule j.e.decl.module j.e.decl.version
  let Md := FvdepCore.Oracle.Command.dotted M
  ask (.view i j.c.snap.tree [Md]) Workflow.Response.view? (halt (internalStop "the library view"))
    fun
    | .error c => halt (.infra (publicOf c.code) s!"{s}: {c.detail}")
    | .ok lv =>
      ask (.leanexport i lv [Md] [Md ++ ".entry"]) Workflow.Response.leanexport?
        (halt (internalStop "the registry export")) fun
        | .error c => halt (.infra (publicOf c.code) s!"{s}: {c.detail}")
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
            | .ok spec, .ok abi => afterResolve h F i j spec abi k
            | .error w, _ => halt (whyStop j.c s w)
            | _, .error w => halt (whyStop j.c s w)

/-! ## P1, P2 + the barrier -/

/-- U6's barrier over the implementation's frozen files (P5a's request over the pinned library's
rows): accepted → C5; refused → `NOT BUILT` with `check`'s reason + cause; infrastructure = its
line. -/
def barrier {α : Type} (h : ByteArray → String) (lim : Limits) (F : Forms α) (fp : String) (i : Nat)
    (j : Delivered) (k : Bound α → Plan UInt32) : Plan UInt32 :=
  let s := subjectOf j.e
  ask (.rows j.c.snap.tree) Workflow.Response.rows? (halt (internalStop "the library rows")) fun
    | .error why => halt (.infra .io why)
    | .ok rows =>
      let req :=
        FvdepCore.Profile.requestOf .consumer rows lim.profile (j.impl.map fun y => (y.1, h y.2)) fp
      let rb := FvdepCore.Json.print req.toJson
      ask (.barrier i rb j.impl) Workflow.Response.barrier?
        (halt (internalStop "the profile check")) fun
        | .ok b =>
          match FvdepCore.Profile.verdictOf req (h rb) b with
          | .accepted _ => resolve h lim F i j k
          | .refused _ f => notBuilt s (refusedReason j.impl f).detail [refusalCause f]
          | .infra c d => halt (.infra (publicOf c) s!"{s}: {d}")
        | .error (c, d) => halt (.infra (publicOf c) s!"{s}: {d}")

/-- What P1 + P2 give: the toolchain's fingerprint, its root, the closed view. -/
structure Tools where
  fp : String
  root : String
  view : String

/-- P1 (T1's fingerprint = `verification`'s) → P2 (each native pin observed afresh = its digest,
then the closed view) → `k`. -/
def pins (k : Tools → Plan UInt32) : Plan UInt32 :=
  ask (.tools false) Workflow.Response.tools? (halt (internalStop "the tools")) fun
    | .error c => halt (.infra (publicOf c.code) c.detail)
    | .ok fp =>
      match fingerprintStop FvdepCore.Judge.verification fp with
      | some why => halt (.infra .toolchain why)
      | none =>
        ask .natives Workflow.Response.natives? (halt (internalStop "the native pins")) fun
          | .error c => halt (.infra (publicOf c.code) c.detail)
          | .ok (root, obs) =>
            match nativeStop Native.manifest obs with
            | some p => halt (.infra .toolchain s!"{p} differs from the pinned toolchain file")
            | none =>
              ask .sysview Workflow.Response.sysview? (halt (internalStop "the closed view")) fun
                | .view v => k ⟨fp, root, v⟩
                | .toolchain d => halt (.infra .toolchain d)
                | .fault c => halt (.infra (publicOf c.code) c.detail)

/-! ## D2 -/

/-- D2: `status`'s judgment of the module alone — no lock (`no lock entry`), P5's disagreement, an
older receipt (no source read), then the capture of its sources (once, all-or-nothing) + C3's inputs
(`entryWith`: with `proof_for`, the pinned feed's read + the transport discovery, U11 T3 + T4,
then one entry discovery) + U2 P6's reason; delivered → `k`. -/
def delivery (h : ByteArray → String) (c : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry)
    (k : Delivered → Plan UInt32) : Plan UInt32 :=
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
            FvdepCore.Workflow.Status.entryWith h c files i e (halt ·) fun x srcs impl =>
              match statusReason c.mf.manifest lk c.status x with
              | some r => notBuilt s (notDelivered r)
              | none =>
                match (entriesFor lk e.decl.module).head? with
                | some (.proof cm d1 d2) => k ⟨c, e, .proof cm d1 d2, d1, srcs, impl⟩
                | _ => halt (internalStop "the delivered receipt")
    | ds => notBuilt s (notDelivered (.disagree ds))

/-! ## The preflight (Q1 → Q6, D1, W1 + O1) -/

/-- U21 B2: the entries by the text of their ids: which one stops a stage never depends on the
command line's order. -/
def byId (es : List FvdepCore.Manifest.Entry) : List FvdepCore.Manifest.Entry :=
  es.mergeSort fun a b => decide (toString a.decl.module ≤ toString b.decl.module)

/-- Q5 + Q6 after O1: the pin's snapshot (its notice first), the toolchain + `index.json`, the
Lake pin's line, then `k`. -/
def snapStage (lim : Limits) (g : Got) (k : Ctx → Plan UInt32) : Plan UInt32 :=
  (pinStep pstop lim (toString g.mf.library) (served (fun c => .pure (.ok c)) g)).bind fun
    | .error st => halt st
    | .ok c => k c

/-- O1: `--out` (as given: `out`) + the cache root, before any cache write (`outStop`; a fault =
`io` before it — no cache root = its message, an examination fault = `examineLine`: the decision
needs the observation), then `k`. -/
def outStage (out : String) (k : Plan UInt32) :
    Except Workflow.OutFault Workflow.OutObs → Plan UInt32
  | .ok o =>
    match outStop out o with
    | some st => halt st
    | none => k
  | .error (.cache why) => halt (.infra .io why)
  | .error (.examine why) => halt (.infra .io (examineLine out why))

/-- `fvdep <word> <id>… [--out <dir>] [--project <dir>]` up to the pin's context: Q1's project
(`--project`, else the nearest `fvdep.toml`), Q3, the ids' membership in the line's order
(`check`'s), D1 of each by id, Q4, W1, O1 (default `<project>/fvdep-build`), Q5 + Q6, then `k` with
the context, the entries by id + the directory. -/
def front (word : String) (lim : Limits) (ids : List ModuleId) (project out : Option String)
    (k : Ctx → List FvdepCore.Manifest.Entry → String → Plan UInt32) : Plan UInt32 :=
  let stop (st : Stop) := halt st
  projectStep stop project fun dir =>
    manifestStep stop dir fun mf =>
      match requested mf ids with
      | .error st => halt st
      | .ok found =>
        let es := byId found
        match es.findSome? fun e => (entryRefusal word e).map (subjectOf e, ·) with
        | some (s, why) => notBuilt s why
        | none =>
          lockStep stop dir fun lock =>
            destStep stop dir
              (let out := out.getD (dir ++ "/fvdep-build")
              ask (.outDir out) Workflow.Response.outDir? (halt (internalStop "the output"))
                (outStage out (snapStage lim ⟨dir, mf, lock, es⟩ fun c => k c es out)))

end FvdepCore.Workflow.Deliver

import FvdepAudit.CLib.Spec
import FvdepAudit.Manifest.Spec
import FvdepAudit.Workflow.Status.Spec
import FvdepCore.Workflow.Deliver

/-! What the commands that build from a delivered implementation share, written apart (contracts
`docs/contracts/U9-clib.md` B, D, P, R, Q, O + `docs/contracts/U21-wasm.md` B3, D, R, Q, O): each
stage = a relation over the observation answers of a complete run, what follows it = its
continuation `K` — `FrontRun` (Q1's project, Q3's manifest + the ids' membership, D1 of each entry,
Q4's lock, W1's cache, O1's `--out`, Q5's snapshot + Q6's Lake pin: `check`'s `SnapRun`),
`DeliveryRun` (D2: `status`'s judgment of a module alone: no lock, P5's agreement, the receipt's
profile, one capture, C3's inputs + U2 P6), `PinsRun` (P1, P2), `BarrierRun` (U6's barrier, C5, R:
phase 1 + e1 against the receipt, the form of the ABI shape, R3: each `.c` against its record, Q's
binding), `ClockedRun`, `PublishRun` (O2: the directory, its lock, the old record's removal, each
file, the record last, all in O1's directory). A module's effects carry its place `i` among the
command's modules. Shared with the shipped code: `check`'s + `status`'s spec pieces (their claims),
U2's `agreement`, `statusReason` + `entriesFor`, `status`'s reason texts (tested presentation), the
C library's `qualify`, `fingerprintStop`, `nativeStop` (their claims), U5b E3's readers, U6's
`verdictOf` + C4's refusal texts, J3's roots, `byId` (`byIdExact`). -/

namespace FvdepAudit.Workflow.Deliver.Spec

open Lean FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Ctx Limits Got refusedReason refusalCause)
open FvdepCore.Project (selectProject)
open FvdepCore.Workflow.Deliver (Delivered Bound Forms Tools byId)
open FvdepCore.CLib
open FvdepCore.Oracle (Cause Src)
open FvdepAudit.Workflow.Check.Spec (Evs Asked Ends plainS infraS irregularS projectS manifestTextS
  manifestOfS requestedS lockOfS SnapRun publicS internalS clockStopS subjectS projS whyS
  captureModsS ctxSnapshotS)
open FvdepAudit.Workflow.Status.Spec (needsS)
open FvdepAudit.Index.Command.Spec (Out)

/-! ## The writes + the texts -/

/-- E: a stop — its line + `details` on stderr (one write), exit 2. -/
def Halted (st : Stop) (details : List String) (evs : Evs) (code : UInt32) : Prop :=
  evs = [(.err (Out (st.line :: details)), .done)] ∧ code = 2

/-- E: exit 1 — the `NOT BUILT` line + its `  detail:` lines on stdout (one write). -/
def Refused (s reason : String) (details : List String) (evs : Evs) (code : UInt32) : Prop :=
  evs = [(.out (Out (s!"NOT BUILT {s}: {reason}" :: details.map ("  detail: " ++ ·))), .done)] ∧
    code = 1

/-- D1: the command `word` builds a proof entry of shape `abi` (`none`); else its reason. -/
def entryRefusalS (word : String) (e : FvdepCore.Manifest.Entry) : Option String :=
  let gives (g : String) : Option String :=
    some s!"{word} builds a proof module of shape abi; fvdep.toml gives {e.decl.module} {g}"
  match e.decl.kind, e.decl.shape with
  | .proof, some .abi => none
  | .proof, some .fn => gives "shape fn"
  | .proof, none => gives "no shape"
  | .differential, _ => gives "test evidence"

/-- W1: the cache inside the project (`check`'s text). -/
def overlapS (x library : String) : Stop :=
  infraS .io s!"the cache directory {x} overlaps the project {library}"

/-- D2: a status reason as the `NOT BUILT` reason (§3's reason text: tested presentation). -/
def notDeliveredS (r : StatusReason) : String :=
  s!"not delivered ({FvdepCore.Workflow.Status.reasonText r})"

/-- `a`'s path components hold `b`'s as a prefix (`a` at or below `b`). -/
def atOrBelow (a b : String) : Prop :=
  ((b.splitOn "/").filter (· ≠ "")).IsPrefix ((a.splitOn "/").filter (· ≠ ""))

instance (a b : String) : Decidable (atOrBelow a b) := by
  unfold atOrBelow
  infer_instance

/-- O1: `--out` (`out` = its given spelling) at or below the cache root or holding it (resolved
forms) = `io` naming both (given forms); else a link or a non-directory at `--out` = `io`; else
none. -/
def outStopS (out : String) (o : OutObs) : Option Stop :=
  if atOrBelow o.outPath o.cachePath ∨ atOrBelow o.cachePath o.outPath then
    some (infraS .io s!"the output directory {out} overlaps the cache directory {o.cache}")
  else
    match o.kind with
    | .link => some (infraS .io s!"the output directory {out} is a link (never followed)")
    | .other => some (infraS .io s!"the output directory {out} is not a directory")
    | .absent | .directory => none

/-- O1: a fault examining `--out` or the cache root = `io` naming `--out` (its given spelling) +
the raw reason. -/
def examineS (out why : String) : String :=
  s!"the output directory {out} could not be examined: {why}"

open Classical in
/-- R3: a frozen `.c` path's module components (`A/B.c` = `[A, B]`), each U3 T3's plain component
(`FvdepAudit.Manifest.Spec.Component`); none for another path. -/
noncomputable def cModuleS (p : String) : Option (List String) :=
  if p.endsWith ".c" then
    let cs := (String.ofList p.toList.dropLast.dropLast).splitOn "/"
    if ∀ c ∈ cs, FvdepAudit.Manifest.Spec.Component c.toList then some cs else none
  else none

/-- R3: each `.c` file's bytes match its record (size + `h`) + its path names a module → (the
module's components, the bytes), in order; else the first offender's text. -/
noncomputable def lineageS (h : ByteArray → String) :
    List CFile → Except String (List (List String × ByteArray))
  | [] => .ok []
  | f :: fs =>
    if f.bytes.size = f.record.size ∧ h f.bytes = f.record.sha256 then
      match cModuleS f.record.path with
      | some cs => (lineageS h fs).map ((cs, f.bytes) :: ·)
      | none => .error s!"the C file {f.record.path} is no module's"
    else .error s!"the C file {f.record.path} differs from its record"

/-- O2's line while another run of the command `word` holds `--out`'s lock. -/
def busyS (word out : String) : String :=
  s!"Another fvdep {word} is writing {out}. Wait for it to finish, then run the command again."

/-! ## O: the writes, in O1's directory (after the eligibility checks) -/

/-- O2 (2) + (3): `out/name` replaced by `b`, then `K`; a failure = `io` naming the file. -/
def PutRun (out name : String) (b : ByteArray) (K : Evs → UInt32 → Prop) (evs : Evs)
    (code : UInt32) : Prop :=
  Asked (.outPut out name b) Workflow.Response.written evs fun w rest =>
    match w with
    | .error why => Halted (infraS .io s!"{out}/{name} could not be written: {why}") [] rest code
    | .ok () => K rest code

/-- Each file in its order, then `K`. -/
def PutsRun (out : String) : List (String × ByteArray) → (Evs → UInt32 → Prop) → Evs → UInt32 → Prop
  | [], K => K
  | f :: fs, K => PutRun out f.1 f.2 (PutsRun out fs K)

/-- O2: the directory made, its lock `lock` (busy = O2's line; a lock node no regular file or a
fault = `io`), the old `record` removed, each file, the new record last — each in O1's directory
(`--out` as requested) under its name —, then `K`. -/
def PublishRun (word out lock record : String) (files : List (String × ByteArray))
    (bytes : ByteArray) (K : Evs → UInt32 → Prop) (evs : Evs) (code : UInt32) : Prop :=
  Asked (.outMake out) Workflow.Response.written evs fun w rest =>
    match w with
    | .error why =>
      Halted (infraS .io s!"the output directory {out} could not be created: {why}") [] rest code
    | .ok () =>
      Asked (.outGuard out lock) Workflow.Response.guard rest fun g rest2 =>
        match g with
        | .busy => Halted (plainS .busy (busyS word out)) [] rest2 code
        | .nonregular k =>
          Halted (infraS .io (irregularS s!"{out}/{lock}" (k == .link))) [] rest2 code
        | .fault r => Halted (infraS .io r) [] rest2 code
        | .held =>
          Asked (.outRemove out record) Workflow.Response.written rest2 fun rm rest3 =>
            match rm with
            | .error why =>
              Halted (infraS .io s!"{out}/{record} could not be removed: {why}") [] rest3 code
            | .ok () => PutsRun out files (PutRun out record bytes K) rest3 code

/-- The clock's answer in D2's UTC, then `K`; any other answer = the clock's refusal. -/
def ClockedRun (K : String → Evs → UInt32 → Prop) (evs : Evs) (code : UInt32) : Prop :=
  Asked .clock Workflow.Response.clock evs fun t rest =>
    (FvdepAudit.Doc.Spec.UtcText t ∧ K t rest code) ∨
      (¬FvdepAudit.Doc.Spec.UtcText t ∧ Halted clockStopS [] rest code)

/-! ## R + Q -/

/-- R after phase 1: its export = the receipt's `phase1_export` (else `the implementation
changed`), the form that the command has for the ABI shape (none = `NOT BUILT` in its words), R3's
lineage over the implementation's + the view's `.c`, Q's binding over the implementation's, then `K`
with the shape, its form, the binding + every `.c`. Phase 1's `failed` = `NOT BUILT` with its
reason + detail; its infrastructure = the module's line. -/
def Phase1Run {α : Type} (h : ByteArray → String) (F : Forms α) (j : Delivered) (implC : String)
    (abi : Name) (K : Bound α → Evs → UInt32 → Prop) (r : Except Cause Phase1Out) (evs : Evs)
    (code : UInt32) : Prop :=
  let s := subjectS j.e
  match r with
  | .error k => Halted (infraS (publicS k.code) s!"{s}: {k.detail}") [] evs code
  | .ok out =>
    match out.obs with
    | .phase1 (.ok d1) =>
      if d1 = j.d1 then
        match F.of abi with
        | none => Refused s s!"{F.none} {abi}" [] evs code
        | some form =>
          match lineageS h out.impl, lineageS h out.library with
          | .error w, _ => Halted (infraS .internal w) [] evs code
          | .ok _, .error w => Halted (infraS .internal w) [] evs code
          | .ok implFs, .ok libFs =>
            match
              qualify (FvdepCore.Oracle.nameOf implC)
                (implFs.map fun f => (f.1.foldl Name.str .anonymous, f.2)) with
            | .error w =>
              Halted
                (infraS .internal
                  s!"the compiled implementation {implC} has no form fvdep can bind: {w}")
                [] evs code
            | .ok b => K ⟨abi, form, b, implFs ++ libFs⟩ evs code
      else Refused s "the implementation changed" [] evs code
    | .phase1 (.failed reason) => Refused s reason [FvdepCore.Profile.cutDetail reason] evs code
    | .infra c d => Halted (infraS (publicS c) s!"{s}: {d}") [] evs code
    | _ => Halted (internalS "the phase-1 observation") [] evs code

/-! ## C5 -/

/-- C5 after E3: the ABI shape (none = `schema`), the trusted-root naming check, then phase 1 alone
over D2's captured implementation files (J3's phase-1 roots + trusted roots; no proof modules). -/
def ResolvedRun {α : Type} (h : ByteArray → String) (F : Forms α) (i : Nat) (j : Delivered)
    (spec : Name) (abi : Option (Name × Name)) (K : Bound α → Evs → UInt32 → Prop) (evs : Evs)
    (code : UInt32) : Prop :=
  let s := subjectS j.e
  match j.e.decl.impl, j.e.decl.proof, abi with
  | some implC, some proofC, some (abiM, abiC) =>
    let trusted := FvdepCore.Judge.mandatory ++ [`Eq, spec, abiC]
    let implN := FvdepCore.Oracle.nameOf implC
    let proofN := FvdepCore.Oracle.nameOf proofC
    let named (cn role : String) :=
      Halted
        (infraS .schema
          s!"fvdep.toml's {j.e.decl.module} names the trusted constant {cn} as its {role}")
        [] evs code
    if implN ∈ trusted then named implC "impl"
    else
      if proofN ∈ trusted then named proofC "proof"
      else
        let jr : FvdepCore.Judge.Request := ⟨implN, spec, proofN, some abiC, .eq⟩
        let req : PhaseReq :=
          ⟨j.c.snap.tree, j.impl, [],
            FvdepCore.Oracle.Command.dotted (leanModule j.e.decl.module j.e.decl.version),
            toString spec, some (FvdepCore.Oracle.Command.dotted abiM, toString abiC),
            (FvdepCore.Judge.exportRoots1 jr).map toString, [],
            (FvdepCore.Judge.trustedRoots jr).map toString⟩
        Asked (.phase1 i req) Workflow.Response.phase1 evs fun r rest =>
          Phase1Run h F j implC abiC K r rest code
  | _, _, none => Halted (infraS .schema s!"{s} declares no ABI shape") [] evs code
  | _, _, _ => Halted (internalS "the manifest entry") [] evs code

/-- C5: the entry closure's fills + one view, E3's export of `M.entry`, U5b E3's spec + ABI shape
over D2's discovery (the decode budget), then `ResolvedRun`. -/
def ResolveRun {α : Type} (h : ByteArray → String) (lim : Limits) (F : Forms α) (i : Nat)
    (j : Delivered) (K : Bound α → Evs → UInt32 → Prop) (evs : Evs) (code : UInt32) : Prop :=
  let s := subjectS j.e
  let M := FvdepCore.Index.Rules.entryModule j.e.decl.module j.e.decl.version
  let Md := FvdepCore.Oracle.Command.dotted M
  Asked (.view i j.c.snap.tree [Md]) Workflow.Response.view evs fun vw rest =>
    match vw with
    | .error k => Halted (infraS (publicS k.code) s!"{s}: {k.detail}") [] rest code
    | .ok lv =>
      Asked (.leanexport i lv [Md] [Md ++ ".entry"]) Workflow.Response.leanexport rest
        fun ex rest2 =>
        match ex with
        | .error k => Halted (infraS (publicS k.code) s!"{s}: {k.detail}") [] rest2 code
        | .ok b =>
          match Export.read Lean.githash Lean.versionString b with
          | .error r =>
            Halted
              (infraS .io
                (s!"{s}: the registry export is unreadable at line " ++ s!"{r.line}: {r.reason}"))
              [] rest2 code
          | .ok ds =>
            let mods := FvdepCore.Index.Rules.closure (FvdepCore.Oracle.factsOf j.srcs) M
            match
              FvdepCore.Oracle.entrySpec lim.decodeNodes j.e.decl.module j.e.decl.version mods ds,
              FvdepCore.Oracle.entryAbi lim.decodeNodes j.e.decl.module j.e.decl.version mods
                ds with
            | .ok spec, .ok abi => ResolvedRun h F i j spec abi K rest2 code
            | .error w, _ => Halted (whyS j.c s w) [] rest2 code
            | .ok _, .error w => Halted (whyS j.c s w) [] rest2 code

/-! ## P1, P2, the barrier -/

/-- U6's barrier over D2's captured implementation files (P5a's request over the pinned library's
rows + T1's fingerprint `fp`): accepted → C5; refused → `NOT BUILT` with `check`'s C4 reason +
cause; infrastructure = the module's line. -/
def BarrierRun {α : Type} (h : ByteArray → String) (lim : Limits) (F : Forms α) (fp : String)
    (i : Nat) (j : Delivered) (K : Bound α → Evs → UInt32 → Prop) (evs : Evs) (code : UInt32) :
    Prop :=
  let s := subjectS j.e
  Asked (.rows j.c.snap.tree) Workflow.Response.rows evs fun rw rest =>
    match rw with
    | .error why => Halted (infraS .io why) [] rest code
    | .ok rows =>
      let req :=
        FvdepCore.Profile.requestOf .consumer rows lim.profile (j.impl.map fun y => (y.1, h y.2)) fp
      let rb := FvdepCore.Json.print req.toJson
      Asked (.barrier i rb j.impl) Workflow.Response.barrier rest fun bv rest2 =>
        match bv with
        | .error (k, d) => Halted (infraS (publicS k) s!"{s}: {d}") [] rest2 code
        | .ok b =>
          match FvdepCore.Profile.verdictOf req (h rb) b with
          | .accepted _ => ResolveRun h lim F i j K rest2 code
          | .refused _ f => Refused s (refusedReason j.impl f).detail [refusalCause f] rest2 code
          | .infra k d => Halted (infraS (publicS k) s!"{s}: {d}") [] rest2 code

/-- P1 (T1's fingerprint = `verification`'s) → P2 (each native pin's observation = its digest, then
the closed view: a toolchain file refusing it = `toolchain`) → `K` with the fingerprint, the
toolchain's root + the view. -/
def PinsRun (K : Tools → Evs → UInt32 → Prop) (evs : Evs) (code : UInt32) : Prop :=
  Asked (.tools false) Workflow.Response.tools evs fun t rest =>
    match t with
    | .error k => Halted (infraS (publicS k.code) k.detail) [] rest code
    | .ok fp =>
      match fingerprintStop FvdepCore.Judge.verification fp with
      | some why => Halted (infraS .toolchain why) [] rest code
      | none =>
        Asked .natives Workflow.Response.natives rest fun nv rest2 =>
          match nv with
          | .error k => Halted (infraS (publicS k.code) k.detail) [] rest2 code
          | .ok (root, obs) =>
            match nativeStop Native.manifest obs with
            | some p =>
              Halted (infraS .toolchain s!"{p} differs from the pinned toolchain file") [] rest2
                code
            | none =>
              Asked .sysview Workflow.Response.sysview rest2 fun sv rest3 =>
                match sv with
                | .view v => K ⟨fp, root, v⟩ rest3 code
                | .toolchain d => Halted (infraS .toolchain d) [] rest3 code
                | .fault k => Halted (infraS (publicS k.code) k.detail) [] rest3 code

/-! ## D2 -/

/-- C3 without a build for the entry (`status`'s `InputsRun` with continuations): the active index
row, U11 T's transport stage (`TransportRun`), K2's discovery + E2's coherence, the request key over
the discovered files + the capture's projections (the proof sources over T4's `proofFiles`), the
pin, `verification`'s id → `K` (+ the discovered sources + the implementation's projection); a stop
→ `S`. -/
def FoundRun (h : ByteArray → String) (c : Ctx) (files : List (String × ByteArray)) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (S : Stop → Evs → Prop)
    (K : Inputs → List Src → List (String × ByteArray) → Evs → Prop) (evs : Evs) : Prop :=
  let s := subjectS e
  let m := e.decl.module
  let v := e.decl.version
  match FvdepCore.Oracle.rowOf c.index m v with
  | none =>
    S
      (infraS .schema
        (if c.index.removed.any fun r => r.id == .operation m && r.version == v then
          s!"{s} was removed from library commit {c.mf.library}"
        else s!"{s} is no operation of library commit {c.mf.library}"))
      evs
  | some row =>
    FvdepAudit.Workflow.Check.Spec.TransportRun c i e s evs S fun tr evs0 =>
      let M := FvdepCore.Index.Rules.entryModule m v
      Asked (.closure i c.snap.tree [FvdepCore.Oracle.Command.dotted M]) Workflow.Response.closure
        evs0 fun cl rest =>
        match cl with
        | .error why => S (infraS .io s!"{s}: the library: {why}") rest
        | .ok srcs =>
          match
            FvdepCore.Oracle.coherence h (FvdepCore.Index.Command.textOfBytes c.snap.toolchain)
              c.index row M srcs with
          | some why =>
            S (infraS .schema s!"{s} is inconsistent in library commit {c.mf.library}: {why}") rest
          | none =>
            match projS files e.implModules, projS files e.proofModules with
            | some impl, some proof =>
              K
                ⟨⟨e.decl,
                    h
                      (FvdepCore.Hash.frame "fvdep/spec-closure/1"
                        (FvdepCore.Index.Statuses.closureFiles (FvdepCore.Oracle.factsOf srcs) M)),
                    some
                      (h
                        (FvdepCore.Hash.frame "fvdep/impl-sources/1"
                          (FvdepCore.Phase.sourceFiles impl))),
                    some
                      (h
                        (FvdepCore.Hash.frame "fvdep/proof-sources/1"
                          (FvdepCore.Lifecycle.proofFiles proof tr))),
                    none⟩,
                  c.mf.library, FvdepCore.Judge.verification.id⟩
                srcs impl rest
            | _, _ => S (infraS .io s!"{s}: a module the capture lacks") rest

/-- D2: `status`'s judgment of the module alone — no lock (`no lock entry`), P5's disagreement, an
older receipt (no source read), one capture of its sources (all-or-nothing) + C3's inputs + U2
P6's reason; delivered (its receipt a proof receipt) → `K` with the receipt + its phase-1 export,
D2's discovery + the implementation's captured files. -/
def DeliveryRun (h : ByteArray → String) (c : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry)
    (K : Delivered → Evs → UInt32 → Prop) (evs : Evs) (code : UInt32) : Prop :=
  let s := subjectS e
  match c.lock with
  | none => Refused s (notDeliveredS .noEntry) [] evs code
  | some lk =>
    match agreement c.mf.manifest lk with
    | [] =>
      if needsS lk e then
        Asked (.capture c.dir (captureModsS [e])) Workflow.Response.capture evs fun fs rest =>
          match fs with
          | .error d => Halted (infraS .io d) [] rest code
          | .ok files =>
            FoundRun h c files i e (fun st evs => Halted st [] evs code)
              (fun x srcs impl evs =>
                match statusReason c.mf.manifest lk (ctxSnapshotS c) x with
                | some r => Refused s (notDeliveredS r) [] evs code
                | none =>
                  match (entriesFor lk e.decl.module).head? with
                  | some (.proof cm d1 d2) => K ⟨c, e, .proof cm d1 d2, d1, srcs, impl⟩ evs code
                  | _ => Halted (internalS "the delivered receipt") [] evs code)
              rest
      else Refused s (notDeliveredS .olderProfile) [] evs code
    | ds => Refused s (notDeliveredS (.disagree ds)) [] evs code

/-! ## The preflight -/

/-- Q1 → Q3 → the ids' membership (in the line's order: `requestedS`) → D1 of each entry, the
entries by their ids' texts (`byId`) → Q4 → W1 → O1 (`--out` as requested, else
`<project>/fvdep-build`: every later write's directory) → Q5 + Q6 (`check`'s `SnapRun` to the
context), then `K` with the context, the entries in that order + the directory. -/
def FrontRun (word : String) (lim : Limits) (ids : List ModuleId) (project out : Option String)
    (K : Ctx → List FvdepCore.Manifest.Entry → String → Evs → UInt32 → Prop) (evs : Evs)
    (code : UInt32) : Prop :=
  ∃ seen rest,
    evs = (.project project, .project seen) :: rest ∧
      match projectS (selectProject seen) with
      | .error st => Halted st [] rest code
      | .ok dir =>
        ∃ mo rest2,
          rest = (.file dir "fvdep.toml" (FvdepCore.Manifest.maxBytes + 1), .file mo) :: rest2 ∧
            match manifestTextS dir mo with
            | .error st => Halted st [] rest2 code
            | .ok text =>
              ∃ pr rest3,
                rest2 = (.parse text, .parse pr) :: rest3 ∧
                  match manifestOfS dir pr with
                  | .error st => Halted st [] rest3 code
                  | .ok mf =>
                    match requestedS mf ids with
                    | .error st => Halted st [] rest3 code
                    | .ok found =>
                      let es := byId found
                      match es.findSome? fun e => (entryRefusalS word e).map (subjectS e, ·) with
                      | some (s, why) => Refused s why [] rest3 code
                      | none =>
                        ∃ lo rest4,
                          rest3 = (.file dir "fvdep.lock" lockBytes, .file lo) :: rest4 ∧
                            match lockOfS dir lo with
                            | .error st => Halted st [] rest4 code
                            | .ok lock =>
                              Asked (.dest dir) Workflow.Response.dest rest4 fun d rest5 =>
                                match d with
                                | .error why => Halted (infraS .io why) [] rest5 code
                                | .ok dd =>
                                  match FvdepCore.Admit.Plan.overlap dd with
                                  | some x => Halted (overlapS x dd.library) [] rest5 code
                                  | none =>
                                    let out := out.getD (dir ++ "/fvdep-build")
                                    Asked (.outDir out) Workflow.Response.outDir rest5
                                      fun ob rest6 =>
                                      match ob with
                                      | .error (.cache why) => Halted (infraS .io why) [] rest6 code
                                      | .error (.examine why) =>
                                        Halted (infraS .io (examineS out why)) [] rest6 code
                                      | .ok o =>
                                        match outStopS out o with
                                        | some st => Halted st [] rest6 code
                                        | none =>
                                          ∃ sr rest7 evs₁ evs₂ r,
                                            rest6 =
                                                (.snapshot (some (toString mf.library)) lim.library,
                                                    .snapshot sr) ::
                                                  rest7 ∧
                                              rest7 = evs₁ ++ evs₂ ∧
                                              SnapRun (fun c evs r => Ends evs r (.ok c))
                                                ⟨dir, mf, lock, es⟩ sr evs₁ r ∧
                                              match r with
                                              | .error st => Halted st [] evs₂ code
                                              | .ok c => K c es out evs₂ code

/-! ## The trace claims' vocabulary -/

/-- An effect kind of the shared stages up to O2 (a whitelist of effect constructors; their
arguments = the relations') — the project's selection, a project file's read (+ U11 L3's record read
+ T3's read of the pinned feed), Lake's parse, the snapshot, W1's destinations, the library store
(U11 S1), O1's observation, the one capture of a module, K2's discovery (+ T4's transport
discovery), T1, P2's native pins + closed view, the rows, U6's barrier, C5's view + export, phase 1,
a warning's line; no phase 2, kernel, adapter, `replace` of a project file, writer lock or write
under `--out`. -/
def FrontAllowed (e : FvdepCore.Eff) : Prop :=
  (∃ x, e = .project x) ∨
    (∃ d n c, e = .file d n c) ∨
    (∃ t, e = .parse t) ∨
    (∃ p l, e = .snapshot p l) ∨
    (∃ d, e = .workflow (.dest d)) ∨
    e = .workflow .store ∨
    (∃ o, e = .workflow (.outDir o)) ∨
    (∃ d ms, e = .workflow (.capture d ms)) ∨
    (∃ i t rs, e = .workflow (.closure i t rs)) ∨
    (∃ p, e = .workflow (.tools p)) ∨
    e = .workflow .natives ∨
    e = .workflow .sysview ∨
    (∃ t, e = .workflow (.rows t)) ∨
    (∃ i rb fs, e = .workflow (.barrier i rb fs)) ∨
    (∃ i t rs, e = .workflow (.view i t rs)) ∨
    (∃ i v im rs, e = .workflow (.leanexport i v im rs)) ∨
    (∃ i q, e = .workflow (.phase1 i q)) ∨ ∃ s, e = .err s

/-- O2: an effect under `--out` — the directory made, its lock, the old record's removal, a
replace. -/
def OutWrite (e : FvdepCore.Eff) : Prop :=
  (∃ o, e = .workflow (.outMake o)) ∨
    (∃ o l, e = .workflow (.outGuard o l)) ∨
    (∃ o r, e = .workflow (.outRemove o r)) ∨ ∃ o n b, e = .workflow (.outPut o n b)

end FvdepAudit.Workflow.Deliver.Spec

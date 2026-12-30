import FvdepAudit.Workflow.Check.Spec
import FvdepCore.Workflow.Status

/-! `fvdep status [--json]` written apart (contract `docs/contracts/U8-workflow.md` S1–S3, J): a
complete run as a relation over the observation answers — Q1 through Q6 (`PreflightRunWith`, the
chain `check` + `lock` share, ending at the context: no capture stage), then the absent lock, U2
P5's disagreement, or the one capture of the modules whose receipt names the current profile, each
module (an older receipt: no effect; a proof entry: C3's inputs without a build; a differential one:
C7's inputs + the adapter frame, no run), the report (U2 P6 + P7 over the read inputs;
`statusReportS`), the writes (`Finished`: the stderr lines + the exit apart; the text mode's stdout
lines = `present`, tested presentation; `--json`'s = the envelope). Shared with the shipped code:
`check`'s preflight pieces + their claims, U2's `agreement`, `statusReason`, `statusExit`,
`retraction`, K2's discovery read as facts (`factsOf`: claim `factsOfExact`), the envelope
`envelope` (its layout: `statusResults`), `jsonLine`; the H3 tags spelled here (U3 H3), never read
from the code's `Tag.spelling`. -/

namespace FvdepAudit.Workflow.Status.Spec

open FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Ctx Limits)
open FvdepCore.Doc.Answer (jsonLine)
open FvdepCore.Workflow.Status
open FvdepAudit.Workflow.Check.Spec (Evs Ends Asked PreflightRunWith infraS subjectS projS
  captureModsS snapshotS ctxSnapshotS statusHeadS headStateS)
open FvdepAudit.Index.Command.Spec (Out)

/-- S1: the receipt of module `e` names the current verification profile (`verification`'s id). -/
def needsS (lk : Lock) (e : FvdepCore.Manifest.Entry) : Prop :=
  match (entriesFor lk e.decl.module).head? with
  | some rc => rc.common.profile = FvdepCore.Judge.verification.id
  | none => False

instance (lk : Lock) (e : FvdepCore.Manifest.Entry) : Decidable (needsS lk e) := by
  unfold needsS
  split <;> infer_instance

/-- C3 without a build for a proof entry (`check`'s `ProofRun` before its barrier): the active
index row (absent or removed = `schema`), U11 T's transport stage (`TransportRun`: none without
`proof_for`), K2's discovery of the entry closure (its failure = `io`), E2's coherence (`schema`),
the module's projections of the capture (a module the capture lacks = `io`), the request key = the
declaration + the three H3 digests (the spec closure over the discovered files, the implementation
sources over their projection, the proof sources over T4's `proofFiles`), the pin, `verification`'s
id. -/
def InputsRun (h : ByteArray → String) (c : Ctx) (files : List (String × ByteArray)) (i : Nat)
    (e : FvdepCore.Manifest.Entry) (evs : Evs) (o : ModIn) : Prop :=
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
    FvdepAudit.Workflow.Check.Spec.TransportRun c i e s evs
      (fun st rest => rest = [] ∧ o = .stop st) fun tr evs0 =>
      let M := FvdepCore.Index.Rules.entryModule m v
      Asked (.closure i c.snap.tree [FvdepCore.Oracle.Command.dotted M]) Workflow.Response.closure
        evs0 fun cl rest =>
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
            match projS files e.implModules, projS files e.proofModules with
            | some impl, some proof =>
              rest = [] ∧
                o =
                  .inputs
                    ⟨⟨e.decl,
                        h
                          (FvdepCore.Hash.frame "fvdep/spec-closure/1"
                            (FvdepCore.Index.Statuses.closureFiles (FvdepCore.Oracle.factsOf srcs)
                              M)),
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
            | _, _ => rest = [] ∧ o = .stop (infraS .io s!"{s}: a module the capture lacks")

/-- C7's inputs without a run for a differential entry: the active index row (absent or removed =
`schema`), K2's discovery of the entry closure (its failure = `io`), E2's coherence (`schema`),
the adapter frame (C10: argv + the named files' current bytes; a refusal = its cause); the request
key = the declaration + the spec closure's H3 digest + the frame's digest, the pin, `verification`'s
id. -/
def DiffInputsRun (h : ByteArray → String) (c : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry)
    (evs : Evs) (o : ModIn) : Prop :=
  let s := subjectS e
  let m := e.decl.module
  let v := e.decl.version
  match e.decl.adapter, FvdepCore.Oracle.rowOf c.index m v with
  | none, _ => evs = [] ∧ o = .stop (FvdepAudit.Workflow.Check.Spec.internalS "the manifest entry")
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
    Asked (.closure i c.snap.tree [FvdepCore.Oracle.Command.dotted M]) Workflow.Response.closure evs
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
          Asked (.frame c.dir argv) Workflow.Response.frame rest fun fr rest2 =>
            rest2 = [] ∧
              o =
                match fr with
                | .error k => .stop (infraS .io s!"{s}: {k.detail}")
                | .ok d =>
                  .inputs
                    ⟨⟨e.decl,
                        h
                          (FvdepCore.Hash.frame "fvdep/spec-closure/1"
                            (FvdepCore.Index.Statuses.closureFiles (FvdepCore.Oracle.factsOf srcs)
                              M)),
                        none, none, some d⟩,
                      c.mf.library, FvdepCore.Judge.verification.id⟩

/-- S1 per module: an older receipt = no effect; a proof entry = `InputsRun`; a differential entry
= `DiffInputsRun`. -/
def EntryRun (h : ByteArray → String) (lk : Lock) (c : Ctx) (files : List (String × ByteArray))
    (i : Nat) (e : FvdepCore.Manifest.Entry) (evs : Evs) (o : ModIn) : Prop :=
  if needsS lk e then
    if e.decl.kind = .proof then InputsRun h c files i e evs o else DiffInputsRun h c i e evs o
  else evs = [] ∧ o = .older

/-- Each manifest module in order, `i` its run namespace; every module runs. -/
def LoopRun (h : ByteArray → String) (lk : Lock) (c : Ctx) (files : List (String × ByteArray)) :
    Nat → List FvdepCore.Manifest.Entry → Evs → List (FvdepCore.Manifest.Entry × ModIn) → Prop
  | _, [], evs, outs => evs = [] ∧ outs = []
  | i, e :: es, evs, outs =>
    ∃ evs₁ evs₂ o rest,
      evs = evs₁ ++ evs₂ ∧
        EntryRun h lk c files i e evs₁ o ∧
        LoopRun h lk c files (i + 1) es evs₂ rest ∧ outs = (e, o) :: rest

/-- P6 + P7's inputs of a module, written apart: its read inputs, else its declaration under
`verification`'s id (an older receipt; an exit-2 module's are never read: its exit is 2). -/
def inputsS (c : Ctx) (e : FvdepCore.Manifest.Entry) : ModIn → Inputs
  | .inputs i => i
  | _ => ⟨⟨e.decl, "", none, none, none⟩, c.mf.library, FvdepCore.Judge.verification.id⟩

/-- S1 + S2's report written apart over agreeing files: each module without an exit-2 cause +
U2 P6's reason over its inputs (P8 over the status snapshot: `ctxSnapshotS`), the exit-2 causes in
manifest order, delivered = a module without a reason, the head (U11 S2), U2 P7's exit (2 with a
cause). -/
def statusReportS (c : Ctx) (lk : Lock) (outs : List (FvdepCore.Manifest.Entry × ModIn)) : Report :=
  let ms : List ModStatus :=
    outs.filterMap fun x =>
      match x.2 with
      | .stop _ => none
      | o => some ⟨x.1.decl, statusReason c.mf.manifest lk (ctxSnapshotS c) (inputsS c x.1 o)⟩
  let errs : List Stop :=
    outs.filterMap fun x =>
      match x.2 with
      | .stop st => some st
      | _ => none
  { modules := ms
    errs
    disagreement := none
    delivered := ms.any fun m => m.reason.isNone
    head := statusHeadS c
    exit :=
      if errs.isEmpty then
        statusExit c.mf.policy c.mf.manifest lk (ctxSnapshotS c)
          (outs.map fun x => inputsS c x.1 x.2)
      else .failure }

/-- S1's absent lock written apart: every manifest module `noEntry`, exit 1 (none: 0). -/
def absentS (c : Ctx) : Report :=
  ⟨c.entries.map fun e => ⟨e.decl, some .noEntry⟩, [], none, false, statusHeadS c,
    if c.entries = [] then .ok else .negative⟩

/-- S1's disagreement written apart: every module `disagree ds`, P5's first, exit 1. -/
def disagreeS (c : Ctx) (ds : List Disagreement) : Report :=
  ⟨c.entries.map fun e => ⟨e.decl, some (.disagree ds)⟩, [], ds.head?, false, statusHeadS c,
    .negative⟩

/-- A stop's writes: its line on stderr; `--json` (J1): then its envelope, the last write. -/
def Stopped (json : Bool) (st : Stop) (evs : Evs) : Prop :=
  if json then
    evs =
      [(.err (Out [st.line]), .done),
        (.outBytes (jsonLine (FvdepCore.Workflow.Status.stopEnvelope st)), .done)]
  else evs = [(.err (Out [st.line]), .done)]

/-- S2's writes: text — stdout = the report's lines (`present`: tested presentation), then stderr =
each exit-2 cause's line in manifest order when there is one, the exit = the report's (U2 P7; 2
with a cause); `--json` (J1) — that stderr, then the envelope (the last write), exit = the
envelope's. -/
def Finished (json : Bool) (r : Report) (evs : Evs) (code : UInt32) : Prop :=
  let errs := if r.errs = [] then [] else [(.err (Out (r.errs.map (·.line))), .done)]
  if json then
    evs = errs ++ [(.outBytes (jsonLine (FvdepCore.Workflow.Status.envelope r)), .done)] ∧
      code = (FvdepCore.Workflow.Status.envelope r).exit.code
  else evs = (.out (Out (present r).1), .done) :: errs ∧ code = r.exit.code

/-- S1 after the capture: every module, then the report's writes. -/
def BodyRun (h : ByteArray → String) (json : Bool) (lk : Lock) (c : Ctx)
    (files : List (String × ByteArray)) (evs : Evs) (code : UInt32) : Prop :=
  ∃ evs₁ evs₂ outs,
    evs = evs₁ ++ evs₂ ∧
      LoopRun h lk c files 0 c.entries evs₁ outs ∧ Finished json (statusReportS c lk outs) evs₂ code

/-- S1 → S2: a complete run of `fvdep status`. -/
def StatusRun (h : ByteArray → String) (lim : Limits) (a : FvdepCore.Workflow.Status.Args)
    (evs : Evs) (code : UInt32) : Prop :=
  ∃ evs₁ evs₂ r,
    evs = evs₁ ++ evs₂ ∧
      PreflightRunWith (fun c evs r => Ends evs r (.ok c)) lim
          { ids := []
            json := a.json
            project := a.project } evs₁ r ∧
        match r with
        | .error st => Stopped a.json st evs₂ ∧ code = 2
        | .ok c =>
          match c.lock with
          | none => Finished a.json (absentS c) evs₂ code
          | some lk =>
            match agreement c.mf.manifest lk with
            | [] =>
              let mods := captureModsS (c.entries.filter fun e => decide (needsS lk e))
              if mods = [] then BodyRun h a.json lk c [] evs₂ code
              else
                Asked (.capture c.dir mods) Workflow.Response.capture evs₂ fun fs rest =>
                  match fs with
                  | .error d => Stopped a.json (infraS .io d) rest ∧ code = 2
                  | .ok files => BodyRun h a.json lk c files rest code
            | ds => Finished a.json (disagreeS c ds) evs₂ code

/-! ## The trace claims' vocabulary + C1's command line -/

/-- S1 (`statusNoBuild`): an effect `fvdep status` may issue — the project's selection, a project
file's read (+ U11 L3's record read + U11 T3's pinned `lifecycle-v1.json`), Lake's parse, the
snapshot, W1's destinations, the library store (U11 S1), the one capture, K2's discovery (+ U11 T4's
transport discovery), an
output; the adapter frame (C10's named-file reads, effect `frame`); no step, view, fill, compile,
kernel, adapter run, `replace`, writer lock or clock. -/
def StatusAllowed (e : FvdepCore.Eff) : Prop :=
  (∃ x, e = .project x) ∨
    (∃ d n c, e = .file d n c) ∨
    (∃ t, e = .parse t) ∨
    (∃ p l, e = .snapshot p l) ∨
    (∃ d, e = .workflow (.dest d)) ∨
    e = .workflow .store ∨
    (∃ d ms, e = .workflow (.capture d ms)) ∨
    (∃ i t rs, e = .workflow (.closure i t rs)) ∨
    (∃ d a, e = .workflow (.frame d a)) ∨
    (∃ s, e = .out s) ∨ (∃ s, e = .err s) ∨ ∃ b, e = .outBytes b

/-- S1 + A3: `status`'s tokens read from `a` to `b` — `--json` sets the flag once, one
command-local `--project <dir>`; no other token. -/
inductive StatusTokens :
    FvdepCore.Workflow.Status.Args → List String → FvdepCore.Workflow.Status.Args → Prop
  | done (a : FvdepCore.Workflow.Status.Args) : StatusTokens a [] a
  |
  json (a b : FvdepCore.Workflow.Status.Args) (rest : List String) :
    a.json = false →
      StatusTokens { a with json := true } rest b → StatusTokens a ("--json" :: rest) b
  |
  project (a b : FvdepCore.Workflow.Status.Args) (d : String) (rest : List String) :
    a.project = none →
      StatusTokens { a with project := some d } rest b → StatusTokens a ("--project" :: d :: rest) b

/-- S1 + A3: a well-formed `status` line — `status` + its tokens from the empty request (no
`--json`, no `--project`), or a leading `--project <dir>` + `status` + tokens holding no
command-local `--project`. -/
def StatusLine (args : List String) (a : FvdepCore.Workflow.Status.Args) : Prop :=
  (∃ rest, args = "status" :: rest ∧ StatusTokens ⟨false, none⟩ rest a) ∨
    ∃ d rest b,
      args = "--project" :: d :: "status" :: rest ∧
        StatusTokens ⟨false, none⟩ rest b ∧ b.project = none ∧ a = { b with project := some d }

/-! ## J2 (`statusResults`) -/

/-- §6's codes of the status reasons written apart: an older verification profile + changed inputs
= `stale_receipt`, a retraction = `retracted`, the rest = `not_delivered`. -/
def reasonCodeS : StatusReason → FvdepCore.Doc.PublicCode
  | .disagree _ => .notDelivered
  | .noEntry => .notDelivered
  | .olderProfile => .staleReceipt
  | .stale _ => .staleReceipt
  | .testEvidenceOnly => .notDelivered
  | .retracted _ => .retracted

/-- §6's status module object written apart (the reason's `detail` = S2's text under D1's clip
(`clipSpec`): its wording = tested presentation). -/
def moduleStatusS (m : ModStatus) : FvdepCore.Json.Value :=
  .obj
    [("delivered", .bool m.reason.isNone),
      ("impl",
        match m.decl.impl with
        | some x => .str x
        | none => .null),
      ("module", .str (toString m.decl.module)),
      ("reason",
        match m.reason with
        | none => .null
        | some r =>
          .obj
            [("code", .str (reasonCodeS r).spelling),
              ("detail", .str (FvdepAudit.Doc.Spec.clipSpec (reasonText r)))]),
      ("version", .str (toString m.decl.version))]

/-- J2's default status `result` written apart. -/
def statusEmptyS : List (String × FvdepCore.Json.Value) :=
  [("disagreement", .null), ("modules", .arr [])]

/-- J2's status envelope written apart: the first exit-2 cause as `error`, P5's first disagreement
(its text: tested presentation) + the module objects, the effective status snapshot's head (the
record's head commit + fetch time, else the pin, never fetched), the trusted base (every residue but
the differential arm's, the C arm's, `fvdep-grow`'s + `admit`'s, `lock-receipts` included) with a
delivered module. -/
def statusEnvelopeS (r : Report) : FvdepCore.Doc.Envelope :=
  { command := .status
    exit := r.exit
    error :=
      match r.errs with
      | [] => none
      | s :: _ => some ⟨s.code, s.detail⟩
    result :=
      [("disagreement",
          match r.disagreement with
          | some d =>
            .str (FvdepAudit.Doc.Spec.clipSpec (FvdepCore.Workflow.Check.disagreementText d))
          | none => .null),
        ("modules", .arr (r.modules.map moduleStatusS))]
    status := headStateS r.head
    trusted :=
      if r.delivered then
        (FvdepCore.Trust.residues.map (·.1)).filter fun x =>
          x != "oracle-driver" && x != "adapter-step" && x != "c-shim" && x != "c-build" &&
            x != "bindings" &&
            x != "growth-io" &&
            x != "http" &&
            x != "verdict-store" &&
            x != "wasm-build" &&
            x != "wasm-runtime" &&
            x != "wasm-loader"
      else [] }

/-- J1 + J2: a stop's status envelope written apart (no status reported). -/
def statusStopEnvelopeS (st : Stop) : FvdepCore.Doc.Envelope :=
  { command := .status
    exit := .failure
    error := some ⟨st.code, st.detail⟩
    result := statusEmptyS
    status := ⟨none, none, none⟩
    trusted := [] }

end FvdepAudit.Workflow.Status.Spec

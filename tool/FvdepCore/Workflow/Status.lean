import FvdepCore.Workflow.Check

/-! `fvdep status [--json]` as a plan (contract `docs/contracts/U8-workflow.md` S1–S3, J): Q1
through Q6 (the chain `check` + `lock` share, no capture stage), then the lock's receipts judged
without a rebuild — an absent lock (`no lock entry`), U2 P5's agreement (a disagreement: every
module not delivered, nothing else read), each receipt's verification profile (an older one: no
source read on its behalf), then the current inputs of the modules that need them (one capture, K2's
discovery + C3's digests over the pinned tree), U2 P6's reason + P7's exit over them; the report
(S2's lines; J2's envelope, the last write). A differential module's adapter frame = a read of its
named files (C10), never a run. No step, view, fill, compile, kernel, adapter run, `replace`, writer
lock or clock. -/

namespace FvdepCore.Workflow.Status

open FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow.Check
open FvdepCore.Doc.Answer (jsonLine)
open FvdepCore.Index.Command (lines textOfBytes)

/-- S1: a parsed `status` line — `--json`, `--project <dir>`. -/
structure Args where
  json : Bool := false
  project : Option String := none
  deriving DecidableEq, Repr

/-- The verification profile a fresh receipt names (`check` + `lock`: `verification`'s id). -/
def profile : String := FvdepCore.Judge.verification.id

/-- S1: a module whose lock receipt names the current profile needs its current inputs; an older
receipt reads `olderProfile` before any source read. -/
def needs (lk : Lock) (e : FvdepCore.Manifest.Entry) : Bool :=
  (entriesFor lk e.decl.module).head?.any fun rc => rc.common.profile == profile

/-- A module's stage before its reason: an older receipt (no source read), its current inputs, or
its exit-2 cause. -/
inductive ModIn where
  | older
  | inputs (i : Inputs)
  | stop (s : Stop)

/-- C3 for a proof entry, without a build (`check`'s stages before its barrier): the active index
row, U11 T's transport stage (`transportWith`: none without `proof_for`), K2's discovery of the
entry closure + E2's coherence, `spec_closure` over the same files, the module's projection of the
capture + its digests (U5 S2; `proof_sources` = U11 T4's `proofFiles`); the request key + the pin +
the current profile = the inputs, handed to `k` with the discovered sources + the implementation's
projection (`build-lib`, contract U9 R1: one discovery feeds D2's inputs, the barrier + C5); a stop
to `stop`. -/
def entryWith {α : Type} (h : ByteArray → String) (c : Ctx) (files : List (String × ByteArray))
    (i : Nat) (e : FvdepCore.Manifest.Entry) (stop : Stop → Plan α)
    (k : Inputs → List FvdepCore.Oracle.Src → List (String × ByteArray) → Plan α) : Plan α :=
  let s := subjectOf e
  let m := e.decl.module
  let v := e.decl.version
  match FvdepCore.Oracle.rowOf c.index m v with
  | none =>
    if c.index.removed.any fun r => r.id == .operation m && r.version == v then
      stop (.infra .schema s!"{s} was removed from library commit {c.mf.library}")
    else stop (.infra .schema s!"{s} is no operation of library commit {c.mf.library}")
  | some o =>
    transportWith c i e s stop fun tr =>
      let M := FvdepCore.Index.Rules.entryModule m v
      ask (.closure i c.snap.tree [FvdepCore.Oracle.Command.dotted M]) Workflow.Response.closure?
        (stop (internalStop "the library discovery")) fun
        | .error why => stop (.infra .io s!"{s}: the library: {why}")
        | .ok srcs =>
          match FvdepCore.Oracle.coherence h (textOfBytes c.snap.toolchain) c.index o M srcs with
          | some why =>
            stop (.infra .schema s!"{s} is inconsistent in library commit {c.mf.library}: {why}")
          | none =>
            match projection files e.implModules, projection files e.proofModules with
            | some impl, some proof =>
              let F := FvdepCore.Oracle.factsOf srcs
              k
                ⟨⟨e.decl,
                    h
                      (FvdepCore.Hash.frame FvdepCore.Hash.Tag.specClosure.spelling
                        (FvdepCore.Index.Statuses.closureFiles F M)),
                    some
                      (h
                        (FvdepCore.Hash.frame FvdepCore.Hash.Tag.implSources.spelling
                          (FvdepCore.Phase.sourceFiles impl))),
                    some
                      (h
                        (FvdepCore.Hash.frame FvdepCore.Hash.Tag.proofSources.spelling
                          (FvdepCore.Lifecycle.proofFiles proof tr))),
                    none⟩,
                  c.mf.library, profile⟩
                srcs impl
            | _, _ => stop (.infra .io s!"{s}: a module the capture lacks")

/-- C3 for a proof entry, without a build: `entryWith`'s inputs or its stop. -/
def entryInputs (h : ByteArray → String) (c : Ctx) (files : List (String × ByteArray)) (i : Nat)
    (e : FvdepCore.Manifest.Entry) : Plan ModIn :=
  entryWith h c files i e (fun st => .pure (.stop st)) fun x _ _ => .pure (.inputs x)

/-- C7's inputs for a differential entry, without a run: the active index row, K2's discovery of
the entry closure + E2's coherence, `spec_closure` over the same files, the adapter frame (C10:
argv + the named files' current bytes, no step); the request key + the pin + the current profile =
the inputs. -/
def diffInputs (h : ByteArray → String) (c : Ctx) (i : Nat) (e : FvdepCore.Manifest.Entry) :
    Plan ModIn :=
  let s := subjectOf e
  let m := e.decl.module
  let v := e.decl.version
  match e.decl.adapter, FvdepCore.Oracle.rowOf c.index m v with
  | none, _ => .pure (.stop (internalStop "the manifest entry"))
  | some _, none =>
    if c.index.removed.any fun r => r.id == .operation m && r.version == v then
      .pure (.stop (.infra .schema s!"{s} was removed from library commit {c.mf.library}"))
    else .pure (.stop (.infra .schema s!"{s} is no operation of library commit {c.mf.library}"))
  | some argv, some o =>
    let M := FvdepCore.Index.Rules.entryModule m v
    ask (.closure i c.snap.tree [FvdepCore.Oracle.Command.dotted M]) Workflow.Response.closure?
      (.pure (.stop (internalStop "the library discovery"))) fun
      | .error why => .pure (.stop (.infra .io s!"{s}: the library: {why}"))
      | .ok srcs =>
        match FvdepCore.Oracle.coherence h (textOfBytes c.snap.toolchain) c.index o M srcs with
        | some why =>
          .pure
            (.stop (.infra .schema s!"{s} is inconsistent in library commit {c.mf.library}: {why}"))
        | none =>
          ask (.frame c.dir argv) Workflow.Response.frame?
            (.pure (.stop (internalStop "the adapter frame"))) fun
            | .ok d =>
              .pure
                (.inputs
                  ⟨⟨e.decl,
                      h
                        (FvdepCore.Hash.frame FvdepCore.Hash.Tag.specClosure.spelling
                          (FvdepCore.Index.Statuses.closureFiles (FvdepCore.Oracle.factsOf srcs)
                            M)),
                      none, none, some d⟩,
                    c.mf.library, profile⟩)
            | .error k => .pure (.stop (.infra .io s!"{s}: {k.detail}"))

/-- S1 per module: an older receipt = no source read; a proof entry = its current inputs; a
differential entry = its current inputs with the adapter frame (`diffInputs`). -/
def entryOut (h : ByteArray → String) (lk : Lock) (c : Ctx) (files : List (String × ByteArray))
    (i : Nat) (e : FvdepCore.Manifest.Entry) : Plan ModIn :=
  if !needs lk e then .pure .older
  else if isProof e then entryInputs h c files i e else diffInputs h c i e

/-- Each manifest module in order (`i` = its run namespace); an exit-2 cause ends no loop. -/
def loop (h : ByteArray → String) (lk : Lock) (c : Ctx) (files : List (String × ByteArray)) :
    Nat → List FvdepCore.Manifest.Entry → Plan (List (FvdepCore.Manifest.Entry × ModIn))
  | _, [] => .pure []
  | i, e :: es =>
    (entryOut h lk c files i e).bind fun o =>
      (loop h lk c files (i + 1) es).bind fun rest => .pure ((e, o) :: rest)

/-! ## The report (S2, J2) -/

/-- P6 + P7's inputs for a module: its read inputs, or (an older receipt, no source read) its
declaration under the current profile alone — P6 reads `olderProfile` from the profile first. -/
def inputsFor (c : Ctx) (e : FvdepCore.Manifest.Entry) : ModIn → Inputs
  | .inputs i => i
  | _ => ⟨⟨e.decl, "", none, none, none⟩, c.mf.library, profile⟩

/-- A module's status: its declaration + U2 P6's reason (`none` = delivered). -/
structure ModStatus where
  decl : Decl
  reason : Option StatusReason
  deriving DecidableEq

/-- S1 + S2: the report — each module without an exit-2 cause (manifest order) + its reason, the
exit-2 causes (manifest order), P5's first disagreement, whether a module is delivered (the
trusted line + field), the status snapshot's head (U11 S2), the exit (U2 P7; exit 2 with a cause).
-/
structure Report where
  modules : List ModStatus
  errs : List Stop
  disagreement : Option Disagreement
  delivered : Bool
  head : StatusHead
  exit : Exit

/-- S1: no lock — every manifest module `no lock entry`, exit 1 (an empty manifest: exit 0). -/
def absent (c : Ctx) : Report :=
  { modules := c.entries.map fun e => ⟨e.decl, some .noEntry⟩
    errs := []
    disagreement := none
    delivered := false
    head := c.head
    exit := if c.entries.isEmpty then .ok else .negative }

/-- S1: the lock disagrees with the manifest (U2 P5) — every module not delivered with it, exit 1,
nothing else read. -/
def disagree (c : Ctx) (ds : List Disagreement) : Report :=
  { modules := c.entries.map fun e => ⟨e.decl, some (.disagree ds)⟩
    errs := []
    disagreement := ds.head?
    delivered := false
    head := c.head
    exit := .negative }

/-- S1: the files agree — each module's reason = U2 P6 over its inputs + the effective status
snapshot's notices (P8: the record's observed notices, then the pin's), the exit = U2 P7 over every
module's inputs, exit 2 with an exit-2 cause. -/
def report (c : Ctx) (lk : Lock) (outs : List (FvdepCore.Manifest.Entry × ModIn)) : Report :=
  let ms :=
    outs.filterMap fun x =>
      match x.2 with
      | .stop _ => none
      | o => some ⟨x.1.decl, statusReason c.mf.manifest lk c.status (inputsFor c x.1 o)⟩
  let errs :=
    outs.filterMap fun x =>
      match x.2 with
      | .stop st => some st
      | _ => none
  { modules := ms
    errs
    disagreement := none
    delivered := ms.any fun m => m.reason.isNone
    head := c.head
    exit :=
      if errs.isEmpty then
        statusExit c.mf.policy c.mf.manifest lk c.status (outs.map fun x => inputsFor c x.1 x.2)
      else .failure }

/-! ### Text (tested presentation over the report) -/

/-- §3's reason texts. -/
def reasonText : StatusReason → String
  | .disagree ds =>
    s!"fvdep.lock and fvdep.toml disagree ({(ds.head?.map disagreementText).getD ""})"
  | .noEntry => "no lock entry"
  | .olderProfile => "the proof was checked under an older verification profile"
  | .stale cs => s!"lock entry is stale ({", ".intercalate (cs.map changeText)})"
  | .testEvidenceOnly => "test evidence only"
  | .retracted r => retractedText r

/-- S2: a module's line. -/
def line (m : ModStatus) : String :=
  let s := s!"{m.decl.module}@{m.decl.version}"
  match m.reason with
  | none => s!"DELIVERED {s} {m.decl.impl.getD ""}"
  | some r => s!"NOT DELIVERED {s}: {reasonText r}"

/-- S2 + S3: `status`'s trusted base = `check`'s + `lock-receipts` (every residue but the
differential arm's `oracle-driver` + `adapter-step` + the C arm's `c-shim`, `c-build` +
`bindings` + `fvdep-grow`'s `growth-io` + `http` + `admit`'s `verdict-store`, the ledger's order).
-/
def trustedIds : List String :=
  (FvdepCore.Trust.residues.map (·.1)).filter fun x =>
    x != "oracle-driver" && x != "adapter-step" && x != "c-shim" && x != "c-build" &&
      x != "bindings" &&
      x != "growth-io" &&
      x != "http" &&
      x != "verdict-store" &&
      x != "wasm-build" &&
      x != "wasm-runtime" &&
      x != "wasm-loader"

/-- S2 as text: stdout = each module's line (an empty manifest's disagreement: its one line), then
`Trusted base: …` (a delivered module) + the status line; stderr = each exit-2 cause's line; the
exit. -/
def present (r : Report) : List String × List String × UInt32 :=
  ((if r.modules.isEmpty then
        (r.disagreement.map fun d =>
            s!"fvdep.lock and fvdep.toml disagree ({disagreementText d})").toList
      else r.modules.map line) ++
      (if r.delivered then [s!"Trusted base: {", ".intercalate trustedIds}"] else []) ++
      [r.head.line],
    r.errs.map (·.line), r.exit.code)

/-! ### JSON (J2) -/

/-- §6's code of a status reason. -/
def reasonCode : StatusReason → FvdepCore.Doc.PublicCode
  | .olderProfile | .stale _ => .staleReceipt
  | .retracted _ => .retracted
  | .disagree _ | .noEntry | .testEvidenceOnly => .notDelivered

/-- §6's status module object (the reason's `detail` D1-clipped: a composed text, e.g. a
retraction's 64 KiB reason inside its sentence, stays a string schema 1 admits). -/
def ModStatus.toJson (m : ModStatus) : FvdepCore.Json.Value :=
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
            [("code", .str (reasonCode r).spelling),
              ("detail", .str (FvdepCore.Doc.clip (reasonText r)))]),
      ("version", .str (toString m.decl.version))]

/-- J2's default status `result` (no module reached the report). -/
def emptyResult : List (String × FvdepCore.Json.Value) :=
  [("disagreement", .null), ("modules", .arr [])]

/-- J2: the report's envelope before its layout check. -/
def envelopeOf (r : Report) : FvdepCore.Doc.Envelope :=
  { command := .status
    exit := r.exit
    error := r.errs.head?.map fun s => ⟨s.code, s.detail⟩
    result :=
      [("disagreement",
          match r.disagreement with
          | some d => .str (FvdepCore.Doc.clip (disagreementText d))
          | none => .null),
        ("modules", .arr (r.modules.map ModStatus.toJson))]
    status := r.head.state
    trusted := if r.delivered then trustedIds else [] }

/-- J2's layout check at the producer (status carries no receipt): outside schema 1's layout =
`internal`, exit 2, the default result, the effective status snapshot's head kept. -/
def envelope (r : Report) : FvdepCore.Doc.Envelope :=
  let e := envelopeOf r
  if e.wellFormed then e
  else
    { e with
      exit := .failure
      error := some ⟨.internal, "the --json document does not fit schema 1"⟩
      result := emptyResult
      status := keptState e.status
      trusted := [] }

/-- J1 + J2: a stop's envelope (no status reported). -/
def stopEnvelope (st : Stop) : FvdepCore.Doc.Envelope :=
  { command := .status
    exit := .failure
    error := some ⟨st.code, st.detail⟩
    result := emptyResult
    status := ⟨none, none, none⟩
    trusted := [] }

/-! ### The writes -/

/-- A stop: its line on stderr, exit 2; `--json` (J1): then its envelope, the last write. -/
def stopped (json : Bool) (st : Stop) : Plan UInt32 :=
  if json then
    .step (.err (lines [st.line])) fun _ =>
      .step (.outBytes (jsonLine (stopEnvelope st))) fun _ => .pure 2
  else FvdepCore.Index.Command.stop [st.line] 2

/-- S2's writes: text — stdout, then stderr when it holds a line; `--json` (J1) — that stderr,
then the envelope, the last write. -/
def finish (json : Bool) (r : Report) : Plan UInt32 :=
  if json then
    let last : Plan UInt32 :=
      .step (.outBytes (jsonLine (envelope r))) fun _ => .pure (envelope r).exit.code
    if (present r).2.1.isEmpty then last else .step (.err (lines (present r).2.1)) fun _ => last
  else
    .step (.out (lines (present r).1)) fun _ =>
      FvdepCore.Index.Command.stop (present r).2.1 (present r).2.2

/-- S1 after Q6: the absent lock, P5's disagreement, or the one capture of the modules that need
their inputs (none: no effect), each module, the report. -/
def body (h : ByteArray → String) (json : Bool) (c : Ctx) : Plan UInt32 :=
  match c.lock with
  | none => finish json (absent c)
  | some lk =>
    match agreement c.mf.manifest lk with
    | [] =>
      let mods := captureMods (c.entries.filter (needs lk))
      let go (files : List (String × ByteArray)) : Plan UInt32 :=
        (loop h lk c files 0 c.entries).bind fun outs => finish json (report c lk outs)
      if mods.isEmpty then go []
      else
        ask (.capture c.dir mods) Workflow.Response.capture?
          (stopped json (internalStop "the capture")) fun
          | .ok files => go files
          | .error d => stopped json (.infra .io d)
    | ds => finish json (disagree c ds)

/-- `fvdep status [--json]` (`h` = the digest function; IO: SHA-256 hex): Q1 → Q6 (`check`'s
chain, no capture stage), then `body`. -/
def plan (h : ByteArray → String) (lim : Limits) (a : Args) : Plan UInt32 :=
  (preflightWith (fun c => .pure (.ok c)) lim
        { ids := []
          json := a.json
          project := a.project }).bind
    fun
    | .error st => stopped a.json st
    | .ok c => body h a.json c

/-- Human-facing usage text of `fvdep status`. -/
def usage : String :=
  "Usage: fvdep status [--json] [--project <dir>]\n\n" ++
    "Shows whether each module of fvdep.toml is delivered.\n" ++
    "Compares fvdep.toml, fvdep.lock and the current sources.\n" ++
    "Does not rebuild modules or check proofs again.\n" ++
    "A module is delivered when fvdep.lock and fvdep.toml agree, when its proof\n" ++
    "receipt matches the current sources and verification profile, and when the\n" ++
    "library has not retracted it.\n" ++
    "Run \"fvdep lock\" to record new receipts.\n\n" ++
    "Options:\n" ++
    "  --json           Print the result as one JSON document (schema 1).\n" ++
    "  --project <dir>  Use the project in <dir> (before or after the command).\n" ++
    "  --help           Show this help.\n"

end FvdepCore.Workflow.Status

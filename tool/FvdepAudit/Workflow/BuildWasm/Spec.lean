import FvdepAudit.Wasm.Spec
import FvdepAudit.Workflow.Deliver.Spec
import FvdepCore.Workflow.BuildWasm

/-! `fvdep build-wasm <id>… [--name <name>] [--out <dir>]` written apart (contract
`docs/contracts/U21-wasm.md` B, D, R, Q, T, S, C, M, H, O, E): a complete run as a relation over the
observation answers, in B3's order — the stages shared with `build-lib` =
`FvdepAudit.Workflow.Deliver.Spec`'s relations: the preflight for the ids, D2 of each module by its
id's text, P1 + P2 once, then of each module U6's barrier → C5 → R → Q2 (`formsS`) → R3 → Q1; this
command's own: R4 (one content of a path), T (what is asked, the step, its answer), S6's one
decision + its lines, C (the step + C3's verdict), M, the clock, H (each field from its source),
O2's names + order + O5's lines. One part per module: from it alone come its row for the slice
+ for the exports that M reads for (`rowS`: its id, the name in its export, its symbol, whether it
can refuse, its own files), its line of the loader (`programsS`) + its entry of the record
(`recordS`). Shared with the shipped code, each under a claim of its own:
`union` (`unionExact`), `Slice.request`, `Slice.cut` + `Cut.text`, `Module.stop`, `encodeRecord`;
residue `wasm-build`: `Build.readAnswer`, `table`, `text`, `commands`, `verdict`, `Driver`; residue
`wasm-loader`: `Loader`. -/

namespace FvdepAudit.Workflow.BuildWasm.Spec

open Lean FvdepCore FvdepCore.Ids FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Ctx Limits)
open FvdepCore.Workflow.BuildWasm (Args Part Build Held union)
open FvdepCore.Workflow.Deliver (Delivered Bound Forms Tools)
open FvdepCore.Wasm
open FvdepAudit.CLib.Spec (stemS utf8S)
open FvdepAudit.Workflow.Deliver.Spec
open FvdepAudit.Workflow.Check.Spec (Evs Asked infraS stepS internalS subjectS statusHeadS
  headLineS)
open FvdepAudit.Index.Command.Spec (Out)

/-! ## The rows -/

/-- Q2: the form of an ABI shape; none = its refusal's words before the constant. -/
def formsS : Forms Shape := ⟨shapeOf, "build-wasm has no form for the shape"⟩

/-- R3's files of a module, each under its path `A/B.c`. -/
def filesS (p : Part) : List (String × ByteArray) :=
  p.bound.files.map fun f => ("/".intercalate f.1 ++ ".c", f.2)

/-- W2: a module's export. -/
def callS (m : ModuleId) : String := "fvdep_call_" ++ stemS m

/-- S1: a module's row — its id, the name in its export (S7's stem), the C symbol that Q1 bound,
whether its shape can refuse, the paths of its own files. -/
def rowS (p : Part) : Slice.Row :=
  ⟨toString p.job.e.decl.module, stemS p.job.e.decl.module, utf8S p.bound.binding.symbol,
    p.bound.form != .encoder, (filesS p).map (·.1)⟩

/-- `<id>@<ver>` of the module whose id's text is `id`. -/
def namedS (ps : List Part) (id : String) : String :=
  match ps.find? fun p => toString p.job.e.decl.module == id with
  | some p => subjectS p.job.e
  | none => id

/-! ## R4 -/

/-- Every file of every module, in the modules' order, with the id that holds it. -/
def heldS (ps : List Part) : List Held :=
  ps.flatMap fun p => (filesS p).map fun f => ⟨toString p.job.e.decl.module, f.1, f.2⟩

/-- Some `f` + a later `g` hold the path `path` in two contents. -/
def TwoS (fs : List Held) (path : String) : Prop :=
  ∃ f ∈ fs, ∃ g ∈ fs, f.path = path ∧ g.path = path ∧ f.bytes ≠ g.bytes

/-- R4 (`unionExact`): the files `files` = every path that some module holds, once, in the order of
the paths' texts, with the content that every holder has. -/
def UnionS (fs : List Held) (files : List (String × ByteArray)) : Prop :=
  (files.map (·.1)).Nodup ∧
    (files.map (·.1)).Pairwise (· ≤ ·) ∧
    (∀ p b, (p, b) ∈ files → ∃ f ∈ fs, f.path = p ∧ f.bytes = b) ∧
    ∀ f ∈ fs, (f.path, f.bytes) ∈ files

/-- R4: `path` = the first path by its text that two modules hold in two contents; `one` = the id of
the first that holds it, `two` = the first after it whose bytes differ. -/
def DiffersS (fs : List Held) (path one two : String) : Prop :=
  (∃ a f b g c,
      fs = a ++ f :: b ++ g :: c ∧
        f.path = path ∧
        g.path = path ∧
        f.id = one ∧
        g.id = two ∧
        (∀ x ∈ a, x.path ≠ path) ∧
        (∀ x ∈ b, x.path = path → x.bytes = f.bytes) ∧ g.bytes ≠ f.bytes) ∧
    ∀ p, TwoS fs p → path ≤ p

/-! ## The lines -/

/-- T3, S4: exit 2; R5, S5: `NOT BUILT`, exit 1. -/
def StoppedS (ps : List Part) (st : Slice.Stop) (evs : Evs) (code : UInt32) : Prop :=
  match st with
  | .missed n =>
    Halted (infraS .internal s!"the toolchain C step missed {Slice.nameText n}") [] evs code
  | .form path what =>
    let module := ((cModuleS path).map (".".intercalate ·)).getD path
    Halted (infraS .internal s!"the C of {module} has a form fvdep cannot slice: {what}") [] evs
      code
  | .clash id other n =>
    Refused (namedS ps id)
      (s!"its compiled code and that of {other} both define {Slice.nameText n}; " ++
        "build the two as two modules")
      [] evs code
  | .lacks id n =>
    Refused (namedS ps id) s!"fvdep's WebAssembly runtime has no {Slice.nameText n}" [] evs code

/-- C + W6: the recipe's id, the runtime's. -/
def recipeS : String := "fvdep/wasm-build/1"

def runtimeS : String := "fvdep/wasm-runtime/1"

/-- O5's lines (the trusted base = `status`'s: every residue but the differential arm's, the C
arm's, this delivery's own, `fvdep-grow`'s + `admit`'s). -/
def builtLinesS (b : Build) : List String :=
  [s!"Built {b.out}/{b.name ++ ".wasm"} for " ++
      ", ".intercalate (b.parts.map fun p => subjectS p.job.e),
    s!"Trusted base: {", ".intercalate
        ((FvdepCore.Trust.residues.map (·.1)).filter fun x =>
          x != "oracle-driver" && x != "adapter-step" && x != "c-shim" && x != "c-build" &&
            x != "bindings" && x != "growth-io" && x != "http" && x != "verdict-store" &&
              x != "wasm-build" && x != "wasm-runtime" && x != "wasm-loader")}",
    s!"WebAssembly delivery also trusts: wasm-build ({recipeS}: Lean's compiler, clang, " ++
      s!"wasm-ld), wasm-runtime ({runtimeS}: tested, not proven), wasm-loader (tested, " ++
      "not proven), the engine that runs it",
    "The module imports nothing, so under WebAssembly's rules it reaches no file, " ++
      "no network, no clock and no source of randomness",
    headLineS (statusHeadS b.c)]

/-! ## H + O2 -/

/-- What the loader + its types say of each module: its id + version, its export, its form. -/
def programsS (b : Build) : List Loader.Program :=
  b.parts.map fun p =>
    ⟨toString p.job.e.decl.module, toString p.job.e.decl.version, callS p.job.e.decl.module,
      p.bound.form⟩

/-- H1: the record of the three files — `built` = the clock, `fvdep` = this fvdep's version,
`library_commit` = the manifest's pin, a row for each module in their order (its id, the digest of
its delivered receipt's canonical J text, its shape's constant, its version), the build's name, the
verification profile, the digests of the bytes written. -/
def recordS (h : ByteArray → String) (b : Build) (t : String) (wasm loader types : ByteArray) :
    Record :=
  ⟨t, Fvdep.version, toString b.c.mf.library, h loader,
    b.parts.map fun p =>
      ⟨toString p.job.e.decl.module, h (FvdepCore.Json.print p.job.receipt.toJson),
        toString p.bound.abi, toString p.job.e.decl.version⟩,
    b.name, h types, FvdepCore.Judge.verification.id, h wasm⟩

/-- The clock, then the loader, its types + the record, then O2: the module, the loader, the types,
the record last, then O5's lines, exit 0. -/
def StampRun (h : ByteArray → String) (b : Build) (wasm : ByteArray) : Evs → UInt32 → Prop :=
  ClockedRun fun t =>
    let loader := (Loader.loaderText b.name (programsS b)).toUTF8
    let types := (Loader.typesText b.name (programsS b)).toUTF8
    PublishRun "build-wasm" b.out ".fvdep-wasm.lock" (b.name ++ ".wasm.json")
      [(b.name ++ ".wasm", wasm), (b.name ++ ".mjs", loader), (b.name ++ ".d.mts", types)]
      (encodeRecord (recordS h b t wasm loader types)) fun evs code =>
      evs = [(.out (Out (builtLinesS b)), .done)] ∧ code = 0

/-! ## C + M -/

/-- C1 + C3 + M1: the step over the closed view + the one C text of the slice, then its verdict: a
compile or link failure = `internal` + its first diagnostic as a detail line, another frame =
`internal`, a step fault = U5's class; built = the module file framed: its bytes read for exactly
the exports of the modules, any other form = `internal`; then the clock. -/
def CStepRun (h : ByteArray → String) (b : Build) (view : String) (s : Slice.Cut) (evs : Evs)
    (code : UInt32) : Prop :=
  let file := b.name ++ ".wasm"
  Asked
    (.cbuild b.parts.length view [("fvdep_wasm", FvdepCore.Wasm.Build.text s)]
      (FvdepCore.Wasm.Build.commands file))
    Workflow.Response.cbuild evs fun cb rest =>
    match cb with
    | .error k =>
      Halted (infraS (stepS k.code) s!"the WebAssembly build step: {k.detail}") [] rest code
    | .ok r =>
      match FvdepCore.Wasm.Build.verdict file (r.framed.map (·.1)) r.result with
      | some (.failed d) =>
        Halted (infraS .internal "the WebAssembly build step failed")
          ["  detail: " ++ FvdepCore.Profile.cutDetail d] rest code
      | some (.internal d) => Halted (infraS .internal d) [] rest code
      | some (.infra c d) =>
        Halted (infraS (stepS c) s!"the WebAssembly build step: {d}") [] rest code
      | some (.toolchain d) => Halted (infraS .toolchain d) [] rest code
      | none =>
        match r.framed.lookup file with
        | none => Halted (internalS "the WebAssembly build's frame") [] rest code
        | some wasm =>
          match Module.stop (b.parts.map fun p => callS p.job.e.decl.module) wasm.data.toList with
          | some what => Halted (infraS .internal s!"the built module {what}") [] rest code
          | none => StampRun h b wasm rest code

/-! ## R4, T, S6 -/

/-- T2 + T3's answer, then S6's one decision over every C file: the modules' own, then those of
Lean's library, which stand among every module's files. -/
def EmitRun (h : ByteArray → String) (b : Build) (view : String) (files : List (String × ByteArray))
    (r : Except FvdepCore.Oracle.Cause ByteArray) (evs : Evs) (code : UInt32) : Prop :=
  match r with
  | .error k => Halted (infraS (stepS k.code) k.detail) [] evs code
  | .ok bytes =>
    match FvdepCore.Wasm.Build.readAnswer bytes with
    | none =>
      Halted (infraS .internal "the toolchain C step gave an answer fvdep cannot read") [] evs code
    | some (.differs m) =>
      Halted (infraS .toolchain s!"the source of {m} does not give the installed module") [] evs
        code
    | some (.absent m) =>
      Halted (infraS .toolchain s!"the toolchain holds no source of {m}") [] evs code
    | some (.made found made) =>
      let rows :=
        b.parts.map fun p => { rowS p with paths := (filesS p).map (·.1) ++ made.map (·.1) }
      match Slice.cut FvdepCore.Wasm.Build.table found (files ++ made) rows with
      | .error st => StoppedS b.parts st evs code
      | .ok s => CStepRun h b view s evs code

/-- R4, then T: fvdep's program over the toolchain alone, asked the names of `requestExact`. -/
def JoinRun (h : ByteArray → String) (b : Build) (view : String) (evs : Evs) (code : UInt32) :
    Prop :=
  match union (heldS b.parts) with
  | .error (path, one, two) =>
    Halted (infraS .internal s!"the C file {path} differs between {one} and {two}") [] evs code
  | .ok files =>
    match Slice.request files (b.parts.map rowS) with
    | .error st => StoppedS b.parts st evs code
    | .ok names =>
      Asked
        (.evaluate b.parts.length "" Driver.driverText (FvdepCore.Wasm.Build.requestText names) 600)
        Workflow.Response.evaluate evs fun r rest => EmitRun h b view files r rest code

/-! ## Every module in turn -/

/-- D2 of each module, one after the other, then `K` with all of them. -/
def DeliveriesRun (h : ByteArray → String) (c : Ctx) :
    Nat →
      List FvdepCore.Manifest.Entry → (List Delivered → Evs → UInt32 → Prop) → Evs → UInt32 → Prop
  | _, [], K => K []
  | i, e :: es, K => DeliveryRun h c i e fun j => DeliveriesRun h c (i + 1) es fun js => K (j :: js)

/-- U6's barrier → C5 → R → Q2 → R3 → Q1 of each module, one after the other, then `K`. -/
def RebuildsRun (h : ByteArray → String) (lim : Limits) (fp : String) :
    Nat → List Delivered → (List Part → Evs → UInt32 → Prop) → Evs → UInt32 → Prop
  | _, [], K => K []
  | i, j :: js, K =>
    BarrierRun h lim formsS fp i j fun x =>
      RebuildsRun h lim fp (i + 1) js fun ps => K (⟨j, x⟩ :: ps)

/-- B3: the preflight for the ids, D2 of each module by its id's text, P1 + P2, the rebuild of each,
then R4 → T → S6 → C → M → the clock → H → O2 → O5. -/
def BuildWasmRun (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs) (code : UInt32) :
    Prop :=
  FrontRun "build-wasm" lim a.ids a.project a.out
    (fun c es out =>
      DeliveriesRun h c 0 es fun js =>
        PinsRun fun t =>
          RebuildsRun h lim t.fp 0 js fun ps => JoinRun h ⟨c, a.name, out, ps⟩ t.view)
    evs code

/-! ## The trace claims' vocabulary -/

/-- B3 (`buildWasmAllowed`): an effect kind `fvdep build-wasm` may issue (a whitelist of effect
constructors; their arguments = `BuildWasmRun`'s) — the shared stages' (`FrontAllowed`), step T, the
C step, the clock, O2's directory, lock, removal + replaces, an output; no phase 2, kernel, adapter,
`replace` of a project file or writer lock. -/
def BuildWasmAllowed (e : FvdepCore.Eff) : Prop :=
  FrontAllowed e ∨
    (∃ i v d r s, e = .workflow (.evaluate i v d r s)) ∨
    (∃ i v fs cs, e = .workflow (.cbuild i v fs cs)) ∨
    e = .workflow .clock ∨ OutWrite e ∨ ∃ s, e = .out s

/-- B3 (`buildWasmNoWriteBeforeBuilt`): before `pre`'s end, a C step answered built — the module
file `<name>.wasm` framed alone — with bytes that M1 reads as a module that imports nothing +
exports the calls of `ids` alone, + the clock answered in UTC. -/
def BuiltBefore (name : String) (ids : List ModuleId) (pre : Evs) : Prop :=
  (∃ i v fs cs b wasm calls,
      (.workflow (.cbuild i v fs cs), .workflow (.cbuild (.ok b))) ∈ pre ∧
        FvdepCore.Wasm.Build.verdict (name ++ ".wasm") (b.framed.map (·.1)) b.result = none ∧
        b.framed.lookup (name ++ ".wasm") = some wasm ∧
        (∀ n, n ∈ calls ↔ ∃ m ∈ ids, n = callS m) ∧ Module.stop calls wasm.data.toList = none) ∧
    ∃ t, (.workflow .clock, .workflow (.clock t)) ∈ pre ∧ FvdepAudit.Doc.Spec.UtcText t

/-- B1's token state: (the ids read so far, `--name`, `--out`, `--project`). -/
abbrev WasmToks := List ModuleId × Option String × Option String × Option String

/-- B1: the tokens after `build-wasm`, from a state to the final one — `--name <name>`, `--out
<dir>` (`<dir>` nonempty, not starting with `-`) + a command-local `--project <dir>`, each once, any
other token a module id (U2's, no `@<ver>`) that did not stand before, any order. -/
inductive BuildWasmTokens : WasmToks → List String → WasmToks → Prop
  | done (a : WasmToks) : BuildWasmTokens a [] a
  |
  name (ids : List ModuleId) (o p : Option String) (b : WasmToks) (n : String)
    (rest : List String) :
    BuildWasmTokens (ids, some n, o, p) rest b →
      BuildWasmTokens (ids, none, o, p) ("--name" :: n :: rest) b
  |
  out (ids : List ModuleId) (n p : Option String) (b : WasmToks) (d : String) (rest : List String) :
    d ≠ "" →
      d.startsWith "-" = false →
      BuildWasmTokens (ids, n, some d, p) rest b →
      BuildWasmTokens (ids, n, none, p) ("--out" :: d :: rest) b
  |
  project (ids : List ModuleId) (n o : Option String) (b : WasmToks) (d : String)
    (rest : List String) :
    BuildWasmTokens (ids, n, o, some d) rest b →
      BuildWasmTokens (ids, n, o, none) ("--project" :: d :: rest) b
  |
  id (ids : List ModuleId) (n o p : Option String) (b : WasmToks) (s : String) (m : ModuleId)
    (rest : List String) :
    s ≠ "--name" →
      s ≠ "--out" →
      s ≠ "--project" →
      ModuleId.parse s = some m →
      m ∉ ids →
      BuildWasmTokens (ids ++ [m], n, o, p) rest b → BuildWasmTokens (ids, n, o, p) (s :: rest) b

/-- B1: a well-formed `build-wasm` line — `build-wasm` + its tokens from the empty state, or a
leading `--project <dir>` + `build-wasm` + tokens without one of their own; at least one id; the
build's name = `--name`'s, or the default that one id has (`BuildNameS`). -/
def BuildWasmLine (args : List String) (a : Args) : Prop :=
  a.ids ≠ [] ∧
    ∃ n,
      FvdepAudit.Wasm.Spec.BuildNameS n a.ids a.name ∧
        ((∃ rest,
            args = "build-wasm" :: rest ∧
              BuildWasmTokens ([], none, none, none) rest (a.ids, n, a.out, a.project)) ∨
          ∃ d rest,
            args = "--project" :: d :: "build-wasm" :: rest ∧
              BuildWasmTokens ([], none, none, none) rest (a.ids, n, a.out, none) ∧
              a.project = some d)

end FvdepAudit.Workflow.BuildWasm.Spec

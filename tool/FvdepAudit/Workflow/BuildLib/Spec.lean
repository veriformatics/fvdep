import FvdepAudit.Workflow.Deliver.Spec
import FvdepCore.Workflow.BuildLib

/-! `fvdep build-lib <id> [--out <dir>]` written apart (contract `docs/contracts/U9-clib.md` B, D,
R, Q, C, O, H, E): a complete run as a relation over the observation answers, in B2's order — the
stages shared with `build-wasm` = `FvdepAudit.Workflow.Deliver.Spec`'s relations, here for the one
module; this command's own: Q4's result class (`formsS`), C (the step + C3's verdict), the clock, H
(the header + the record, each field from its source), O2's names + order (the header, the module
library, the helper, the record last) + O5's lines. Shared with the shipped code: the C library's
pure core (`resultClass`, `encodeRecord`: their claims; `headerText`: H1's tested presentation;
`Recipe.commands` + `Recipe.verdict`: residue `c-build`). -/

namespace FvdepAudit.Workflow.BuildLib.Spec

open Lean FvdepCore FvdepCore.Ids FvdepCore.Evidence FvdepCore.Status FvdepCore.Workflow
open FvdepCore.Workflow.Check (Limits)
open FvdepCore.Workflow.BuildLib (Args)
open FvdepCore.Workflow.Deliver (Delivered Bound Forms Tools)
open FvdepCore.CLib
open FvdepAudit.Workflow.Deliver.Spec
open FvdepAudit.Workflow.Check.Spec (Evs Asked infraS stepS internalS subjectS statusHeadS
  headLineS)
open FvdepAudit.Index.Command.Spec (Out)

/-! ## The texts + names -/

/-- Q4: the result class of an ABI shape; none = its refusal's words before the constant. -/
def formsS : Forms ResultClass := ⟨resultClass, "build-lib has no C binding for the shape"⟩

/-- H2: the ABI shape constant's last component. -/
def shapeS : Name → String
  | .str _ s => s
  | n => toString n

/-- O2's fixed names (A2): the shim's helper, the record, the lock file; S1's shim id. -/
def helperS : String := "libfvdep_shim.so.1"

def recordS : String := "fvdep-build.json"

def lockS : String := ".fvdep-build.lock"

def shimS : String := "fvdep/c-shim/2"

/-- O2's header name (A2: `fvdep_<m>.h`, `<m>` = S7's stem). -/
def headerS (m : ModuleId) : String := s!"fvdep_{FvdepAudit.CLib.Spec.stemS m}.h"

/-- O2's module library name (A2: `libfvdep_<m>.so`). -/
def libS (m : ModuleId) : String := s!"libfvdep_{FvdepAudit.CLib.Spec.stemS m}.so"

/-- O5's lines (the trusted base = `status`'s: every residue but the differential arm's, the C
arm's, `fvdep-grow`'s + `admit`'s; S1's host premises beside the C-ABI claim). -/
def builtLinesS (j : Delivered) (out shape root : String) : List String :=
  [s!"Built {out}/{libS j.e.decl.module} for {subjectS j.e} ({shape})",
    s!"Trusted base: {", ".intercalate
        ((FvdepCore.Trust.residues.map (·.1)).filter fun x =>
          x != "oracle-driver" && x != "adapter-step" && x != "c-shim" && x != "c-build" &&
            x != "bindings" && x != "growth-io" && x != "http" &&
              x != "verdict-store" &&
              x != "wasm-build" && x != "wasm-runtime" && x != "wasm-loader")}",
    s!"C-ABI delivery also trusts: c-shim ({shimS}), c-build, your binding glue",
    s!"Loading needs the Lean runtime {root}/lib/lean/libleanshared.so beside the library " ++
      "or on the loader path",
    "Supported hosts: the normal loader only (no dlmopen, no replaced helper or runtime), " ++
      "exactly that runtime file, and no Lean code in the process except fvdep C libraries",
    headLineS (statusHeadS j.c)]

/-! ## The clock, H, O2 -/

/-- The clock, then H1's header + H2's record — `built` = the clock, `header` + `library` = the
digests of the bytes written, `module` + `version` = the manifest's, `receipt` = the digest of the
delivered receipt's canonical J text (no LF), `shape` = the ABI constant's last component,
`verification_profile` = the receipt's —, then O2: the header, the module library, the helper, the
record, each under its literal name (S7's stem), then O5's lines, exit 0. -/
def StampRun (h : ByteArray → String) (j : Delivered) (abi : Name) (out root : String)
    (lib helper : ByteArray) : Evs → UInt32 → Prop :=
  ClockedRun fun t =>
    let m := j.e.decl.module
    let header := (headerText m (toString j.e.decl.version) (shapeS abi)).toUTF8
    PublishRun "build-lib" out lockS recordS [(headerS m, header), (libS m, lib), (helperS, helper)]
      (encodeRecord
        ⟨t, h header, h lib, toString m, h (FvdepCore.Json.print j.receipt.toJson), shapeS abi,
          j.receipt.common.profile, toString j.e.decl.version⟩)
      fun evs code => evs = [(.out (Out (builtLinesS j out (shapeS abi) root)), .done)] ∧ code = 0

/-! ## C -/

/-- C1 + C3: the step over the closed view + every `.c` of the closure (C2's commands for the
binding + its class), then C3's verdict over its observation + the framed paths (`Recipe.verdict`:
residue `c-build`): a compile or link failure = `internal` + its first diagnostic as a detail line
(J4's cap), another frame = `internal`, a step fault = U5's class; built = the helper + the module
library framed, then the clock. -/
def CStepRun (h : ByteArray → String) (j : Delivered) (out : String) (t : Tools)
    (x : Bound ResultClass) (evs : Evs) (code : UInt32) : Prop :=
  let lib := libS j.e.decl.module
  let files := x.files.map fun f => (".".intercalate f.1, f.2)
  let cmds := Recipe.commands (files.map (·.1)) j.e.decl.module x.binding x.form shimId
  Asked (.cbuild 0 t.view files cmds) Workflow.Response.cbuild evs fun cb rest =>
    match cb with
    | .error k => Halted (infraS (stepS k.code) s!"the C build step: {k.detail}") [] rest code
    | .ok b =>
      match Recipe.verdict [helperS, lib] (b.framed.map (·.1)) b.result with
      | some (.failed d) =>
        Halted (infraS .internal "the C build step failed")
          ["  detail: " ++ FvdepCore.Profile.cutDetail d] rest code
      | some (.internal d) => Halted (infraS .internal d) [] rest code
      | some (.infra c d) => Halted (infraS (stepS c) s!"the C build step: {d}") [] rest code
      | some (.toolchain d) => Halted (infraS .toolchain d) [] rest code
      | none =>
        match b.framed.lookup helperS, b.framed.lookup lib with
        | some helper, some l => StampRun h j x.abi out t.root l helper rest code
        | _, _ => Halted (internalS "the C build's frame") [] rest code

/-! ## The run -/

/-- B2: the preflight for `a.id` alone, D2, P1 + P2, U6's barrier → C5 → R → Q4 → R3 → Q, C + the
rest. -/
def BuildLibRun (h : ByteArray → String) (lim : Limits) (a : Args) (evs : Evs) (code : UInt32) :
    Prop :=
  FrontRun "build-lib" lim [a.id] a.project a.out
    (fun c es out evs code =>
      match es with
      | [e] =>
        DeliveryRun h c 0 e
          (fun j => PinsRun fun t => BarrierRun h lim formsS t.fp 0 j (CStepRun h j out t)) evs code
      | _ => Halted (internalS "the manifest entry") [] evs code)
    evs code

/-! ## The trace claims' vocabulary -/

/-- B2 (`buildLibAllowed`): an effect kind `fvdep build-lib` may issue (a whitelist of effect
constructors; their arguments — `--out` + O2's file names — are `BuildLibRun`'s) — the shared
stages' (`FrontAllowed`), the C step, the clock, O2's directory, lock, removal + replaces, an
output; no phase 2, kernel, adapter, `replace` of a project file or writer lock. -/
def BuildLibAllowed (e : FvdepCore.Eff) : Prop :=
  FrontAllowed e ∨
    (∃ i v fs cs, e = .workflow (.cbuild i v fs cs)) ∨
    e = .workflow .clock ∨ OutWrite e ∨ ∃ s, e = .out s

/-- B2 (`buildLibNoWriteBeforeBuilt`): before `pre`'s end, the C step of module `m` answered built
(C3's verdict over its observation passes: exactly the helper + the module library framed) + the
clock answered in UTC. -/
def BuiltBefore (m : ModuleId) (pre : Evs) : Prop :=
  (∃ v fs cs b,
      (.workflow (.cbuild 0 v fs cs), .workflow (.cbuild (.ok b))) ∈ pre ∧
        Recipe.verdict [helperS, libS m] (b.framed.map (·.1)) b.result = none) ∧
    ∃ t, (.workflow .clock, .workflow (.clock t)) ∈ pre ∧ FvdepAudit.Doc.Spec.UtcText t

/-- B1's token state: (the module id, `--out`, `--project`). -/
abbrev LibToks := Option ModuleId × Option String × Option String

/-- B1 + U11 P1 + U8 A3: the tokens after `build-lib`, from a state to the final one — `--out
<dir>` once (`<dir>` nonempty, not starting with `-`), one command-local `--project <dir>`, one
operand = the module id (U2's, no `@<ver>`), any order. -/
inductive BuildLibTokens : LibToks → List String → LibToks → Prop
  | done (a : LibToks) : BuildLibTokens a [] a
  |
  out (m : Option ModuleId) (p : Option String) (b : LibToks) (d : String) (rest : List String) :
    d ≠ "" →
      d.startsWith "-" = false →
      BuildLibTokens (m, some d, p) rest b → BuildLibTokens (m, none, p) ("--out" :: d :: rest) b
  |
  project (m : Option ModuleId) (o : Option String) (b : LibToks) (d : String)
    (rest : List String) :
    BuildLibTokens (m, o, some d) rest b → BuildLibTokens (m, o, none) ("--project" :: d :: rest) b
  |
  operand (o p : Option String) (b : LibToks) (s : String) (x : ModuleId) (rest : List String) :
    s ≠ "--out" →
      s ≠ "--project" →
      ModuleId.parse s = some x →
      BuildLibTokens (some x, o, p) rest b → BuildLibTokens (none, o, p) (s :: rest) b

/-- B1 + U11 P1 + U8 A3: a well-formed `build-lib` line — `build-lib` + its tokens from the empty
state holding the module id, or a leading `--project <dir>` + `build-lib` + tokens holding the id
+ no command-local `--project`. -/
def BuildLibLine (args : List String) (a : Args) : Prop :=
  (∃ rest,
      args = "build-lib" :: rest ∧
        BuildLibTokens (none, none, none) rest (some a.id, a.out, a.project)) ∨
    ∃ d rest,
      args = "--project" :: d :: "build-lib" :: rest ∧
        BuildLibTokens (none, none, none) rest (some a.id, a.out, none) ∧ a.project = some d

end FvdepAudit.Workflow.BuildLib.Spec

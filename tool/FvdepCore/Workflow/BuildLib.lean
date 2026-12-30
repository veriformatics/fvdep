import FvdepCore.Workflow.Deliver

/-! `fvdep build-lib <id> [--out <dir>] [--project <dir>]` as a plan (contract
`docs/contracts/U9-clib.md` B, D, R, Q, C, O, H, E): the stages shared with `build-wasm` =
`FvdepCore.Workflow.Deliver`, in B2's order — the preflight for the one module, D2, P1 + P2, U6's
barrier, C5, R, Q4's result class, R3, Q; then this command's own: C (the step + C3's verdict), the
clock, H (the header + the record), O2, O5's lines. Every eligibility check precedes O2's first
effect (O2's own checks follow its `mkdir`); `fvdep.toml`, `fvdep.lock` + the project's sources are
never written. Every text message = one line through interface §1's line rule. -/

namespace FvdepCore.Workflow.BuildLib

open Lean FvdepCore FvdepCore.Ids FvdepCore.Status FvdepCore.Workflow.Check
open FvdepCore.Workflow.Deliver
open FvdepCore.CLib
open FvdepCore.Index.Command (lines)

/-- B1: a parsed `build-lib` line — the module id, `--out <dir>` (`none` = `fvdep-build` in the
project directory); `project` = `--project`'s directory (U11 P1; `none` = the nearest
`fvdep.toml`). -/
structure Args where
  id : ModuleId
  out : Option String := none
  project : Option String := none
  deriving DecidableEq, Repr

def word : String := "build-lib"

/-- Q4: this command's form of an ABI shape = its result class. -/
def forms : Forms ResultClass := ⟨resultClass, "build-lib has no C binding for the shape"⟩

/-- H2: an ABI shape constant's last component (`encoder`, `decoder`). -/
def shapeWord (abi : Name) :
    String := match abi with
  | .str _ s => s
  | _ => toString abi

/-- O5: the lines after the record's replace, exit 0. -/
def built (j : Delivered) (out shape root : String) : Plan UInt32 :=
  .step
    (.out
      (lines
        [s!"Built {out}/{libraryFile j.e.decl.module} for {subjectOf j.e} ({shape})",
          s!"Trusted base: {", ".intercalate FvdepCore.Workflow.Status.trustedIds}",
          s!"C-ABI delivery also trusts: c-shim ({shimId}), c-build, your binding glue",
          s!"Loading needs the Lean runtime {root}/lib/lean/libleanshared.so beside the library " ++
            "or on the loader path",
          "Supported hosts: the normal loader only (no dlmopen, no replaced helper or runtime), " ++
            "exactly that runtime file, and no Lean code in the process except fvdep C libraries",
          j.c.head.line]))
    fun _ => .pure 0

/-- The clock, then H1's header + H2's record over the built bytes (every digest + the record's
bytes before O2's first write), then O2: the header, the module library, the helper, the record. -/
def stamp (h : ByteArray → String) (j : Delivered) (abi : Name) (out root : String)
    (lib helper : ByteArray) : Plan UInt32 :=
  clocked fun t =>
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
    publish word out lockFile recordFile
      [(headerFile j.e.decl.module, header), (libraryFile j.e.decl.module, lib),
        (helperFile, helper)]
      (encodeRecord r) (built j out shape root)

/-! ## C: the C step -/

/-- C1 + C3: the step over the closed view → C3's verdict over P5's observation + the framed paths
(exactly the helper + the module library = built; a compile or link failure = `internal` + its
first diagnostic line; another frame = `internal`; a step fault = U5's class), then the clock. -/
def cStep (h : ByteArray → String) (j : Delivered) (out : String) (t : Tools)
    (x : Bound ResultClass) : Plan UInt32 :=
  let lib := libraryFile j.e.decl.module
  let files := x.files.map fun f => (".".intercalate f.1, f.2)
  let cmds := Recipe.commands (files.map (·.1)) j.e.decl.module x.binding x.form shimId
  ask (.cbuild 0 t.view files cmds) Workflow.Response.cbuild? (halt (internalStop "the C build"))
    fun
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
        | some helper, some l => stamp h j x.abi out t.root l helper
        | _, _ => halt (internalStop "the C build's frame")

/-- `fvdep build-lib <id> [--out <dir>] [--project <dir>]` (`h` = the digest function; IO: SHA-256
hex). -/
def plan (h : ByteArray → String) (lim : Limits) (a : Args) : Plan UInt32 :=
  front word lim [a.id] a.project a.out fun c es out =>
    match es with
    | [e] => delivery h c 0 e fun j => pins fun t => barrier h lim forms t.fp 0 j (cStep h j out t)
    | _ => halt (internalStop "the manifest entry")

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

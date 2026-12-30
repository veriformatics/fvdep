import Fvdep.Version
import FvdepCore.Wasm.Build
import FvdepCore.Wasm.Driver
import FvdepCore.Wasm.Loader
import FvdepCore.Wasm.Module
import FvdepCore.Workflow.Deliver

/-! `fvdep build-wasm <id>… [--name <name>] [--out <dir>] [--project <dir>]` as a plan (contract
`docs/contracts/U21-wasm.md` B, D, R, Q, T, S, C, M, H, O, E). The stages shared with `build-lib` =
`FvdepCore.Workflow.Deliver`: the preflight, D2 of every module one after the other, the pins once,
then each module's barrier, C5, phase 1, form + binding. Then over all of them: R4 (one content of a
path), T (the C of Lean's own library), S6's one decision, C (the step + C3's verdict), M (the
linked bytes), the clock, H (the loader, its types, the record), O2, O5's lines. The modules stand
in the order of their ids' texts from D1 on; T + C carry the place after the last one. -/

namespace FvdepCore.Workflow.BuildWasm

open Lean FvdepCore FvdepCore.Ids FvdepCore.Status FvdepCore.Workflow.Check
open FvdepCore.Workflow.Deliver
open FvdepCore.Wasm
open FvdepCore.CLib (bytesOf cModule callName)
open FvdepCore.Index.Command (lines)

/-- B1: a parsed `build-wasm` line — the module ids (at least one, none twice), the build's name
(`--name`, or the default for one id), `--out <dir>` (`none` = `fvdep-build` in the project
directory), `--project`'s directory (`none` = the nearest `fvdep.toml`). -/
structure Args where
  ids : List ModuleId
  name : String
  out : Option String := none
  project : Option String := none
  deriving DecidableEq, Repr

def word : String := "build-wasm"

/-- Q2: this command's own table of shapes. -/
def shapes : Forms Shape := ⟨shapeOf, "build-wasm has no form for the shape"⟩

/-- A module of the build: what D2 found, what R + Q found. -/
structure Part where
  job : Delivered
  bound : Bound Shape

/-- S1's row of a module: the id, the name in its export, its C symbol, whether it can refuse, the
files that its names are read in. -/
def Part.files (p : Part) : List Slice.File :=
  p.bound.files.map fun f => ("/".intercalate f.1 ++ ".c", f.2)

def Part.row (p : Part) : Slice.Row :=
  { id := toString p.job.e.decl.module
    name := FvdepCore.CLib.stem p.job.e.decl.module
    symbol := bytesOf p.bound.binding.symbol
    refuses := p.bound.form.refuses
    paths := p.files.map (·.1) }

/-- The module's subject (`<id>@<ver>`) behind a row's id. -/
def subject (ps : List Part) (id : String) : String :=
  match ps.find? (·.row.id == id) with
  | some p => subjectOf p.job.e
  | none => id

/-! ## R4 -/

/-- A C file with the id that holds it. -/
structure Held where
  id : String
  path : String
  bytes : ByteArray

/-- R4 for one path: its content; an error = the first id that holds it, the first after it whose
bytes differ. -/
def content (fs : List Held) (path : String) : Except (String × String × String) Slice.File :=
  match fs.filter (·.path == path) with
  | [] => .ok (path, .empty)
  | f :: rest =>
    match rest.find? (·.bytes != f.bytes) with
    | some g => .error (path, f.id, g.id)
    | none => .ok (path, f.bytes)

/-- R4: every path once, by its text, with its one content; else the first path with two. -/
def union (fs : List Held) : Except (String × String × String) (List Slice.File) :=
  ((fs.map (·.path)).eraseDups.mergeSort fun a b => decide (a ≤ b)).mapM (content fs)

def held (ps : List Part) : List Held :=
  ps.flatMap fun p => p.files.map fun f => ⟨p.row.id, f.1, f.2⟩

/-! ## The stops of S6 -/

/-- T3, S4: exit 2; R5, S5: `NOT BUILT`, exit 1. -/
def sliceStop (ps : List Part) : Slice.Stop → Plan UInt32
  | .missed n => halt (.infra .internal s!"the toolchain C step missed {Slice.nameText n}")
  | .form path what =>
    let module := ((cModule path).map (".".intercalate ·)).getD path
    halt (.infra .internal s!"the C of {module} has a form fvdep cannot slice: {what}")
  | .clash id other n =>
    notBuilt (subject ps id)
      (s!"its compiled code and that of {other} both define {Slice.nameText n}; " ++
        "build the two as two modules")
  | .lacks id n =>
    notBuilt (subject ps id) s!"fvdep's WebAssembly runtime has no {Slice.nameText n}"

/-! ## H + O -/

/-- What the stages after the preflight carry. -/
structure Build where
  c : Ctx
  name : String
  out : String
  parts : List Part

/-- O5's lines, exit 0. -/
def built (b : Build) : Plan UInt32 :=
  .step
    (.out
      (lines
        [s!"Built {b.out}/{moduleFile b.name} for " ++
            ", ".intercalate (b.parts.map fun p => subjectOf p.job.e),
          s!"Trusted base: {", ".intercalate FvdepCore.Workflow.Status.trustedIds}",
          s!"WebAssembly delivery also trusts: wasm-build ({recipeId}: Lean's compiler, clang, " ++
            s!"wasm-ld), wasm-runtime ({runtimeId}: tested, not proven), wasm-loader (tested, " ++
            "not proven), the engine that runs it",
          "The module imports nothing, so under WebAssembly's rules it reaches no file, " ++
            "no network, no clock and no source of randomness",
          b.c.head.line]))
    fun _ => .pure 0

/-- H1's record of the three files. -/
def recordOf (h : ByteArray → String) (b : Build) (t : String) (wasm loader types : ByteArray) :
    Record :=
  { built := t
    fvdep := Fvdep.version
    libraryCommit := toString b.c.mf.library
    loader := h loader
    modules :=
      b.parts.map fun p =>
        { module := toString p.job.e.decl.module
          receipt := h (FvdepCore.Json.print p.job.receipt.toJson)
          shape := toString p.bound.abi
          version := toString p.job.e.decl.version }
    name := b.name
    types := h types
    verificationProfile := FvdepCore.Judge.verification.id
    wasm := h wasm }

/-- The clock → the loader, its types + the record (every byte before O2's first write) → O2, O5. -/
def stamp (h : ByteArray → String) (b : Build) (wasm : ByteArray) : Plan UInt32 :=
  clocked fun t =>
    let programs :=
      b.parts.map fun p =>
        { id := toString p.job.e.decl.module
          version := toString p.job.e.decl.version
          call := callName p.job.e.decl.module
          shape := p.bound.form : Loader.Program }
    let loader := (Loader.loaderText b.name programs).toUTF8
    let types := (Loader.typesText b.name programs).toUTF8
    publish word b.out lockFile (recordFile b.name)
      [(moduleFile b.name, wasm), (loaderFile b.name, loader), (typesFile b.name, types)]
      (encodeRecord (recordOf h b t wasm loader types)) (built b)

/-! ## C + M -/

/-- C1 + C3: the step over the closed view → C3's verdict; M1 over the framed bytes; then the clock.
-/
def cStep (h : ByteArray → String) (b : Build) (view : String) (s : Slice.Cut) : Plan UInt32 :=
  let file := moduleFile b.name
  ask (.cbuild b.parts.length view [(Build.unit, Build.text s)] (Build.commands file))
    Workflow.Response.cbuild? (halt (internalStop "the WebAssembly build")) fun
    | .error k => halt (.infra (stepCode k.code) s!"the WebAssembly build step: {k.detail}")
    | .ok cb =>
      match Build.verdict file (cb.framed.map (·.1)) cb.result with
      | some (.failed d) =>
        halt (.infra .internal "the WebAssembly build step failed")
          ["  detail: " ++ FvdepCore.Profile.cutDetail d]
      | some (.internal d) => halt (.infra .internal d)
      | some (.infra code d) => halt (.infra (stepCode code) s!"the WebAssembly build step: {d}")
      | some (.toolchain d) => halt (.infra .toolchain d)
      | none =>
        match cb.framed.lookup file with
        | none => halt (internalStop "the WebAssembly build's frame")
        | some wasm =>
          match Module.stop (Build.calls s.rows) wasm.data.toList with
          | some what => halt (.infra .internal s!"the built module {what}")
          | none => stamp h b wasm

/-! ## R4, T, S6 -/

/-- T's answer, then S6's one decision over every C file. -/
def afterEmit (h : ByteArray → String) (b : Build) (view : String) (files : List Slice.File) :
    Except FvdepCore.Oracle.Cause ByteArray → Plan UInt32
  | .error k => halt (.infra (stepCode k.code) k.detail)
  | .ok bytes =>
    match Build.readAnswer bytes with
    | none => halt (.infra .internal "the toolchain C step gave an answer fvdep cannot read")
    | some (.differs m) =>
      halt (.infra .toolchain s!"the source of {m} does not give the installed module")
    | some (.absent m) => halt (.infra .toolchain s!"the toolchain holds no source of {m}")
    | some (.made found made) =>
      match
        Slice.cut Build.table found (files ++ made)
          (Build.withMade made (b.parts.map Part.row)) with
      | .error st => sliceStop b.parts st
      | .ok s => cStep h b view s

/-- R4, then T over the names that the programs use + none of their files defines. -/
def assemble (h : ByteArray → String) (b : Build) (view : String) : Plan UInt32 :=
  match union (held b.parts) with
  | .error (path, one, two) =>
    halt (.infra .internal s!"the C file {path} differs between {one} and {two}")
  | .ok files =>
    match Slice.request files (b.parts.map Part.row) with
    | .error st => sliceStop b.parts st
    | .ok names =>
      ask (.evaluate b.parts.length "" Driver.driverText (Build.requestText names) Driver.deadline)
        Workflow.Response.evaluate? (halt (internalStop "the toolchain C step"))
        (afterEmit h b view files)

/-! ## Every module in turn -/

/-- D2 of each module in order, then `k` with all of them. -/
def deliveries (h : ByteArray → String) (c : Ctx) :
    Nat → List FvdepCore.Manifest.Entry → (List Delivered → Plan UInt32) → Plan UInt32
  | _, [], k => k []
  | i, e :: es, k => delivery h c i e fun j => deliveries h c (i + 1) es fun js => k (j :: js)

/-- U6's barrier → C5 → phase 1 → its form + binding, of each module in order, then `k`. -/
def rebuilds (h : ByteArray → String) (lim : Limits) (fp : String) :
    Nat → List Delivered → (List Part → Plan UInt32) → Plan UInt32
  | _, [], k => k []
  | i, j :: js, k =>
    barrier h lim shapes fp i j fun x => rebuilds h lim fp (i + 1) js fun ps => k (⟨j, x⟩ :: ps)

/-- `fvdep build-wasm <id>…` (`h` = the digest function; IO: SHA-256 hex). -/
def plan (h : ByteArray → String) (lim : Limits) (a : Args) : Plan UInt32 :=
  front word lim a.ids a.project a.out fun c es out =>
    deliveries h c 0 es fun js =>
      pins fun t => rebuilds h lim t.fp 0 js fun ps => assemble h ⟨c, a.name, out, ps⟩ t.view

/-- Human-facing usage text of `fvdep build-wasm`. -/
def usage : String :=
  "Usage: fvdep build-wasm <id>... [--name <name>] [--out <dir>] [--project <dir>]\n\n" ++
    "Builds one WebAssembly module from the proven implementations of one or more\n" ++
    "modules of fvdep.toml. It runs in browsers and in Node.js and imports nothing.\n" ++
    "Each module must have shape abi and must be delivered: run \"fvdep lock\" first.\n" ++
    "Writes the module, a JavaScript loader, its types and a build record.\n" ++
    "fvdep.toml and fvdep.lock do not change. fvdep's own cache can change.\n\n" ++
    "Options:\n" ++
    "  --name <name>    Name the files <name>.wasm, <name>.mjs, <name>.d.mts and\n" ++
    "                   <name>.wasm.json: a lowercase letter, then lowercase letters,\n" ++
    "                   digits, _ or -, at most 64 characters. Needed for two or more\n" ++
    "                   modules (default for one: fvdep_ and its id with _ for .).\n" ++
    "  --out <dir>      Write to <dir> (default: fvdep-build in the project\n" ++
    "                   directory). A relative <dir> starts at the current directory.\n" ++
    "  --project <dir>  Use the project in <dir> (before or after the command).\n" ++
    "  --help           Show this help.\n"

end FvdepCore.Workflow.BuildWasm

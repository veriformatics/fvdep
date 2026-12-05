import FvdepCore.CLib
import FvdepCore.Phase

/-! Recipe `fvdep/c-build/1` (contract `docs/contracts/U9-clib.md` C1–C3; residue `c-build`:
tested): the C step's commands, the step helper's arguments + the step's verdict. Every path lies
in the step's layout — P2's closed view at `/fvdep/sysroot`, the closure's C at
`/fvdep/src/c/<A/B>.c`, the shim's sources at `/fvdep/src/shim/`, objects under
`/fvdep/work/obj/`, the two libraries under `/fvdep/work/out/` — so U5 R1's cwd (`/fvdep/src`)
never matters. -/

namespace FvdepCore.CLib.Recipe

open FvdepCore.CLib

def leanc : String := "/fvdep/sysroot/bin/leanc"

def obj (n : String) : String := "/fvdep/work/obj/" ++ n ++ ".o"

def out (f : String) : String := "/fvdep/work/out/" ++ f

/-- C1: closure module `A.B`'s C inside the step. -/
def source (module : String) : String := "/fvdep/src/c/" ++ FvdepCore.Phase.stem module ++ ".c"

def shim (f : String) : String := "/fvdep/src/shim/" ++ f

/-- C2: the closure in compile order, module names ascending (byte order: `String`'s order is the
code points', which UTF-8 keeps). -/
def order (mods : List String) : List String := mods.mergeSort fun a b => decide (a ≤ b)

/-- C2: closure module `i` (its place in `order`) → `obj/<i>.o`. -/
def compileClosure (i : Nat) (module : String) : List String :=
  [leanc, "-c", "-O3", "-DNDEBUG", source module, "-o", obj (toString i)]

/-- C2: the flags fvdep's own two sources take beside the closure's. -/
def ownFlags : List String := ["-std=gnu11", "-Wall", "-Wextra", "-Werror"]

def idDefine (id : String) : String := "-DFVDEP_SHIM_ID=\"" ++ id ++ "\""

/-- C2 + S1: the stub's parameters — `<m>`, the bound symbol, the initializer, the result class
(`Option ByteArray` = 1), the shim id. -/
def stubDefines (m : String) (b : Binding) (c : ResultClass) (id : String) : List String :=
  ["-DFVDEP_M=" ++ m, "-DFVDEP_FN=" ++ b.symbol, "-DFVDEP_INIT=" ++ b.init,
    "-DFVDEP_OPTION=" ++ (if c == .optBytes then "1" else "0"), idDefine id]

def compileStub (m : String) (b : Binding) (c : ResultClass) (id : String) : List String :=
  [leanc, "-c", "-O3", "-DNDEBUG"] ++ ownFlags ++ stubDefines m b c id ++
    [shim "fvdep_stub.c", "-o", obj "stub"]

/-- C2: the shared helper's object (`test` = N's test-only controls, never shipped). -/
def compileHelper (id : String) (test : Bool) : List String :=
  [leanc, "-c", "-O3", "-DNDEBUG"] ++ ownFlags ++ [idDefine id] ++
    (if test then ["-DFVDEP_SHIM_TEST"] else []) ++
    [shim "fvdep_shim.c", "-o", obj "shim"]

/-- C2: every link's tail (S1, S5). -/
def linkFlags (soname : String) : List String :=
  ["-Wl,-soname," ++ soname, "-Wl,-z,defs", "-Wl,-z,nodelete", "-Wl,-rpath,$ORIGIN"]

def linkHelper : List String :=
  [leanc, "-shared", "-o", out helperFile, obj "shim", "-lleanshared"] ++ linkFlags helperFile

/-- C2: the module library — the closure's `n` objects in order, the stub, the helper + the
runtime. -/
def linkModule (n : Nat) (lib : String) : List String :=
  [leanc, "-shared", "-o", out lib] ++ (List.range n).map (fun i => obj (toString i)) ++
    [obj "stub", "-L/fvdep/work/out", "-l:" ++ helperFile, "-lleanshared"] ++
    linkFlags lib

/-- C2's commands for module `m` over its closure's modules `mods`: each closure module, the
stub, the helper, the helper's link, the module's link. -/
def commands (mods : List String) (m : FvdepCore.Ids.ModuleId) (b : Binding) (c : ResultClass)
    (id : String) : List (List String) :=
  let ms := order mods
  ((List.range ms.length).zip ms).map (fun p => compileClosure p.1 p.2) ++
    [compileStub (stem m) b c id, compileHelper id false, linkHelper,
      linkModule ms.length (libraryFile m)]

/-- N: the helper alone (`fvdep-dev clib helper`). -/
def helperCommands (id : String) (test : Bool) : List (List String) :=
  [compileHelper id test, linkHelper]

/-- C1: the step helper's arguments — the two output directories, the per-file cap, every command
but the last as `--run <k> …` (U5 R8), the last after `--`. -/
def helperArgs (fileCap : Nat) (cmds : List (List String)) : List String :=
  ["--mkdir", "obj", "--mkdir", "out", "--file-bytes", toString fileCap] ++
    cmds.dropLast.flatMap (fun c => "--run" :: toString c.length :: c) ++
    "--" :: cmds.getLastD []

/-- C3: the step's deadline (seconds; the dev seam may override it). -/
def deadline : Nat := 120

/-- C1 + C3 + P2: the C build's faults — a pin refusal (`toolchain`), a compile or link failure (its
first diagnostic line: `internal` + `  detail:`), a frame other than C1's (`internal`), a step fault
(U5's classes). -/
inductive Fault where
  | toolchain (detail : String)
  | failed (diagnostic : String)
  | internal (detail : String)
  | infra (code : FvdepCore.Evidence.Infra) (detail : String)
  deriving DecidableEq, Repr

/-- C1 + C3: the step's verdict over P5's observation of it + the paths it framed — exit 0 with
exactly `want` framed = built; a nonzero exit = a compile or link failure (its first diagnostic
line); exit 0 with another frame = `internal`; any other fault = U5's class. -/
def verdict (want framed : List String) (r : FvdepCore.Phase.StepResult) : Option Fault :=
  match FvdepCore.Phase.stepVerdict .exportStep r with
  | .pass =>
    if order framed == order want then none
    else
      some
        (.internal
          (s!"the C build step framed {", ".intercalate framed}; " ++
            s!"expected {", ".intercalate want}"))
  | .failed d => some (.failed d)
  | .infra code d => some (.infra code d)

end FvdepCore.CLib.Recipe

import FvdepCore.CLib
import FvdepCore.Json.Print
import FvdepCore.Oracle.Resolve
import FvdepIO.CLib
import FvdepIO.Phase
import FvdepIO.Tools

/-! `fvdep-dev clib` (contract `docs/contracts/U9-clib.md` N): `qualify --impl <constant>
<c file>…` = Q's reader alone over phase-1 C files, each file's module = its path below the working
directory (`A/B.c` = `A.B`, the phase-1 IR layout): stdout = the bound symbol, its form + the
initializer (exit 0), or Q5's line (exit 2). `helper [--test] [--id <id>] <dir>` = the shared
helper alone through the C step (`--test`: N's test-only controls) into `<dir>`; `build` = the
C step over a directory of closure C (U9-D1's seam: D2 routes the command); `recipe` = the
commands `build` would run, one JSON array per line (P2's qualification: `tools/clib-native.sh`). -/

namespace FvdepDev.CLib

open FvdepCore.CLib FvdepCore.CLib.Recipe

/-- The module a phase-1 C file holds: its path relative to the working directory, `.c` dropped,
each `/` a name separator (the phase-1 IR layout); none for another path. -/
def moduleOf (p : String) : Option Lean.Name :=
  if p.endsWith ".c" then
    let comps := (String.ofList p.toList.dropLast.dropLast).splitOn "/"
    if comps.any fun c => c.isEmpty || c == "." || c == ".." then none
    else some (comps.foldl Lean.Name.str .anonymous)
  else none

def formWord : Form → String
  | .direct => "direct"
  | .boxed => "boxed"

def usage : String :=
  "Usage: fvdep-dev clib qualify --impl <constant> <c file>...\n" ++
    "       fvdep-dev clib helper [--test] [--id <id>] <dir>\n" ++
    "       fvdep-dev clib build --impl <constant> --abi <constant> --id <id> --out <dir> " ++
    "[--deadline <s>] <c root>\n" ++
    "       fvdep-dev clib recipe --impl <constant> --abi <constant> --id <id> <c root>\n"

def qualifyFiles (impl : String) (paths : List String) : IO UInt32 := do
  let mut fs : Array (Lean.Name × ByteArray) := #[]
  for p in paths do
    let b ← IO.FS.readBinFile p
    match moduleOf p with
    | some m =>
      fs := fs.push (m, b)
    | none =>
      IO.eprintln s!"fvdep-dev: {p} is no module path (<A>/<B>.c below the working directory)"
      return 2
  match qualify (FvdepCore.Oracle.nameOf impl) fs.toList with
  | .ok b =>
    IO.println s!"{b.symbol} {formWord b.form} {b.init}"
    return 0
  | .error w =>
    IO.println s!"the compiled implementation {impl} has no form fvdep can bind: {w}"
    return 2

def fail (line : String) : IO UInt32 := do
  IO.eprintln line
  return 2

def faultLine : Fault → String
  | .toolchain d => s!"infra toolchain: {d}"
  | .internal d => s!"infra internal: {d}"
  | .infra c d => s!"infra {FvdepIO.Cache.infraText c}: {d}"

/-- T1 + P1 + P2 for a C step: bwrap, the toolchain, the helper copy, the fingerprint = `v1`'s, the
native pins observed afresh, the closed view → `k`; each failure = its `infra` line, exit 2. -/
def withView (k : FvdepIO.Cache.Env → System.FilePath → IO UInt32) : IO UInt32 := do
  let some r ← FvdepIO.Tools.cacheRoot | fail "infra io: no cache directory"
  let bwrap ←
    match ← FvdepIO.Tools.preflightBwrap with
    | .ok b =>
      pure b
    | .error why =>
      return ← fail s!"infra tool_missing: {why}"
  let run ← FvdepIO.Phase.runDir r
  try
    let (sys, fp) ←
      match ← FvdepIO.Tools.tools r run with
      | .ok x =>
        pure x
      | .error why =>
        return ← fail s!"infra tool_missing: {why}"
    if let some why := fingerprintStop FvdepCore.Judge.v1 fp then
      return ← fail s!"infra toolchain: {why}"
    if let some p := nativeStop Native.manifest (← FvdepIO.CLib.observe sys Native.manifest) then
      return ← fail s!"infra toolchain: {p} differs from the pinned toolchain file"
    let e ← FvdepIO.Tools.env r run {} bwrap sys (run / "step") fp
    match ← FvdepIO.CLib.resolve e sys Native.manifest with
    | .error f =>
      fail (faultLine f)
    | .ok view =>
      k e view
  finally
    if ← run.pathExists then
      IO.FS.removeDirAll run

/-- Writes the framed libraries into `dir` + prints `<file> <sha256>` per file. -/
def emit (dir : System.FilePath) (files : List (String × ByteArray)) : IO UInt32 := do
  IO.FS.createDirAll dir
  for (name, bytes) in files.mergeSort fun a b => decide (a.1 ≤ b.1) do
    IO.FS.writeBinFile (dir / name) bytes
    IO.println s!"{name} {FvdepIO.Hash.sha256Hex bytes}"
  return 0

def helper (test : Bool) (id dir : String) : IO UInt32 :=
  withView fun e view => do
    match ← FvdepIO.CLib.build e view [] (helperCommands id test) [helperFile] { deadline } with
    | .error f =>
      fail (faultLine f)
    | .ok files =>
      emit dir files

/-- A directory of closure C: every `.c` below `root` with its module (the phase-1 layout). -/
partial def cFiles (root : System.FilePath) (rel : String := "") :
    IO (List (Lean.Name × ByteArray)) := do
  let mut acc := []
  for d in ← (if rel.isEmpty then root else root / rel).readDir do
    let r := if rel.isEmpty then d.fileName else rel ++ "/" ++ d.fileName
    if (← d.path.symlinkMetadata).type == .dir then
      acc := acc ++ (← cFiles root r)
    else
      if let some m := moduleOf r then
        acc := acc ++ [(m, ← IO.FS.readBinFile d.path)]
  return acc

/-- Q + Q4 over a closure directory: the module id, the binding, the result class, the files. -/
def plan (impl abi id root : String) :
    IO
      (Except String
        (FvdepCore.Ids.ModuleId × Binding × ResultClass × List (String × ByteArray))) :=
  do
  let some mid := FvdepCore.Ids.ModuleId.parse id | return .error s!"{id} is no module id"
  let some cls := resultClass (FvdepCore.Oracle.nameOf abi)
    | return .error s!"build-lib has no C binding for the shape {abi}"
  let fs ← cFiles root
  match qualify (FvdepCore.Oracle.nameOf impl) fs with
  | .error w =>
    return .error s!"the compiled implementation {impl} has no form fvdep can bind: {w}"
  | .ok b =>
    return .ok (mid, b, cls, fs.map fun f => (f.1.toString, f.2))

def build (impl abi id out root : String) (secs : Nat) : IO UInt32 := do
  match ← plan impl abi id root with
  | .error why =>
    fail why
  | .ok (mid, b, cls, fs) =>
    IO.println s!"binding {b.symbol} {formWord b.form} {b.init}"
    withView fun e view => do
        let cmds := commands (fs.map (·.1)) mid b cls shimId
        match
          ←
            FvdepIO.CLib.build e view fs cmds [helperFile, libraryFile mid]
                { deadline := secs } with
        | .error f =>
          fail (faultLine f)
        | .ok files =>
          emit out files

def recipe (impl abi id root : String) : IO UInt32 := do
  match ← plan impl abi id root with
  | .error why =>
    fail why
  | .ok (mid, b, cls, fs) =>
    for c in commands (fs.map (·.1)) mid b cls shimId do
      IO.println (String.fromUTF8! (FvdepCore.Json.print (.arr (c.map .str))))
    return 0

def run : List String → IO UInt32
  | "qualify" :: "--impl" :: impl :: p :: ps => qualifyFiles impl (p :: ps)
  | ["helper", dir] => helper false shimId dir
  | ["helper", "--test", dir] => helper true shimId dir
  | ["helper", "--test", "--id", id, dir] => helper true id dir
  | ["helper", "--id", id, dir] => helper false id dir
  | ["build", "--impl", impl, "--abi", abi, "--id", id, "--out", out, root] =>
    build impl abi id out root deadline
  | ["build", "--impl", impl, "--abi", abi, "--id", id, "--out", out, "--deadline", s, root] =>
    match s.toNat? with
    | some n => if 0 < n then build impl abi id out root n else fail usage
    | none => fail usage
  | ["recipe", "--impl", impl, "--abi", abi, "--id", id, root] => recipe impl abi id root
  | _ => do
    IO.eprint usage
    return 2

end FvdepDev.CLib

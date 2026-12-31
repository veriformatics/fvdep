import FvdepCore.Wasm.Build
import FvdepCore.Wasm.Driver
import FvdepCore.Wasm.Module
import FvdepDev.CLib
import FvdepDev.WasmNumbers
import FvdepIO.Oracle

/-! `fvdep-dev wasm` (contract `docs/contracts/U21-wasm.md` N1): the parts of `build-wasm` one by
one. A `<row>` = `<id>=<name>=<symbol>=<0|1>`: a program, the name in its export, its C symbol,
whether it can refuse; it sees every C file that the command gets. Exit 2 = a stop, its line on
stderr.

- `emit <names> <dir>` = step T alone: the C of the toolchain's modules that the names of the file
`<names>` need (one a line) → `<dir>/<A/B>.c`; stdout = the names that those files must define. -
`slice --row <row>… <c file>…` = R5 + S alone: stdout = the slice's C text + the entry's lines,
stderr = its numbers. - `make --name <name> --row <row>… --out <dir> <c root>` = T, S, C + M over
the C files below `<c root>` → `<dir>/<name>.wasm`, beside it `<name>.c` = the text that was
compiled. - `recipe <name>` = C2's commands, one JSON array a line. - `module <file> <export>…` =
M1's reader alone: `ok`, or what is wrong. - `numbers <Number.c>` = the runtime's `digits.c` from
Lean's C of its arithmetic (contract U27 C1). -/

namespace FvdepDev.Wasm

open FvdepCore.CLib (bytesOf)
open FvdepCore.Wasm FvdepCore.Wasm.CText FvdepCore.Wasm.Slice
open FvdepDev.CLib (fail)

def usage : String :=
  "Usage: fvdep-dev wasm emit <names file> <dir>\n" ++
    "       fvdep-dev wasm slice --row <row>... <c file>...\n" ++
    "       fvdep-dev wasm make --name <name> --row <row>... --out <dir> <c root>\n" ++
    "       fvdep-dev wasm recipe <name>\n" ++
    "       fvdep-dev wasm module <file> <export>...\n" ++
    "       fvdep-dev wasm numbers <Number.c>\n" ++
    "<row> = <id>=<name>=<symbol>=<0|1>\n"

def rowOf (paths : List String) (s : String) : Option Row :=
  match s.splitOn "=" with
  | [id, name, symbol, r] => some ⟨id, name, bytesOf symbol, r == "1", paths⟩
  | _ => none

def stopLine : Stop → String
  | .missed n => s!"missed {nameText n}"
  | .form p w => s!"form {p}: {w}"
  | .clash a b n => s!"clash {a} {b} {nameText n}"
  | .lacks id n => s!"lacks {id} {nameText n}"

/-- The options before the files. -/
structure Options where
  name : String := ""
  rows : List String := []
  out : String := ""
  rest : List String := []

def options (o : Options) : List String → Options
  | "--name" :: n :: rest => options { o with name := n } rest
  | "--row" :: r :: rest => options { o with rows := o.rows ++ [r] } rest
  | "--out" :: d :: rest => options { o with out := d } rest
  | rest => { o with rest }

def numbers (files : Nat) (s : Cut) (bytes ms : Nat) : String :=
  s!"{files} files, {s.kept.length} definitions, {s.start.length} constants, " ++
    s!"{bytes} bytes in {ms} ms"

def slicing (rows paths : List String) : IO UInt32 := do
  let some rows := rows.mapM (rowOf paths) | fail usage
  let files ← paths.mapM fun (f : String) => return (f, ← IO.FS.readBinFile f)
  let begun ← IO.monoMsNow
  match cut Build.table [] files rows with
  | .error e =>
    fail (stopLine e)
  | .ok s =>
    let out := packed (s.text ++ s.entries)
    (← IO.getStdout).write out
    IO.eprintln (numbers files.length s out.size ((← IO.monoMsNow) - begun))
    return 0

/-- T: the names that the toolchain's files must define + those files, or its line. -/
def made (e : FvdepIO.Cache.Env) (names : List Bytes) :
    IO (Except String (List Bytes × List File)) := do
  match
    ←
      FvdepIO.Oracle.program e e.run (e.run / "wasm") "" Driver.driverText (Build.requestText names)
          Driver.deadline with
  | .error c =>
    return .error s!"infra {FvdepIO.Cache.infraText c.code}: {c.detail}"
  | .ok b =>
    match Build.readAnswer b with
    | some (.made found files) =>
      return .ok (found, files)
    | some (.differs m) =>
      return .error s!"differs {m}"
    | some (.absent m) =>
      return .error s!"absent {m}"
    | none =>
      return .error "the answer has no form fvdep reads"

def writeAll (dir : System.FilePath) (files : List File) : IO Unit :=
  for (p, b) in files do
    let f := dir / p
    IO.FS.createDirAll (f.parent.getD dir)
    IO.FS.writeBinFile f b

def emit (names dir : String) : IO UInt32 := do
  let asked := ((← IO.FS.readFile names).splitOn "\n").filter (· != "")
  FvdepDev.CLib.withView fun e _ => do
      match ← made e (asked.map bytesOf) with
      | .error why =>
        fail why
      | .ok (found, files) =>
        writeAll dir files
        for n in found do
          IO.println (nameText n)
        return 0

def make (o : Options) (root : String) : IO UInt32 := do
  let own : List File :=
    (← FvdepDev.CLib.cFiles root).map fun f => (FvdepCore.Phase.stem f.1.toString ++ ".c", f.2)
  let some rows := o.rows.mapM (rowOf (own.map (·.1))) | fail usage
  let names ←
    match request own rows with
    | .error e =>
      return ← fail (stopLine e)
    | .ok names =>
      pure names
  FvdepDev.CLib.withView fun e view => do
      let begun ← IO.monoMsNow
      match ← made e names with
      | .error why =>
        fail why
      | .ok (found, files) =>
        let there ← IO.monoMsNow
        IO.eprintln s!"T: {names.length} names, {files.length} files in {there - begun} ms"
        match cut Build.table found (own ++ files) (Build.withMade files rows) with
        | .error e =>
          fail (stopLine e)
        | .ok s =>
          let text := Build.text s
          IO.eprintln (numbers (own.length + files.length) s text.size ((← IO.monoMsNow) - there))
          writeAll o.out [(o.name ++ ".c", text)]
          let file := o.name ++ ".wasm"
          match
            ←
              FvdepIO.CLib.step e view [(Build.unit, text)] (Build.commands file)
                  { deadline := FvdepCore.CLib.Recipe.deadline } with
          | .error why =>
            fail s!"infra sandbox_setup: {why}"
          | .ok (r, framed) =>
            if let some f := Build.verdict file (framed.map (·.1)) r then
              return ← fail (FvdepDev.CLib.faultLine f)
            for (_, b) in framed do
              if let some why := Module.stop (Build.calls s.rows) b.data.toList then
                return ← fail why
            writeAll o.out framed
            for (p, b) in framed do
              IO.println s!"{p} {b.size} {FvdepIO.Hash.sha256Hex b}"
            return 0

def recipe (name : String) : IO UInt32 := do
  for c in Build.commands (name ++ ".wasm") do
    IO.println (String.fromUTF8! (FvdepCore.Json.print (.arr (c.map .str))))
  return 0

def module (file : String) (calls : List String) : IO UInt32 := do
  match Module.stop calls (← IO.FS.readBinFile file).data.toList with
  | none =>
    IO.println "ok"
    return 0
  | some why =>
    fail why

def run (args : List String) : IO UInt32 :=
  match args with
  | ["emit", names, dir] => emit names dir
  | "slice" :: rest =>
    let o := options {} rest
    slicing o.rows o.rest
  | "make" :: rest =>
    let o := options {} rest
    match o.name, o.out, o.rest with
    | "", _, _ => fail usage
    | _, "", _ => fail usage
    | _, _, [root] => make o root
    | _, _, _ => fail usage
  | ["recipe", name] => recipe name
  | "module" :: file :: calls => module file calls
  | ["numbers", file] => FvdepDev.WasmNumbers.run file
  | _ => fail usage

end FvdepDev.Wasm

import FvdepCore.Wasm.Module
import FvdepCore.Wasm.Slice

/-! `fvdep-dev wasm` (contract `docs/contracts/U21-wasm.md` N1): `slice --table <functions.tsv>
--row <id>=<name>=<symbol>=<0|1>… <c file>…` = R5 + S alone over C files, each program with every
file: stdout = the slice's C text + the entry's lines (exit 0) or the stop (exit 2), stderr = its
numbers; `module <file> <export>…` = M1's reader alone: `ok` (exit 0) or what is wrong (exit 2). -/

namespace FvdepDev.Wasm

open FvdepCore.Wasm FvdepCore.Wasm.CText FvdepCore.Wasm.Slice

def usage : String :=
  "Usage: fvdep-dev wasm slice --table <functions.tsv> --row <id>=<name>=<symbol>=<0|1>... " ++
    "<c file>...\n" ++
    "       fvdep-dev wasm module <file> <export>...\n"

def bytes (s : String) : Bytes := s.toUTF8.data.toList

/-- `c/wasm/functions.tsv`: a function, a tab, the missing one behind it. -/
def tableOf (s : String) : Table :=
  s.splitOn "\n" |>.foldl (init := ∅) fun t l =>
    match l.splitOn "\t" with
    | [n, m] => t.insert (bytes n) (bytes m)
    | _ => t

def rowOf (paths : List String) (s : String) : Option Row :=
  match s.splitOn "=" with
  | [id, name, symbol, r] => some ⟨id, name, bytes symbol, r == "1", paths⟩
  | _ => none

def stopLine : Stop → String
  | .missed n => s!"missed {nameText n}"
  | .form p w => s!"form {p}: {w}"
  | .clash a b n => s!"clash {a} {b} {nameText n}"
  | .lacks id n => s!"lacks {id} {nameText n}"

def fail (line : String) : IO UInt32 := do
  IO.eprintln line
  return 2

def slicing (table : String) (rows files : List String) : IO UInt32 := do
  let t := tableOf (← IO.FS.readFile table)
  let some rows := rows.mapM (rowOf files) | fail "a row = <id>=<name>=<symbol>=<0|1>"
  let mut found := []
  for f in files do
    found := (f, ← IO.FS.readBinFile f) :: found
  let begun ← IO.monoMsNow
  match cut t [] found.reverse rows with
  | .error e =>
    fail (stopLine e)
  | .ok s =>
    let out := packed (s.text ++ s.entries)
    (← IO.getStdout).write out
    let done ← IO.monoMsNow
    IO.eprintln
        s!"{files.length} files, {s.kept.length} definitions, {s.start.length} constants, \
      {out.size} bytes in {done - begun} ms"
    return 0

def module (file : String) (calls : List String) : IO UInt32 := do
  match Module.stop calls (← IO.FS.readBinFile file).data.toList with
  | none =>
    IO.println "ok"
    return 0
  | some why =>
    fail why

/-- The options before the files. -/
def options : List String → Option String → List String → Option String × List String × List String
  | "--table" :: t :: rest, _, rows => options rest (some t) rows
  | "--row" :: r :: rest, t, rows => options rest t (r :: rows)
  | rest, t, rows => (t, rows.reverse, rest)

def run (args : List String) : IO UInt32 :=
  match args with
  | "slice" :: rest =>
    match options rest none [] with
    | (some t, rows, files) => slicing t rows files
    | _ => fail usage
  | "module" :: file :: calls => module file calls
  | _ => fail usage

end FvdepDev.Wasm

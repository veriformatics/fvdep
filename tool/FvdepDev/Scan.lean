import FvdepCore.Json.Print
import FvdepCore.Scan.Toml

/-! `fvdep-dev scan toml [--summary] <file>…` (contract U12 M + Q: development evidence, never
shipped): each file through M's reader → one line `<file>\taccept\t<tree as J text>`
(`--summary`: the tree's node count + depth in place of its text) or
`<file>\trefuse\tline L column C: <cause>`. -/

namespace FvdepDev.Scan

open FvdepCore.Scan

/-- A TOML tree as JSON (members in order). -/
partial def tomlJson : Toml.Value → FvdepCore.Json.Value
  | .str s => .str s
  | .int n => .int n
  | .bool b => .bool b
  | .arr xs => .arr (xs.map tomlJson)
  | .tbl kvs => .obj (kvs.map fun kv => (kv.1, tomlJson kv.2))

/-- A tree's node count + depth (a scalar 1 node, depth 1). -/
partial def measure : Toml.Value → Nat × Nat
  | .arr xs =>
    xs.foldl
      (fun (acc : Nat × Nat) x =>
        let m := measure x;
        (acc.1 + m.1, max acc.2 (m.2 + 1)))
      (1, 1)
  | .tbl kvs =>
    kvs.foldl
      (fun (acc : Nat × Nat) kv =>
        let m := measure kv.2;
        (acc.1 + m.1, max acc.2 (m.2 + 1)))
      (1, 1)
  | _ => (1, 1)

def usage : String := "usage: fvdep-dev scan toml [--summary] <file>...\n"

def run (args : List String) : IO UInt32 := do
  let (summary, files) :=
    match args with
    | "toml" :: "--summary" :: fs => (true, fs)
    | "toml" :: fs => (false, fs)
    | _ => (false, [])
  if !(args.head? == some "toml") || files.isEmpty then
    IO.eprint usage
    return 2
  for f in files do
    let b ← IO.FS.readBinFile f
    match Toml.read b with
    | .ok t =>
      if summary then
        let m := measure t
        IO.println s!"{f}\taccept\t{m.1} {m.2}"
      else
        IO.println s!"{f}\taccept\t{(String.fromUTF8? (FvdepCore.Json.print (tomlJson t))).getD ""}"
    | .error r =>
      IO.println s!"{f}\trefuse\tline {r.line} column {r.col}: {r.cause}"
  return 0

end FvdepDev.Scan

import FvdepCore.Json.Print
import FvdepCore.Scan.Cargo
import FvdepCore.Scan.Lake
import FvdepCore.Scan.Npm
import FvdepCore.Scan.Pnpm
import FvdepCore.Scan.Toml
import FvdepCore.Scan.Uv
import FvdepCore.Scan.Yaml

/-! `fvdep-dev scan toml|yaml|cargo|uv|lake|npm|pnpm [--summary] <file>…` (contract U12 M, Y, F + Q:
development evidence, never shipped): a lock format = each file's occurrences (`lockLines`); `toml`
+ `yaml` = each file through M's or Y's reader → one line `<file>\taccept\t<tree as J text>`
(`--summary`: the tree's node count + depth in place of its text) or
`<file>\trefuse\tline L column C: <cause>` (`end of file: <cause>` at line 0). A YAML tree = the
documents' array: a mapping = an object (members in order), a sequence = an array, a scalar = a
string led by its style (`p:` plain, `q:` quoted, `b:` block). -/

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

/-- A YAML node as JSON: style-led scalar strings. -/
partial def yamlJson : Yaml.Node → FvdepCore.Json.Value
  | .scalar .plain t => .str ("p:" ++ t)
  | .scalar .quoted t => .str ("q:" ++ t)
  | .scalar .block t => .str ("b:" ++ t)
  | .seq vs => .arr (vs.map yamlJson)
  | .map kvs => .obj (kvs.map fun kv => (kv.1, yamlJson kv.2))

/-- A YAML tree's node count + collection depth (a scalar 1 node, depth 0). -/
partial def yamlMeasure : Yaml.Node → Nat × Nat
  | .seq vs =>
    vs.foldl
      (fun (acc : Nat × Nat) v =>
        let m := yamlMeasure v;
        (acc.1 + m.1, max acc.2 (m.2 + 1)))
      (1, 1)
  | .map kvs =>
    kvs.foldl
      (fun (acc : Nat × Nat) kv =>
        let m := yamlMeasure kv.2;
        (acc.1 + m.1, max acc.2 (m.2 + 1)))
      (1, 1)
  | .scalar _ _ => (1, 0)

def usage : String :=
  "usage: fvdep-dev scan toml|yaml|cargo|uv|lake|npm|pnpm [--summary] <file>...\n"

/-- A TSV field: `\`, a tab, a line feed + a carriage return escaped (`\\`, `\t`, `\n`, `\r`). -/
def tsv (s : String) : String :=
  String.join
    (s.toList.map fun c =>
      match c with
      | '\\' => "\\\\"
      | '\t' => "\\t"
      | '\n' => "\\n"
      | '\r' => "\\r"
      | c => c.toString)

/-- A lock reader's result: `accept <n>` + one `occ` line per occurrence (scope, ecosystem,
package, version, class, alternative), or `refuse <cause>`. -/
def lockLines (f : String) (r : Except String (List Occurrence)) : IO Unit :=
  match r with
  | .ok occs => do
    IO.println s!"{f}\taccept\t{occs.length}"
    for o in occs do
      match o with
      | .resolved eco pkg ver cls obs direct =>
        IO.println
            (s!"{f}\tocc\t{if direct then 1 else 0}\t{eco.text}\t{tsv pkg}\t" ++
              s!"{tsv (ver.getD "-")}\t" ++
              s!"{cls.text}\t{if obs.alternative then 1 else 0}")
      | .unresolved eco pkg range =>
        IO.println s!"{f}\tunresolved\t{eco.text}\t{tsv pkg}\t{tsv range}"
  | .error e => IO.println s!"{f}\trefuse\t{tsv e}"

/-- A refusal's location text. -/
def place (r : Refusal) : String :=
  if r.line == 0 then "end of file" else s!"line {r.line} column {r.col}"

/-- One file's line. -/
def one (fmt : String) (summary : Bool) (f : String) : IO Unit := do
  let b ← IO.FS.readBinFile f
  if fmt == "cargo" then
    lockLines f (Cargo.read b)
  else if fmt == "uv" then
    lockLines f (Uv.read b)
  else if fmt == "lake" then
    lockLines f (Lake.read b)
  else if fmt == "npm" then
    lockLines f (Npm.read b)
  else if fmt == "pnpm" then
    lockLines f (Pnpm.read b)
  else if fmt == "toml" then
    match Toml.read b with
    | .ok t =>
      if summary then
        let m := measure t
        IO.println s!"{f}\taccept\t{m.1} {m.2}"
      else
        IO.println s!"{f}\taccept\t{(String.fromUTF8? (FvdepCore.Json.print (tomlJson t))).getD ""}"
    | .error r =>
      IO.println s!"{f}\trefuse\t{place r}: {r.cause}"
  else
    match Yaml.read b with
    | .ok ds =>
      if summary then
        let ms := ds.map fun d => yamlMeasure (.map d)
        IO.println s!"{f}\taccept\t{(ms.map (·.1)).sum} {(ms.map (·.2)).foldl max 0}"
      else
        let j := FvdepCore.Json.Value.arr (ds.map fun d => yamlJson (.map d))
        IO.println s!"{f}\taccept\t{(String.fromUTF8? (FvdepCore.Json.print j)).getD ""}"
    | .error r =>
      IO.println s!"{f}\trefuse\t{place r}: {r.cause}"

def run (args : List String) : IO UInt32 := do
  let (fmt, summary, files) :=
    match args with
    | f :: "--summary" :: fs => (f, true, fs)
    | f :: fs => (f, false, fs)
    | [] => ("", false, [])
  if !(["toml", "yaml", "cargo", "uv", "lake", "npm", "pnpm"].contains fmt) || files.isEmpty then
    IO.eprint usage
    return 2
  for f in files do
    one fmt summary f
  return 0

end FvdepDev.Scan

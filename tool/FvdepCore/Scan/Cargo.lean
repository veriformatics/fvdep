import FvdepCore.Package.Grammar
import FvdepCore.Scan.Graph
import FvdepCore.Scan.Layout
import FvdepCore.Scan.Text
import Std.Data.HashSet

/-! F3: `Cargo.lock` → its occurrences (`docs/contracts/U12-scan.md` C1–C7, L1–L7, B3; A6's order):
M's tree → the version member → the top-level members in document order → each `[[package]]` +
`[[patch.unused]]` record (C2, C3, C7, L1) → registration (B3's identities, C4's repeats) → B3's
edges → each edge resolved (C5) → the lock graph (roots = the source-less packages, C6) → L7's
occurrences. Proven exact against `FvdepAudit.Scan.Cargo.Spec.LockS` (`cargoExact`). -/

namespace FvdepCore.Scan.Cargo

open Toml (Value)
open Layout

/-- C2: a `[[package]]` (or `[[patch.unused]]`) record. -/
structure Pkg where
  name : String
  version : String
  source : Option String
  checksum : Option String
  deps : List String
  deriving Repr, Inhabited, DecidableEq

/-- C3: a source text's class — `registry+` | `sparse+` ⇒ registry, `git+` with a `#` ⇒ git. -/
def srcClass (s : String) : Option Class :=
  if "registry+".toList.isPrefixOf s.toList || "sparse+".toList.isPrefixOf s.toList then
    some .registry
  else if "git+".toList.isPrefixOf s.toList && s.toList.contains '#' then some .git else none

/-- C3 + C7: a checksum = 64 lowercase hex digits (a SHA-256). -/
def hex64 (s : String) : Bool := s.toList.length == 64 && s.toList.all Package.Grammar.hexChar

/-- L1: a nonempty version text. -/
def versionChk (v : Value) : Except String Unit := do
  let s ← str v
  if s.isEmpty then
    .error ": empty"
  else
    .ok ()

/-- C3: a supported source text. -/
def sourceChk (v : Value) : Except String Unit := do
  let s ← str v
  if (srcClass s).isSome then
    .ok ()
  else
    .error (": an unsupported source " ++ s)

/-- C7: a SHA-256 checksum. -/
def checksumChk (v : Value) : Except String Unit := do
  let s ← str v
  if hex64 s then
    .ok ()
  else
    .error ": not a SHA-256 (64 lowercase hex digits)"

/-- C2's members (`replace` + every other name refused). -/
def pkgRules : Rules Value :=
  ⟨[("name", fun v => unit (str v)), ("version", versionChk), ("source", sourceChk),
      ("checksum", checksumChk), ("dependencies", strsChk)],
    []⟩

/-- C2: one record. -/
def pkg (v : Value) : Except String Pkg := do
  let kvs ← tbl v
  pass pkgRules kvs
  need kvs "name"
  need kvs "version"
  pure
      ⟨getStr kvs "name", getStr kvs "version", getStr? kvs "source", getStr? kvs "checksum",
        strs (getArr kvs "dependencies")⟩

/-- C1: `patch` = a table whose one allowed member, optional, is `unused`: an array of tables. -/
def patchChk (v : Value) : Except String Unit := do
  let kvs ← tbl v
  pass ⟨[("unused", fun w => unit (arr w))], []⟩ kvs

/-- C1: `metadata` = a table of strings. -/
def metaChk (v : Value) : Except String Unit := do
  let kvs ← tbl v
  allOk (fun kv => under kv.1 (unit (str kv.2))) kvs

/-- C1's top-level members (the version member checked first, A6). -/
def topRules : Rules Value :=
  ⟨[("version", fun _ => .ok ()), ("package", fun v => unit (arr v)), ("patch", patchChk),
      ("metadata", metaChk)],
    []⟩

/-- A value in a refusal's text. -/
def render : Value → String
  | .int n => toString n
  | .str s => "\"" ++ s ++ "\""
  | .bool b => toString b
  | .arr _ => "(an array)"
  | .tbl _ => "(a table)"

/-- C1: a supported format version (3 or 4). -/
def isVersion : Value → Bool
  | .int n => n == 3 || n == 4
  | _ => false

/-- C1 + A6: the version member first — absent = v1/v2, else 3 or 4. -/
def version (kvs : List (String × Value)) : Except String Unit :=
  match kvs.lookup "version" with
  | none => .error "unsupported Cargo.lock version: v1/v2"
  | some v => if isVersion v then .ok () else .error ("unsupported version " ++ render v)

/-- The records of an array member (each a C2 record), `pre` = the member's path. -/
def records (pre : String) (v : Option Value) : Except String (List Pkg) :=
  match v with
  | some (.arr xs) => (mapAt pkg 0 xs).mapError (pre ++ ·)
  | _ => .ok []

/-- `patch.unused`'s records. -/
def unused (kvs : List (String × Value)) : Except String (List Pkg) :=
  match kvs.lookup "patch" with
  | some (.tbl p) => records "/patch/unused" (p.lookup "unused")
  | _ => .ok []

/-- C5's edge texts: `<name>` | `<name> <version>` | `<name> <version> (<source>)`. -/
inductive Ref where
  | name (n : String)
  | nv (n v : String)
  | nvs (n v s : String)
  deriving Repr, DecidableEq

/-- C5: an edge text's form (single spaces, nonempty parts, the third part parenthesized). -/
def parseRef (e : String) : Option Ref :=
  match Package.Grammar.brk ' ' e.toList with
  | (n, none) => if n.isEmpty then none else some (.name (String.ofList n))
  | (n, some r) =>
    if n.isEmpty then none
    else
      match Package.Grammar.brk ' ' r with
      | (v, none) => if v.isEmpty then none else some (.nv (String.ofList n) (String.ofList v))
      | (v, some s) =>
        if v.isEmpty then none
        else
          match s with
          | '(' :: rest =>
            if rest.getLast? == some ')' then
              some (.nvs (String.ofList n) (String.ofList v) (String.ofList rest.dropLast))
            else none
          | _ => none

/-- C5: a source text compared without a `git+` source's `#<commit>`. -/
def strip (s : String) : String :=
  if "git+".toList.isPrefixOf s.toList then String.ofList (s.toList.takeWhile (· != '#')) else s

/-- A name's one version (`none` once two versions appear). -/
def addVersion (v : String) : Option (Option String) → Option String
  | none => some v
  | some (some w) => if w == v then some w else none
  | some none => none

/-- C5's lookup tables over the packages. -/
structure Maps where
  version : Std.HashMap String (Option String)
  nv : Std.HashMap (String × String) Hits
  path : Std.HashMap (String × String) Hits
  src : Std.HashMap (String × String × String) Hits

/-- The lookup tables (indices = the packages' positions). -/
def maps (ps : List Pkg) : Maps :=
  ⟨ps.foldl (fun m p => m.insert p.name (addVersion p.version m[p.name]?)) {},
    cands (keyed (fun p => some (p.name, p.version)) 0 ps),
    cands (keyed (fun p => if p.source.isNone then some (p.name, p.version) else none) 0 ps),
    cands (keyed (fun p => p.source.map fun s => (p.name, p.version, strip s)) 0 ps)⟩

/-- C5's no-source rule over the packages of one name + version: the one candidate, else the one
source-less candidate (a path twin). -/
def byVersion (m : Maps) (n v : String) (dangling ambiguous : Except String Nat) :
    Except String Nat :=
  match m.nv[(n, v)]? with
  | some (.one j) => .ok j
  | some .many =>
    match m.path[(n, v)]? with
    | some (.one j) => .ok j
    | _ => ambiguous
  | none => dangling

/-- C5: an edge text of package `owner` → its one target. -/
def resolve (m : Maps) (owner e : String) : Except String Nat :=
  let dangling : Except String Nat := .error (": dangling dependency " ++ e ++ " of " ++ owner)
  let ambiguous : Except String Nat := .error (": ambiguous dependency " ++ e ++ " of " ++ owner)
  match parseRef e with
  | none => .error (": a malformed dependency " ++ e ++ " of " ++ owner)
  | some (.name n) =>
    match m.version[n]? with
    | some (some v) => byVersion m n v dangling ambiguous
    | some none => ambiguous
    | none => dangling
  | some (.nv n v) => byVersion m n v dangling ambiguous
  | some (.nvs n v s) =>
    match m.src[(n, v, strip s)]? with
    | some (.one j) => .ok j
    | some .many => ambiguous
    | none => dangling

/-- C4: the first repeated identity (name, version, source text), from index `i`. -/
def repeated (seen : Std.HashSet (String × String × Option String)) :
    Nat → List Pkg → Except String Unit
  | _, [] => .ok ()
  | i, p :: ps =>
    if seen.contains (p.name, p.version, p.source) then
      .error ("/package/" ++ toString i ++ ": a repeated package " ++ p.name ++ " " ++ p.version)
    else repeated (seen.insert (p.name, p.version, p.source)) (i + 1) ps

/-- C3 + C6: a package's class (no source = a root). -/
def clsOf : Option String → Class
  | none => .localTree
  | some s => (srcClass s).getD .localTree

/-- L1: a package's identity in the graph, its edges resolved. -/
def ident (p : Pkg) (ds : List Nat) : Ident :=
  { package := p.name
    version := some p.version
    cls := clsOf p.source
    obs := { artifact := .checksum p.checksum }
    deps := ds }

/-- The deps' total count. -/
def edgeCount (ps : List Pkg) : Nat := (ps.map fun p => p.deps.length).sum

/-- B3 + C4: registration — the identities' count, no repeated identity, the edges' count. -/
def register (ps us : List Pkg) : Except String Unit := do
  if maxIds < ps.length + us.length then
    .error ("more than " ++ toString maxIds ++ " identities")
  repeated {} 0 ps
  if maxEdges < edgeCount ps + edgeCount us then
    .error ("more than " ++ toString maxEdges ++ " edges")

/-- C5: each package's edge texts resolved, in order. -/
def edges (ps : List Pkg) : Except String (List (List Nat)) :=
  let m := maps ps
  (mapAt (fun p => (mapAt (resolve m p.name) 0 p.deps).mapError ("/dependencies" ++ ·)) 0
        ps).mapError
    ("/package" ++ ·)

/-- The lock graph: each package's identity with its resolved edges. -/
def lockOf (ps : List Pkg) (ds : List (List Nat)) : Lock :=
  ⟨.crates, ((ps.zip ds).map fun pd => ident pd.1 pd.2).toArray⟩

/-- B3, C4, C5: registration, then each edge resolved → the lock graph. -/
def graph (ps us : List Pkg) : Except String Lock := do
  register ps us
  let ds ← edges ps
  pure (lockOf ps ds)

/-- F3 over M's tree. -/
def ofTree (t : Value) : Except String (List Occurrence) := do
  let kvs ← (tbl t).mapError fun _ => "the document is not a table"
  version kvs
  pass topRules kvs
  let ps ← records "/package" (kvs.lookup "package")
  let us ← unused kvs
  let g ← graph ps us
  pure g.occurrences

/-- F3: a `Cargo.lock`'s bytes → its occurrences, or the first refusal's cause. -/
def read (b : ByteArray) : Except String (List Occurrence) :=
  match Toml.read b with
  | .ok t => ofTree t
  | .error r => .error r.text

end FvdepCore.Scan.Cargo

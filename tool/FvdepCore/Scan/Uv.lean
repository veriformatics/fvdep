import FvdepCore.Package.Grammar
import FvdepCore.Scan.Graph
import FvdepCore.Scan.Layout
import FvdepCore.Scan.Text
import Std.Data.HashSet

/-! F4: `uv.lock` → its occurrences (`docs/contracts/U12-scan.md` U1–U8, L1–L7, B3; A6's order): M's
tree → `version`, then `revision` → the top-level members in document order (`[manifest]`, each
`[[package]]` with its source, edges + archives) → registration (B3's identities + edges, U5's
repeated identities) → each edge resolved (U5) → the project record (U6) → U7's walk over (identity,
extra) states, shipped as an expanded lock graph walked by `Lock.reach` (B3's states) → L7's
occurrences with U8's alternatives. Proven exact against `FvdepAudit.Scan.Uv.Spec.LockS`
(`uvExact`). -/

namespace FvdepCore.Scan.Uv

open Toml (Value)
open Layout

/-- U4: a source's kind. -/
inductive SrcKind where
  | registry
  | url
  | path
  | git
  | directory
  | editable
  | virtual
  deriving Repr, DecidableEq, Hashable, Inhabited

/-- U4: a source kind's member name. -/
def SrcKind.text : SrcKind → String
  | .registry => "registry"
  | .url => "url"
  | .path => "path"
  | .git => "git"
  | .directory => "directory"
  | .editable => "editable"
  | .virtual => "virtual"

/-- The kinds in U4's order. -/
def kinds : List SrcKind := [.registry, .url, .path, .git, .directory, .editable, .virtual]

/-- A member name's source kind. -/
def kindOf (k : String) : Option SrcKind := kinds.find? fun c => c.text == k

/-- U4: a source = one kind's text + a `subdirectory` (url + git alone). -/
structure Source where
  kind : SrcKind
  value : String
  subdir : Option String
  deriving Repr, DecidableEq, Hashable, Inhabited

/-- U5: an edge table. -/
structure Edge where
  name : String
  version : Option String
  source : Option Source
  extras : List String
  deriving Repr, DecidableEq, Inhabited

/-- U3: a `[[package]]` record — its edges by group + K4's archive facts (sdist, then each wheel:
its SHA-256 hex, `none` without one). -/
structure Pkg where
  name : String
  version : Option String
  source : Source
  base : List Edge
  opt : List (String × List Edge)
  dev : List (String × List Edge)
  archives : List (Option String)
  deriving Repr, DecidableEq, Inhabited

/-- U2: the members + whether `requirements` or a dependency group holds an entry. -/
structure Manifest where
  members : List String
  declared : Bool
  deriving Repr, DecidableEq, Inhabited

/-- L3 + U4: a local source (a root). -/
def SrcKind.isLocal : SrcKind → Bool
  | .directory | .editable | .virtual => true
  | _ => false

/-- L2 + U4: a source kind's class. -/
def SrcKind.cls : SrcKind → Class
  | .registry => .registry
  | .url => .url
  | .path => .file
  | .git => .git
  | _ => .localTree

/-! ## Layout -/

/-- U4: a source table — exactly one kind, a `subdirectory` beside a url or git kind, strings. -/
def source (v : Value) : Except String Source := do
  let kvs ← tbl v
  allOk (fun kv => under kv.1 (unit (str kv.2))) kvs
  match kvs.filter fun kv => (kindOf kv.1).isSome with
  | [(k, w)] =>
    match kindOf k with
    | some c =>
      let sub := c == .url || c == .git
      allOk
          (fun kv =>
            if kv.1 == c.text || (sub && kv.1 == "subdirectory") then .ok ()
            else .error ("/" ++ kv.1 ++ ": an unknown member"))
          kvs
      pure
          ⟨c,
            (match w with
            | .str s => s
            | _ => ""),
            getStr? kvs "subdirectory"⟩
    | none =>
      .error ": no source kind"
  | [] =>
    .error ": no source kind"
  | _ =>
    .error ": more than one source kind"

/-- U4's hash algorithms + their hex lengths. -/
def hashLen : List Char → Option Nat
  | ['m', 'd', '5'] => some 32
  | ['s', 'h', 'a', '2', '5', '6'] => some 64
  | ['s', 'h', 'a', '3', '8', '4'] => some 96
  | ['s', 'h', 'a', '5', '1', '2'] => some 128
  | _ => none

/-- U4: `<alg>:<lowercase hex>` at its algorithm's length → the hex when SHA-256 (K4's fact). -/
def hashFact (s : String) : Option (Option String) :=
  match Package.Grammar.brk ':' s.toList with
  | (alg, some hx) =>
    match hashLen alg with
    | some n =>
      if hx.length == n && hx.all Package.Grammar.hexChar then
        some (if alg == ['s', 'h', 'a', '2', '5', '6'] then some (String.ofList hx) else none)
      else none
    | none => none
  | (_, none) => none

/-- U3: `size` = a nonnegative integer. -/
def sizeChk : Value → Except String Unit
  | .int n => if 0 ≤ n then .ok () else .error ": not a size"
  | _ => .error ": not a size"

/-- U3 + U4: a hash member. -/
def hashChk (v : Value) : Except String Unit := do
  let s ← str v
  if (hashFact s).isSome then
    .ok ()
  else
    .error ": outside the hash form"

/-- U3's archive members (`filename`: wheels alone). -/
def archiveRules (wheel : Bool) : Rules Value :=
  ⟨[("url", fun v => unit (str v)), ("path", fun v => unit (str v)), ("hash", hashChk),
        ("size", sizeChk), ("upload-time", fun v => unit (str v))] ++
      (if wheel then [("filename", fun v => unit (str v))] else []),
    []⟩

/-- K4: an archive's fact (its SHA-256 hex, `none` without one). -/
def archive (wheel : Bool) (v : Value) : Except String (Option String) := do
  let kvs ← tbl v
  pass (archiveRules wheel) kvs
  pure
      (match getStr? kvs "hash" with
      | some s => (hashFact s).getD none
      | none => none)

/-- U5: an edge table's members. -/
def edgeRules : Rules Value :=
  ⟨[("name", fun v => unit (str v)), ("version", fun v => unit (str v)),
      ("source", fun v => unit (source v)), ("marker", fun v => unit (str v)), ("extra", strsChk)],
    []⟩

/-- U5 + L1: an edge (`name` required; a version nonempty). -/
def edge (v : Value) : Except String Edge := do
  let kvs ← tbl v
  pass edgeRules kvs
  need kvs "name"
  let ver := getStr? kvs "version"
  if ver == some "" then
    .error "/version: empty"
  let src ←
    match kvs.lookup "source" with
    | some w =>
      (source w).map some
    | none =>
      .ok none
  pure ⟨getStr kvs "name", ver, src, strs (getArr kvs "extra")⟩

/-- An array of edge tables. -/
def edgesOf (v : Value) : Except String (List Edge) := do
  let xs ← arr v
  mapAt edge 0 xs

/-- A table of groups, each an array of edge tables. -/
def groups (v : Value) : Except String (List (String × List Edge)) := do
  let kvs ← tbl v
  mapAll (fun kv => (under kv.1 (edgesOf kv.2)).map fun es => (kv.1, es)) kvs

/-- No two `-` in a row. -/
def noDoubleDash : List Char → Bool
  | a :: b :: r => !(a == '-' && b == '-') && noDoubleDash (b :: r)
  | _ => true

/-- U3: a PEP 503-normalized name `[a-z0-9]+(-[a-z0-9]+)*`. -/
def normalized (s : String) : Bool :=
  !s.toList.isEmpty && s.toList.head? != some '-' && s.toList.getLast? != some '-' &&
    s.toList.all (fun d => Package.Grammar.lowerAlnum d || d == '-') &&
    noDoubleDash s.toList

/-- U3: the wheels' facts. -/
def wheels (v : Value) : Except String (List (Option String)) := do
  let xs ← arr v
  mapAt (archive true) 0 xs

/-- U3's members (each read member's form; the record's fields checked below). -/
def pkgRules : Rules Value :=
  ⟨[("name", fun v => unit (str v)), ("version", fun v => unit (str v)),
      ("source", fun v => unit (source v)), ("dependencies", fun v => unit (edgesOf v)),
      ("optional-dependencies", fun v => unit (groups v)),
      ("dev-dependencies", fun v => unit (groups v)), ("sdist", fun v => unit (archive false v)),
      ("wheels", fun v => unit (wheels v))],
    ["resolution-markers", "metadata", "default-groups", "group-requires-python"]⟩

/-- U3: `source` (required). -/
def srcOf (kvs : List (String × Value)) : Except String Source :=
  match kvs.lookup "source" with
  | some w => under "source" (source w)
  | none => .error "/source: missing"

/-- U3: `dependencies` (absent: none). -/
def baseOf (kvs : List (String × Value)) : Except String (List Edge) :=
  match kvs.lookup "dependencies" with
  | some w => under "dependencies" (edgesOf w)
  | none => .ok []

/-- U3: a groups member (absent: none). -/
def groupsAt (kvs : List (String × Value)) (k : String) :
    Except String (List (String × List Edge)) :=
  match kvs.lookup k with
  | some w => under k (groups w)
  | none => .ok []

/-- K4: the sdist's fact (absent: none). -/
def sdistOf (kvs : List (String × Value)) : Except String (List (Option String)) :=
  match kvs.lookup "sdist" with
  | some w => (under "sdist" (archive false w)).map fun h => [h]
  | none => .ok []

/-- K4: each wheel's fact (absent: none). -/
def wheelsOf (kvs : List (String × Value)) : Except String (List (Option String)) :=
  match kvs.lookup "wheels" with
  | some w => under "wheels" (wheels w)
  | none => .ok []

/-- K4: the archive facts — the sdist's, then each wheel's. -/
def archivesOf (kvs : List (String × Value)) : Except String (List (Option String)) := do
  let sd ← sdistOf kvs
  let wh ← wheelsOf kvs
  pure (sd ++ wh)

/-- U3 + U4 + L1: one record. -/
def pkg (v : Value) : Except String Pkg := do
  let kvs ← tbl v
  pass pkgRules kvs
  need kvs "name"
  need kvs "source"
  check (normalized (getStr kvs "name")) "/name: not a normalized name"
  check (getStr? kvs "version" != some "") "/version: empty"
  let src ← srcOf kvs
  check (!(getStr? kvs "version").isNone || src.kind.isLocal) "/version: missing"
  let base ← baseOf kvs
  let opt ← groupsAt kvs "optional-dependencies"
  let dev ← groupsAt kvs "dev-dependencies"
  let as ← archivesOf kvs
  pure ⟨getStr kvs "name", getStr? kvs "version", src, base, opt, dev, as⟩

/-- U2: `[manifest]`'s members. -/
def manifestRules : Rules Value :=
  ⟨[("members", strsChk), ("requirements", fun v => unit (arr v)),
      ("dependency-groups", fun v =>
        unit
          (do
            let kvs ← tbl v
            allOk (fun kv => under kv.1 (unit (arr kv.2))) kvs))],
    ["constraints", "overrides", "excludes", "build-constraints", "dependency-metadata",
      "default-groups", "group-requires-python"]⟩

/-- An array's entries (`[]` otherwise). -/
def entries : Option Value → List Value
  | some (.arr xs) => xs
  | _ => []

/-- U2: a dependency group holds an entry. -/
def groupDeclared : Option Value → Bool
  | some (.tbl gs) => gs.any fun g => !(entries (some g.2)).isEmpty
  | _ => false

/-- U2: `requirements` or a dependency group holds an entry. -/
def declared (kvs : List (String × Value)) : Bool :=
  !(entries (kvs.lookup "requirements")).isEmpty || groupDeclared (kvs.lookup "dependency-groups")

/-- U2: the manifest (absent = no members, nothing declared). -/
def manifest (v : Option Value) : Except String Manifest :=
  match v with
  | none => .ok ⟨[], false⟩
  | some w => do
    let kvs ← under "manifest" (tbl w)
    under "manifest" (pass manifestRules kvs)
    pure ⟨strs (getArr kvs "members"), declared kvs⟩

/-- U1's top-level members (`version` + `revision` checked first, A6). -/
def topRules : Rules Value :=
  ⟨[("version", fun _ => .ok ()), ("revision", fun _ => .ok ()),
      ("requires-python", fun v => unit (str v)), ("manifest", fun v => unit (tbl v)),
      ("package", fun v => unit (arr v)),
      ("requires-preview-features", fun _ => .error ": uv preview features")],
    ["resolution-markers", "supported-markers", "required-markers", "conflicts", "options"]⟩

/-- A value in a refusal's text. -/
def render : Value → String
  | .int n => toString n
  | .str s => "\"" ++ s ++ "\""
  | .bool b => toString b
  | .arr _ => "(an array)"
  | .tbl _ => "(a table)"

/-- U1 + A6: `version` = 1. -/
def formatChk (kvs : List (String × Value)) : Except String Unit :=
  match kvs.lookup "version" with
  | some (.int n) => if n == 1 then .ok () else .error ("unsupported version " ++ toString n)
  | some v => .error ("unsupported version " ++ render v)
  | none => .error "unsupported version (absent)"

/-- U1 + A6: `revision` = 3, 4 or 5. -/
def revisionChk (kvs : List (String × Value)) : Except String Unit :=
  match kvs.lookup "revision" with
  | some (.int n) =>
    if n == 3 || n == 4 || n == 5 then .ok () else .error ("unsupported revision " ++ toString n)
  | some v => .error ("unsupported revision " ++ render v)
  | none => .error "unsupported revision (absent)"

/-- U1 + A6: `version`, then `revision`. -/
def version (kvs : List (String × Value)) : Except String Unit := do
  formatChk kvs
  revisionChk kvs

/-- The records of `package`. -/
def records (v : Option Value) : Except String (List Pkg) :=
  match v with
  | some (.arr xs) => (mapAt pkg 0 xs).mapError ("/package" ++ ·)
  | _ => .ok []

/-! ## Graph -/

/-- U5: a package's identity. -/
def keyOf (p : Pkg) : String × Option String × Source := (p.name, p.version, p.source)

/-- Every edge of a package (base, each optional group, each dev group). -/
def allEdges (p : Pkg) : List Edge := p.base ++ (p.opt.flatMap (·.2)) ++ (p.dev.flatMap (·.2))

/-- B3: the recorded edges' count. -/
def edgeCount (ps : List Pkg) : Nat := (ps.map fun p => (allEdges p).length).sum

/-- U5: the first repeated identity, from index `i`. -/
def repeated (seen : Std.HashSet (String × Option String × Source)) :
    Nat → List Pkg → Except String Unit
  | _, [] => .ok ()
  | i, p :: ps =>
    if seen.contains (keyOf p) then
      .error ("/package/" ++ toString i ++ ": a repeated package " ++ p.name)
    else repeated (seen.insert (keyOf p)) (i + 1) ps

/-- B3 + U5: registration — the identities' count, no repeated identity, the edges' count. -/
def register (ps : List Pkg) : Except String Unit := do
  check (ps.length ≤ maxIds) ("more than " ++ toString maxIds ++ " identities")
  repeated {} 0 ps
  check (edgeCount ps ≤ maxEdges) ("more than " ++ toString maxEdges ++ " edges")

/-- U5's lookup tables: candidates by name + identities by key. -/
structure Maps where
  byName : Std.HashMap String Hits
  byKey : Std.HashMap (String × Option String × Source) Hits

/-- The lookup tables (indices = the packages' positions). -/
def maps (ps : List Pkg) : Maps :=
  ⟨cands (keyed (fun p => some p.name) 0 ps), cands (keyed (fun p => some (keyOf p)) 0 ps)⟩

/-- U5: an edge of package `owner` → its one target. -/
def resolve (ps : Array Pkg) (m : Maps) (owner : String) (e : Edge) : Except String Nat :=
  let dangling : Except String Nat := .error (": dangling dependency " ++ e.name ++ " of " ++ owner)
  match m.byName[e.name]? with
  | some (.one j) =>
    match ps[j]? with
    | some p =>
      if
          (e.version.isNone || e.version == p.version) &&
            (e.source.isNone || e.source == some p.source) then
        .ok j
      else dangling
    | none => dangling
  | some .many =>
    match e.source with
    | some s =>
      match m.byKey[(e.name, e.version, s)]? with
      | some (.one j) => .ok j
      | _ => dangling
    | none => .error (": ambiguous dependency " ++ e.name ++ " of " ++ owner)
  | none => dangling

/-- A package's edges resolved: base, optional + dev groups (target, extras). -/
structure Resolved where
  base : List (Nat × List String)
  opt : List (String × List (Nat × List String))
  dev : List (String × List (Nat × List String))
  deriving Repr, Inhabited

/-- U5: one edge → (target, extras). -/
def resolveEdge (arr : Array Pkg) (m : Maps) (owner : String) (e : Edge) :
    Except String (Nat × List String) := (resolve arr m owner e).map fun j => (j, e.extras)

/-- U5: one group's edges resolved. -/
def resolveGroup (arr : Array Pkg) (m : Maps) (owner : String) (g : String × List Edge) :
    Except String (String × List (Nat × List String)) :=
  (under g.1 (mapAt (resolveEdge arr m owner) 0 g.2)).map fun r => (g.1, r)

/-- U5: a package's edges resolved. -/
def resolvePkg (arr : Array Pkg) (m : Maps) (p : Pkg) : Except String Resolved := do
  let b ← (mapAt (resolveEdge arr m p.name) 0 p.base).mapError ("/dependencies" ++ ·)
  let o ← (mapAll (resolveGroup arr m p.name) p.opt).mapError ("/optional-dependencies" ++ ·)
  let d ← (mapAll (resolveGroup arr m p.name) p.dev).mapError ("/dev-dependencies" ++ ·)
  pure ⟨b, o, d⟩

/-- U5: every edge of every package resolved, in order. -/
def resolveAll (ps : List Pkg) : Except String (List Resolved) :=
  (mapAt (resolvePkg ps.toArray (maps ps)) 0 ps).mapError ("/package" ++ ·)

/-- U6: the project record — each member exactly one local package, else exactly one `.` root. -/
def project (ps : List Pkg) (man : Manifest) : Except String Unit :=
  if man.members.isEmpty then
    single
      (ps.filter fun p => p.source == ⟨.editable, ".", none⟩ || p.source == ⟨.virtual, ".", none⟩)
      (if man.declared then "projectless uv.lock" else "no project root") "several project roots"
  else
    allOk
      (fun n =>
        single (ps.filter fun p => p.name == n && p.source.kind.isLocal)
          ("member " ++ n ++ ": no single local package")
          ("member " ++ n ++ ": no single local package"))
      man.members

/-! ## U7's walk: an expanded graph over (identity, extra) states -/

/-- Every (target, extra) pair the resolved edges request, in order. -/
def pairsOf (rs : List Resolved) : List (Nat × String) :=
  rs.flatMap fun r =>
    (r.base ++ r.opt.flatMap (·.2) ++ r.dev.flatMap (·.2)).flatMap fun e =>
      e.2.map fun x => (e.1, x)

/-- Each distinct pair's index (first occurrence order) + the pairs by index. -/
def number (ps : List (Nat × String)) : Std.HashMap (Nat × String) Nat × Array (Nat × String) :=
  ps.foldl
    (fun acc q => if acc.1.contains q then acc else (acc.1.insert q acc.2.size, acc.2.push q))
    ({}, #[])

/-- An edge list's state indices: each target's base state + its requested extras' states. -/
def expand (n : Nat) (idx : Std.HashMap (Nat × String) Nat) (es : List (Nat × List String)) :
    List Nat := es.flatMap fun e => e.1 :: e.2.map fun x => n + idx.getD (e.1, x) 0

/-- The resolved edges of package `i`'s optional group `x` (every group of that name). -/
def optGroup (rs : Array Resolved) (i : Nat) (x : String) : List (Nat × List String) :=
  match rs[i]? with
  | some r => (r.opt.filter (·.1 == x)).flatMap (·.2)
  | none => []

/-- U7 as a lock graph over the numbered pairs: state `i` < n = package `i` with its base edges (a
root: every group), state `n + k` = the k-th requested (target, extra) pair with that group's
edges. -/
def expandedWith (ps : List Pkg) (rs : List Resolved) (idx : Std.HashMap (Nat × String) Nat)
    (pairs : Array (Nat × String)) : Lock :=
  let n := ps.length
  let rsa := rs.toArray
  ⟨.pypi,
    ((ps.zip rs).map fun pr =>
          { package := pr.1.name
            version := pr.1.version
            cls := if pr.1.source.kind.isLocal then .localTree else .registry
            deps :=
              expand n idx
                (if pr.1.source.kind.isLocal then
                  pr.2.base ++ pr.2.opt.flatMap (·.2) ++ pr.2.dev.flatMap (·.2)
                else pr.2.base) }).toArray ++
      pairs.map fun q =>
        { package := ""
          version := none
          cls := .registry
          deps := expand n idx (optGroup rsa q.1 q.2) }⟩

/-- U7 as a lock graph (`expandedWith` over `number`'s pairs). -/
def expanded (ps : List Pkg) (rs : List Resolved) : Lock :=
  let nb := number (pairsOf rs)
  expandedWith ps rs nb.1 nb.2

/-- U8: each name's reached non-root identities. -/
def alternatives (ps : List Pkg) (reached : Array Bool) : Std.HashMap String Hits :=
  cands
    (keyed
      (fun ip =>
        if (reached[ip.2]?.getD false) && !ip.1.source.kind.isLocal then some ip.1.name else none)
      0 ps.zipIdx)

/-- L7: each reached non-local package's occurrence (U8's alternatives marked). -/
def occurrences (ps : List Pkg) (g : Lock) : List Occurrence :=
  let r := g.reach
  let d := g.directs
  let alt := alternatives ps r
  (List.range ps.length).filterMap fun i =>
    match ps[i]? with
    | some p =>
      if !p.source.kind.isLocal && r[i]?.getD false then
        some
          (.resolved .pypi p.name p.version p.source.kind.cls
            { artifact := .archives p.archives
              alternative := alt[p.name]? == some .many } (d[i]?.getD false))
      else none
    | none => none

/-- B3: the walk's states (each reached state of the expanded graph). -/
def stateCount (g : Lock) : Nat := (g.reach.toList.filter id).length

/-- F4 over M's tree. -/
def ofTree (t : Value) : Except String (List Occurrence) := do
  let kvs ← (tbl t).mapError fun _ => "the document is not a table"
  version kvs
  pass topRules kvs
  need kvs "requires-python"
  let man ← manifest (kvs.lookup "manifest")
  let ps ← records (kvs.lookup "package")
  register ps
  let rs ← resolveAll ps
  project ps man
  let g := expanded ps rs
  check (stateCount g ≤ maxStates) ("more than " ++ toString maxStates ++ " walk states")
  pure (occurrences ps g)

/-- F4: a `uv.lock`'s bytes → its occurrences, or the first refusal's cause. -/
def read (b : ByteArray) : Except String (List Occurrence) :=
  match Toml.read b with
  | .ok t => ofTree t
  | .error r => .error r.text

end FvdepCore.Scan.Uv

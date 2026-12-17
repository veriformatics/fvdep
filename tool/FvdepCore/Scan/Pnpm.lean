import FvdepCore.Scan.Graph
import FvdepCore.Scan.Layout
import FvdepCore.Scan.Sri
import FvdepCore.Scan.Trie
import FvdepCore.Scan.Yaml
import Std.Data.HashMap
import Std.Data.HashSet

/-! F1: `pnpm-lock.yaml` → its occurrences (`docs/contracts/U12-scan.md` N1–N7, Y5, L1–L7, B3;
A6's order): Y's documents (the project document, or a boot document + the project document), each
checked in turn — `lockfileVersion` first, the top members in document order (each section's
entries through N3–N5's layout), N5's bases + every package's snapshot, B3 (the file's snapshots +
recorded references so far), N6's references (a link from an importer through the trie of importer
paths) — then the project document's lock graph (roots = the importers + the local snapshots, L3) →
L7's occurrences. Proven exact against `FvdepAudit.Scan.Pnpm.Spec.PnpmS` (`pnpmExact`). -/

namespace FvdepCore.Scan.Pnpm

open Yaml (Node)
open Layout

/-! ## Y5's slots -/

/-- An ASCII digit. -/
def digit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- An unsigned canonical decimal (SemVer's numeric identifier, Y5's integer slot): `0` or
`[1-9][0-9]*`. -/
def numId : List Char → Bool
  | c :: r => if c == '0' then r.isEmpty else '1' ≤ c && c ≤ '9' && r.all digit
  | [] => false

/-- Y5: a string slot — a quoted or block scalar, or a plain one neither table types. -/
def strOf : Node → Option String
  | .scalar .plain t => if Yaml.typed t.toList then none else some t
  | .scalar .quoted t => some t
  | .scalar .block t => some t
  | _ => none

/-- A string slot's text. -/
def ystr (v : Node) : Except String String :=
  match strOf v with
  | some s => .ok s
  | none => .error ": not a string"

/-- A string slot. -/
def ystrChk (v : Node) : Except String Unit := unit (ystr v)

/-- A mapping's entries. -/
def ymap : Node → Except String (List (String × Node))
  | .map kvs => .ok kvs
  | _ => .error ": not a mapping"

/-- Y5: a boolean slot — plain `true` or `false`. -/
def yboolChk : Node → Except String Unit
  | .scalar .plain t => if t == "true" || t == "false" then .ok () else .error ": not a boolean"
  | _ => .error ": not a boolean"

/-- Y5: an integer slot — a plain canonical decimal. -/
def yintChk : Node → Except String Unit
  | .scalar .plain t => if numId t.toList then .ok () else .error ": not an integer"
  | _ => .error ": not an integer"

/-- L1: a nonempty version text. -/
def versionChk (v : Node) : Except String Unit := do
  let s ← ystr v
  if s.isEmpty then
    .error ": empty"
  else
    .ok ()

/-- K4: an SRI integrity text. -/
def sriChk (v : Node) : Except String Unit := do
  let s ← ystr v
  if (Sri.parse s).isSome then
    .ok ()
  else
    .error ": not an SRI integrity"

/-! ## N4's keys + exact SemVer -/

/-- SemVer's identifier characters `[0-9A-Za-z-]`. -/
def identChar (c : Char) : Bool := digit c || 'A' ≤ c && c ≤ 'Z' || 'a' ≤ c && c ≤ 'z' || c == '-'

/-- A pre-release identifier: numeric, or `[0-9A-Za-z-]+` holding a non-digit. -/
def preId (cs : List Char) : Bool :=
  numId cs || !cs.isEmpty && cs.all identChar && cs.any fun c => !digit c

/-- A build identifier: `[0-9A-Za-z-]+`. -/
def buildId (cs : List Char) : Bool := !cs.isEmpty && cs.all identChar

/-- `<major>.<minor>.<patch>`. -/
def core (cs : List Char) : Bool :=
  match cs.splitOn '.' with
  | [a, b, c] => numId a && numId b && numId c
  | _ => false

/-- The version before any `+`: the core, then an optional `-` + pre-release identifiers. -/
def semverMain (cs : List Char) : Bool :=
  match cs.span (· != '-') with
  | (c, []) => core c
  | (c, _ :: pre) => core c && (pre.splitOn '.').all preId

/-- N4: an exact SemVer 2.0.0 version over ASCII (the whole text). -/
def semver (v : String) : Bool :=
  match v.toList.splitOn '+' with
  | [a] => semverMain a
  | [a, b] => semverMain a && (b.splitOn '.').all buildId
  | _ => false

/-- N4: a package name — `@<s>/<n>` (`s`, `n` nonempty, no `/` in `n`) or a text without `/`. -/
def nameOk : List Char → Bool
  | '@' :: r =>
    match r.span (· != '/') with
    | (s, _ :: n) => !s.isEmpty && !n.isEmpty && !n.contains '/'
    | (_, []) => false
  | cs => !cs.contains '/'

/-- N4: a packages key's name + version text — the name = the text before the first `@` after the
first character, the version = the rest (nonempty). -/
def splitKey (key : String) : Option (String × String) :=
  match key.toList with
  | c :: r =>
    match r.span (· != '@') with
    | (nm, _ :: v) =>
      if !v.isEmpty && nameOk (c :: nm) then some (String.ofList (c :: nm), String.ofList v)
      else none
    | (_, []) => none
  | [] => none

/-- A prefix test. -/
def pre (p s : String) : Bool := p.toList.isPrefixOf s.toList

/-- N4: a named registry's version form `<r>:<exact SemVer>` (`<r>` ∈
`[A-Za-z0-9][A-Za-z0-9._-]*`, not `file`; a cause alone: N4's class rule refuses the form too). -/
def namedRegistry (v : String) : Bool :=
  match v.toList.span (· != ':') with
  | (c :: r, _ :: s) =>
    (identChar c && c != '-') && r.all (fun x => identChar x || x == '.' || x == '_') &&
      c :: r != "file".toList &&
      semver (String.ofList s)
  | _ => false

/-- N4: the class an archive's version form gives (`none` = an unsupported form). -/
def classOf (v : String) : Option Class :=
  if semver v then some .registry
  else
    if pre "http://" v || pre "https://" v then some .url
    else if pre "file:" v then some .file else none

/-! ## Layout (N2–N5) -/

/-- N3: an importer dependency = `{specifier, version}` strings, both required. -/
def specChk (v : Node) : Except String Unit := do
  let ms ← ymap v
  pass ⟨[("specifier", ystrChk), ("version", ystrChk)], []⟩ ms
  need ms "specifier"
  need ms "version"

/-- N3: a dependency group = alias → its `{specifier, version}`. -/
def depsChk (v : Node) : Except String Unit := do
  let ms ← ymap v
  allOk (fun kv => under kv.1 (specChk kv.2)) ms

/-- N3: an importer's dependency groups (the boot document's: `configDependencies` +
`packageManagerDependencies`). -/
def groupsOf (boot : Bool) : List String :=
  if boot then ["configDependencies", "packageManagerDependencies"]
  else ["dependencies", "devDependencies", "optionalDependencies"]

/-- N3: an importer's members (the boot document's: its two groups alone). -/
def importerRules (boot : Bool) : Rules Node :=
  ⟨(groupsOf boot).map fun g => (g, depsChk),
    if boot then [] else ["dependenciesMeta", "publishDirectory"]⟩

/-- N3: a path's components. -/
def comps (s : String) : List String := (s.toList.splitOn '/').map String.ofList

/-- N3: an importer id — `.` or a relative path (components nonempty + not `.`; `..` allowed). -/
def idOk (id : String) : Bool := id == "." || (comps id).all fun c => !c.isEmpty && c != "."

/-- N3: one importer. -/
def importerChk (boot : Bool) (id : String) (v : Node) : Except String Unit := do
  check (idOk id) ": an importer id outside the form"
  let ms ← ymap v
  pass (importerRules boot) ms

/-- N1 + N3: `importers` (the boot document's = `.` alone). -/
def importersChk (boot : Bool) (v : Node) : Except String Unit := do
  let ms ← ymap v
  check (!boot || ms.map (·.1) == ["."]) ": the boot document holds importer . alone"
  allOk (fun kv => under kv.1 (importerChk boot kv.1 kv.2)) ms

/-- N4: `type: directory`'s members. -/
def dirRules : Rules Node := ⟨[("type", fun _ => .ok ()), ("directory", ystrChk)], []⟩

/-- N4: `type: git`'s members. -/
def gitRules : Rules Node :=
  ⟨[("type", fun _ => .ok ()), ("repo", ystrChk), ("commit", ystrChk), ("path", ystrChk)], []⟩

/-- N4: `type: variations`'s members (`variants` any value). -/
def varRules : Rules Node := ⟨[("type", fun _ => .ok ()), ("variants", fun _ => .ok ())], []⟩

/-- N4: an archive resolution's members. -/
def tarRules : Rules Node :=
  ⟨[("integrity", sriChk), ("tarball", ystrChk), ("gitHosted", yboolChk), ("path", ystrChk),
      ("revision", yintChk)],
    []⟩

/-- N4: a package's `resolution` (`v` = its key's version text). -/
def resChk (v : String) (r : Node) : Except String Unit := do
  let ms ← ymap r
  match ms.lookup "type" with
  | some t =>
    let ty ← under "type" (ystr t)
    if ty == "directory" then
      pass dirRules ms
      need ms "directory"
    else
      if ty == "git" then
        pass gitRules ms
        need ms "repo"
        need ms "commit"
      else
        if ty == "variations" then
          pass varRules ms
          need ms "variants"
        else
          .error (": unsupported resolution type " ++ ty)
  | none =>
    check (!namedRegistry v) ": a package from a named registry"
    pass tarRules ms
    check ((ms.lookup "integrity").isSome || (ms.lookup "tarball").isSome)
        ": neither integrity nor tarball"
    check (classOf v).isSome (": an unsupported version form " ++ v)

/-- N4: `name` equal to the key's. -/
def nameChk (name : String) (v : Node) : Except String Unit := do
  let s ← ystr v
  check (s == name) ": differs from the key"

/-- N4: a package's members (the key's name + version text). -/
def pkgRules (name v : String) : Rules Node :=
  ⟨[("resolution", resChk v), ("version", versionChk), ("name", nameChk name)],
    ["engines", "cpu", "os", "libc", "deprecated", "hasBin", "peerDependencies",
      "peerDependenciesMeta", "bundledDependencies", "prepare", "specifiers"]⟩

/-- N4: one package. -/
def pkgChk (key : String) (v : Node) : Except String Unit := do
  let (name, ver) ←
    match splitKey key with
    | some p =>
      .ok p
    | none =>
      .error ": a key outside the form <name>@<version>"
  let ms ← ymap v
  pass (pkgRules name ver) ms
  need ms "resolution"
  if semver ver then
    .ok ()
  else
    need ms "version"

/-- N5: a reference group = alias → a reference string. -/
def refsChk (v : Node) : Except String Unit := do
  let ms ← ymap v
  allOk (fun kv => under kv.1 (ystrChk kv.2)) ms

/-- N5: a snapshot's members. -/
def snapRules : Rules Node :=
  ⟨[("dependencies", refsChk), ("optionalDependencies", refsChk)],
    ["transitivePeerDependencies", "optional", "id", "patched"]⟩

/-- N5: one snapshot. -/
def snapChk (v : Node) : Except String Unit := do
  let ms ← ymap v
  pass snapRules ms

/-- N2: `settings` = a mapping whose `integrityTarget` is a string (other members ignored). -/
def settingsChk (v : Node) : Except String Unit := do
  let ms ← ymap v
  match ms.lookup "integrityTarget" with
  | some t =>
    under "integrityTarget" (ystrChk t)
  | none =>
    .ok ()

/-- Each entry of a section's mapping. -/
def entriesChk (f : String → Node → Except String Unit) (v : Node) : Except String Unit := do
  let ms ← ymap v
  allOk (fun kv => under kv.1 (f kv.1 kv.2)) ms

/-- N2: a document's members (the boot document's importers: N1). -/
def topRules (boot : Bool) : Rules Node :=
  ⟨[("lockfileVersion", fun _ => .ok ()), ("importers", importersChk boot),
      ("packages", entriesChk pkgChk), ("snapshots", entriesChk fun _ => snapChk),
      ("settings", settingsChk)],
    ["catalogs", "overrides", "packageExtensionsChecksum", "pnpmfileChecksum",
      "untrackedPnpmfileReadPackageHook", "ignoredOptionalDependencies", "patchedDependencies",
      "time"]⟩

/-- A value's text in a refusal (a collection named). -/
def render : Node → String
  | .scalar _ t => t
  | .seq _ => "(a sequence)"
  | .map _ => "(a mapping)"

/-- N1 + A6: `lockfileVersion` first — the string `9.0`. -/
def version (ms : List (String × Node)) : Except String Unit :=
  match ms.lookup "lockfileVersion" with
  | none => .error "/lockfileVersion: missing"
  | some v =>
    if strOf v == some "9.0" then .ok () else .error ("unsupported lockfileVersion " ++ render v)

/-! ## Records -/

/-- N3: an importer — its id + each recorded reference (group, alias, reference). -/
structure Imp where
  id : String
  deps : List (String × String × String)
  deriving Repr, Inhabited

/-- N4 + N7: a package — its key, name, identity version, class + its integrity's SRI tokens
(parsed once: every snapshot of the package shares them). -/
structure Pkg where
  key : String
  name : String
  version : String
  cls : Class
  toks : List (String × String)
  deriving Repr, Inhabited

/-- N5: a snapshot — its key + each recorded reference (group, alias, reference). -/
structure Snap where
  key : String
  deps : List (String × String × String)
  deriving Repr, Inhabited

/-- Member `k`'s mapping entries (`[]` when absent or another kind). -/
def getMap (ms : List (String × Node)) (k : String) : List (String × Node) :=
  match ms.lookup k with
  | some (.map kvs) => kvs
  | _ => []

/-- A node's mapping entries (`[]` for another kind). -/
def entriesOf : Node → List (String × Node)
  | .map kvs => kvs
  | _ => []

/-- Member `k`'s string, `none` when absent or no string slot. -/
def strAt (ms : List (String × Node)) (k : String) : Option String := (ms.lookup k).bind strOf

/-- N3: an importer's recorded references, group by group. -/
def impOf (boot : Bool) (kv : String × Node) : Imp :=
  ⟨kv.1,
    (groupsOf boot).flatMap fun g =>
      (getMap (entriesOf kv.2) g).map fun d => (g, d.1, (strAt (entriesOf d.2) "version").getD "")⟩

/-- A marker test on a mapping member (a plain `true`). -/
def flag (ms : List (String × Node)) (k : String) : Bool :=
  match ms.lookup k with
  | some (.scalar .plain t) => t == "true"
  | _ => false

/-- N4: a positive `revision` (a plain integer other than `0`). -/
def revised (rs : List (String × Node)) : Bool :=
  match rs.lookup "revision" with
  | some (.scalar .plain t) => t != "0"
  | _ => false

/-- N4: a resolution's class (`v` = the key's version text; the layout ruled out the rest). -/
def resClass (v : String) (rs : List (String × Node)) : Class :=
  match strAt rs "type" with
  | some ty => if ty == "directory" then .localTree else if ty == "git" then .git else .runtime
  | none =>
    if revised rs then .patched
    else if flag rs "gitHosted" then .git else (classOf v).getD .registry

/-- N4 + N7: one package's record. -/
def pkgOf (kv : String × Node) : Pkg :=
  let (name, v) := (splitKey kv.1).getD ("", "")
  let ms := entriesOf kv.2
  let rs := getMap ms "resolution"
  ⟨kv.1, name, if semver v then v else (strAt ms "version").getD "", resClass v rs,
    ((strAt rs "integrity").bind Sri.parse).getD []⟩

/-- N5: one snapshot's record. -/
def snapOf (kv : String × Node) : Snap :=
  ⟨kv.1,
    ["dependencies", "optionalDependencies"].flatMap fun g =>
      (getMap (entriesOf kv.2) g).map fun d => (g, d.1, (strOf d.2).getD "")⟩

/-! ## N5: groups -/

/-- N5: a key's characters read backward (`d` = the open groups' depth, `g` = the current group
in source order): the base (backward) + the groups stripped from the end, in source order. -/
def groupsGo : List Char → Nat → List Char → List String → Option (List Char × List String)
  | [], 0, _, gs => some ([], gs)
  | [], _ + 1, _, _ => none
  | c :: r, 0, _, gs => if c == ')' then groupsGo r 1 [] gs else some (c :: r, gs)
  | c :: r, d + 1, g, gs =>
    if c == '(' then
      match d with
      | 0 => groupsGo r 0 [] (String.ofList g :: gs)
      | d' + 1 => groupsGo r (d' + 1) (c :: g) gs
    else if c == ')' then groupsGo r (d + 2) (c :: g) gs else groupsGo r (d + 1) (c :: g) gs

/-- N5: a snapshot key's base + its balanced groups stripped from the end (`none` = unbalanced). -/
def stripGroups (key : String) : Option (String × List String) :=
  (groupsGo key.toList.reverse 0 [] []).map fun r => (String.ofList r.1.reverse, r.2)

/-- N5: a patch group. -/
def isPatch (g : String) : Bool := "patch_hash=".toList.isPrefixOf g.toList

/-! ## N6: references -/

/-- N6: the first `@` comes before any `:` + `(`. -/
def atFirst : List Char → Bool
  | [] => false
  | c :: r => c == '@' || c != ':' && c != '(' && atFirst r

/-- N6: a reference's snapshot key (`none` = a `link:` reference): an `@`-led reference, or one
whose first `@` precedes its first `:` + `(`, = the key; else `<alias>@<reference>`. -/
def refKey (alias ref : String) : Option String :=
  if pre "link:" ref then none
  else if atFirst ref.toList then some ref else some (alias ++ "@" ++ ref)

/-- N6: one step of a path's walk over the importer trie: `some (node, k)` = the node's path + `k`
components no importer path continues with; `none` = past the lock's directory. -/
def walkStep (t : Trie String) (p : Option (Nat × Nat)) (c : String) : Option (Nat × Nat) :=
  match p with
  | none => none
  | some (j, k) =>
    if c.isEmpty || c == "." then some (j, k)
    else
      if c == ".." then
        match k with
        | k' + 1 => some (j, k')
        | 0 => if j == 0 then none else some (t.par.getD j 0, 0)
      else
        match k with
        | 0 =>
          match t.next[(j, c)]? with
          | some j' => some (j', 0)
          | none => some (j, 1)
        | k' + 1 => some (j, k' + 2)

/-- N6: a path's walk. -/
def walk (t : Trie String) (p : Option (Nat × Nat)) (cs : List String) : Option (Nat × Nat) :=
  cs.foldl (walkStep t) p

/-- N3: an importer id's components (`.` = none). -/
def idComps (id : String) : List String := if id == "." then [] else comps id

/-- One more importer path into the trie (an id holding `..` = no path: no link reaches it). -/
def markStep (acc : Trie String × Std.HashMap Nat Nat) (ii : Imp × Nat) :
    Trie String × Std.HashMap Nat Nat :=
  let (t, m) := acc
  let cs := idComps ii.1.id
  if cs.contains ".." then (t, m)
  else
    let (t', j) := t.insertFrom 0 cs
    (t', m.insert j ii.2)

/-- The trie of the importer paths + each importer's node. -/
def trieOf (is : List Imp) : Trie String × Std.HashMap Nat Nat :=
  is.zipIdx.foldl markStep (Trie.empty "", {})

/-- N6: a `link:<p>` reference's importer from a start position (an absolute `p` or one past the
lock's directory = none: a terminal link). -/
def linkTarget (t : Trie String) (marks : Std.HashMap Nat Nat) (start : Option (Nat × Nat))
    (p : String) : Option Nat :=
  if pre "/" p then none
  else
    match walk t start (comps p) with
    | some (j, 0) => marks[j]?
    | _ => none

/-- N6: a recorded reference's target (a lock index: importers first, then snapshots; `none` = a
terminal link): a `link:` reference through `lnk`, else its key among the snapshots (`n` = the
importers' count). -/
def target (sidx : Std.HashMap String Nat) (n : Nat) (lnk : String → Option Nat) (owner : String)
    (d : String × String × String) : Except String (Option Nat) :=
  match refKey d.2.1 d.2.2 with
  | none => .ok (lnk (String.ofList (d.2.2.toList.drop 5)))
  | some k =>
    match sidx[k]? with
    | some j => .ok (some (n + j))
    | none =>
      .error ("dangling reference " ++ d.2.2 ++ " at " ++ owner ++ "/" ++ d.1 ++ "/" ++ d.2.1)

/-- N6: an owner's references → their targets. -/
def targets (sidx : Std.HashMap String Nat) (n : Nat) (lnk : String → Option Nat) (owner : String)
    (ds : List (String × String × String)) : Except String (List Nat) := do
  let ts ← mapAll (target sidx n lnk owner) ds
  pure ts.reduceOption

/-! ## A document -/

/-- N5: each snapshot's base package index + patch mark. -/
def baseOf (pidx : Std.HashMap String Nat) (s : Snap) : Except String (Nat × Bool) :=
  match stripGroups s.key with
  | none => .error ("/snapshots/" ++ s.key ++ ": unbalanced groups")
  | some (b, gs) =>
    match pidx[b]? with
    | some i => .ok (i, gs.any isPatch)
    | none => .error ("/snapshots/" ++ s.key ++ ": no packages entry " ++ b)

/-- One more key → its index. -/
def idxStep (m : Std.HashMap String Nat) (ki : String × Nat) : Std.HashMap String Nat :=
  m.insert ki.1 ki.2

/-- Each key → its index. -/
def indexOf (ks : List String) : Std.HashMap String Nat := ks.zipIdx.foldl idxStep {}

/-- N5: the first package without a snapshot. -/
def unsnapped (ps : List Pkg) (bs : List (Nat × Bool)) : Option Pkg :=
  let has := Std.HashSet.ofList (bs.map (·.1))
  (ps.zipIdx.find? fun pi => !has.contains pi.2).map (·.1)

/-- B3: the recorded references (links included). -/
def refCount (is : List Imp) (ss : List Snap) : Nat :=
  (is.map (·.deps.length)).sum + (ss.map (·.deps.length)).sum

/-- One more importer's targets (its start position walked once). -/
def impTargets (sidx : Std.HashMap String Nat) (n : Nat) (t : Trie String)
    (marks : Std.HashMap Nat Nat) (im : Imp) : Except String (List Nat) :=
  targets sidx n (linkTarget t marks (walk t (some (0, 0)) (idComps im.id)))
    ("/importers/" ++ im.id) im.deps

/-- L3: an importer's identity — a local root. -/
def impIdent (it : Imp × List Nat) : Ident := ⟨it.1.id, none, .localTree, {}, it.2⟩

/-- L1 + K4: a snapshot's identity — its base package's name, identity version + SRI tokens;
`patched` for a patch group over an archive (L2: a local tree stays a root). -/
def snapIdent (comparable : Bool) (ps : Array Pkg) (bt : (Nat × Bool) × List Nat) : Ident :=
  let p := ps.getD bt.1.1 default
  ⟨p.name, some p.version, if bt.1.2 && p.cls != .localTree then .patched else p.cls,
    { artifact := .sri comparable p.toks }, bt.2⟩

/-- L1 + L3: the lock graph — the importers, then the snapshots. -/
def lockOf (comparable : Bool) (is : List Imp) (ps : Array Pkg) (bs : List (Nat × Bool))
    (its sts : List (List Nat)) : Lock :=
  ⟨.npm, ((is.zip its).map impIdent ++ (bs.zip sts).map (snapIdent comparable ps)).toArray⟩

/-- N1: the boot document's `importers` present. -/
def bootChk (boot : Bool) (ms : List (String × Node)) : Except String Unit :=
  if boot then need ms "importers" else .ok ()

/-- N5: every package has a snapshot (the first without one named). -/
def snappedChk (ps : List Pkg) (bs : List (Nat × Bool)) : Except String Unit :=
  match unsnapped ps bs with
  | some p => .error ("/packages/" ++ p.key ++ ": no snapshot")
  | none => .ok ()

/-- N1–N7 + B3 (counts `n0` identities + `e0` references before it): a document's lock graph + the
file's counts so far. -/
def docOf (boot : Bool) (n0 e0 : Nat) (ms : List (String × Node)) :
    Except String (Nat × Nat × Lock) := do
  version ms
  pass (topRules boot) ms
  bootChk boot ms
  let is := (getMap ms "importers").map (impOf boot)
  let ps := (getMap ms "packages").map pkgOf
  let ss := (getMap ms "snapshots").map snapOf
  let bs ← mapAll (baseOf (indexOf (ps.map (·.key)))) ss
  snappedChk ps bs
  let n := n0 + ss.length
  let e := e0 + refCount is ss
  check (n ≤ maxIds) ("more than " ++ toString maxIds ++ " identities")
  check (e ≤ maxEdges) ("more than " ++ toString maxEdges ++ " edges")
  let sidx := indexOf (ss.map (·.key))
  let ni := is.length
  let sts ← mapAll (fun s => targets sidx ni (fun _ => none) ("/snapshots/" ++ s.key) s.deps) ss
  let tm := trieOf is
  let its ← mapAll (impTargets sidx ni tm.1 tm.2) is
  pure
      (n, e,
        lockOf ((strAt (getMap ms "settings") "integrityTarget").isNone) is ps.toArray bs its sts)

/-- F1: a `pnpm-lock.yaml`'s bytes → its occurrences, or the first refusal's cause (a boot
document's led by `boot document: `). -/
def read (b : ByteArray) : Except String (List Occurrence) :=
  match Yaml.read b with
  | .error r => .error r.text
  | .ok [d] => do
    let (_, _, g) ← docOf false 0 0 d
    pure g.occurrences
  | .ok [bd, d] => do
    let (n, e, _) ← (docOf true 0 0 bd).mapError ("boot document: " ++ ·)
    let (_, _, g) ← docOf false n e d
    pure g.occurrences
  | .ok _ => .error "internal: a stream of neither one nor two documents"

end FvdepCore.Scan.Pnpm

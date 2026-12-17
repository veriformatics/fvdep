import FvdepCore.Json.Decode
import FvdepCore.Scan.Graph
import FvdepCore.Scan.Layout
import FvdepCore.Scan.Sri
import Std.Data.HashMap
import Std.Data.HashSet
import Std.Data.TreeMap

/-! F2: `package-lock.json` → its occurrences (`docs/contracts/U12-scan.md` P1–P6, J1, L1–L7, B3;
A6's order): J's decode → `lockfileVersion` first → the top members in J's member order →
`packages` (empty = no rows, else `""` present) → each entry in J's order: its key (P2), its
members (P3), its class (P4) → B3's identities + edges → each entry's declared names resolved (P5
over a location trie: each node's answers computed once from its walk parent's; a link → its
target; npm's permitted misses; a root's registry-spec miss = L6's unresolved) → the
lock graph (roots = the local entries, L3) → L7's occurrences, then L6's. Proven exact against
`FvdepAudit.Scan.Npm.Spec.LockS` (`npmExact`). -/

namespace FvdepCore.Scan.Npm

open FvdepCore.Json (Value)
open Layout

/-! ## P2 keys + P5 names -/

/-- `node_modules`'s characters. -/
def nm : List Char := ['n', 'o', 'd', 'e', '_', 'm', 'o', 'd', 'u', 'l', 'e', 's']

/-- P2: a location component — not empty, `.`, `..` or `node_modules`. -/
def compOk (c : List Char) : Bool := !(c.isEmpty || c == ['.'] || c == ['.', '.'] || c == nm)

/-- P2: a key's kind — the root `""`, a local location, an install location (its hops' package
names, outermost first). -/
inductive Kind where
  | root
  | localLoc
  | install (names : List String)
  deriving Repr, DecidableEq, Inhabited

/-- P2: the hops of an install location from its first `node_modules` — each `node_modules/<n>`
(`<n>` a component not led by `@`) or `node_modules/@<s>/<n>` (`<s>` nonempty, `<n>` a
component not led by `@`); their names in order (`none` outside the form). -/
def hops : List (List Char) → Option (List String)
  | [] => some []
  | [_] => none
  | m :: c :: rest =>
    if m != nm then none
    else
      match c, rest with
      | '@' :: s, n :: rest' =>
        if !s.isEmpty && compOk n && n.head? != some '@' then
          (hops rest').map (String.ofList ('@' :: s ++ '/' :: n) :: ·)
        else none
      | '@' :: _, [] => none
      | c, rest =>
        if compOk c && c.head? != some '@' then (hops rest).map (String.ofList c :: ·) else none

/-- P2: a key's kind (`none` outside the forms): the components before the first `node_modules`
= a local location (every one `compOk`), the rest = its hops. -/
def kind (key : String) : Option Kind :=
  if key.isEmpty then some .root
  else
    let cs := key.toList.splitOn '/'
    let pre := cs.takeWhile (· != nm)
    let rest := cs.dropWhile (· != nm)
    if !pre.all compOk then none
    else if rest.isEmpty then some .localLoc else (hops rest).map .install

/-- P5: a declared name = one package name: `<n>` (not led by `@`) or `@<s>/<n>`. -/
def nameOk (n : String) : Bool :=
  match n.toList.splitOn '/' with
  | [('@' :: s), r] => compOk s && compOk r
  | [c] => c.head? != some '@' && compOk c
  | _ => false

/-! ## Layout (P1, P3) -/

/-- L1: a nonempty version text. -/
def versionChk (v : Value) : Except String Unit := do
  let s ← jstr v
  if s.isEmpty then
    .error ": empty"
  else
    .ok ()

/-- K4: an SRI integrity text. -/
def sriChk (v : Value) : Except String Unit := do
  let s ← jstr v
  if (Sri.parse s).isSome then
    .ok ()
  else
    .error ": not an SRI integrity"

/-- P3: a map of strings keyed by package names (P5). -/
def mapChk (v : Value) : Except String Unit := do
  let ms ← jobj v
  allOk (fun kv => under kv.1 (if nameOk kv.1 then jstrChk kv.2 else .error ": not a package name"))
      ms

/-- P3: `peerDependenciesMeta` = name → {`optional`: bool} (the names unchecked: the graph never
reads them). -/
def metaChk (v : Value) : Except String Unit := do
  let ms ← jobj v
  allOk
      (fun kv =>
        under kv.1
          (do
            let o ← jobj kv.2
            pass ⟨[("optional", jboolChk)], []⟩ o))
      ms

/-- P3: an entry's members. -/
def entryRules : Rules Value :=
  ⟨[("version", versionChk), ("resolved", jstrChk), ("integrity", sriChk), ("link", jboolChk),
      ("name", jstrChk), ("dependencies", mapChk), ("optionalDependencies", mapChk),
      ("peerDependencies", mapChk), ("peerDependenciesMeta", metaChk), ("devDependencies", mapChk),
      ("inBundle", jboolChk), ("dev", jboolChk), ("optional", jboolChk), ("devOptional", jboolChk),
      ("peer", jboolChk), ("extraneous", jboolChk)],
    ["license", "engines", "bin", "funding", "cpu", "os", "libc", "deprecated", "hasInstallScript",
      "hasShrinkwrap", "workspaces", "bundleDependencies", "bundledDependencies",
      "acceptDependencies"]⟩

/-- P1: the top-level members (v2's legacy `dependencies` ignored; in v3 refused). -/
def topRules (v3 : Bool) : Rules Value :=
  ⟨[("lockfileVersion", fun _ => .ok ()), ("packages", fun v => unit (jobj v))],
    ["name", "version", "requires"] ++ (if v3 then [] else ["dependencies"])⟩

/-- P1 + A6: the version member first — 2 or 3 (`true` = 3). -/
def version (ms : List (String × Value)) : Except String Bool :=
  match ms.lookup "lockfileVersion" with
  | some (.int 2) => .ok false
  | some (.int 3) => .ok true
  | some v => .error ("unsupported lockfileVersion " ++ jrender v)
  | none => .error "/lockfileVersion: missing"

/-! ## Entries (P2–P4, P6) -/

/-- A `packages` entry: its key + kind, a link's target key, its package, version, class,
integrity + its four dependency maps (each (name, spec) in J's order). -/
structure Entry where
  key : String
  kind : Kind
  link : Option String
  pkg : String
  version : Option String
  cls : Class
  integrity : Option String
  deps : List (String × String)
  opt : List (String × String)
  peer : List (String × String)
  dev : List (String × String)
  deriving Repr, Inhabited

/-- P4: a prefix test. -/
def pre (p s : String) : Bool := p.toList.isPrefixOf s.toList

/-- P4: an install location's non-link class from `inBundle` + `resolved` (`none` = an
unsupported `resolved`). -/
def classOf (bundle : Bool) : Option String → Option Class
  | none => if bundle then some .bundled else some .registry
  | some r =>
    if bundle then some .bundled
    else
      if pre "https://registry.npmjs.org/" r then some .registry
      else
        if pre "http://" r || pre "https://" r then some .url
        else
          if pre "file:" r then some .file
          else if pre "git+" r || pre "git:" r || pre "github:" r then some .git else none

/-- A map member's (name, spec) pairs (each value checked a string first). -/
def specs (ms : List (String × Value)) (k : String) : List (String × String) :=
  (jgetObj ms k).map fun kv =>
    (kv.1,
      match kv.2 with
      | .str s => s
      | _ => "")

/-- P2: one more `packages` key's kind. -/
def kindStep (m : Std.HashMap String Kind) (kv : String × Value) : Std.HashMap String Kind :=
  match kind kv.1 with
  | some k => m.insert kv.1 k
  | none => m

/-- P2: each `packages` key's kind (a key outside the forms: none). -/
def kindsOf (pk : List (String × Value)) : Std.HashMap String Kind := pk.foldl kindStep {}

/-- P2–P4: one entry, given the `packages` keys' kinds (a link's target must be a local entry). -/
def entry (kinds : Std.HashMap String Kind) (key : String) (v : Value) : Except String Entry := do
  let k ←
    match kind key with
    | some k =>
      .ok k
    | none =>
      .error ": a key outside the form"
  let ms ← jobj v
  pass entryRules ms
  let base : Entry :=
    ⟨key, k, none, (jgetStr? ms "name").getD key, jgetStr? ms "version", .localTree,
      jgetStr? ms "integrity", specs ms "dependencies", specs ms "optionalDependencies",
      specs ms "peerDependencies", specs ms "devDependencies"⟩
  match k with
  | .install names =>
    if jgetBool ms "link" then
      match jgetStr? ms "resolved" with
      | some t =>
        if kinds[t]? == some .localLoc then
          .ok { base with link := some t }
        else
          .error ": a link whose target is no local entry"
      | none =>
        .error ": a link whose target is no local entry"
    else
      do
        need ms "version"
        let c ←
          match classOf (jgetBool ms "inBundle") (jgetStr? ms "resolved") with
          | some c =>
            .ok c
          | none =>
            .error ("/resolved: an unsupported resolved " ++ (jgetStr? ms "resolved").getD "")
        pure
            { base with
              pkg := (jgetStr? ms "name").getD (names.getLastD ""), cls := c }
  | _ =>
    .ok base

/-! ## P5 edges + L6 -/

/-- A location's components (the root `""` = none). -/
def locOf (key : String) : List (List Char) := if key.isEmpty then [] else key.toList.splitOn '/'

/-- P5: an npm-package-arg URL scheme `^[A-Za-z][A-Za-z0-9+.-]*:`'s rest. -/
def schemeRest : List Char → Bool
  | [] => false
  | c :: r => c == ':' || ((c.isAlphanum || c == '+' || c == '.' || c == '-') && schemeRest r)

/-- P5: a URL = npm-package-arg's `^[A-Za-z][A-Za-z0-9+.-]*:`. -/
def scheme (s : String) : Bool :=
  match s.toList with
  | c :: r => c.isAlpha && schemeRest r
  | [] => false

/-- P5: a registry spec = npm-package-arg's fallthrough (an `npm:` alias; no URL, path or
hosted-git shorthand). -/
def registrySpec (s : String) : Bool :=
  pre "npm:" s ||
    !(scheme s || pre "." s || pre "/" s || pre "~/" s || (s.toList.contains '/' && !pre "@" s))

/-- A key in a refusal's text (the root = `""`). -/
def owner (key : String) : String := if key.isEmpty then "\"\"" else key

/-- P5's miss rules: npm's permitted miss, a non-root's prod miss, a root's (L6). -/
inductive Miss where
  | skip
  | refuse
  | root
  deriving Repr, DecidableEq

/-! ## P5's walk over location ids (each node's answers once: linear in the keys + names) -/

/-- A location trie's edge (P5's walk over location ids): a local location's component, or an
install hop's package name. -/
inductive Label where
  | loc (c : String)
  | hop (n : String)
  deriving DecidableEq, Hashable, Inhabited

/-- A local component's label. -/
def locLabel (c : List Char) : Label := .loc (String.ofList c)

/-- A `packages` key's labels (by its kind): its local components, then its install hops' names. -/
def labelsOf (key : String) : Kind → List Label
  | .root => []
  | .localLoc => (locOf key).map locLabel
  | .install names => ((locOf key).takeWhile (· != nm)).map locLabel ++ names.map .hop

/-- The location trie: node 0 = the root `""`; `next` = each (node, label) → its child; per node its
parent + label (the root's own: 0 + a placeholder). -/
structure Trie where
  next : Std.HashMap (Nat × Label) Nat
  par : Array Nat
  lab : Array Label

/-- The trie of the root alone. -/
def Trie.empty : Trie := ⟨{}, #[0], #[.loc ""]⟩

/-- Node `i`'s child by label `l`, created when absent (the fields destructured first: each update
then owns its map or array instead of copying it). -/
def Trie.child (t : Trie) (i : Nat) (l : Label) : Trie × Nat :=
  let ⟨next, par, lab⟩ := t
  match next[(i, l)]? with
  | some j => (⟨next, par, lab⟩, j)
  | none =>
    let n := par.size
    (⟨next.insert (i, l) n, par.push i, lab.push l⟩, n)

/-- One more label down a path. -/
def Trie.step (ti : Trie × Nat) (l : Label) : Trie × Nat :=
  let (t, i) := ti
  t.child i l

/-- A label path's node from node `i`, its nodes created as needed. -/
def Trie.insertFrom (t : Trie) (i : Nat) (p : List Label) : Trie × Nat := p.foldl Trie.step (t, i)

/-- One more entry: its key's node (its path's nodes created as needed). -/
def nodeStep (acc : Trie × Array Nat) (e : Entry) : Trie × Array Nat :=
  let (t, ids) := acc
  let (t', i) := t.insertFrom 0 (labelsOf e.key e.kind)
  (t', ids.push i)

/-- The trie over every `packages` key + each entry's node, in order. -/
def nodesOf (es : List Entry) : Trie × Array Nat := es.foldl nodeStep (Trie.empty, #[])

/-- One more entry's node: a key sits there; a hop node = a present hop child (name, key) of its
parent. -/
def keyStep (t : Trie) (acc : Array Bool × Array (List (String × String))) (ei : Entry × Nat) :
    Array Bool × Array (List (String × String)) :=
  let (has, inst) := acc
  let has := has.set! ei.2 true
  match t.lab.getD ei.2 default with
  | .hop n => (has, inst.modify (t.par.getD ei.2 0) ((n, ei.1.key) :: ·))
  | .loc _ => (has, inst)

/-- Per node: whether a key sits there + its present hop children (name, key). -/
def keysOf (t : Trie) (es : List Entry) (ids : Array Nat) :
    Array Bool × Array (List (String × String)) :=
  (es.zip ids.toList).foldl (keyStep t)
    (Array.replicate t.par.size false, Array.replicate t.par.size [])

/-- Node `j`'s walk parent given the earlier nodes' (`w`): a hop node's = its trie parent; a local
node's = its nearest proper prefix holding a key, else the root. -/
def walkPar (t : Trie) (has : Array Bool) (w : Array Nat) (j : Nat) : Nat :=
  let p := t.par.getD j 0
  match t.lab.getD j default with
  | .hop _ => p
  | .loc _ => if p == 0 || has.getD p false then p else w.getD p 0

/-- Nodes `w.size`… in id order: each one's walk parent + its answers (its present hop children over
its walk parent's answers: each declared name → the key the walk from the node reaches). -/
def answersGo (t : Trie) (has : Array Bool) (inst : Array (List (String × String))) :
    Nat →
      Array Nat × Array (Std.TreeMap String String) → Array Nat × Array (Std.TreeMap String String)
  | 0, acc => acc
  | k + 1, acc =>
    let (w, a) := acc
    let wj := walkPar t has w w.size
    let aj := (a.getD wj ∅).insertMany (inst.getD w.size [])
    answersGo t has inst k (w.push wj, a.push aj)

/-- Each node's answers (node 0 = the root: its present hop children alone). -/
def answers (t : Trie) (has : Array Bool) (inst : Array (List (String × String))) :
    Array (Std.TreeMap String String) :=
  (answersGo t has inst (t.par.size - 1)
      (#[0], #[(∅ : Std.TreeMap String String).insertMany (inst.getD 0 [])])).2

/-- P5: an entry's declared name → its target key through its node's answers (a link's target in
its place). -/
def target (ans : Array (Std.TreeMap String String)) (links : Std.HashMap String String) (i : Nat)
    (n : String) : Option String := ((ans.getD i ∅)[n]?).map fun k => links[k]?.getD k

/-- P5 + L6: one group's declared names, in order → their targets + a root's new misses (`seen` =
the root's earlier misses by name: one name with two specs refused). -/
def groupOf (tgt : String → Option String) (key : String) (miss : Miss)
    (seen : Std.HashMap String String) :
    List (String × String) → Except String (List String × List (String × String))
  | [] => .ok ([], [])
  | d :: ds =>
    match tgt d.1 with
    | some t => (groupOf tgt key miss seen ds).map fun r => (t :: r.1, r.2)
    | none =>
      match miss with
      | .skip => groupOf tgt key miss seen ds
      | .refuse => .error ("unresolved dependency " ++ d.1 ++ " of " ++ owner key)
      | .root =>
        if !registrySpec d.2 then
          .error
            ("unresolved dependency " ++ d.1 ++ " of " ++ owner key ++ ": a non-registry spec " ++
              d.2)
        else
          match seen[d.1]? with
          | some s =>
            if s == d.2 then groupOf tgt key miss seen ds
            else .error (d.1 ++ ": two root groups with different specs and no install")
          | none => (groupOf tgt key miss (seen.insert d.1 d.2) ds).map fun r => (r.1, d :: r.2)

/-- L6: a root's misses by name (a name's first spec, as a list lookup reads it). -/
def seenOf (ms : List (String × String)) : Std.HashMap String String :=
  ms.reverse.foldl (fun m d => m.insert d.1 d.2) {}

/-- An entry's root mark (L3: the root + every local location). -/
def isRoot (e : Entry) :
    Bool := match e.kind with
  | .install _ => false
  | _ => true

/-- P5 + L6: an entry's edges (dependencies minus the names it lists as optional, then
optionalDependencies, peerDependencies, a root's devDependencies) → its targets + its misses (`t` =
its declared names' targets). -/
def edges (t : String → Option String) (e : Entry) :
    Except String (List String × List (String × String)) := do
  let opt := Std.HashSet.ofList (e.opt.map (·.1))
  let prod := e.deps.filter fun d => !opt.contains d.1
  let main := if isRoot e then Miss.root else Miss.refuse
  let a ← groupOf t e.key main {} prod
  let b ← groupOf t e.key .skip {} e.opt
  let c ← groupOf t e.key .skip {} e.peer
  let d ←
    if isRoot e then
      groupOf t e.key .root (seenOf a.2) e.dev
    else
      .ok ([], [])
  pure (a.1 ++ b.1 ++ c.1 ++ d.1, a.2 ++ d.2)

/-- B3: the recorded edges — every entry's four maps + every link. -/
def edgeCount (es : List Entry) : Nat :=
  (es.map fun e =>
      e.deps.length + e.opt.length + e.peer.length + e.dev.length +
        if e.link.isSome then 1 else 0).sum

/-- K4: an identity's artifact observation (the tarball's SRI tokens). -/
def obsOf (e : Entry) : Obs :=
  if e.cls == .localTree then {}
  else { artifact := .sri true ((e.integrity.bind Sri.parse).getD []) }

/-- P5: one more entry's link target. -/
def linkStep (m : Std.HashMap String String) (e : Entry) : Std.HashMap String String :=
  match e.link with
  | some t => m.insert e.key t
  | none => m

/-- P5: each link entry's target key. -/
def linksOf (es : List Entry) : Std.HashMap String String := es.foldl linkStep {}

/-- P5 + L6: an entry's edges through its node's answers. -/
def edgesAt (ans : Array (Std.TreeMap String String)) (links : Std.HashMap String String)
    (ei : Entry × Nat) : Except String (List String × List (String × String)) :=
  edges (target ans links ei.2) ei.1

/-- P5 + L6: every entry's edges, each name resolved through its node's answers (the answers + the
link map = arguments of one partial application: computed once, never per entry). -/
def edgesAll (es : List Entry) : Except String (List (List String × List (String × String))) :=
  let ix := nodesOf es
  let ks := keysOf ix.1 es ix.2
  mapAll (edgesAt (answers ix.1 ks.1 ks.2) (linksOf es)) (es.zip ix.2.toList)

/-- L1: one more identity's key → its index. -/
def idxStep (m : Std.HashMap String Nat) (eti : (Entry × List String) × Nat) :
    Std.HashMap String Nat := m.insert eti.1.1.key eti.2

/-- L1: each identity's key → its index (the identities = the non-link entries; B3 counts every
`packages` key instead: the two counts differ on purpose). -/
def idxOf (ids : List (Entry × List String)) : Std.HashMap String Nat :=
  (ids.zipIdx).foldl idxStep {}

/-- The lock graph: the non-link entries in J's order (roots = the local ones), each with its
targets' indices. -/
def lockOf (es : List Entry) (ts : List (List String)) : Lock :=
  let ids := (es.zip ts).filter fun et => et.1.link.isNone
  let idx := idxOf ids
  ⟨.npm,
    (ids.map fun et =>
        ({  package := et.1.pkg
            version := et.1.version
            cls := et.1.cls
            obs := obsOf et.1
            deps := et.2.filterMap (idx[·]?) } : Ident)).toArray⟩

/-- L6: the roots' unresolved declarations, in file order. -/
def unresolvedOf (es : List Entry) (rs : List (List String × List (String × String))) :
    List Occurrence :=
  ((es.zip rs).filter (isRoot ·.1)).flatMap fun er => er.2.2.map fun d => .unresolved .npm d.1 d.2

/-! ## The lock -/

/-- P1 (A6: the version member first): a decoded document's `packages` members. -/
def top (v : Value) : Except String (List (String × Value)) := do
  let ms ← (jobj v).mapError fun _ => "the document is no object"
  let v3 ← version ms
  pass (topRules v3) ms
  need ms "packages"
  pure (jgetObj ms "packages")

/-- P1–P6 + B3 + L3–L7: a nonempty `packages`' occurrences. -/
def lock (pk : List (String × Value)) : Except String (List Occurrence) := do
  check (pk.lookup "").isSome "/packages: no root entry \"\""
  let kinds := kindsOf pk
  let es ← mapAll (fun kv => (entry kinds kv.1 kv.2).mapError (("/packages/" ++ kv.1) ++ ·)) pk
  check (pk.length ≤ maxIds) ("more than " ++ toString maxIds ++ " identities")
  check (edgeCount es ≤ maxEdges) ("more than " ++ toString maxEdges ++ " edges")
  let rs ← edgesAll es
  pure ((lockOf es (rs.map (·.1))).occurrences ++ unresolvedOf es rs)

/-- P1–P6 + B3 + L3–L7: a decoded lock's occurrences (an empty `packages` = none). -/
def manifest (v : Value) : Except String (List Occurrence) := do
  let pk ← top v
  if pk.isEmpty then
    pure []
  else
    lock pk

/-- F2: a `package-lock.json`'s bytes → its occurrences, or the first refusal's cause. -/
def read (b : ByteArray) : Except String (List Occurrence) :=
  match Json.decode b with
  | .ok v => manifest v
  | .error e => .error (jcause e)

end FvdepCore.Scan.Npm

import FvdepCore.Json.Decode
import FvdepCore.Scan.Graph
import FvdepCore.Scan.Layout
import FvdepCore.Scan.Sri
import Std.Data.HashMap

/-! F2: `package-lock.json` → its occurrences (`docs/contracts/U12-scan.md` P1–P6, J1, L1–L7, B3;
A6's order): J's decode → `lockfileVersion` first → the top members in J's member order →
`packages` (empty = no rows, else `""` present) → each entry in J's order: its key (P2), its
members (P3), its class (P4) → B3's identities + edges → each entry's declared names resolved (P5:
a link → its target; npm's permitted misses; a root's registry-spec miss = L6's unresolved) → the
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

/-- A location's key. -/
def keyOf (l : List (List Char)) : String := String.ofList (['/'].intercalate l)

/-- P5: the components before a location's last `node_modules`. -/
def beforeLast (l : List (List Char)) : List (List Char) :=
  ((l.reverse.dropWhile (· != nm)).drop 1).reverse

/-- P5: a local location's nearest proper prefix that is a key, else the root. -/
def nearest (present : String → Bool) (l : List (List Char)) : List (List Char) :=
  match (List.range (l.length - 1)).reverse.find? fun k => present (keyOf (l.take (k + 1))) with
  | some k => l.take (k + 1)
  | none => []

/-- P5: the parent location (by path syntax: an install location minus its last hop, whether or not
that prefix is a key; a local location's nearest proper prefix key, else the root). -/
def parent (present : String → Bool) (l : List (List Char)) : List (List Char) :=
  if l.contains nm then beforeLast l else nearest present l

/-- P5 (Arborist's `resolve`): from location `l`, the first present key among `l/node_modules/n`,
then the same from `parent l`, up to `node_modules/n`; `fuel` = the location's length + 1 (each
parent is shorter). -/
def resolveGo (present : String → Bool) (n : String) : Nat → List (List Char) → Option String
  | 0, _ => none
  | fuel + 1, l =>
    let k := keyOf (l ++ nm :: n.toList.splitOn '/')
    if present k then some k
    else if l.isEmpty then none else resolveGo present n fuel (parent present l)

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

/-- P5 + L6: one group's declared names, in order → their targets + a root's new misses (`seen` =
the root's earlier misses: one name with two specs refused). -/
def group (tgt : String → Option String) (key : String) (miss : Miss)
    (seen : List (String × String)) :
    List (String × String) → Except String (List String × List (String × String))
  | [] => .ok ([], [])
  | d :: ds =>
    match tgt d.1 with
    | some t => (group tgt key miss seen ds).map fun r => (t :: r.1, r.2)
    | none =>
      match miss with
      | .skip => group tgt key miss seen ds
      | .refuse => .error ("unresolved dependency " ++ d.1 ++ " of " ++ owner key)
      | .root =>
        if !registrySpec d.2 then
          .error
            ("unresolved dependency " ++ d.1 ++ " of " ++ owner key ++ ": a non-registry spec " ++
              d.2)
        else
          match seen.lookup d.1 with
          | some s =>
            if s == d.2 then group tgt key miss seen ds
            else .error (d.1 ++ ": two root groups with different specs and no install")
          | none => (group tgt key miss ((d.1, d.2) :: seen) ds).map fun r => (r.1, d :: r.2)

/-- An entry's root mark (L3: the root + every local location). -/
def isRoot (e : Entry) :
    Bool := match e.kind with
  | .install _ => false
  | _ => true

/-- P5 + L6: an entry's edges (dependencies minus the names it lists as optional, then
optionalDependencies, peerDependencies, a root's devDependencies) → its targets + its misses. -/
def edgesOf (tgt : List (List Char) → String → Option String) (e : Entry) :
    Except String (List String × List (String × String)) := do
  let t := tgt (locOf e.key)
  let prod := e.deps.filter fun d => !(e.opt.map (·.1)).contains d.1
  let main := if isRoot e then Miss.root else Miss.refuse
  let a ← group t e.key main [] prod
  let b ← group t e.key .skip [] e.opt
  let c ← group t e.key .skip [] e.peer
  let d ←
    if isRoot e then
      group t e.key .root a.2 e.dev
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

/-- P5: entry location `l`'s declared name `n` → its target key (a link's in its place). -/
def tgtOf (kinds : Std.HashMap String Kind) (links : Std.HashMap String String)
    (l : List (List Char)) (n : String) : Option String :=
  (resolveGo kinds.contains n (l.length + 1) l).map fun k => links[k]?.getD k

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
  let rs ← mapAll (edgesOf (tgtOf kinds (linksOf es))) es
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

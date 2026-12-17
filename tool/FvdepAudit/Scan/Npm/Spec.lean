import FvdepAudit.Json.Spec
import FvdepAudit.Scan.Layout.Spec
import FvdepAudit.Scan.Model.Spec
import FvdepCore.Scan.Npm

/-! F2's relation (`docs/contracts/U12-scan.md` P1–P6, J1, L1–L7, B3), written from the contract
apart from the shipped reader (`FvdepCore.Scan.Npm`): J's value, its layout (P1, P3), P2's keys,
P4's classes, B3's counts, P5's resolution (Arborist's walk) + L6's unresolved declarations, then
L3–L5 + L7's occurrences. The shipped record types `Kind` + `Entry` = shared data. -/

namespace FvdepAudit.Scan.Npm.Spec

open FvdepCore.Scan FvdepAudit.Scan.Layout.Spec
open FvdepCore.Scan.Npm (Kind Entry)
open FvdepCore.Json (Value)

/-! ## P2 keys + P5 names -/

/-- `node_modules`'s characters. -/
def nmS : List Char := ['n', 'o', 'd', 'e', '_', 'm', 'o', 'd', 'u', 'l', 'e', 's']

/-- P2: a location component — no `/`, not empty, `.`, `..` or `node_modules`. -/
def CompS (c : List Char) : Prop := '/' ∉ c ∧ c ≠ [] ∧ c ≠ ['.'] ∧ c ≠ ['.', '.'] ∧ c ≠ nmS

/-- P2: an install location's hops from its first `node_modules` + their package names —
`node_modules/<n>` (`<n>` not led by `@`) or `node_modules/@<s>/<n>`. -/
inductive HopsS : List (List Char) → List String → Prop
  | nil : HopsS [] []
  |
  plain {c : List Char} {rest : List (List Char)} {ns : List String} :
    CompS c → c.head? ≠ some '@' → HopsS rest ns → HopsS (nmS :: c :: rest) (String.ofList c :: ns)
  |
  scope {s n : List Char} {rest : List (List Char)} {ns : List String} :
    s ≠ [] →
      '/' ∉ s →
      CompS n →
      n.head? ≠ some '@' →
      HopsS rest ns →
      HopsS (nmS :: ('@' :: s) :: n :: rest) (String.ofList ('@' :: s ++ '/' :: n) :: ns)

/-- P2: a key's kind — `""` = the root; a local location = components joined by `/`; an install
location = a local prefix (maybe none), then its hops. -/
inductive KindS : String → Kind → Prop
  | root : KindS "" .root
  |
  loc {cs : List (List Char)} :
    cs ≠ [] → (∀ c ∈ cs, CompS c) → KindS (String.ofList (['/'].intercalate cs)) .localLoc
  |
  install {pre hs : List (List Char)} {ns : List String} :
    (∀ c ∈ pre, CompS c) →
      HopsS hs ns → ns ≠ [] → KindS (String.ofList (['/'].intercalate (pre ++ hs))) (.install ns)

/-- P5: a declared name — one component not led by `@`, or `@<s>/<n>` (two components). -/
def NameS (n : String) : Prop :=
  CompS n.toList ∧ n.toList.head? ≠ some '@' ∨
    ∃ s r, n.toList = '@' :: s ++ '/' :: r ∧ CompS s ∧ CompS r

/-! ## Layout (P1, P3) -/

/-- L1: a nonempty version text. -/
def VersionV (v : Value) : Prop := ∃ s, v = .str s ∧ s ≠ ""

/-- K4: an SRI integrity text. -/
def SriV (v : Value) : Prop := ∃ s outs, v = .str s ∧ FvdepAudit.Scan.Model.Spec.SriS s outs

/-- P3: a map of strings keyed by package names (P5). -/
def MapV (v : Value) : Prop := ∃ ms, v = .obj ms ∧ ∀ kv ∈ ms, NameS kv.1 ∧ IsJStr kv.2

/-- P3: `peerDependenciesMeta` = any text → `{}` or `{"optional": bool}`. -/
def MetaV (v : Value) : Prop :=
  ∃ ms, v = .obj ms ∧ ∀ kv ∈ ms, ∃ o, kv.2 = .obj o ∧ PassS ⟨[("optional", IsJBool)], []⟩ o

/-- P3: an entry's members + their forms; the ignored names. -/
def entryRulesS : RulesS Value :=
  ⟨[("version", VersionV), ("resolved", IsJStr), ("integrity", SriV), ("link", IsJBool),
      ("name", IsJStr), ("dependencies", MapV), ("optionalDependencies", MapV),
      ("peerDependencies", MapV), ("peerDependenciesMeta", MetaV), ("devDependencies", MapV),
      ("inBundle", IsJBool), ("dev", IsJBool), ("optional", IsJBool), ("devOptional", IsJBool),
      ("peer", IsJBool), ("extraneous", IsJBool)],
    ["license", "engines", "bin", "funding", "cpu", "os", "libc", "deprecated", "hasInstallScript",
      "hasShrinkwrap", "workspaces", "bundleDependencies", "bundledDependencies",
      "acceptDependencies"]⟩

/-- P1: the top-level members (`v3`: lockfileVersion 3, where v2's legacy `dependencies` is
refused). -/
def topRulesS (v3 : Bool) : RulesS Value :=
  ⟨[("lockfileVersion", fun _ => True), ("packages", fun v => ∃ ms, v = .obj ms)],
    ["name", "version", "requires"] ++ (if v3 then [] else ["dependencies"])⟩

/-- P1: `lockfileVersion` 2 (`v3` false) or 3 (`v3` true). -/
def VersionS (ms : List (String × Value)) (v3 : Bool) : Prop :=
  ms.lookup "lockfileVersion" = some (.int 2) ∧ v3 = false ∨
    ms.lookup "lockfileVersion" = some (.int 3) ∧ v3 = true

/-! ## Entries (P2–P4) -/

/-- Member `k` absent (`none`) or the string `s` (`some s`). -/
def OptS (ms : List (String × Value)) (k : String) : Option String → Prop
  | none => ms.lookup k = none
  | some s => ms.lookup k = some (.str s)

/-- Member `k` absent (`[]`) or the map of the (name, spec) pairs `ds`. -/
def SpecsS (ms : List (String × Value)) (k : String) (ds : List (String × String)) : Prop :=
  ms.lookup k = none ∧ ds = [] ∨ ms.lookup k = some (.obj (ds.map fun d => (d.1, .str d.2)))

/-- P4: the package = `name` when present, else `d`. -/
def PkgS (ms : List (String × Value)) (d p : String) : Prop :=
  (∃ s, ms.lookup "name" = some (.str s) ∧ p = s) ∨ ms.lookup "name" = none ∧ p = d

/-- `s` begins with `p`. -/
def PrefixS (p s : String) : Prop := ∃ u, s = p ++ u

/-- P4: a non-link install entry's class by its `resolved` (absent = registry). -/
inductive ResolvedS : Option String → Class → Prop
  | absent : ResolvedS none .registry
  | registry {r : String} : PrefixS "https://registry.npmjs.org/" r → ResolvedS (some r) .registry
  |
  url {r : String} :
    ¬PrefixS "https://registry.npmjs.org/" r →
      PrefixS "http://" r ∨ PrefixS "https://" r → ResolvedS (some r) .url
  | file {r : String} : PrefixS "file:" r → ResolvedS (some r) .file
  |
  git {r : String} :
    PrefixS "git+" r ∨ PrefixS "git:" r ∨ PrefixS "github:" r → ResolvedS (some r) .git

/-- P2–P4: entry `key` (the `packages` members `pk`: a link's target must be a local entry's key)
→ its record. -/
def EntryS (pk : List (String × Value)) (key : String) (v : Value) (e : Entry) : Prop :=
  ∃ ms,
    e.key = key ∧
      KindS key e.kind ∧
      v = .obj ms ∧
      PassS entryRulesS ms ∧
      OptS ms "version" e.version ∧
      OptS ms "integrity" e.integrity ∧
      SpecsS ms "dependencies" e.deps ∧
      SpecsS ms "optionalDependencies" e.opt ∧
      SpecsS ms "peerDependencies" e.peer ∧
      SpecsS ms "devDependencies" e.dev ∧
      match e.kind with
      | .install names =>
        (ms.lookup "link" = some (.bool true) ∧
            ∃ t,
              ms.lookup "resolved" = some (.str t) ∧
                (∃ w, pk.lookup t = some w) ∧
                KindS t .localLoc ∧ e.link = some t ∧ e.cls = .localTree ∧ PkgS ms key e.pkg) ∨
          ms.lookup "link" ≠ some (.bool true) ∧
            (∃ w, ms.lookup "version" = some w) ∧
            e.link = none ∧
            (ms.lookup "inBundle" = some (.bool true) ∧ e.cls = .bundled ∨
              ms.lookup "inBundle" ≠ some (.bool true) ∧
                ∃ r, OptS ms "resolved" r ∧ ResolvedS r e.cls) ∧
            PkgS ms (names.getLastD "") e.pkg
      | _ => e.link = none ∧ e.cls = .localTree ∧ PkgS ms key e.pkg

/-- P1–P4: the layout — an object, `lockfileVersion` first, its members, `packages` = the
members `pk` (empty = an empty lock; else `""` present), each entry's record in order. -/
def LayoutS (v : Value) (es : List Entry) : Prop :=
  ∃ (ms pk : List (String × Value)) (v3 : Bool),
    v = .obj ms ∧
      VersionS ms v3 ∧
      PassS (topRulesS v3) ms ∧
      ms.lookup "packages" = some (.obj pk) ∧
      (pk = [] ∨ ∃ w, pk.lookup "" = some w) ∧
      pk.length = es.length ∧ ∀ q ∈ pk.zip es, EntryS pk q.1.1 q.1.2 q.2

/-! ## B3 + P5 + L6 -/

/-- B3: the recorded edges — every entry's four maps + every link. -/
def EdgesS (es : List Entry) : Nat :=
  (es.map fun e =>
      e.deps.length + e.opt.length + e.peer.length + e.dev.length +
        if e.link.isSome then 1 else 0).sum

/-- A location's key text. -/
def keyText (l : List (List Char)) : String := String.ofList (['/'].intercalate l)

/-- P5: an entry's location (the root = no component). -/
def locS (key : String) : List (List Char) := if key = "" then [] else key.toList.splitOn '/'

/-- P5: `l/node_modules/n`. -/
def childS (l : List (List Char)) (n : String) : List (List Char) :=
  l ++ nmS :: n.toList.splitOn '/'

/-- P5: a location's parent — an install location minus its last `node_modules/<n>` hop (by
syntax, whether or not that prefix is a key), else its nearest proper prefix that is a key, else the
root. -/
def ParentS (keys : String → Prop) (l p : List (List Char)) : Prop :=
  (∃ a b, l = a ++ nmS :: b ∧ nmS ∉ b ∧ p = a) ∨
    nmS ∉ l ∧
      ((∃ k,
          0 < k ∧
            k < l.length ∧
            keys (keyText (l.take k)) ∧
            p = l.take k ∧ ∀ k', k < k' → k' < l.length → ¬keys (keyText (l.take k'))) ∨
        (∀ k, 0 < k → k < l.length → ¬keys (keyText (l.take k))) ∧ p = [])

/-- P5 (Arborist's `resolve`): from location `l`, name `n` reaches key `k` = the first present key
among `l/node_modules/n`, then the same from the parent, up to `node_modules/n`. -/
inductive WalkS (keys : String → Prop) (n : String) : List (List Char) → String → Prop
  |
  here {l : List (List Char)} : keys (keyText (childS l n)) → WalkS keys n l (keyText (childS l n))
  |
  up {l p : List (List Char)} {k : String} :
    l ≠ [] → ¬keys (keyText (childS l n)) → ParentS keys l p → WalkS keys n p k → WalkS keys n l k

/-- P5: no key on `n`'s walk from `l`. -/
inductive MissS (keys : String → Prop) (n : String) : List (List Char) → Prop
  | top : ¬keys (keyText (childS [] n)) → MissS keys n []
  |
  up {l p : List (List Char)} :
    l ≠ [] → ¬keys (keyText (childS l n)) → ParentS keys l p → MissS keys n p → MissS keys n l

/-- The `packages` keys. -/
def KeyS (es : List Entry) (k : String) : Prop := ∃ e ∈ es, e.key = k

/-- P5: entry `e`'s declared name `n` → its target `t` = the walk's key, a link's target in its
place. -/
def TargetS (es : List Entry) (e : Entry) (n t : String) : Prop :=
  ∃ k,
    WalkS (KeyS es) n (locS e.key) k ∧
      ((∃ x ∈ es, x.key = k ∧ x.link = some t) ∨ (∀ x ∈ es, x.key = k → x.link = none) ∧ t = k)

/-- P5: name `n` misses from entry `e`. -/
def MissedS (es : List Entry) (e : Entry) (n : String) : Prop := MissS (KeyS es) n (locS e.key)

/-- L3: a root = the `""` entry or a local location's. -/
def IsRootS (e : Entry) : Prop := ∀ ns, e.kind ≠ .install ns

/-- P5: an entry's prod names = `dependencies` minus the names its `optionalDependencies` list
(optional overrides prod). -/
def prodS (e : Entry) : List (String × String) :=
  e.deps.filter fun d => decide (d.1 ∉ e.opt.map (·.1))

/-- P5: npm-package-arg's URL form `^[A-Za-z][A-Za-z0-9+.-]*:`. -/
def SchemeS (s : String) : Prop :=
  ∃ c r b,
    s.toList = c :: r ++ ':' :: b ∧
      c.isAlpha = true ∧ ∀ x ∈ r, x.isAlphanum = true ∨ x = '+' ∨ x = '.' ∨ x = '-'

/-- P5: a registry spec = npm-package-arg's fallthrough — an `npm:` alias, or no URL, no path (a
`.`, `/` or `~/` start), no hosted-git shorthand (a `/` in a spec not led by `@`). -/
def RegistrySpecS (s : String) : Prop :=
  PrefixS "npm:" s ∨
    ¬(SchemeS s ∨ PrefixS "." s ∨ PrefixS "/" s ∨ PrefixS "~/" s ∨ '/' ∈ s.toList ∧ ¬PrefixS "@" s)

/-- B3 + P5 + L6: at most 2^18 identities (every `packages` key) + 2^20 edges; every prod name
resolves, else (a root's) has a registry spec; a root's `devDependencies` likewise; a name a root
lists in both groups with no install = one spec. -/
def GraphS (es : List Entry) : Prop :=
  es.length ≤ 2 ^ 18 ∧
    EdgesS es ≤ 2 ^ 20 ∧
    ∀ e ∈ es,
      (∀ d ∈ prodS e, (∃ t, TargetS es e d.1 t) ∨ IsRootS e ∧ RegistrySpecS d.2) ∧
        (IsRootS e → ∀ d ∈ e.dev, (∃ t, TargetS es e d.1 t) ∨ RegistrySpecS d.2) ∧
        (IsRootS e → ∀ d ∈ prodS e, ∀ d' ∈ e.dev, d.1 = d'.1 → MissedS es e d.1 → d.2 = d'.2)

open Classical in
/-- L6: a root's unresolved declarations — its prod misses in order, then its `devDependencies`
misses of a name the prod misses lack. -/
noncomputable def UnresS (es : List Entry) (e : Entry) : List (String × String) :=
  let pm := (prodS e).filter fun d => decide (MissedS es e d.1)
  pm ++ e.dev.filter fun d => decide (MissedS es e d.1 ∧ d.1 ∉ pm.map (·.1))

/-! ## Scope + occurrences (L3–L5, L7) -/

/-- L1: the identities = the non-link entries in order (a link resolves to its target). -/
def idsS (es : List Entry) : List Entry := es.filter fun e => decide (e.link = none)

/-- L4: an edge from identity `i` to identity `j` = a read name of `i` whose target is `j`'s key. -/
def EdgeS (es : List Entry) (i j : Nat) : Prop :=
  ∃ e x,
    (idsS es)[i]? = some e ∧
      (idsS es)[j]? = some x ∧
      ((∃ d ∈ prodS e ++ e.opt ++ e.peer, TargetS es e d.1 x.key) ∨
        IsRootS e ∧ ∃ d ∈ e.dev, TargetS es e d.1 x.key)

/-- L3: identity `i` is a root. -/
def RootS (es : List Entry) (i : Nat) : Prop := ∃ e, (idsS es)[i]? = some e ∧ IsRootS e

/-- L5: reachable from a root by edges (roots included). -/
inductive ReachS (es : List Entry) : Nat → Prop
  | root {j : Nat} : RootS es j → ReachS es j
  | step {i j : Nat} : ReachS es i → EdgeS es i j → ReachS es j

/-- L5: direct = a non-root target of a root's edge. -/
def DirectS (es : List Entry) (j : Nat) : Prop := ¬RootS es j ∧ ∃ r, RootS es r ∧ EdgeS es r j

open Classical in
/-- K4 (P6): an identity's SRI tokens (`integrity` absent = none). -/
noncomputable def toksS (e : Entry) : List (String × String) :=
  match e.integrity with
  | some s => if h : ∃ outs, FvdepAudit.Scan.Model.Spec.SriS s outs then Classical.choose h else []
  | none => []

open Classical in
/-- L7 + L6: the occurrences — each reached non-root identity in decoded order (J's ascending
`packages` keys; ecosystem `npm`, its package, version, class + SRI tokens (P6), direct iff
`DirectS`), then each root's unresolved declarations (its decoded `dependencies`, then the new
names of its `devDependencies`). -/
noncomputable def OccsS (es : List Entry) : List Occurrence :=
  ((List.range (idsS es).length).filterMap fun i =>
      match (idsS es)[i]? with
      | some e =>
        if ¬IsRootS e ∧ ReachS es i then
          some
            (.resolved .npm e.pkg e.version e.cls ⟨.sri true (toksS e), none, none, false⟩
              (decide (DirectS es i)))
        else none
      | none => none) ++
    (es.filter fun e => decide (IsRootS e)).flatMap fun e =>
      (UnresS es e).map fun d => .unresolved .npm d.1 d.2

/-- F2 over a J value: the layout, the graph rules, the occurrences. -/
def LockS (v : Value) (occs : List Occurrence) : Prop :=
  ∃ es, LayoutS v es ∧ GraphS es ∧ occs = OccsS es

/-- F2 over the bytes: J's value (`Json.Spec.Outcome`) + `LockS`. -/
def NpmS (b : ByteArray) (occs : List Occurrence) : Prop :=
  ∃ v, FvdepAudit.Json.Spec.Outcome b.data.toList (.ok v) ∧ LockS v occs

end FvdepAudit.Scan.Npm.Spec

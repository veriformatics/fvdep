import FvdepAudit.Scan.Layout.Spec
import FvdepAudit.Scan.Model.Spec
import FvdepAudit.Scan.Yaml.Spec
import FvdepCore.Scan.Pnpm

/-! F1's relation (`docs/contracts/U12-scan.md` N1–N7, Y5, L1–L7, B3), written from the contract
apart from the shipped reader (`FvdepCore.Scan.Pnpm`): Y's documents (one project document, or a
boot document + the project document), each document's layout over Y5's slots (N2–N5), N4's keys
+ exact SemVer, N5's groups stripped from the end, N6's references (a `link:` path normalized from
its importer), B3's counts over both documents, then the project document's lock graph (L3–L5) +
L7's occurrences. The shipped records `Imp`, `Pkg` + `Snap` = shared data. -/

namespace FvdepAudit.Scan.Pnpm.Spec

open FvdepCore.Scan FvdepAudit.Scan.Layout.Spec
open FvdepCore.Scan.Yaml (Node)
open FvdepCore.Scan.Pnpm (Imp Pkg Snap)

/-! ## Y5's slots -/

/-- Y5: a string slot holding `s` — a quoted or block scalar, or a plain one neither table types. -/
def StrS (v : Node) (s : String) : Prop :=
  v = .scalar .quoted s ∨
    v = .scalar .block s ∨ v = .scalar .plain s ∧ ¬FvdepAudit.Scan.Yaml.Spec.Typed s.toList

/-- A string slot. -/
def IsStrS (v : Node) : Prop := ∃ s, StrS v s

/-- Y5: a boolean slot — plain `true` or `false`. -/
def IsBoolS (v : Node) : Prop := v = .scalar .plain "true" ∨ v = .scalar .plain "false"

/-- An ASCII digit. -/
def DigitS (c : Char) : Prop := '0' ≤ c ∧ c ≤ '9'

/-- An unsigned canonical decimal (SemVer 2.0.0's numeric identifier, Y5's integer slot) — `0`,
or a nonzero digit, then digits. -/
def NumIdS (cs : List Char) : Prop :=
  cs = ['0'] ∨ ∃ c r, cs = c :: r ∧ '1' ≤ c ∧ c ≤ '9' ∧ ∀ x ∈ r, DigitS x

/-- Y5: an integer slot — a plain canonical decimal. -/
def IsIntS (v : Node) : Prop := ∃ t, v = .scalar .plain t ∧ NumIdS t.toList

/-- L1: a nonempty version text. -/
def VersionV (v : Node) : Prop := ∃ s, StrS v s ∧ s ≠ ""

/-- K4: an SRI integrity text. -/
def SriV (v : Node) : Prop := ∃ s outs, StrS v s ∧ FvdepAudit.Scan.Model.Spec.SriS s outs

/-! ## N4: keys + exact SemVer -/

/-- SemVer 2.0.0: an identifier character `[0-9A-Za-z-]`. -/
def IdCharS (c : Char) : Prop := DigitS c ∨ 'A' ≤ c ∧ c ≤ 'Z' ∨ 'a' ≤ c ∧ c ≤ 'z' ∨ c = '-'

/-- SemVer 2.0.0: a pre-release identifier — numeric, or identifier characters holding a non-digit.
-/
def PreIdS (cs : List Char) : Prop :=
  NumIdS cs ∨ cs ≠ [] ∧ (∀ x ∈ cs, IdCharS x) ∧ ∃ x ∈ cs, ¬DigitS x

/-- SemVer 2.0.0: a build identifier — identifier characters, at least one. -/
def BuildIdS (cs : List Char) : Prop := cs ≠ [] ∧ ∀ x ∈ cs, IdCharS x

/-- Identifiers after a separator, joined by `.` (none = no text). -/
def tailS (sep : Char) (ids : List (List Char)) : List Char :=
  if ids = [] then [] else sep :: ['.'].intercalate ids

/-- N4: an exact SemVer 2.0.0 version (the whole text, ASCII) —
`<major>.<minor>.<patch>[-<pre-release>][+<build>]`. -/
def SemverS (v : String) : Prop :=
  ∃ (a b c : List Char) (pre bld : List (List Char)),
    NumIdS a ∧
      NumIdS b ∧
      NumIdS c ∧
      (∀ p ∈ pre, PreIdS p) ∧
      (∀ q ∈ bld, BuildIdS q) ∧
      v.toList = a ++ '.' :: b ++ '.' :: c ++ tailS '-' pre ++ tailS '+' bld

/-- N4: a package name — `@<s>/<n>` (`s`, `n` nonempty, no `/` in either) or a text not led by `@`
without `/`. -/
def PkgNameS (n : List Char) : Prop :=
  (∃ s r, n = '@' :: s ++ '/' :: r ∧ s ≠ [] ∧ '/' ∉ s ∧ r ≠ [] ∧ '/' ∉ r) ∨
    n.head? ≠ some '@' ∧ '/' ∉ n

/-- N4: a packages key `<name>@<v>` — the name = the text before the first `@` after the first
character (a package name), the version text `v` = the rest, nonempty. -/
def PkgKeyS (key name v : String) : Prop :=
  ∃ c nm,
    name.toList = c :: nm ∧
      '@' ∉ nm ∧ key.toList = name.toList ++ '@' :: v.toList ∧ v ≠ "" ∧ PkgNameS name.toList

/-- `s` begins with `p`. -/
def PrefixS (p s : String) : Prop := ∃ u, s = p ++ u

/-- N4: an archive resolution's class by its key's version text — an exact SemVer = `registry`, else
`http://` or `https://` = `url`, else `file:` = `file` (any other form: none). -/
def ClassOfS (v : String) (c : Class) : Prop :=
  SemverS v ∧ c = .registry ∨
    ¬SemverS v ∧ (PrefixS "http://" v ∨ PrefixS "https://" v) ∧ c = .url ∨
    ¬SemverS v ∧ ¬(PrefixS "http://" v ∨ PrefixS "https://" v) ∧ PrefixS "file:" v ∧ c = .file

/-! ## Layout (N2–N5) -/

/-- Member `k` present. -/
def HasS (ms : List (String × Node)) (k : String) : Prop := ∃ w, ms.lookup k = some w

/-- N3: an importer dependency — `specifier` + `version` strings, both present, nothing else. -/
def SpecV (v : Node) : Prop :=
  ∃ ms,
    v = .map ms ∧
      PassS ⟨[("specifier", IsStrS), ("version", IsStrS)], []⟩ ms ∧
      HasS ms "specifier" ∧ HasS ms "version"

/-- N3: a dependency group — alias → its dependency. -/
def DepsV (v : Node) : Prop := ∃ ms, v = .map ms ∧ ∀ kv ∈ ms, SpecV kv.2

/-- N3: an importer's groups (the boot document's: `configDependencies` +
`packageManagerDependencies`). -/
def groupsS (boot : Bool) : List String :=
  if boot then ["configDependencies", "packageManagerDependencies"]
  else ["dependencies", "devDependencies", "optionalDependencies"]

/-- N3: an importer's members (the boot document's: its two groups, nothing ignored). -/
def importerRulesS (boot : Bool) : RulesS Node :=
  ⟨(groupsS boot).map fun g => (g, DepsV),
    if boot then [] else ["dependenciesMeta", "publishDirectory"]⟩

/-- N3: an importer id — `.` or a relative path (each component nonempty + not `.`). -/
def IdOkS (id : String) : Prop := id = "." ∨ ∀ c ∈ id.toList.splitOn '/', c ≠ [] ∧ c ≠ ['.']

/-- N1 + N3: `importers` — each id + its members (the boot document's: `.` alone). -/
def ImportersV (boot : Bool) (v : Node) : Prop :=
  ∃ ms,
    v = .map ms ∧
      (boot = true → ms.map (·.1) = ["."]) ∧
      ∀ kv ∈ ms, IdOkS kv.1 ∧ ∃ im, kv.2 = .map im ∧ PassS (importerRulesS boot) im

/-- N4: `type: directory`'s members. -/
def dirRulesS : RulesS Node := ⟨[("type", fun _ => True), ("directory", IsStrS)], []⟩

/-- N4: `type: git`'s members. -/
def gitRulesS : RulesS Node :=
  ⟨[("type", fun _ => True), ("repo", IsStrS), ("commit", IsStrS), ("path", IsStrS)], []⟩

/-- N4: `type: variations`'s members. -/
def varRulesS : RulesS Node := ⟨[("type", fun _ => True), ("variants", fun _ => True)], []⟩

/-- N4: an archive resolution's members. -/
def tarRulesS : RulesS Node :=
  ⟨[("integrity", SriV), ("tarball", IsStrS), ("gitHosted", IsBoolS), ("path", IsStrS),
      ("revision", IsIntS)],
    []⟩

/-- N4: a resolution (`v` = its key's version text) — a `type` form (`directory`, `git`,
`variations`) or an archive (`integrity` and/or `tarball`) whose version text has a class. -/
def ResV (v : String) (r : Node) : Prop :=
  ∃ ms,
    r = .map ms ∧
      ((∃ t, ms.lookup "type" = some t ∧ StrS t "directory") ∧
          PassS dirRulesS ms ∧ HasS ms "directory" ∨
        (∃ t, ms.lookup "type" = some t ∧ StrS t "git") ∧
          PassS gitRulesS ms ∧ HasS ms "repo" ∧ HasS ms "commit" ∨
        (∃ t, ms.lookup "type" = some t ∧ StrS t "variations") ∧
          PassS varRulesS ms ∧ HasS ms "variants" ∨
        ms.lookup "type" = none ∧
          PassS tarRulesS ms ∧ (HasS ms "integrity" ∨ HasS ms "tarball") ∧ ∃ c, ClassOfS v c)

/-- N4: `name` = the key's. -/
def NameV (name : String) (v : Node) : Prop := StrS v name

/-- N4: a package's members (its key's name + version text). -/
def pkgRulesS (name v : String) : RulesS Node :=
  ⟨[("resolution", ResV v), ("version", VersionV), ("name", NameV name)],
    ["engines", "cpu", "os", "libc", "deprecated", "hasBin", "peerDependencies",
      "peerDependenciesMeta", "bundledDependencies", "prepare", "specifiers"]⟩

/-- N4: a package — its key's form, its members, `resolution` present, `version` present unless the
key's version text is an exact SemVer. -/
def PkgV (key : String) (v : Node) : Prop :=
  ∃ name ver ms,
    PkgKeyS key name ver ∧
      v = .map ms ∧
      PassS (pkgRulesS name ver) ms ∧ HasS ms "resolution" ∧ (SemverS ver ∨ HasS ms "version")

/-- N5: a reference group — alias → a string. -/
def RefsV (v : Node) : Prop := ∃ ms, v = .map ms ∧ ∀ kv ∈ ms, IsStrS kv.2

/-- N5: a snapshot's members. -/
def snapRulesS : RulesS Node :=
  ⟨[("dependencies", RefsV), ("optionalDependencies", RefsV)],
    ["transitivePeerDependencies", "optional", "id", "patched"]⟩

/-- N2: `settings` — a mapping whose `integrityTarget`, when present, is a string. -/
def SettingsV (v : Node) : Prop :=
  ∃ ms, v = .map ms ∧ ∀ w, ms.lookup "integrityTarget" = some w → IsStrS w

/-- A section — a mapping, each entry of its form. -/
def SectV (P : String → Node → Prop) (v : Node) : Prop := ∃ ms, v = .map ms ∧ ∀ kv ∈ ms, P kv.1 kv.2

/-- N2: a document's members (the boot document's importers: N1). -/
def topRulesS (boot : Bool) : RulesS Node :=
  ⟨[("lockfileVersion", fun _ => True), ("importers", ImportersV boot), ("packages", SectV PkgV),
      ("snapshots", SectV fun _ v => ∃ ms, v = .map ms ∧ PassS snapRulesS ms),
      ("settings", SettingsV)],
    ["catalogs", "overrides", "packageExtensionsChecksum", "pnpmfileChecksum",
      "untrackedPnpmfileReadPackageHook", "ignoredOptionalDependencies", "patchedDependencies",
      "time"]⟩

/-! ## Records -/

/-- Member `k`'s mapping entries (absent = none). -/
def EntriesS (ms : List (String × Node)) (k : String) (es : List (String × Node)) : Prop :=
  ms.lookup k = none ∧ es = [] ∨ ms.lookup k = some (.map es)

/-- N3: an importer group's recorded references — (group, alias, its `version` string) in order. -/
def ImpRefsS (g : String) (es : List (String × Node)) (ds : List (String × String × String)) :
    Prop :=
  es.length = ds.length ∧
    ∀ q ∈ es.zip ds,
      q.2.1 = g ∧
        q.2.2.1 = q.1.1 ∧ ∃ sm w, q.1.2 = .map sm ∧ sm.lookup "version" = some w ∧ StrS w q.2.2.2

/-- N5: a snapshot group's recorded references — (group, alias, its string) in order. -/
def SnapRefsS (g : String) (es : List (String × Node)) (ds : List (String × String × String)) :
    Prop :=
  es.length = ds.length ∧ ∀ q ∈ es.zip ds, q.2.1 = g ∧ q.2.2.1 = q.1.1 ∧ StrS q.1.2 q.2.2.2

/-- Each group's references, the groups in order. -/
def GroupRefsS (R : String → List (String × Node) → List (String × String × String) → Prop)
    (ms : List (String × Node)) : List String → List (String × String × String) → Prop
  | [], ds => ds = []
  | g :: gs, ds => ∃ es d1 d2, EntriesS ms g es ∧ R g es d1 ∧ GroupRefsS R ms gs d2 ∧ ds = d1 ++ d2

/-- N3: an importer's record — its id + its groups' references. -/
def ImpS (boot : Bool) (kv : String × Node) (im : Imp) : Prop :=
  ∃ ms, kv.2 = .map ms ∧ im.id = kv.1 ∧ GroupRefsS ImpRefsS ms (groupsS boot) im.deps

/-- N5: a snapshot's record — its key + its two groups' references. -/
def SnapS (kv : String × Node) (s : Snap) : Prop :=
  ∃ ms,
    kv.2 = .map ms ∧
      s.key = kv.1 ∧ GroupRefsS SnapRefsS ms ["dependencies", "optionalDependencies"] s.deps

/-- N4: a resolution's class (`v` = its key's version text): `directory` = local, `git` = git,
`variations` = runtime; an archive by its version text, `gitHosted: true` = git, then `revision` > 0
= patched. -/
def ResClassS (v : String) (rs : List (String × Node)) (c : Class) : Prop :=
  (∃ t, rs.lookup "type" = some t ∧ StrS t "directory") ∧ c = .localTree ∨
    (∃ t, rs.lookup "type" = some t ∧ StrS t "git") ∧ c = .git ∨
    (∃ t, rs.lookup "type" = some t ∧ StrS t "variations") ∧ c = .runtime ∨
    rs.lookup "type" = none ∧
      ∃ c0 c1,
        ClassOfS v c0 ∧
          (rs.lookup "gitHosted" = some (.scalar .plain "true") ∧ c1 = .git ∨
            rs.lookup "gitHosted" ≠ some (.scalar .plain "true") ∧ c1 = c0) ∧
          ((∃ t, rs.lookup "revision" = some (.scalar .plain t) ∧ t ≠ "0") ∧ c = .patched ∨
            ¬(∃ t, rs.lookup "revision" = some (.scalar .plain t) ∧ t ≠ "0") ∧ c = c1)

/-- N4 + N7 + K4: a package's record — its key, the key's name, its identity version (the key's
version text when an exact SemVer, else `version`), its resolution's class + its `integrity`'s SRI
tokens (none: no integrity). -/
def PkgS (kv : String × Node) (p : Pkg) : Prop :=
  ∃ ver ms rs,
    p.key = kv.1 ∧
      PkgKeyS kv.1 p.name ver ∧
      kv.2 = .map ms ∧
      ms.lookup "resolution" = some (.map rs) ∧
      (SemverS ver ∧ p.version = ver ∨
        ¬SemverS ver ∧ ∃ w, ms.lookup "version" = some w ∧ StrS w p.version) ∧
      ResClassS ver rs p.cls ∧
      (rs.lookup "integrity" = none ∧ p.toks = [] ∨
        ∃ w s, rs.lookup "integrity" = some w ∧ StrS w s ∧ FvdepAudit.Scan.Model.Spec.SriS s p.toks)

/-- A section's records, one per entry in order. -/
def RecsS {R : Type} (S : String × Node → R → Prop) (ms : List (String × Node)) (k : String)
    (rs : List R) : Prop :=
  ∃ es, EntriesS ms k es ∧ es.length = rs.length ∧ ∀ q ∈ es.zip rs, S q.1 q.2

/-- A document's records: its importers, packages, snapshots + whether its SRI digests are
comparable (K4: no `settings.integrityTarget`). -/
structure DocR where
  imps : List Imp
  pkgs : List Pkg
  snaps : List Snap
  comparable : Bool

/-- N1–N5: a document's layout + records — `lockfileVersion` = the string `9.0`, its members, the
boot document's `importers` present, each section's records, `integrityTarget` absent iff
comparable. -/
def DocS (boot : Bool) (ms : List (String × Node)) (d : DocR) : Prop :=
  (∃ w, ms.lookup "lockfileVersion" = some w ∧ StrS w "9.0") ∧
    PassS (topRulesS boot) ms ∧
    (boot = true → HasS ms "importers") ∧
    RecsS (ImpS boot) ms "importers" d.imps ∧
    RecsS PkgS ms "packages" d.pkgs ∧
    RecsS SnapS ms "snapshots" d.snaps ∧
    (d.comparable = true ↔
      ∀ es, ms.lookup "settings" = some (.map es) → es.lookup "integrityTarget" = none)

/-! ## N5: groups -/

/-- N5: a group balanced read from its end — as many `(` as `)`, every suffix closing at least what
it opens. -/
def BalS (g : List Char) : Prop :=
  g.count '(' = g.count ')' ∧ ∀ p s, g = p ++ s → s.count '(' ≤ s.count ')'

/-- N5: a snapshot key = a base + balanced groups `(<g>)` stripped from the end (the base ends in no
`)`). -/
def GroupsS (key base : String) (gs : List String) : Prop :=
  key.toList = base.toList ++ (gs.map fun g => '(' :: g.toList ++ [')']).flatten ∧
    (∀ g ∈ gs, BalS g.toList) ∧ base.toList.getLast? ≠ some ')'

/-- N5: a patch group. -/
def PatchS (g : String) : Prop := PrefixS "patch_hash=" g

/-- N5: snapshot `s`'s package `p` + groups `gs` — its key's base = `p`'s key. -/
def BaseS (d : DocR) (s : Snap) (p : Pkg) (gs : List String) : Prop :=
  p ∈ d.pkgs ∧ GroupsS s.key p.key gs

/-- L2 + N5: a snapshot's class — its package's, `patched` for a patch group over an archive (a
local tree stays local: L3). -/
def SnapClsS (p : Pkg) (gs : List String) (c : Class) : Prop :=
  (∃ g ∈ gs, PatchS g) ∧ p.cls ≠ .localTree ∧ c = .patched ∨
    ¬((∃ g ∈ gs, PatchS g) ∧ p.cls ≠ .localTree) ∧ c = p.cls

/-! ## N6: references -/

/-- N6: the first `@` comes before any `:` + `(`. -/
def AtFirstS (cs : List Char) : Prop := ∃ p q, cs = p ++ '@' :: q ∧ '@' ∉ p ∧ ':' ∉ p ∧ '(' ∉ p

/-- N6: a `link:<p>` reference. -/
def LinkS (ref p : String) : Prop := ref = "link:" ++ p

/-- N6: a non-link reference's snapshot key — the reference when `@` comes first, else
`<alias>@<reference>`. -/
def RefKeyS (alias ref k : String) : Prop :=
  ¬PrefixS "link:" ref ∧
    (AtFirstS ref.toList ∧ k = ref ∨ ¬AtFirstS ref.toList ∧ k = alias ++ "@" ++ ref)

/-- N6: a path normalized from a stack (components, the last pushed first): an empty component +
`.` skipped, `..` pops (none: past the lock's directory), a name pushed. -/
def normS : List (List Char) → List (List Char) → Option (List (List Char))
  | st, [] => some st
  | st, c :: cs =>
    if c = [] ∨ c = ['.'] then normS st cs
    else
      if c = ['.', '.'] then
        match st with
        | [] => none
        | _ :: st' => normS st' cs
      else normS (c :: st) cs

/-- N3: an importer id's path components (`.` = none). -/
def idCompsS (id : String) : List (List Char) := if id = "." then [] else id.toList.splitOn '/'

/-- N6: a normalized path's text (none = `.`). -/
def pathTextS (st : List (List Char)) : String :=
  if st = [] then "." else String.ofList (['/'].intercalate st.reverse)

/-- N6: importer `I`'s `link:<p>` reaches importer `J` — `p` not `/`-led, `I/p` normalized within
the lock's directory = `J`. -/
def LinkToS (I p J : String) : Prop :=
  ¬PrefixS "/" p ∧ ∃ st, normS [] (idCompsS I ++ p.toList.splitOn '/') = some st ∧ pathTextS st = J

/-- N6: a recorded reference resolves — a link (terminal unless it reaches an importer: no
requirement), or its key is a snapshot's. -/
def ResolvesS (d : DocR) (x : String × String × String) : Prop :=
  (∃ p, LinkS x.2.2 p) ∨ ∃ k, RefKeyS x.2.1 x.2.2 k ∧ ∃ s ∈ d.snaps, s.key = k

/-- N5 + N6: every snapshot's base is a package, every package has a snapshot, every recorded
reference resolves. -/
def GraphS (d : DocR) : Prop :=
  (∀ s ∈ d.snaps, ∃ p gs, BaseS d s p gs) ∧
    (∀ p ∈ d.pkgs, ∃ s ∈ d.snaps, ∃ gs, GroupsS s.key p.key gs) ∧
    (∀ s ∈ d.snaps, ∀ x ∈ s.deps, ResolvesS d x) ∧ ∀ im ∈ d.imps, ∀ x ∈ im.deps, ResolvesS d x

/-- B3: the recorded references (links included). -/
def RefsS (d : DocR) : Nat := (d.imps.map (·.deps.length)).sum + (d.snaps.map (·.deps.length)).sum

/-! ## Scope + occurrences (L3–L5, L7): the importers, then the snapshots -/

/-- An identity's index: the importers first (`i` < their count), then the snapshots. -/
def ImpAt (d : DocR) (i : Nat) (im : Imp) : Prop := d.imps[i]? = some im

/-- The snapshot at identity index `i`. -/
def SnapAt (d : DocR) (i : Nat) (s : Snap) : Prop :=
  d.imps.length ≤ i ∧ d.snaps[i - d.imps.length]? = some s

/-- L4: an edge from identity `i` to identity `j` — an importer's reference to a snapshot's key or
its link to an importer, a snapshot's reference to a snapshot's key. -/
def EdgeS (d : DocR) (i j : Nat) : Prop :=
  (∃ im x,
      ImpAt d i im ∧
        x ∈ im.deps ∧
        ((∃ s, SnapAt d j s ∧ RefKeyS x.2.1 x.2.2 s.key) ∨
          ∃ J p, ImpAt d j J ∧ LinkS x.2.2 p ∧ LinkToS im.id p J.id)) ∨
    ∃ s x s', SnapAt d i s ∧ x ∈ s.deps ∧ SnapAt d j s' ∧ RefKeyS x.2.1 x.2.2 s'.key

/-- L3: a root — an importer, or a snapshot of class `local`. -/
def RootS (d : DocR) (i : Nat) : Prop :=
  (∃ im, ImpAt d i im) ∨ ∃ s p gs, SnapAt d i s ∧ BaseS d s p gs ∧ SnapClsS p gs .localTree

/-- L5: reachable from a root by edges (roots included). -/
inductive ReachS (d : DocR) : Nat → Prop
  | root {j : Nat} : RootS d j → ReachS d j
  | step {i j : Nat} : ReachS d i → EdgeS d i j → ReachS d j

/-- L5: direct = a non-root target of a root's edge. -/
def DirectS (d : DocR) (j : Nat) : Prop := ¬RootS d j ∧ ∃ r, RootS d r ∧ EdgeS d r j

open Classical in
/-- L7: the occurrences — each reached non-root snapshot in file order: ecosystem `npm`, its
package's name, identity version + SRI tokens (comparable unless `integrityTarget`), its class,
direct iff `DirectS`. -/
noncomputable def OccsS (d : DocR) : List Occurrence :=
  (List.range d.snaps.length).filterMap fun k =>
    if h :
        ∃ q : Snap × Pkg × List String × Class,
          SnapAt d (d.imps.length + k) q.1 ∧
            BaseS d q.1 q.2.1 q.2.2.1 ∧
            SnapClsS q.2.1 q.2.2.1 q.2.2.2 ∧
            q.2.2.2 ≠ .localTree ∧ ReachS d (d.imps.length + k) then
      let q := Classical.choose h
      some
        (.resolved .npm q.2.1.name (some q.2.1.version) q.2.2.2
          ⟨.sri d.comparable q.2.1.toks, none, none, false⟩
          (decide (DirectS d (d.imps.length + k))))
    else none

/-! ## The stream (N1) + B3 -/

/-- N1 + B3 + L7: one project document, or a boot document (validated, reported nowhere) + the
project document; B3 over both: at most 2^18 snapshots + 2^20 recorded references. -/
def StreamS (docs : List (List (String × Node))) (occs : List Occurrence) : Prop :=
  (∃ ms d,
      docs = [ms] ∧
        DocS false ms d ∧ GraphS d ∧ d.snaps.length ≤ 2 ^ 18 ∧ RefsS d ≤ 2 ^ 20 ∧ occs = OccsS d) ∨
    ∃ bms ms b d,
      docs = [bms, ms] ∧
        DocS true bms b ∧
        GraphS b ∧
        DocS false ms d ∧
        GraphS d ∧
        b.snaps.length + d.snaps.length ≤ 2 ^ 18 ∧ RefsS b + RefsS d ≤ 2 ^ 20 ∧ occs = OccsS d

/-- F1 over the bytes: Y's documents (`Yaml.Spec.Doc`) + `StreamS`. -/
def PnpmS (b : ByteArray) (occs : List Occurrence) : Prop :=
  ∃ docs, FvdepAudit.Scan.Yaml.Spec.Doc b docs ∧ StreamS docs occs

end FvdepAudit.Scan.Pnpm.Spec

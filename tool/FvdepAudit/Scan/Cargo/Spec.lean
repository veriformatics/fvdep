import FvdepAudit.Package.Grammar.Spec
import FvdepAudit.Scan.Layout.Spec
import FvdepAudit.Scan.Toml.Spec
import FvdepCore.Scan.Cargo

/-! F3's relation (`docs/contracts/U12-scan.md` C1–C7, L1–L7, B3), written from the contract apart
from the shipped reader (`FvdepCore.Scan.Cargo`): a TOML tree's layout (C1, C2, C3, C7, L1), its
graph (C4's identities, C5's edge relation, B3's counts), its occurrences (L3–L5 + L7 over C6's
roots: every source-less package). The shipped record type `Pkg` = shared data. -/

namespace FvdepAudit.Scan.Cargo.Spec

open FvdepCore.Scan FvdepAudit.Scan.Layout.Spec
open FvdepCore.Scan.Cargo (Pkg)
open FvdepCore.Scan.Toml (Value)

/-! ## Layout (C1, C2, C3, C7, L1) -/

/-- C3: a registry source text (`registry+<url>` | `sparse+<url>`, the url any text). -/
def RegistryS (s : String) : Prop := ∃ u, s = "registry+" ++ u ∨ s = "sparse+" ++ u

/-- C3: a git source text `git+<url>#<commit>` (each part any text). -/
def GitS (s : String) : Prop := ∃ u c, s = "git+" ++ u ++ "#" ++ c

/-- C3: a supported source text. -/
def SourceS (s : String) : Prop := RegistryS s ∨ GitS s

/-- C7: 64 lowercase hex digits (a SHA-256). -/
def Hex64S (s : String) : Prop :=
  s.toList.length = 64 ∧ ∀ c ∈ s.toList, FvdepAudit.Package.Grammar.Spec.HexDigit c

/-- C2's members + their forms: `name` + `version` strings (L1: a version nonempty), `source` a
supported source (C3), `checksum` a SHA-256 (C7), `dependencies` an array of strings. -/
def pkgRulesS : RulesS Value :=
  ⟨[("name", IsStr), ("version", fun v => ∃ s, v = .str s ∧ s ≠ ""),
      ("source", fun v => ∃ s, v = .str s ∧ SourceS s),
      ("checksum", fun v => ∃ s, v = .str s ∧ Hex64S s), ("dependencies", IsStrs)],
    []⟩

/-- C2: a record = a table of C2's members, `name` + `version` required. -/
def PkgS (v : Value) (p : Pkg) : Prop :=
  ∃ kvs,
    v = .tbl kvs ∧
      PassS pkgRulesS kvs ∧
      StrAt kvs "name" p.name ∧
      StrAt kvs "version" p.version ∧
      OptStrAt kvs "source" p.source ∧
      OptStrAt kvs "checksum" p.checksum ∧ StrsAt kvs "dependencies" p.deps

/-- C1: the top-level members — `version` (`VersionS`), `package` an array, `patch` a table
whose one allowed member, optional, is `unused` (an array), `metadata` a table of strings. -/
def topRulesS : RulesS Value :=
  ⟨[("version", fun _ => True), ("package", IsArr),
      ("patch", fun v => ∃ kvs, v = .tbl kvs ∧ PassS ⟨[("unused", IsArr)], []⟩ kvs),
      ("metadata", fun v => ∃ kvs, v = .tbl kvs ∧ ∀ kv ∈ kvs, IsStr kv.2)],
    []⟩

/-- C1: the format version 3 or 4. -/
def VersionS (kvs : List (String × Value)) : Prop :=
  kvs.lookup "version" = some (.int 3) ∨ kvs.lookup "version" = some (.int 4)

/-- An array member's records, each a C2 record (absent: none). -/
def RecordsS : Option Value → List Pkg → Prop
  | some (.arr xs), ps => xs.length = ps.length ∧ ∀ q ∈ xs.zip ps, PkgS q.1 q.2
  | _, ps => ps = []

/-- C1: `patch.unused`'s records. -/
def UnusedS (kvs : List (String × Value)) (us : List Pkg) : Prop :=
  match kvs.lookup "patch" with
  | some (.tbl p) => RecordsS (p.lookup "unused") us
  | _ => us = []

/-- C1 + C2: the layout — the version, the members, the packages `ps` + the unused records `us`. -/
def LayoutS (kvs : List (String × Value)) (ps us : List Pkg) : Prop :=
  VersionS kvs ∧ PassS topRulesS kvs ∧ RecordsS (kvs.lookup "package") ps ∧ UnusedS kvs us

/-! ## Graph (C4, C5, B3) -/

/-- A text without a space. -/
def NoSpace (s : String) : Prop := ' ' ∉ s.toList

/-- C5: an edge text's parts — `<name>` | `<name> <version>` | `<name> <version> (<source>)`
(single spaces, nonempty name + version, the source any text). -/
inductive RefS : String → String → Option String → Option String → Prop
  | name {n : String} : n ≠ "" → NoSpace n → RefS n n none none
  |
  nv {n v : String} : n ≠ "" → NoSpace n → v ≠ "" → NoSpace v → RefS (n ++ " " ++ v) n (some v) none
  |
  nvs {n v s : String} :
    n ≠ "" →
      NoSpace n → v ≠ "" → NoSpace v → RefS (n ++ " " ++ v ++ " (" ++ s ++ ")") n (some v) (some s)

/-- C5: a source text without a `git+` source's `#<commit>` (the text before its first `#`). -/
def StripS (s t : String) : Prop :=
  (t = s ∧ ¬∃ u c, s = "git+" ++ u ++ "#" ++ c) ∨
    ∃ u c, s = "git+" ++ u ++ "#" ++ c ∧ '#' ∉ u.toList ∧ t = "git+" ++ u

/-- C5: two source texts name one source (each compared without a git source's `#<commit>`:
Cargo's source equality ignores the precise part). -/
def SameSourceS (a b : String) : Prop := ∃ t, StripS a t ∧ StripS b t

/-- C5: package `j` = one of edge text `e`'s candidates — its name, the given version (none
given: the name's packages share one version), then by source: the given source's one package
(compared by `SameSourceS`), none given: the one candidate, else the one source-less candidate. -/
def TargetS (ps : List Pkg) (e : String) (j : Nat) : Prop :=
  ∃ (n : String) (ov os : Option String) (p : Pkg),
    RefS e n ov os ∧
      ps[j]? = some p ∧
      p.name = n ∧
      (ov = some p.version ∨
        ov = none ∧ ∀ (k : Nat) (q : Pkg), ps[k]? = some q → q.name = n → q.version = p.version) ∧
      match os with
      | some s =>
        ∀ k,
          (∃ q c,
              ps[k]? = some q ∧
                q.name = n ∧ q.version = p.version ∧ q.source = some c ∧ SameSourceS c s) ↔
            k = j
      | none =>
        (∀ k, (∃ q, ps[k]? = some q ∧ q.name = n ∧ q.version = p.version) ↔ k = j) ∨
          (∃ k q, ps[k]? = some q ∧ q.name = n ∧ q.version = p.version ∧ k ≠ j) ∧
            ∀ k,
              (∃ q, ps[k]? = some q ∧ q.name = n ∧ q.version = p.version ∧ q.source = none) ↔ k = j

/-- C4: a package's identity. -/
def keyOf (p : Pkg) : String × String × Option String := (p.name, p.version, p.source)

/-- B3: the recorded edges' count. -/
def edgesS (ps : List Pkg) : Nat := (ps.map fun p => p.deps.length).sum

/-- B3 + C4 + C5: at most 2^18 identities (the unused records included), no repeated identity, at
most 2^20 edges (the unused records' included), each package's edge text resolved. -/
def GraphS (ps us : List Pkg) : Prop :=
  ps.length + us.length ≤ 2 ^ 18 ∧
    (ps.map keyOf).Nodup ∧
    edgesS ps + edgesS us ≤ 2 ^ 20 ∧
    ∀ (i : Nat) (p : Pkg), ps[i]? = some p → ∀ e ∈ p.deps, ∃ j, TargetS ps e j

/-! ## Scope + occurrences (C6, L3–L5, L7) -/

/-- C6: a root = a source-less package. -/
def RootS (ps : List Pkg) (j : Nat) : Prop := ∃ p, ps[j]? = some p ∧ p.source = none

/-- L4: an edge from package `i` to package `j`. -/
def EdgeS (ps : List Pkg) (i j : Nat) : Prop := ∃ p, ps[i]? = some p ∧ ∃ e ∈ p.deps, TargetS ps e j

/-- L5: reachable from a root by edges (roots included). -/
inductive ReachS (ps : List Pkg) : Nat → Prop
  | root {j : Nat} : RootS ps j → ReachS ps j
  | step {i j : Nat} : ReachS ps i → EdgeS ps i j → ReachS ps j

/-- L5: direct = a non-root target of a root's edge. -/
def DirectS (ps : List Pkg) (j : Nat) : Prop := ¬RootS ps j ∧ ∃ r, RootS ps r ∧ EdgeS ps r j

open Classical in
/-- C3: a supported source's class. -/
noncomputable def classS (s : String) : Class := if RegistryS s then .registry else .git

open Classical in
/-- L7: the occurrences — each reached sourced package in file order: ecosystem `crates`, its name,
version, class + checksum (K4's fact), direct iff `DirectS`. -/
noncomputable def OccsS (ps : List Pkg) : List Occurrence :=
  (List.range ps.length).filterMap fun j =>
    match ps[j]? with
    | some p =>
      match p.source with
      | some s =>
        if ReachS ps j then
          some
            (.resolved .crates p.name (some p.version) (classS s)
              ⟨.checksum p.checksum, none, none, false⟩ (decide (DirectS ps j)))
        else none
      | none => none
    | none => none

/-- F3 over a TOML tree: the layout, the graph rules, the occurrences. -/
def LockS (t : Value) (occs : List Occurrence) : Prop :=
  ∃ (kvs : List (String × Value)) (ps us : List Pkg),
    t = .tbl kvs ∧ LayoutS kvs ps us ∧ GraphS ps us ∧ occs = OccsS ps

/-- F3 over the bytes: M's tree (`Toml.Spec.Doc`) + `LockS`. -/
def CargoS (b : ByteArray) (occs : List Occurrence) : Prop :=
  ∃ t, FvdepAudit.Scan.Toml.Spec.Doc b t ∧ LockS t occs

end FvdepAudit.Scan.Cargo.Spec

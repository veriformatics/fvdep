import FvdepAudit.Package.Grammar.Spec
import FvdepAudit.Scan.Layout.Spec
import FvdepAudit.Scan.Toml.Spec
import FvdepCore.Scan.Uv

/-! F4's relation (`docs/contracts/U12-scan.md` U1–U8, L1–L7, B3), written from the contract apart
from the shipped reader (`FvdepCore.Scan.Uv`): a TOML tree's layout (U1–U5, L1), its graph (U5's
identities + edge relation, U6's project record, B3's counts), U7's walk over (identity, extra)
states, its occurrences (L3–L5 + L7, U8's alternatives). The shipped record types (`Source`, `Edge`,
`Pkg`, `Manifest`) = shared data. -/

namespace FvdepAudit.Scan.Uv.Spec

open FvdepCore.Scan FvdepAudit.Scan.Layout.Spec
open FvdepCore.Scan.Uv (SrcKind Source Edge Pkg Manifest)
open FvdepCore.Scan.Toml (Value)

/-! ## Layout (U1–U5, L1) -/

/-- U4: each source kind's member name. -/
def kindNamesS : List (String × SrcKind) :=
  [("registry", .registry), ("url", .url), ("path", .path), ("git", .git),
    ("directory", .directory), ("editable", .editable), ("virtual", .virtual)]

/-- U4: a source table — all strings, exactly one kind member, a `subdirectory` beside a url or
git kind alone. -/
def SourceS (v : Value) (s : Source) : Prop :=
  ∃ kvs,
    v = .tbl kvs ∧
      (∀ kv ∈ kvs, IsStr kv.2) ∧
      (kvs.filter fun kv => decide (kv.1 ∈ kindNamesS.map Prod.fst)).length = 1 ∧
      ∃ name,
        (name, s.kind) ∈ kindNamesS ∧
          kvs.lookup name = some (.str s.value) ∧
          (∀ kv ∈ kvs, kv.1 = name ∨ kv.1 = "subdirectory" ∧ (s.kind = .url ∨ s.kind = .git)) ∧
          OptStrAt kvs "subdirectory" s.subdir

/-- U4's hash algorithms + their lowercase hex lengths. -/
def hashAlgsS : List (String × Nat) :=
  [("md5", 32), ("sha256", 64), ("sha384", 96), ("sha512", 128)]

/-- U4: `<alg>:<lowercase hex>` at the algorithm's length → K4's fact (the hex when SHA-256). -/
def HashS (s : String) (fact : Option String) : Prop :=
  ∃ (alg hx : String) (n : Nat),
    s = alg ++ ":" ++ hx ∧
      (alg, n) ∈ hashAlgsS ∧
      hx.toList.length = n ∧
      (∀ c ∈ hx.toList, FvdepAudit.Package.Grammar.Spec.HexDigit c) ∧
      (alg = "sha256" ∧ fact = some hx ∨ alg ≠ "sha256" ∧ fact = none)

/-- U3: an archive table's members (`filename`: wheels alone). -/
def archiveRulesS (wheel : Bool) : RulesS Value :=
  ⟨[("url", IsStr), ("path", IsStr), ("hash", fun v => ∃ s f, v = .str s ∧ HashS s f),
        ("size", fun v => ∃ n : Int, v = .int n ∧ 0 ≤ n), ("upload-time", IsStr)] ++
      (if wheel then [("filename", IsStr)] else []),
    []⟩

/-- U3 + K4: an archive table + its fact (no hash: none). -/
def ArchiveS (wheel : Bool) (v : Value) (fact : Option String) : Prop :=
  ∃ kvs,
    v = .tbl kvs ∧
      PassS (archiveRulesS wheel) kvs ∧
      match kvs.lookup "hash" with
      | some (.str s) => HashS s fact
      | _ => fact = none

/-- U5: an edge table's members. -/
def edgeRulesS : RulesS Value :=
  ⟨[("name", IsStr), ("version", IsStr), ("source", fun v => ∃ s, SourceS v s), ("marker", IsStr),
      ("extra", IsStrs)],
    []⟩

/-- U5 + L1: an edge (`name` required, a version nonempty). -/
def EdgeS (v : Value) (e : Edge) : Prop :=
  ∃ kvs,
    v = .tbl kvs ∧
      PassS edgeRulesS kvs ∧
      StrAt kvs "name" e.name ∧
      OptStrAt kvs "version" e.version ∧
      e.version ≠ some "" ∧
      (match kvs.lookup "source" with
      | none => e.source = none
      | some w => ∃ s, SourceS w s ∧ e.source = some s) ∧
      StrsAt kvs "extra" e.extras

/-- An array of edge tables. -/
def EdgesS (v : Value) (es : List Edge) : Prop :=
  ∃ xs, v = .arr xs ∧ xs.length = es.length ∧ ∀ q ∈ xs.zip es, EdgeS q.1 q.2

/-- A table of groups, each an array of edge tables. -/
def GroupsS (v : Value) (gs : List (String × List Edge)) : Prop :=
  ∃ kvs,
    v = .tbl kvs ∧ kvs.length = gs.length ∧ ∀ q ∈ kvs.zip gs, q.1.1 = q.2.1 ∧ EdgesS q.1.2 q.2.2

/-- U3: a PEP 503-normalized name `[a-z0-9]+(-[a-z0-9]+)*` — lowercase letters, digits + single
`-` between them. -/
def NormS (s : String) : Prop :=
  s.toList ≠ [] ∧
    (∀ c ∈ s.toList, FvdepAudit.Package.Grammar.Spec.LowerAlnum c ∨ c = '-') ∧
    s.toList.head? ≠ some '-' ∧
    s.toList.getLast? ≠ some '-' ∧ ∀ i, ¬(s.toList[i]? = some '-' ∧ s.toList[i + 1]? = some '-')

/-- L3 + U4: a local source kind (a root). -/
def LocalKindS (k : SrcKind) : Prop := k = .directory ∨ k = .editable ∨ k = .virtual

/-- U3's members + their forms. -/
def pkgRulesS : RulesS Value :=
  ⟨[("name", IsStr), ("version", IsStr), ("source", fun v => ∃ s, SourceS v s),
      ("dependencies", fun v => ∃ es, EdgesS v es),
      ("optional-dependencies", fun v => ∃ gs, GroupsS v gs),
      ("dev-dependencies", fun v => ∃ gs, GroupsS v gs),
      ("sdist", fun v => ∃ f, ArchiveS false v f),
      ("wheels", fun v =>
        ∃ (xs : List Value) (fs : List (Option String)),
          v = .arr xs ∧ xs.length = fs.length ∧ ∀ q ∈ xs.zip fs, ArchiveS true q.1 q.2)],
    ["resolution-markers", "metadata", "default-groups", "group-requires-python"]⟩

/-- K4: a package's archive facts — its sdist's, then each wheel's. -/
def ArchivesS (kvs : List (String × Value)) (as : List (Option String)) : Prop :=
  ∃ sd wh,
    as = sd ++ wh ∧
      (match kvs.lookup "sdist" with
      | none => sd = []
      | some w => ∃ f, ArchiveS false w f ∧ sd = [f]) ∧
      match kvs.lookup "wheels" with
      | none => wh = []
      | some w => ∃ xs, w = .arr xs ∧ xs.length = wh.length ∧ ∀ q ∈ xs.zip wh, ArchiveS true q.1 q.2

/-- An optional group member (absent: none). -/
def GroupsAt (kvs : List (String × Value)) (k : String) (gs : List (String × List Edge)) : Prop :=
  match kvs.lookup k with
  | none => gs = []
  | some w => GroupsS w gs

/-- U3 + U4 + L1: a record — `name` (PEP 503) + `source` required, a version nonempty + required
for a non-local source. -/
def PkgS (v : Value) (p : Pkg) : Prop :=
  ∃ kvs,
    v = .tbl kvs ∧
      PassS pkgRulesS kvs ∧
      StrAt kvs "name" p.name ∧
      NormS p.name ∧
      OptStrAt kvs "version" p.version ∧
      p.version ≠ some "" ∧
      (∃ w, kvs.lookup "source" = some w ∧ SourceS w p.source) ∧
      (p.version = none → LocalKindS p.source.kind) ∧
      (match kvs.lookup "dependencies" with
      | none => p.base = []
      | some w => EdgesS w p.base) ∧
      GroupsAt kvs "optional-dependencies" p.opt ∧
      GroupsAt kvs "dev-dependencies" p.dev ∧ ArchivesS kvs p.archives

/-- U2: `[manifest]`'s members. -/
def manifestRulesS : RulesS Value :=
  ⟨[("members", IsStrs), ("requirements", IsArr),
      ("dependency-groups", fun v => ∃ kvs, v = .tbl kvs ∧ ∀ kv ∈ kvs, IsArr kv.2)],
    ["constraints", "overrides", "excludes", "build-constraints", "dependency-metadata",
      "default-groups", "group-requires-python"]⟩

/-- U2: the manifest (absent: no members, nothing declared); declared = `requirements` or a
dependency group holds an entry. -/
def ManifestS : Option Value → Manifest → Prop
  | none, m => m = ⟨[], false⟩
  | some w, m =>
    ∃ kvs,
      w = .tbl kvs ∧
        PassS manifestRulesS kvs ∧
        StrsAt kvs "members" m.members ∧
        (m.declared = true ↔
          (∃ xs, kvs.lookup "requirements" = some (.arr xs) ∧ xs ≠ []) ∨
            ∃ gs,
              kvs.lookup "dependency-groups" = some (.tbl gs) ∧
                ∃ g ∈ gs, ∃ ys, g.2 = .arr ys ∧ ys ≠ [])

/-- U1's top-level members (`requires-preview-features` refused: preview semantics). -/
def topRulesS : RulesS Value :=
  ⟨[("version", fun _ => True), ("revision", fun _ => True), ("requires-python", IsStr),
      ("manifest", fun v => ∃ kvs, v = .tbl kvs), ("package", IsArr),
      ("requires-preview-features", fun _ => False)],
    ["resolution-markers", "supported-markers", "required-markers", "conflicts", "options"]⟩

/-- U1: `version` 1 + `revision` 3, 4 or 5. -/
def VersionS (kvs : List (String × Value)) : Prop :=
  kvs.lookup "version" = some (.int 1) ∧
    (kvs.lookup "revision" = some (.int 3) ∨
      kvs.lookup "revision" = some (.int 4) ∨ kvs.lookup "revision" = some (.int 5))

/-- `package`'s records. -/
def RecordsS : Option Value → List Pkg → Prop
  | some (.arr xs), ps => xs.length = ps.length ∧ ∀ q ∈ xs.zip ps, PkgS q.1 q.2
  | _, ps => ps = []

/-- U1–U4: the layout — the version, the members, `requires-python`, the manifest + the records. -/
def LayoutS (kvs : List (String × Value)) (man : Manifest) (ps : List Pkg) : Prop :=
  VersionS kvs ∧
    PassS topRulesS kvs ∧
    (kvs.lookup "requires-python").isSome ∧
    ManifestS (kvs.lookup "manifest") man ∧ RecordsS (kvs.lookup "package") ps

/-! ## Graph (U5, U6, B3) -/

/-- U5: a package's identity (name, version?, source). -/
def keyOf (p : Pkg) : String × Option String × Source := (p.name, p.version, p.source)

/-- Every edge of a package: base, each optional group's, each dev group's. -/
def allEdgesS (p : Pkg) : List Edge := p.base ++ p.opt.flatMap (·.2) ++ p.dev.flatMap (·.2)

/-- L3: a local package (a root). -/
def LocalS (p : Pkg) : Prop := LocalKindS p.source.kind

/-- U5: edge `e` resolves to package `j` — one package of its name (a given version or source
equal to its), else a given source + the edge's (version or none, source) = exactly one
identity's. -/
def TargetS (ps : List Pkg) (e : Edge) (j : Nat) : Prop :=
  ∃ p,
    ps[j]? = some p ∧
      p.name = e.name ∧
      ((∀ (k : Nat) (q : Pkg), ps[k]? = some q → q.name = e.name → k = j) ∧
          (e.version = none ∨ e.version = p.version) ∧
          (e.source = none ∨ e.source = some p.source) ∨
        (∃ (k : Nat) (q : Pkg), ps[k]? = some q ∧ q.name = e.name ∧ k ≠ j) ∧
          e.source = some p.source ∧
          e.version = p.version ∧
          ∀ (k : Nat) (q : Pkg), ps[k]? = some q → keyOf q = keyOf p → k = j)

/-- U6: a `.` project root (editable or virtual). -/
def DotS (p : Pkg) : Prop := p.source = ⟨.editable, ".", none⟩ ∨ p.source = ⟨.virtual, ".", none⟩

/-- U6: members given ⇒ each names exactly one local package; none ⇒ exactly one `.` root. -/
def ProjectS (ps : List Pkg) (man : Manifest) : Prop :=
  (man.members ≠ [] →
      ∀ n ∈ man.members,
        ∃ (j : Nat) (p : Pkg),
          ps[j]? = some p ∧
            p.name = n ∧
            LocalS p ∧ ∀ (k : Nat) (q : Pkg), ps[k]? = some q → q.name = n → LocalS q → k = j) ∧
    (man.members = [] →
      ∃ (j : Nat) (p : Pkg),
        ps[j]? = some p ∧ DotS p ∧ ∀ (k : Nat) (q : Pkg), ps[k]? = some q → DotS q → k = j)

/-- U7: the edges a state follows — a root's base, optional + dev edges, another package's base
edges, (package, extra x)'s optional group x (every group of that name). -/
def FollowsS (ps : List Pkg) : Nat × Option String → Edge → Prop
  | (i, none), e => ∃ p, ps[i]? = some p ∧ (e ∈ p.base ∨ LocalS p ∧ e ∈ allEdgesS p)
  | (i, some x), e => ∃ p, ps[i]? = some p ∧ ∃ g ∈ p.opt, g.1 = x ∧ e ∈ g.2

/-- U7: the walk's states — each root's base activation, each followed edge's target + each extra
it requests (a fixpoint: monotone, markers never evaluated). -/
inductive StateS (ps : List Pkg) : Nat × Option String → Prop
  | root {r : Nat} {p : Pkg} : ps[r]? = some p → LocalS p → StateS ps (r, none)
  |
  edge {s : Nat × Option String} {e : Edge} {t : Nat} :
    StateS ps s → FollowsS ps s e → TargetS ps e t → StateS ps (t, none)
  |
  extra {s : Nat × Option String} {e : Edge} {t : Nat} {x : String} :
    StateS ps s → FollowsS ps s e → TargetS ps e t → x ∈ e.extras → StateS ps (t, some x)

/-- B3 + U5 + U6 + U7: at most 2^18 identities, no repeated identity, at most 2^20 edges, every edge
resolved, the project record, at most 2^20 walk states. -/
def GraphS (ps : List Pkg) (man : Manifest) : Prop :=
  ps.length ≤ 2 ^ 18 ∧
    (ps.map keyOf).Nodup ∧
    (ps.map fun p => (allEdgesS p).length).sum ≤ 2 ^ 20 ∧
    (∀ (i : Nat) (p : Pkg), ps[i]? = some p → ∀ e ∈ allEdgesS p, ∃ j, TargetS ps e j) ∧
    ProjectS ps man ∧
    ∃ ss : List (Nat × Option String), ss.Nodup ∧ (∀ s, s ∈ ss ↔ StateS ps s) ∧ ss.length ≤ 2 ^ 20

/-! ## Occurrences (L5, L7, U8) -/

/-- L5: a reached non-local package (U7's base activation). -/
def ReachedS (ps : List Pkg) (j : Nat) : Prop :=
  StateS ps (j, none) ∧ ∃ p, ps[j]? = some p ∧ ¬LocalS p

/-- L5 + U7: direct = a non-local target of a root's edge (any group). -/
def DirectS (ps : List Pkg) (j : Nat) : Prop :=
  (∃ p, ps[j]? = some p ∧ ¬LocalS p) ∧
    ∃ (r : Nat) (p : Pkg) (e : Edge), ps[r]? = some p ∧ LocalS p ∧ e ∈ allEdgesS p ∧ TargetS ps e j

/-- U8: a name with two reached non-local identities. -/
def AltS (ps : List Pkg) (n : String) : Prop :=
  ∃ k k',
    k ≠ k' ∧
      (∃ q, ps[k]? = some q ∧ q.name = n ∧ ReachedS ps k) ∧
      ∃ q, ps[k']? = some q ∧ q.name = n ∧ ReachedS ps k'

/-- L2 + U4: a non-local source kind's class. -/
def classS : SrcKind → Class
  | .registry => .registry
  | .url => .url
  | .path => .file
  | .git => .git
  | _ => .localTree

open Classical in
/-- L7: the occurrences — each reached non-local package in file order: ecosystem `pypi`, its
name, version, class, archive facts (K4) + U8's mark, direct iff `DirectS`. -/
noncomputable def OccsS (ps : List Pkg) : List Occurrence :=
  (List.range ps.length).filterMap fun j =>
    match ps[j]? with
    | some p =>
      if ¬LocalS p ∧ StateS ps (j, none) then
        some
          (.resolved .pypi p.name p.version (classS p.source.kind)
            ⟨.archives p.archives, none, none, decide (AltS ps p.name)⟩ (decide (DirectS ps j)))
      else none
    | none => none

/-- F4 over a TOML tree: the layout, the graph rules, the occurrences. -/
def LockS (t : Value) (occs : List Occurrence) : Prop :=
  ∃ (kvs : List (String × Value)) (man : Manifest) (ps : List Pkg),
    t = .tbl kvs ∧ LayoutS kvs man ps ∧ GraphS ps man ∧ occs = OccsS ps

/-- F4 over the bytes: M's tree (`Toml.Spec.Doc`) + `LockS`. -/
def UvS (b : ByteArray) (occs : List Occurrence) : Prop :=
  ∃ t, FvdepAudit.Scan.Toml.Spec.Doc b t ∧ LockS t occs

end FvdepAudit.Scan.Uv.Spec

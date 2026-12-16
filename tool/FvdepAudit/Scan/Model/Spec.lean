import FvdepAudit.Hash.Spec
import FvdepAudit.Json.Spec
import FvdepCore.Scan.Rows

/-! The U12 scan contract's model relations (`docs/contracts/U12-scan.md` L3–L5, L7, K1–K7, L8 +
B4), written from the contract apart from the shipped code (`FvdepCore.Scan.Graph`, …); the
shipped types (`Lock`, `Occurrence`, …) are shared data. -/

namespace FvdepAudit.Scan.Model.Spec

open FvdepCore.Scan

/-! ## L3–L5 + L7: the recorded graph's scope -/

/-- L3: a root = an identity of class `local`. -/
def Root (g : Lock) (i : Nat) : Prop := ∃ x, g.ids[i]? = some x ∧ x.cls = .localTree

/-- L4: a recorded edge from identity `a` to identity `b`. -/
def Edge (g : Lock) (a b : Nat) : Prop := ∃ x, g.ids[a]? = some x ∧ b ∈ x.deps ∧ b < g.ids.size

/-- L5: reachable from a root by edges (roots included). -/
inductive Reach (g : Lock) : Nat → Prop
  | root {i : Nat} : Root g i → Reach g i
  | step {a b : Nat} : Reach g a → Edge g a b → Reach g b

/-- L5: direct = a non-root target of an edge whose source is a root. -/
def Direct (g : Lock) (i : Nat) : Prop := ¬Root g i ∧ ∃ r, Root g r ∧ Edge g r i

/-- L5 + L7: an occurrence of the graph — a reached identity of a class other than `local` (a
record no root reaches has none), its scope direct iff L5's direct (else indirect). -/
def OccS (g : Lock) (o : Occurrence) : Prop :=
  ∃ (i : Nat) (x : Ident) (d : Bool),
    g.ids[i]? = some x ∧
      x.cls ≠ .localTree ∧
      Reach g i ∧ (d = true ↔ Direct g i) ∧ o = .resolved g.eco x.package x.version x.cls x.obs d

/-! ## K4: SRI syntax -/

/-- RFC 4648 §4 Table 1: the base 64 alphabet, values 0–63 in order. -/
def b64Alphabet : List Char :=
  ['A', 'B', 'C', 'D', 'E', 'F', 'G', 'H', 'I', 'J', 'K', 'L', 'M', 'N', 'O', 'P', 'Q', 'R', 'S',
    'T', 'U', 'V', 'W', 'X', 'Y', 'Z', 'a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l',
    'm', 'n', 'o', 'p', 'q', 'r', 's', 't', 'u', 'v', 'w', 'x', 'y', 'z', '0', '1', '2', '3', '4',
    '5', '6', '7', '8', '9', '+', '/']

/-- The alphabet's character of a 6-bit group's value. -/
def b64Char (n : Nat) : Char := b64Alphabet.getD n '='

/-- RFC 4648 §4: a 24-bit group's four 6-bit groups, the most significant first. -/
def sixes (v : Nat) : List Nat := [v / 2 ^ 18 % 64, v / 2 ^ 12 % 64, v / 2 ^ 6 % 64, v % 64]

/-- RFC 4648 §4's encoding: each 3 bytes (a 24-bit group, the first byte most significant) → 4
characters; a final 1 or 2 bytes, zero bits added on the right to whole 6-bit groups → 2 or 3
characters + `==` or `=`. -/
def b64 : List UInt8 → List Char
  | x :: y :: z :: rest =>
    (sixes (x.toNat * 2 ^ 16 + y.toNat * 2 ^ 8 + z.toNat)).map b64Char ++ b64 rest
  | [x, y] => ((sixes (x.toNat * 2 ^ 16 + y.toNat * 2 ^ 8)).take 3).map b64Char ++ ['=']
  | [x] => ((sixes (x.toNat * 2 ^ 16)).take 2).map b64Char ++ ['=', '=']
  | [] => []

/-- K4's algorithms + their digest sizes in bytes. -/
def sriAlgs : List (String × Nat) := [("sha1", 20), ("sha256", 32), ("sha384", 48), ("sha512", 64)]

/-- K4: one SRI token = `<alg>-` + the canonical padded base64 of a digest of the algorithm's size →
(alg, the digest as lowercase hex: U3 H1's form). -/
def SriTokenS (tok : List Char) (out : String × String) : Prop :=
  ∃ (alg : String) (n : Nat) (bs : List UInt8),
    (alg, n) ∈ sriAlgs ∧
      bs.length = n ∧
      tok = alg.toList ++ '-' :: b64 bs ∧ out = (alg, FvdepAudit.Hash.Spec.hexSpec ⟨bs.toArray⟩)

/-- K4: an `integrity` text = its tokens (at least one) joined by single ASCII spaces → each token's
(alg, hex) in order. -/
def SriS (s : String) (outs : List (String × String)) : Prop :=
  ∃ toks : List (List Char),
    toks ≠ [] ∧
      s.toList = [' '].intercalate toks ∧
      toks.length = outs.length ∧ ∀ p ∈ toks.zip outs, SriTokenS p.1 p.2

/-! ## K4: the artifact fact -/

/-- K4 written apart: the profile artifact `a` (`<alg>:<digest>`) vs the lock's artifact facts —
npm: the sha512 SRI digests of a comparable representation (≥ 1: all equal holds, none equal
differs, some equal not observed); crates: the `.crate`'s sha256 (equal holds, else differs);
pypi: every locked archive's sha256 (≥ 1 archive, each with one: all equal holds, none equal
differs, some equal not observed); another algorithm, no recorded digest, an incomparable
representation, an archive without a sha256 hash or no archive = not observed. -/
def ArtifactS (a : String) (f : Facts) (r : Fact) : Prop :=
  match f with
  | .sri comparable toks =>
    let ds := (toks.filter fun t => decide (t.1 = "sha512")).map fun t => t.2
    (∃ d,
        a = "sha512:" ++ d ∧
          comparable = true ∧ ds ≠ [] ∧ (r = .holds ↔ ∀ x ∈ ds, x = d) ∧ (r = .differs ↔ d ∉ ds)) ∨
      (¬(comparable = true ∧ ds ≠ [] ∧ ∃ d, a = "sha512:" ++ d) ∧ r = .notObserved)
  | .checksum c =>
    (∃ d x, a = "sha256:" ++ d ∧ c = some x ∧ (r = .holds ↔ x = d) ∧ (r = .differs ↔ x ≠ d)) ∨
      (¬(∃ d x, a = "sha256:" ++ d ∧ c = some x) ∧ r = .notObserved)
  | .archives hs =>
    (∃ (d : String) (xs : List String),
        a = "sha256:" ++ d ∧
          hs = xs.map some ∧ xs ≠ [] ∧ (r = .holds ↔ ∀ x ∈ xs, x = d) ∧ (r = .differs ↔ d ∉ xs)) ∨
      (¬(∃ (d : String) (xs : List String), a = "sha256:" ++ d ∧ hs = xs.map some ∧ xs ≠ []) ∧
        r = .notObserved)
  | .unrecorded => r = .notObserved

/-! ## K1–K7: the classification -/

open FvdepCore.Index (ProfileRow Notice)

/-- K1 (U10 P4 over the snapshot's rows `rs`): a current row — it lists ≥ 1 operation + no row of
its id + area has a later version (an emptied latest row leaves none, never an earlier one). -/
def CurrentRowS (rs : List ProfileRow) (x : ProfileRow) : Prop :=
  x ∈ rs ∧ x.operations ≠ [] ∧ ∀ y ∈ rs, y.id = x.id → y.area = x.area → y.version.le x.version

/-- K1 (E2): a notice of the row's own id + version, or of a listed operation's `contract` id +
version. -/
def RetractedS (ns : List Notice) (x : ProfileRow) : Prop :=
  ∃ n ∈ ns,
    n.id = .profile x.id ∧ n.version = x.version ∨
      ∃ op ∈ x.operations, n.id = .operation op.contract.1 ∧ n.version = op.contract.2

/-- K1 (consultant G5): a published row listing an operation whose `exact` status or a deviation's
`witness` status is other than `proven`. -/
def IneligibleS (x : ProfileRow) : Prop :=
  x.area = .published ∧
    ∃ op ∈ x.operations, op.exact.status ≠ .proven ∨ ∃ d ∈ op.deviations, d.witness.status ≠ .proven

/-- K1: a candidate = a current row, neither retracted nor ineligible. -/
def CandS (rs : List ProfileRow) (ns : List Notice) (x : ProfileRow) : Prop :=
  CurrentRowS rs x ∧ ¬RetractedS ns x ∧ ¬IneligibleS x

/-- U10 P2's split of a profile id `<eco>:<pkg>@<pkgver>[#<variant>]` by its separators: `<eco>`
holds no `:`, `<pkg>` is nonempty with no `@` after its first character, `<pkgver>` holds no `#`,
the rest is empty or starts with `#` (a decoded index's ids meet P2's whole grammar: U10 I3). -/
def IdPartsS (id eco pkg ver : String) : Prop :=
  ∃ rest : List Char,
    id.toList = eco.toList ++ ':' :: (pkg.toList ++ '@' :: (ver.toList ++ rest)) ∧
      ':' ∉ eco.toList ∧
      pkg.toList ≠ [] ∧
      '@' ∉ pkg.toList.tail ∧ '#' ∉ ver.toList ∧ (rest = [] ∨ rest.head? = some '#')

/-- K2: the id names the ecosystem `eco` (`lake` never), the package `pkg` + the package version
`ver`, each as exact text. -/
def NamesS (id : String) (eco : Eco) (pkg ver : String) : Prop :=
  eco ≠ .lake ∧ IdPartsS id eco.text pkg ver

/-- K3 + K8's seam: a recorded runtime holds iff it is the profile's `r`, else differs; none
recorded (no v1 format records one) = not observed. -/
def RuntimeS (r : String) (o : Option String) (f : Fact) : Prop :=
  o = none ∧ f = .notObserved ∨ o = some r ∧ f = .holds ∨ ∃ t, o = some t ∧ t ≠ r ∧ f = .differs

/-- K3 + K8's seam: the profile option `o` holds iff the recorded option set lists it, else differs;
none recorded (no v1 format records one) = not observed. -/
def OptionS (os : Option (List String)) (o : String) (f : Fact) : Prop :=
  os = none ∧ f = .notObserved ∨ ∃ xs, os = some xs ∧ (o ∈ xs ∧ f = .holds ∨ o ∉ xs ∧ f = .differs)

/-- K3's artifact assumption text; F4's (the `archives` facts) names the locked archives. -/
def artifactTextS (a : String) : Facts → String
  | .archives _ => "artifact " ++ a ++ " (one of the locked archives)"
  | _ => "artifact " ++ a

/-- K3: a row's facts in order — the artifact (K4), the runtime, each option in index order — each
with its not-observed assumption text (`artifact …`, `runtime <r>`, `option <o>`). -/
def FactsS (x : ProfileRow) (obs : Obs) (fs : List (Fact × String)) : Prop :=
  ∃ (fa fr : Fact) (fo : List Fact),
    ArtifactS x.artifact obs.artifact fa ∧
      RuntimeS x.runtime obs.runtime fr ∧
      fo.length = x.options.length ∧
      (∀ p ∈ x.options.zip fo, OptionS obs.options p.1 p.2) ∧
      fs =
        (fa, artifactTextS x.artifact obs.artifact) ::
          (fr, "runtime " ++ x.runtime) :: (x.options.zip fo).map fun p => (p.2, "option " ++ p.1)

/-- K5: a candidate's class over its facts `fs` — covered (published, every fact holds), conditional
(published, ≥ 1 fact not observed), preview (the preview area). -/
def ClassS (x : ProfileRow) (fs : List (Fact × String)) (c : Coverage) : Prop :=
  x.area = .published ∧ (∀ f ∈ fs, f.1 = .holds) ∧ c = .covered ∨
    x.area = .published ∧ (∃ f ∈ fs, f.1 = .notObserved) ∧ c = .conditional ∨
    x.area = .preview ∧ c = .preview

/-- K5's class order: covered > conditional > preview (`BetterS a b`: `a` is the better). -/
def BetterS (a b : Coverage) : Prop :=
  a = .covered ∧ (b = .conditional ∨ b = .preview) ∨ a = .conditional ∧ b = .preview

/-- K2 + K5: a viable candidate for a `registry` occurrence of `pkg` at `ver` under `eco` with the
observations `obs` — a K1 candidate whose id names them, no fact of it `differs`; `fs` = its facts,
`c` = its class. -/
def ViableS (rs : List ProfileRow) (ns : List Notice) (eco : Eco) (pkg ver : String) (obs : Obs)
    (x : ProfileRow) (fs : List (Fact × String)) (c : Coverage) : Prop :=
  CandS rs ns x ∧
    NamesS x.id eco pkg ver ∧ FactsS x obs fs ∧ (∀ f ∈ fs, f.1 ≠ .differs) ∧ ClassS x fs c

/-- K5: the verdict of the winner `x` (facts `fs`, class `c`) — `operations` = (its operations,
those + its `uncovered` count) for covered + conditional, else none; `assumes` = K3's not-observed
texts in order, then F4 U8's `environment selects <pkg> <ver>` when the identity has an
alternative, for conditional + preview, [] for covered. -/
def VerdictS (x : ProfileRow) (fs : List (Fact × String)) (c : Coverage) (obs : Obs)
    (pkg ver : String) (v : Verdict) : Prop :=
  let ops := some (x.operations.length, x.operations.length + x.uncovered.length)
  let ts :=
    ((fs.filter fun f => decide (f.1 = .notObserved)).map fun f => f.2) ++
      if obs.alternative = true then ["environment selects " ++ pkg ++ " " ++ ver] else []
  c = .covered ∧ v = { coverage := .covered, operations := ops } ∨
    c = .conditional ∧ v = { coverage := .conditional, operations := ops, assumes := ts } ∨
    c = .preview ∧ v = { coverage := .preview, assumes := ts }

/-- K6: the suggestions `ss` for a not-covered `registry` occurrence of `pkg` at `ver` under `eco` —
every K1 candidate of the published area whose id names `eco` + `pkg` at another package version, as
`<id>@<entry version>`, each once, strictly ascending (byte order). -/
def SuggestS (rs : List ProfileRow) (ns : List Notice) (eco : Eco) (pkg ver : String)
    (ss : List String) : Prop :=
  ss.Pairwise (· < ·) ∧
    ∀ t,
      t ∈ ss ↔
        ∃ (x : ProfileRow) (w : String),
          CandS rs ns x ∧
            x.area = .published ∧
            NamesS x.id eco pkg w ∧ w ≠ ver ∧ t = x.id ++ "@" ++ toString x.version

/-- K2 + K5–K7 written apart: occurrence `o`'s verdict `v` over the snapshot's profile rows `rs` +
E2's notices `ns` — unresolved: `unresolved` (K7); no locked version: not covered; a class other
than `registry`: not covered (K2); else the viable candidate no other precedes (a better class, or
the same class + a lesser id: K5) gives `VerdictS`; none viable: not covered + K6's suggestions. -/
def ClassifyS (rs : List ProfileRow) (ns : List Notice) (o : Occurrence) (v : Verdict) : Prop :=
  match o with
  | .unresolved .. => v = { coverage := .unresolved }
  | .resolved _ _ none _ _ _ => v = { coverage := .notCovered }
  | .resolved eco pkg (some ver) cls obs _ =>
    cls ≠ .registry ∧ v = { coverage := .notCovered } ∨
      cls = .registry ∧
        ((∃ x fs c,
            ViableS rs ns eco pkg ver obs x fs c ∧
              (∀ y gs d,
                ViableS rs ns eco pkg ver obs y gs d → ¬(BetterS d c ∨ d = c ∧ y.id < x.id)) ∧
              VerdictS x fs c obs pkg ver v) ∨
          (∀ y gs d, ¬ViableS rs ns eco pkg ver obs y gs d) ∧
            ∃ ss,
              SuggestS rs ns eco pkg ver ss ∧ v = { coverage := .notCovered, suggestions := ss })

/-! ## L8 + B4: rows + the report budget -/

open FvdepCore.Json (Value)

/-- L6–L8: occurrence `o`'s row under the classification `v` — its ecosystem + package, its recorded
version + class (resolved) or its range (unresolved), its scope (an unresolved occurrence counts
direct: L6 + L8), its verdict + the lock file's path. -/
def rowOfS (v : Occurrence → Verdict) (file : String) (o : Occurrence) : Row :=
  match o with
  | .resolved eco pkg ver cls _ d =>
    { eco := eco
      package := pkg
      subject := .resolved ver cls
      direct := d
      verdict := v o
      lockfile := file }
  | .unresolved eco pkg g =>
    { eco := eco
      package := pkg
      subject := .unresolved g
      direct := true
      verdict := v o
      lockfile := file }

/-- O2 + interface §6: a row's `coverage` text. -/
def coverageS : Coverage → String
  | .covered => "covered"
  | .conditional => "conditional"
  | .preview => "preview"
  | .notCovered => "not_covered"
  | .unresolved => "unresolved"

/-- O2 + interface §6: a row's object of the `scan` result — `ecosystem`, `package`, `resolved`
(the recorded version, else null) + `range` (an unresolved row's, else null), `scope`, `coverage`,
`operations` (null | `{proven, total}`), `suggestions`, `assumes`, `lockfile`; members in key
order (J1's `Valid` requires it). -/
def rowJsonS (r : Row) : Value :=
  .obj
    [("assumes", .arr (r.verdict.assumes.map .str)),
      ("coverage", .str (coverageS r.verdict.coverage)), ("ecosystem", .str r.eco.text),
      ("lockfile", .str r.lockfile),
      ("operations",
        match r.verdict.operations with
        | none => .null
        | some (k, n) => .obj [("proven", .int k), ("total", .int n)]),
      ("package", .str r.package),
      ("range",
        match r.subject with
        | .resolved _ _ => .null
        | .unresolved g => .str g),
      ("resolved",
        match r.subject with
        | .resolved (some x) _ => .str x
        | .resolved none _ => .null
        | .unresolved _ => .null),
      ("scope", .str (if r.direct then "direct" else "indirect")),
      ("suggestions", .arr (r.verdict.suggestions.map .str))]

/-- L2 + L8: a row's class (an unresolved row has none). -/
def classS (r : Row) : Option Class :=
  match r.subject with
  | .resolved _ c => some c
  | .unresolved _ => none

/-- A text's code points: `String` order = code point order = UTF-8 byte order (UTF-8 preserves
scalar order), so L8's byte order on texts = this list's order. -/
def codesS (s : String) : List Nat := s.toList.map Char.toNat

/-- L8's key: scope (direct first), package, kind (resolved < no locked version < unresolved), the
recorded version or range, the class name (none: empty), then the row's canonical J bytes. -/
def keyS (r : Row) : List (List Nat) :=
  [[if r.direct then 0 else 1], codesS r.package,
    [match r.subject with
      | .resolved (some _) _ => 0
      | .resolved none _ => 1
      | .unresolved _ => 2],
    codesS
      (match r.subject with
      | .resolved (some x) _ => x
      | .resolved none _ => ""
      | .unresolved g => g),
    codesS
      (match classS r with
      | some c => c.text
      | none => ""),
    (FvdepAudit.Json.Spec.canonical (rowJsonS r)).map UInt8.toNat]

/-- L8's order: row `a` before row `b` (their keys lexicographically). -/
def RowLtS (a b : Row) : Prop := keyS a < keyS b

/-- L8: rows `a` + `b` merge — their classes + JSON objects agree on every member but `scope`. -/
def SameS (a b : Row) : Prop :=
  classS a = classS b ∧ rowJsonS { a with direct := true } = rowJsonS { b with direct := true }

/-- L8: `r` is a row of the lock file `file` — some occurrence's row merges with it, and it is
direct iff an occurrence's row that merges with it is direct. -/
def MergedS (v : Occurrence → Verdict) (file : String) (occs : List Occurrence) (r : Row) : Prop :=
  (∃ o ∈ occs, SameS (rowOfS v file o) r) ∧
    (r.direct = true ↔ ∃ o ∈ occs, SameS (rowOfS v file o) r ∧ (rowOfS v file o).direct = true)

/-- L8: `rs` = the rows of `file`'s occurrences `occs` — each merged row once, in L8's order. -/
def RowsS (v : Occurrence → Verdict) (file : String) (occs : List Occurrence) (rs : List Row) :
    Prop := rs.Pairwise RowLtS ∧ ∀ r, r ∈ rs ↔ MergedS v file occs r

/-- Interface §6: the `scan` result over the report's rows. -/
def resultS (rs : List Row) : Value := .obj [("dependencies", .arr (rs.map rowJsonS))]

/-- B4 (string → int → size): the `scan` result holds a string over J's 65,536 bytes of UTF-8, else
an integer outside J's range, else its canonical bytes pass 64 MiB (67,108,864 bytes), else none. -/
def budgetS (rs : List Row) : Option Budget :=
  if FvdepAudit.Json.Spec.stringsFit (resultS rs) = false then some .string
  else
    if FvdepAudit.Json.Spec.intsFit (resultS rs) = false then some .int
    else
      if 67108864 < (FvdepAudit.Json.Spec.canonical (resultS rs)).length then some .size else none

end FvdepAudit.Scan.Model.Spec

import FvdepAudit.Doc.Spec
import FvdepAudit.Package.Statement.Spec
import FvdepCore.Index.Rules

/-! C3 V1–V9 + C4's file check in C9's order, written apart (contract
`docs/contracts/U4-library.md` C3, C4, C9): each row = the condition that passes it + what a
refusal there reports; the relations the checks decide — `ConstReach` (V3: through library
definition values), `ImportReach` (C4's closure), `HasFlag`, `IsLeast` (the least printed name),
alpha-equivalence = equality after `erase`.
Shared with the shipped code: lookups (`libDecl?`, `companion?`, `modFacts?`, `abiTypeOf?`,
`defeqOf?`, `listedAt?`) + naming data (`canonical?`, `entryModule`, `specModule`, `modulePath`,
`versionedPart`, `spelled`, `sortPaths`, `subject`, `key`/`lexLt`, `erase`). -/

namespace FvdepAudit.Index.Rules.Spec

open Lean FvdepCore.Ids FvdepCore.Index.Registry FvdepCore.Index.Rules FvdepCore.Package.Statement
open FvdepCore.Package.Algebra FvdepAudit.Package.Statement.Spec

/-- The constant `n` occurs as a `.const` node of `e`. -/
def Mentions : Expr → Name → Prop
  | .const c _, n => c = n
  | .app f a, n => Mentions f n ∨ Mentions a n
  | .lam _ t b _, n => Mentions t n ∨ Mentions b n
  | .forallE _ t b _, n => Mentions t n ∨ Mentions b n
  | .letE _ t v b _, n => Mentions t n ∨ Mentions v n ∨ Mentions b n
  | .mdata _ e, n => Mentions e n
  | .proj _ _ e, n => Mentions e n
  | _, _ => False

/-- `c` is reached from `roots` (roots included) through definition values of the libraries
`libs` (a theorem's or an opaque constant's value is never walked). -/
inductive ConstReachIn (F : Facts) (libs roots : List Name) : Name → Prop
  | root {c : Name} : c ∈ roots → ConstReachIn F libs roots c
  |
  step {c n : Name} {d : Decl} {v : Expr} :
    ConstReachIn F libs roots c →
      libDeclIn? F libs c = some d →
      d.kind = .defn → d.value = some v → Mentions v n → ConstReachIn F libs roots n

/-- C3 V3: `c` is reached from `roots` (roots included) through library definition values. -/
abbrev ConstReach (F : Facts) (roots : List Name) : Name → Prop := ConstReachIn F [`Fvdep] roots

/-- `m` is in `M`'s closure over the libraries `libs` — `M`, or a module of `libs` a closure
module imports. -/
inductive ImportReachIn (F : Facts) (libs : List Name) (M : Name) : Name → Prop
  | self : ImportReachIn F libs M M
  |
  step {a b : Name} {x : ModFacts} :
    ImportReachIn F libs M a →
      modFacts? F a = some x → b ∈ x.imports → b.getRoot ∈ libs → ImportReachIn F libs M b

/-- C4: `m` is in `M`'s closure — `M`, or an `Fvdep` module a closure module imports. -/
abbrev ImportReach (F : Facts) (M : Name) : Name → Prop := ImportReachIn F [`Fvdep] M

/-- Lean's own compiled form of `c` (`<c>._unsafe_rec`, a definition of partial safety). -/
def LeanForm (x : Decl) : Prop := x.kind = .defn ∧ x.safety = .partial

/-- C3 V3: the flags as the contract defines them. -/
def HasFlag (F : Facts) (d : Decl) : Flag → Prop
  | .partial =>
    d.safety = .partial ∨ d.kind = .opaque ∧ ∃ x, companion? F d.name = some x ∧ LeanForm x
  | .unsafe => d.safety = .unsafe
  | .implementedBy => d.implementedBy = true ∨ ∃ x, companion? F d.name = some x ∧ ¬LeanForm x
  | .extern => d.isExtern = true
  | .opaque => d.kind = .opaque
  | .noncomputable => d.isNoncomputable = true

/-- C9: `c` has `P`, and no `c'` with `P` has a strictly smaller printed name. -/
def IsLeast (P : Name → Prop) (c : Name) : Prop := P c ∧ ∀ c', P c' → lexLt (key c') (key c) = false

/-- A row of C9's order: the condition that passes it + the refusals it may report. -/
abbrev Row := Prop × (Found → Prop)

/-- Passes when `P`; a refusal there reports exactly `f`. -/
def row (P : Prop) (f : Found) : Row := (P, (· = f))

/-- Passes when nothing has `P`; a refusal there reports its least carrier. -/
def leastRow (P : Name → Prop) (report : Name → Found) : Row :=
  (∀ c, ¬P c, fun f => ∃ c, IsLeast P c ∧ f = report c)

/-- V3: checked — an entry's roots + the library constants their definition values reach. -/
def Checked (F : Facts) (e : Entry) (c : Name) : Prop :=
  ConstReach F (e.spec :: e.abi.toList) c ∧ libDecl? F c ≠ none

/-- V4: `S.<name>` for the entry's spec module `S`, a definition declared in `S` of type exactly
`Prop`. -/
def PropObligation (F : Facts) (e : Entry) (o : Name) : Prop :=
  canonical? e ≠ none ∧
    (∃ name, o = .str (specModule e) name) ∧
    ∃ d,
      libDecl? F o = some d ∧ d.kind = .defn ∧ d.module = specModule e ∧ erase d.type = .sort .zero

/-- V5: a definition of a module `Fvdep.Abi.V<x>_<y>_<z>`. -/
def AbiShape (F : Facts) (a : Name) : Prop :=
  ∃ d s,
    libDecl? F a = some d ∧ d.kind = .defn ∧ d.module = .str `Fvdep.Abi s ∧ versionedPart s = true

/-- V6: an earlier (`Ids` order) listed version of the same id. -/
def CompatEarlier (l : Lists) (e : Entry) (c : String) : Prop :=
  ∃ cv m v,
    EntryVersion.parse c = some cv ∧
      canonical? e = some (m, v) ∧ EntryVersion.cmp cv v = .lt ∧ listedAt? l e.id c ≠ none

/-- V7: what a closure may hold. -/
def HoldsOk (M m : Name) : Prop :=
  m = M ∨
    m = `Fvdep.Registry.Types.V1 ∨
    versionedName m = true ∧ (`Fvdep.Registry.ProfileTypes).isPrefixOf m = false

/-- V7: an import inside Init, Std + the library. -/
def ImportOk (i : Name) : Prop := i.getRoot = `Init ∨ i.getRoot = `Std ∨ i.getRoot = `Fvdep

/-- C9 (load): a listed entry in its canonical module has its file among the entry files. -/
def observedRow (F : Facts) (e : Entry) : Row :=
  row
    (∀ m v,
      canonical? e = some (m, v) → e.module = entryModule m v → modulePath e.module ∈ F.entryFiles)
    (subject e.id e.version, .unobserved "entry file")

/-- An entry's rows: V1 → V2 → V3 (reasons, then each flag in order) → V4 → V5 → V5a → V6 → V7 →
C4. -/
def entryRows (F : Facts) (l : Lists) (i : Nat) (e : Entry) : List Row :=
  let s := subject e.id e.version
  let S := specModule e
  [row (ModuleId.parse e.id ≠ none) (s, .idNotCanonical),
      row (EntryVersion.parse e.version ≠ none) (s, .versionNotCanonical),
      (∀ m v, canonical? e = some (m, v) → e.module = entryModule m v, fun f =>
        ∃ m v, canonical? e = some (m, v) ∧ f = (s, .declaredIn e.module (entryModule m v))),
      row (∀ x ∈ l.entries.take i, ¬(x.id = e.id ∧ x.version = e.version)) (s, .listedTwice),
      row
        (canonical? e ≠ none ∧
          (∃ fn, e.spec = .str S fn) ∧
          ∃ d, libDecl? F e.spec = some d ∧ d.kind = .defn ∧ d.module = S)
        (s, .specNotDefinition e.spec S),
      row (∃ d sig, libDecl? F e.spec = some d ∧ FvdepCore.Protocol.sigOf d.type = some sig)
        (s, .specNotEncodable e.spec)] ++
    Flag.all.map
      (fun fl =>
        leastRow (fun c => Checked F e c ∧ ∃ d, libDecl? F c = some d ∧ HasFlag F d fl) fun c =>
          (s, .flagged c fl)) ++
    [(∀ o ∈ e.obligations, PropObligation F e o, fun f =>
        ∃ pre o post,
          e.obligations = pre ++ o :: post ∧
            (∀ o' ∈ pre, PropObligation F e o') ∧
            ¬PropObligation F e o ∧ f = (s, .obligationNotProp o S)),
      (e.obligations.Nodup, fun f =>
        ∃ pre o post,
          e.obligations = pre ++ o :: post ∧ pre.Nodup ∧ o ∈ pre ∧ f = (s, .obligationTwice o)),
      (∀ a, e.abi = some a → AbiShape F a, fun f =>
        ∃ a, e.abi = some a ∧ f = (s, .abiNotDefinition a)),
      (∀ a,
          e.abi = some a →
            ∃ t,
              abiTypeOf? F a e.spec = some (some t) ∧
                (erase t = erase bytesFn ∨ erase t = erase bytesOptFn),
        fun f =>
        ∃ a,
          e.abi = some a ∧
            (abiTypeOf? F a e.spec = none ∧ f = (s, .unobserved "ABI application type") ∨
              abiTypeOf? F a e.spec ≠ none ∧ f = (s, .abiNotBytes a))),
      row (ImportReach F e.module S) (s, .notImported S e.module),
      (∀ a d, e.abi = some a → libDecl? F a = some d → ImportReach F e.module d.module, fun f =>
        ∃ a d,
          e.abi = some a ∧
            libDecl? F a = some d ∧
            ¬ImportReach F e.module d.module ∧ f = (s, .notImported d.module e.module)),
      (∀ c, e.compat = some c → CompatEarlier l e c, fun f =>
        ∃ c, e.compat = some c ∧ f = (s, .compatNotEarlier c)),
      (∀ c,
          e.compat = some c →
            ∀ old, listedAt? l e.id c = some old → defeqOf? F e.spec old.spec = some true,
        fun f =>
        ∃ c,
          e.compat = some c ∧
            ∃ old,
              listedAt? l e.id c = some old ∧
                (defeqOf? F e.spec old.spec = none ∧ f = (s, .unobserved "spec type comparison") ∨
                  defeqOf? F e.spec old.spec = some false ∧ f = (s, .compatOtherType c))),
      leastRow (fun m => ImportReach F e.module m ∧ ¬HoldsOk e.module m) fun m =>
        (s, .closureHolds m),
      leastRow
        (fun i =>
          ∃ m x, ImportReach F e.module m ∧ modFacts? F m = some x ∧ i ∈ x.imports ∧ ¬ImportOk i)
        fun i => (s, .closureImports i),
      leastRow (fun m => ImportReach F e.module m ∧ ∀ x, modFacts? F m = some x → x.file = none)
        fun m => (s, .notRegularFile m (modulePath m))]

/-- U11 B1: an id's class — `operation` when it parses as a module id, else `profile`. -/
def ClassOf (id : String) : Kind :=
  match ModuleId.parse id with
  | some _ => .operation
  | none => .profile

/-- V8 + V9 (U11 B2, B3): (id, version) listed by a row of the id's class — an operation entry, or
a profile entry of either area. -/
def ListedAs (l : Lists) (id version : String) : Prop :=
  ClassOf id = .operation ∧ (∃ e ∈ l.entries, e.id = id ∧ e.version = version) ∨
    ClassOf id = .profile ∧ ∃ p ∈ l.profiles ++ l.previews, p.id = id ∧ p.version = version

/-- V8 (U11 B2): a listed (by a row of its class) or removed (id, version). -/
def Known (l : Lists) (id version : String) : Prop :=
  ListedAs l id version ∨ ∃ r ∈ l.removed, r.id = id ∧ r.version = version

/-- V8: 1 to 65,536 UTF-8 bytes without a Unicode `Cc` character. -/
def ReasonText (s : String) : Prop :=
  1 ≤ s.utf8ByteSize ∧
    s.utf8ByteSize ≤ 65536 ∧ ∀ c ∈ s.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159)

def noticeRows (l : Lists) (n : Notice) : List Row :=
  let s := subject n.id n.version
  [row (Known l n.id n.version) (s, .noticeNamesNothing),
    (∀ r, n.replacement = some r → r ≠ n.version ∧ Known l n.id r, fun f =>
      ∃ r, n.replacement = some r ∧ f = (s, .noticeReplacement r n.id)),
    row (ReasonText n.reason) (s, .noticeReason)]

/-- V9: `n` lowercase hex digits. -/
def LowerHex (s : String) (n : Nat) : Prop :=
  s.length = n ∧ ∀ c ∈ s.toList, '0' ≤ c ∧ c ≤ '9' ∨ 'a' ≤ c ∧ c ≤ 'f'

/-- V9 (U11 B3): listed by no row of its class, recorded once, its kind = its id's class, then its
fields + a notice. -/
def removedRows (l : Lists) (k : Nat) (r : Removed) : List Row :=
  let s := subject r.id r.version
  [row (¬ListedAs l r.id r.version) (s, .removedListed),
    row (∀ x ∈ l.removed.take k, ¬(x.id = r.id ∧ x.version = r.version)) (s, .removedTwice),
    row (r.kind = ClassOf r.id) (s, .removedKind (ClassOf r.id)),
    row (LowerHex r.digest 64) (s, .removedDigest),
    row (Commit.parse r.lastCommit ≠ none) (s, .removedLastCommit),
    row (r.toolchain ≠ "") (s, .removedToolchain),
    row (∃ n ∈ l.notices, n.id = r.id ∧ n.version = r.version) (s, .removedUnnamed)]

/-! ## U10 P (contract `docs/contracts/U10-profiles.md` P0–P10 + P·R): each rule's clauses in order,
offenders in record order. Shared with the code: the algebra pin (`algebraText`, `algebraConsts`,
`algebraModule`), the area + subject spellings (`areaLib`, `areaList`, `algebraSubject`), naming
data (`strComps`, `pOf`, `capitalized`, `ecoOf`, `vPart`, `profilePath`, `opConsts`,
`entryConsts`, `codeConsts`, `textFields`), the lookups (`libDeclIn?`, `contractOf?`,
`specType?`, `modelType?`, `claimValue?`) + S (`specArity`, `arrows`, `shape?`, `roles` —
`rolesExact` pins it — + `built?`, the observation-to-`build` wrapper: the two types' lookup, then
`build`, whose totality + outputs `PackageStatementClaims` pin); the grammars = U10's texts written
apart (`FvdepAudit.Package.Grammar.Spec`, `FvdepAudit.Doc.Spec`). -/

/-- Passes when every item's row passes; a refusal = what the first failing item's row reports. -/
def firstRow {α : Type} (xs : List α) (r : α → Row) : Row :=
  (∀ x ∈ xs, (r x).1, fun f =>
    ∃ pre x post, xs = pre ++ x :: post ∧ (∀ y ∈ pre, (r y).1) ∧ ¬(r x).1 ∧ (r x).2 f)

/-- A row on the item `P` holds of (at most one), passing when none. -/
def ifRow {α : Type} (P : α → Prop) (r : α → Row) : Row :=
  (∀ x, P x → (r x).1, fun f => ∃ x, P x ∧ (r x).2 f)

/-- A row on the value of `o`, passing when `o` is `none`. -/
def optRow {α : Type} (o : Option α) (r : α → Row) : Row := ifRow (o = some ·) r

/-- Passes when the keys are distinct; a refusal reports the first item whose key repeats an
earlier item's. -/
def dupRow {α β : Type} (xs : List α) (k : α → β) (report : α → Found) : Row :=
  ((xs.map k).Nodup, fun f =>
    ∃ pre o post, xs = pre ++ o :: post ∧ (pre.map k).Nodup ∧ k o ∈ pre.map k ∧ f = report o)

/-- A row that always passes. -/
def passRow : Row := (True, fun _ => False)

/-- P0. -/
def p0Rows (F : Facts) : List Row :=
  (F.algebraFile = some algebraText.toUTF8, fun f =>
      F.algebraFile = none ∧ f = (algebraSubject, .unobserved "algebra file") ∨
        F.algebraFile ≠ none ∧ f = (algebraSubject, .algebraDiffers)) ::
    algebraConsts.map fun c =>
      row (∃ d ∈ F.decls, d.name = c ∧ d.module = algebraModule)
        (algebraSubject, .algebraUndeclared c)

/-- P1's form clause: R3's entry module for the area `lib`. -/
def ModuleForm (lib : String) (e : ProfileEntry) : Prop :=
  ∃ rest,
    FvdepCore.Package.Grammar.strComps e.module = some (lib :: "Registry" :: "Profiles" :: rest) ∧
      3 ≤ rest.length ∧
      (∀ c ∈ rest.dropLast, FvdepAudit.Package.Grammar.Spec.UpperCompText c.toList) ∧
      (∃ c v, rest.getLast? = some c ∧ c.toList = vPart v) ∧
      (".".intercalate (lib :: "Registry" :: "Profiles" :: rest)).utf8ByteSize ≤ 1024 ∧
      (FvdepAudit.Package.Grammar.Spec.PackageIdText e.id →
        ∃ c,
          rest.head? = some c ∧
            c.toList =
              FvdepCore.Package.Grammar.capitalized (FvdepCore.Package.Grammar.ecoOf e.id)) ∧
      ∀ v, EntryVersion.parse e.version = some v → ∃ c, rest.getLast? = some c ∧ c.toList = vPart v

/-- P1 + P2 + P3 of the entry at position `j` of `all`. -/
def p13Rows (F : Facts) (all : List ProfileEntry) (pre : Bool) (j : Nat) (e : ProfileEntry) :
    List Row :=
  let s := subject e.id e.version
  let earlier := all.take j
  [row (ModuleForm (areaLib pre) e) (s, .profileModule e.module (areaLib pre)),
    row (∀ x ∈ earlier, x.module ≠ e.module) (s, .listedTwice),
    firstRow earlier fun x =>
      row (pOf x.module = pOf e.module ↔ x.id = e.id) (s, .holdsEntry x.module x.id),
    row (modulePath e.module ∈ F.profileFiles) (s, .unobserved "entry file"),
    row (FvdepAudit.Package.Grammar.Spec.PackageIdText e.id) (s, .idNotCanonical),
    row (EntryVersion.parse e.version ≠ none) (s, .versionNotCanonical),
    row (∀ x ∈ earlier, ¬(x.id = e.id ∧ x.version = e.version)) (s, .listedTwice)]

/-- Entry-version order on texts. -/
def VerLt (a b : String) : Prop :=
  ∃ x y, EntryVersion.parse a = some x ∧ EntryVersion.parse b = some y ∧ x.cmp y = .lt

/-- No entry of `x`'s id in `es` has a greater version. -/
def LatestIn (es : List ProfileEntry) (x : ProfileEntry) : Prop :=
  ∀ y ∈ es, y.id = x.id → ¬VerLt x.version y.version

/-- P4: `e` is the current preview (a preview listing ≥ 1 operation, the latest preview version of
its id) + `p` the current published entry of its id (the first with the latest published
version). -/
def CurrentPair (l : Lists) (pre : Bool) (e p : ProfileEntry) : Prop :=
  pre = true ∧
    e.operations ≠ [] ∧
    LatestIn l.previews e ∧
    ∃ before after,
      l.profiles = before ++ p :: after ∧
        p.id = e.id ∧ LatestIn l.profiles p ∧ ∀ y ∈ before, ¬(y.id = e.id ∧ LatestIn l.profiles y)

/-- P4 (subject = the current preview). -/
def p4Rows (l : Lists) (pre : Bool) (e : ProfileEntry) : List Row :=
  let s := subject e.id e.version
  let inv (x : ProfileEntry) := x.operations.map (·.name) ++ x.uncovered
  [ifRow (CurrentPair l pre e) fun p =>
      firstRow e.operations fun o =>
        row (∀ q ∈ p.operations, q.name ≠ o.name) (s, .bothAreas o.name),
    ifRow (CurrentPair l pre e) fun p =>
      row (∀ n, n ∈ inv p ↔ n ∈ inv e) (s, .inventoryDiffers (subject p.id p.version)),
    ifRow (CurrentPair l pre e) fun p =>
      row (p.artifact = e.artifact ∧ p.runtime = e.runtime ∧ p.options = e.options)
        (s, .identityDiffers (subject p.id p.version))]

/-- P5. -/
def p5Rows (l : Lists) (pre : Bool) (e : ProfileEntry) : List Row :=
  let s := subject e.id e.version
  let n := e.operations.length
  [row (pre = true ∨ 1 ≤ n ∧ n ≤ 64) (s, .publishedOps), row (pre = true → n ≤ 64) (s, .previewOps),
    row (pre = true → n = 0 → ∃ x ∈ l.previews, x.id = e.id ∧ VerLt x.version e.version)
      (s, .emptyPreview),
    firstRow e.operations fun o =>
      row (FvdepAudit.Package.Grammar.Spec.OpNameText o.name) (s, .opName o.name),
    dupRow (e.operations.map (·.name)) id fun op => (s, .opTwice op),
    firstRow e.operations fun o =>
      row (contractOf? l o.contract ≠ none) (s, .contractNotListed o.name o.contract),
    firstRow e.operations fun o => row (o.deviations.length ≤ 31) (s, .devCount o.name),
    firstRow e.operations fun o =>
      firstRow o.deviations fun d =>
        row (FvdepAudit.Package.Grammar.Spec.DevNameText d.name) (s, .devName o.name d.name),
    firstRow e.operations fun o =>
      dupRow (o.deviations.map (·.name)) id fun d => (s, .devTwice o.name d),
    row (e.uncovered.length ≤ 1024) (s, .uncoveredCount),
    firstRow e.uncovered fun u => row (FvdepAudit.Doc.Spec.TextFits 256 u) (s, .uncoveredName u),
    dupRow e.uncovered id fun u => (s, .uncoveredTwice u),
    firstRow e.uncovered fun u => row (∀ o ∈ e.operations, o.name ≠ u) (s, .uncoveredOp u)]

/-- P6's plain name (U7 B4): ≥ 1 string components, each T3's, ≤ 1,024 bytes spelled. -/
def PlainName (n : Name) : Prop :=
  ∃ cs,
    FvdepCore.Package.Grammar.strComps n = some cs ∧
      cs ≠ [] ∧
      (∀ c ∈ cs, FvdepAudit.Package.Grammar.Spec.CompText c.toList) ∧
      (".".intercalate cs).utf8ByteSize ≤ 1024

/-- P6 + P9: the two libraries a profile entry's walk crosses (U10 P9), written apart. -/
def profileLibsS : List Name := [`Fvdep, `FvdepPreview]

/-- C3 V3's flags in C9's order, written apart (P6's flag rows, flag-major). -/
def flagsS : List Flag := [.partial, .unsafe, .implementedBy, .extern, .opaque, .noncomputable]

/-- P6 (entry `e`'s closure over both libraries). -/
def p6Rows (F : Facts) (l : Lists) (e : ProfileEntry) : List Row :=
  let s := subject e.id e.version
  let cs := entryConsts e
  [firstRow cs (fun c => row (PlainName c.2.1) (s, .notPlain c.1 c.2.1)),
      firstRow cs
        (fun c =>
          row
            (∃ d,
              libDeclIn? F profileLibsS c.2.1 = some d ∧
                d.kind = .defn ∧ ImportReachIn F profileLibsS e.module d.module)
            (s, .notInClosure c.1 c.2.1)),
      firstRow cs
        (fun c =>
          row (∀ d, libDeclIn? F profileLibsS c.2.1 = some d → d.levelParams = [])
            (s, .hasLevels c.1 c.2.1)),
      firstRow cs
        (fun c =>
          row (∀ d, libDeclIn? F profileLibsS c.2.1 = some d → Closed d.type 0)
            (s, .typeNotClosed c.1 c.2.1)),
      firstRow cs
        (fun c =>
          row
            (c.2.2 = true →
              ∀ d, libDeclIn? F profileLibsS c.2.1 = some d → erase d.type = .sort .zero)
            (s, .claimNotProp c.1 c.2.1)),
      dupRow (cs.filter (·.2.2)) (·.2.1) fun c => (s, .claimTwice c.1 c.2.1)] ++
    e.operations.flatMap
      (fun o =>
        flagsS.map fun fl =>
          leastRow
            (fun c =>
              (ConstReachIn F profileLibsS (codeConsts o) c ∧ libDeclIn? F profileLibsS c ≠ none) ∧
                ∃ d, libDeclIn? F profileLibsS c = some d ∧ HasFlag F d fl)
            fun c => (s, .opFlagged o.name c fl)) ++
    [firstRow e.operations fun o =>
        optRow (contractOf? l o.contract) fun x =>
          optRow (libDecl? F x.spec) fun d =>
            row (ImportReachIn F profileLibsS e.module d.module)
              (s, .specNotImported o.name x.spec e.module)]

/-- P7. -/
def p7Rows (F : Facts) (l : Lists) (e : ProfileEntry) : List Row :=
  let s := subject e.id e.version
  [firstRow e.operations
      (fun o =>
        optRow (specType? F l o) fun p => row (specArity p.2 = true) (s, .specArity o.name p.1)),
    firstRow e.operations
      (fun o =>
        optRow (specType? F l o) fun p =>
          optRow (modelType? F o) fun mt =>
            row (specArity p.2 = true → (arrows mt).1.length = (arrows p.2).1.length)
              (s, .modelArity o.name o.model (arrows mt).1.length (arrows p.2).1.length)),
    firstRow e.operations
      (fun o =>
        optRow (shape? F l o) fun sh =>
          firstRow (roles sh o) fun r =>
            row (∀ d, libDeclIn? F profileLibsS r.1 = some d → erase d.type = erase r.2.2)
              (s, .roleType o.name r.1 r.2.1)),
    firstRow e.operations fun o =>
      optRow (modelType? F o) fun mt =>
        row (FvdepCore.Protocol.sigOf mt ≠ none) (s, .notServable o.model)]

/-- P8: every operation's exact claim, then every deviation's witness claim. -/
def p8Rows (F : Facts) (l : Lists) (e : ProfileEntry) : List Row :=
  let s := subject e.id e.version
  [firstRow e.operations
      (fun o =>
        optRow (built? F l o) fun b =>
          row (∃ v, claimValue? F o.claim = some v ∧ erase v = erase b.1) (s, .notExact o.claim)),
    firstRow e.operations fun o =>
      optRow (built? F l o) fun b =>
        firstRow (o.deviations.zip b.2) fun p =>
          row (∃ v, claimValue? F p.1.claim = some v ∧ erase v = erase p.2)
            (s, .notWitness p.1.claim p.1.name)]

/-- P9: what a profile entry `M`'s closure may hold. -/
def ProfileHoldsOk (pre : Bool) (M m : Name) : Prop :=
  m = M ∨
    m = `Fvdep.Registry.ProfileTypes.V1 ∨
    versionedName m = true ∧ (m.getRoot = `Fvdep ∨ pre = true ∧ m.getRoot = `FvdepPreview)

/-- P9: an import inside Init, Std + the two libraries. -/
def ProfileImportOk (i : Name) : Prop :=
  i.getRoot = `Init ∨ i.getRoot = `Std ∨ i.getRoot = `Fvdep ∨ i.getRoot = `FvdepPreview

/-- P9 (V7's texts + C4's file check over the walk through both libraries). -/
def p9Rows (F : Facts) (pre : Bool) (e : ProfileEntry) : List Row :=
  let s := subject e.id e.version
  let cl (m : Name) := ImportReachIn F profileLibsS e.module m
  [leastRow (fun m => cl m ∧ ¬ProfileHoldsOk pre e.module m) fun m => (s, .closureHolds m),
    leastRow (fun i => ∃ m x, cl m ∧ modFacts? F m = some x ∧ i ∈ x.imports ∧ ¬ProfileImportOk i)
      fun i => (s, .closureImports i),
    leastRow (fun m => cl m ∧ ∀ x, modFacts? F m = some x → x.file = none) fun m =>
      (s, .notRegularFile m (modulePath m))]

/-- P10. -/
def p10Rows (e : ProfileEntry) : List Row :=
  let s := subject e.id e.version
  [row (FvdepAudit.Package.Grammar.Spec.ArtifactText e.artifact) (s, .badArtifact),
    row (FvdepAudit.Package.Grammar.Spec.RuntimeText e.runtime) (s, .badRuntime),
    row (e.options.length ≤ 32) (s, .optionCount),
    firstRow e.options
      (fun o =>
        row
          (FvdepAudit.Package.Grammar.Spec.OptionText o ∧
            ∀ c ∈ o.toList, ¬FvdepAudit.Doc.Spec.Control c)
          (s, .badOption o)),
    dupRow e.options FvdepAudit.Package.Grammar.Spec.optKey fun o =>
      (s, .optionKey (String.ofList (FvdepAudit.Package.Grammar.Spec.optKey o))),
    row (FvdepAudit.Doc.Spec.Ascends e.options) (s, .optionOrder),
    row (e.notes.length ≤ 16) (s, .noteCount),
    firstRow (textFields e) fun t => row (FvdepAudit.Doc.Spec.TextFits 1024 t.2) (s, .badText t.1)]

/-- A profile entry's rows (area `pre`, position `j` in the published list, then the preview list):
P1 → … → P10. -/
def profileRows (F : Facts) (l : Lists) (pre : Bool) (j : Nat) (e : ProfileEntry) : List Row :=
  p13Rows F (l.profiles ++ l.previews) pre j e ++ p4Rows l pre e ++ p5Rows l pre e ++
    p6Rows F l e ++
    p7Rows F l e ++
    p8Rows F l e ++
    p9Rows F pre e ++
    p10Rows e

/-- P1's unlisted profile entry files (path byte order; subject = the path). -/
def unlistedRows (F : Facts) (l : Lists) : List Row :=
  (sortPaths F.profileFiles).map fun p =>
    match profilePath p with
    | some (some pre) =>
      row (∃ x ∈ l.profiles ++ l.previews, modulePath x.module = p)
        (p, .unlistedProfile p (areaList pre))
    | some none => row False (p, .notProfileEntry p)
    | none => passRow

/-- C9's order: the entries' observed files; each entry's rows (`modules` order); the unlisted
entry files (path byte order); `notices`; `removed`; U10 P0 (a profile listed); each published
profile's rows, then each preview's (registry order); the unlisted profile entry files (path byte
order). -/
def specChecks (F : Facts) (l : Lists) : List Row :=
  l.entries.map (observedRow F) ++ (l.entries.zipIdx.flatMap fun p => entryRows F l p.2 p.1) ++
    (sortPaths F.entryFiles).map
      (fun p => row (∃ e ∈ l.entries, modulePath e.module = p) (spelled p, .unlisted p)) ++
    l.notices.flatMap (noticeRows l) ++
    (l.removed.zipIdx.flatMap fun p => removedRows l p.2 p.1) ++
    (if l.profiles = [] ∧ l.previews = [] then [] else p0Rows F) ++
    (l.profiles.zipIdx.flatMap fun p => profileRows F l false p.2 p.1) ++
    (l.previews.zipIdx.flatMap fun p => profileRows F l true (l.profiles.length + p.2) p.1) ++
    unlistedRows F l

/-- C3: every rule holds. -/
def RegistryValid (F : Facts) (l : Lists) : Prop := ∀ r ∈ specChecks F l, r.1

/-- C9: `f` = what the first failing row reports. -/
def FirstFail (rs : List Row) (f : Found) : Prop :=
  ∃ pre r post, rs = pre ++ r :: post ∧ (∀ x ∈ pre, x.1) ∧ ¬r.1 ∧ r.2 f

end FvdepAudit.Index.Rules.Spec

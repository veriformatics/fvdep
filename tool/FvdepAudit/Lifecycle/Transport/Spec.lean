import FvdepAudit.Lifecycle.Classify.Spec
import FvdepAudit.Package.Grammar.Spec
import FvdepCore.Lifecycle.Transport

/-! T2's path written apart (contract `docs/contracts/U11-updates.md` T2): the compat forest's
edges (a version's first row names an older listed version, any status), a walk in the undirected
forest (`up` leaves a version for its parent, `down` a parent for its child) + the versions it
visits, a simple path (no version twice) between two listed versions. -/

namespace FvdepAudit.Lifecycle.Transport.Spec

open FvdepCore.Ids
open FvdepCore.Lifecycle (Node Step)
open FvdepAudit.Lifecycle.Classify.Spec (FirstRow)

/-- T2's forest edge `w → c`: `w`'s first row names `c` as its compat version (any status), `c`
lies below `w` (U2's numeric order), `c` is a listed version. -/
def EdgeS (ns : List Node) (w c : EntryVersion) : Prop :=
  (∃ x s, FirstRow ns w x ∧ x.parent = some (c, s)) ∧ c.le w ∧ c ≠ w ∧ ∃ y ∈ ns, y.version = c

/-- A walk in the undirected forest from `x` to `y` along `ss`, visiting `vs` in order (both ends
included): `up w` leaves `w` for its parent, `down w` leaves `w`'s parent for `w`. -/
inductive WalkS (ns : List Node) :
    EntryVersion → List Step → List EntryVersion → EntryVersion → Prop where
  | nil (x : EntryVersion) : WalkS ns x [] [x] x
  |
  up {w c y : EntryVersion} {ss : List Step} {vs : List EntryVersion} :
    EdgeS ns w c → WalkS ns c ss vs y → WalkS ns w (⟨.up, w⟩ :: ss) (w :: vs) y
  |
  down {w c y : EntryVersion} {ss : List Step} {vs : List EntryVersion} :
    EdgeS ns w c → WalkS ns w ss vs y → WalkS ns c (⟨.down, w⟩ :: ss) (c :: vs) y

/-- T2 (`pathExact`): `ss` = a simple path from `u` to `v` in the compat forest — both listed, a
walk visiting no version twice. -/
def PathS (ns : List Node) (u v : EntryVersion) (ss : List Step) : Prop :=
  (∃ x ∈ ns, x.version = u) ∧ (∃ x ∈ ns, x.version = v) ∧ ∃ vs, WalkS ns u ss vs v ∧ vs.Nodup

/-! ## T3 the descriptor, T4 the proof inputs, T5 the generated text (written apart) -/

open FvdepCore.Lifecycle (Descriptor Transport Feed)
open FvdepAudit.Package.Grammar.Spec (PlainNameText)

/-- T2's nodes of an id in a feed — its operation rows in feed order, each version + compat edge. -/
def nodesS (f : Feed) (m : ModuleId) : List Node :=
  (f.operations.filter fun o => o.id = m).map fun o =>
    ⟨o.version, o.compat.map fun c => (c.version, c.status)⟩

/-- T3: `out` = `ms` in name-byte order (a permutation of `ms`, ascending). -/
def SortedS (ms out : List String) : Prop := out.Perm ms ∧ out.Pairwise (· ≤ ·)

/-- T3: the feed agrees with `index.json` — the same toolchain, the same operations in order, each
compared by id, version, compat version + status. -/
def CoherentS (f : Feed) (i : FvdepCore.Index.IndexFile) : Prop :=
  f.toolchain = i.toolchain ∧
    f.operations.map (fun o => (o.id, o.version, o.compat.map fun c => (c.version, c.status))) =
      i.operations.map fun o => (o.id, o.version, o.compat.map fun c => (c.version, c.status))

/-- T3: `t` = the locator of `w`'s compat theorem — `w`'s first operation row of `m` in the
feed. -/
def LocatorS (f : Feed) (m : ModuleId) (w : EntryVersion) (t : String) : Prop :=
  ∃ pre o post,
    f.operations = pre ++ o :: post ∧
      (∀ y ∈ pre, ¬(y.id = m ∧ y.version = w)) ∧
      o.id = m ∧ o.version = w ∧ ∃ c, o.compat = some c ∧ c.locator = some t

/-- T3 (`descriptorExact`): a descriptor the feed + the manifest entry support — coherent with
`index.json`, its steps = the simple path from `u` to the entry's version, each step's locator,
every manifest name (impl, proof, proof modules) plain, the id, `from` = `u`, `to` = the entry's
version, the proof modules in name-byte order. -/
def DescOkS (i : FvdepCore.Index.IndexFile) (e : FvdepCore.Manifest.Entry) (u : EntryVersion)
    (f : Feed) (d : Descriptor) : Prop :=
  CoherentS f i ∧
    PathS (nodesS f e.decl.module) u e.decl.version (d.steps.map (·.1)) ∧
    (∀ x ∈ d.steps, LocatorS f e.decl.module x.1.version x.2) ∧
    (∀ n ∈ e.decl.impl.toList ++ e.decl.proof.toList ++ e.proofModules, PlainNameText n) ∧
    d.id = e.decl.module ∧
    d.src = u ∧ d.dst = e.decl.version ∧ SortedS e.proofModules d.proofModules

/-- T3: the descriptor's value — `from`, `id`, `proof_modules`, `recipe` `fvdep/transport/1`,
`steps` (each `direction`, `theorem`, `version`), `to` (keys ascending). -/
def descLayoutS (d : Descriptor) : FvdepCore.Json.Value :=
  .obj
    [("from", .str (toString d.src)), ("id", .str (toString d.id)),
      ("proof_modules", .arr (d.proofModules.map .str)), ("recipe", .str "fvdep/transport/1"),
      ("steps",
        .arr
          (d.steps.map fun x =>
            .obj
              [("direction", .str (if x.1.dir = .up then "up" else "down")), ("theorem", .str x.2),
                ("version", .str (toString x.1.version))])),
      ("to", .str (toString d.dst))]

/-- T4: a module named under `FvdepProofs` (its first `.`-component). -/
abbrev ProofsLedS (m : String) : Prop := (m.splitOn ".").head? = some "FvdepProofs"

/-- T4: K2's discovery `srcs` over `roots` complete — each root + each `FvdepProofs` import of a
discovered `FvdepProofs` module is a discovered module (`SelOkS`'s first conjunct). -/
def CompleteS (roots : List String) (srcs : List FvdepCore.Oracle.Src) : Prop :=
  ∀ x,
    (x ∈ roots ∨ ∃ s ∈ srcs, ProofsLedS s.module ∧ x ∈ s.imports ∧ ProofsLedS x) →
      ∃ s ∈ srcs, s.module = x

/-- T4 (`proofInputsExact`): the selection K2's discovery `srcs` over `roots` yields — complete
(each root + each `FvdepProofs` import of a discovered `FvdepProofs` module is a discovered
module), within S1's caps (each such source ≤ 1 MiB, their total ≤ 16 MiB), = those sources in
discovery order as (module, bytes). -/
def SelOkS (roots : List String) (srcs : List FvdepCore.Oracle.Src)
    (sel : List (String × ByteArray)) : Prop :=
  (∀ x,
      (x ∈ roots ∨ ∃ s ∈ srcs, ProofsLedS s.module ∧ x ∈ s.imports ∧ ProofsLedS x) →
        ∃ s ∈ srcs, s.module = x) ∧
    (∀ s ∈ srcs, ProofsLedS s.module → s.bytes.size ≤ 1048576) ∧
    ((srcs.filter fun s => decide (ProofsLedS s.module)).map fun s => s.bytes.size).sum ≤ 16777216 ∧
    sel = (srcs.filter fun s => decide (ProofsLedS s.module)).map fun s => (s.module, s.bytes)

/-- T5: a name explicit + root-qualified. -/
def rootedS (n : String) : String := "@_root_." ++ n

/-- T5: `<E>` — `[]` = `rfl`; one step = its term (`@T` up, `Eq.symm @T` down); more = `Eq.trans`
of the first (a `down` one parenthesized) and the rest's `<E>` in parentheses. -/
def chainS : List (Step × String) → String
  | [] => "rfl"
  | [(⟨.up, _⟩, t)] => rootedS t
  | [(⟨.down, _⟩, t)] => "Eq.symm " ++ rootedS t
  | (⟨.up, _⟩, t) :: rest => "Eq.trans " ++ rootedS t ++ " (" ++ chainS rest ++ ")"
  | (⟨.down, _⟩, t) :: rest =>
    "Eq.trans " ++ ("(" ++ ("Eq.symm " ++ rootedS t) ++ ")") ++ " (" ++ chainS rest ++ ")"

/-- T5's registry module of the step version `v` of `m` (U2 I3's module form, its helpers shared:
`Seg.camel`, `camelAll`, `vPart`): `FvdepProofs.Registry.<Dep>.<Op>.V<x>_<y>_<z>`. -/
def regNameS (m : ModuleId) (v : EntryVersion) : String :=
  ".".intercalate
    ["FvdepProofs", "Registry", String.ofList m.dep.camel,
      String.ofList (camelAll (m.op₀ :: m.ops)), String.ofList (vPart v)]

/-- T5's registry modules: each step's `FvdepProofs.Registry.<Dep>.<Op>.V<w>`, path order, the first
occurrence of each. -/
def regsS (d : Descriptor) : List String :=
  (d.steps.map fun x => regNameS d.id x.1.version).eraseDups

/-- T5 (`transportSourceExact`): `FvdepTransport.lean` — one `import` line per proof module (the
descriptor's order) then per registry module, a blank line, `theorem FvdepTransport.proof : <T> :=`,
then the term on its own line indented two spaces: fn — `<T>` = `@Eq (type_of% @S) @I @S`, term
`Eq.trans @P (<E>)`; abi (shape `A`) — `<T>` = `@Eq (type_of% (@A @S)) @I (@A @S)`, term
`Eq.trans @P (congrArg @A (<E>))`. -/
def sourceS (d : Descriptor) (impl proof spec : String) (abi : Option String) : String :=
  match abi with
  | none =>
    String.join ((d.proofModules ++ regsS d).map fun m => "import " ++ m ++ "\n") ++
      "\ntheorem FvdepTransport.proof : @Eq (type_of% " ++
      rootedS spec ++
      ") " ++
      rootedS impl ++
      " " ++
      rootedS spec ++
      " :=\n  Eq.trans " ++
      rootedS proof ++
      " (" ++
      chainS d.steps ++
      ")\n"
  | some a =>
    String.join ((d.proofModules ++ regsS d).map fun m => "import " ++ m ++ "\n") ++
      "\ntheorem FvdepTransport.proof : @Eq (type_of% " ++
      ("(" ++ rootedS a ++ " " ++ rootedS spec ++ ")") ++
      ") " ++
      rootedS impl ++
      " " ++
      ("(" ++ rootedS a ++ " " ++ rootedS spec ++ ")") ++
      " :=\n  Eq.trans " ++
      rootedS proof ++
      " (" ++
      ("congrArg " ++ rootedS a ++ " (" ++ chainS d.steps ++ ")") ++
      ")\n"

end FvdepAudit.Lifecycle.Transport.Spec

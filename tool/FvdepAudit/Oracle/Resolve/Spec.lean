import FvdepCore.Oracle.Resolve

/-! Spec of the oracle's entry resolution (contract `docs/contracts/U5b-oracle.md` E1–E5; a profile
target: `docs/contracts/U10-profiles.md` C4), written from the contract apart from
`FvdepCore.Oracle.Resolve`: the target's row, the snapshot's coherence, the expanded size C2's
decoder may visit, the entry stage (export 1 → the spec constant) + the signature stage (export 2 →
the protocol signature); a profile entry's row, I1's coherence, E3's projection onto the row
(`EntrySame`) + the operations' partitions (`PartOk`). Shared with the shipped code: the
claimed C2 decoder + record extraction (`decode`, `moduleForm`, `entryOf`), C4's entry frame
(`entryFrame`), `sigOf`, `trimText`, the module naming (`entryModule`, `leanModule`), the discovery
→ facts reading (`nameOf`, `factsOf`: claim `factsOfExact` against `factsOfS`); U10: I1's closure
(`closureIn`) + its files (`closureFilesIn`: claims `closureFilesInExact` +
`closureFilesInDistinct`; the frame's tag spelled here), R4's profile form + extraction
(`profileForm`, `profileOf`), P6's names (`isPlainName`, `nameText`), I3's contract text
(`contractText`). -/

namespace FvdepAudit.Oracle.Resolve.Spec

open Lean FvdepCore FvdepCore.Ids FvdepCore.Index FvdepCore.Index.Registry FvdepCore.Index.Rules
open FvdepCore.Index.Assemble FvdepCore.Oracle

/-- K2's discovery read as C4's facts, written apart from `factsOf` (U5b E2, U8 C3): a dotted
module name = its `.`-separated parts as string components, in order. -/
def nameS (s : String) : Name := (s.splitOn ".").foldl (fun n c => Name.str n c) .anonymous

/-- K2's discovery read as C4's facts, written apart: one module per discovered source, in
discovery order — its name, its imports' names, its bytes as the module's file; no declaration,
entry file, ABI application type or spec comparison. -/
def factsOfS (srcs : List Src) : Facts :=
  { decls := []
    modules := srcs.map fun s => ⟨nameS s.module, s.imports.map nameS, some s.bytes⟩
    entryFiles := []
    abiType := []
    specDefeq := [] }

/-- E1: an operation of `index.json` with the target's id + version. -/
def Listed (i : IndexFile) (m : ModuleId) (v : EntryVersion) (o : Operation) : Prop :=
  o ∈ i.operations ∧ o.id = m ∧ o.version = v

/-- E2: every module of `M`'s closure (C4) among the discovered modules (a closure module without
its source = a refusal; `M` is in its own closure), `index.json`'s toolchain = the tree's
`lean-toolchain` trimmed, the row's digest = `h` of C4's entry frame of `M`'s closure over the
discovery. -/
def Coherent (h : ByteArray → String) (tc : String) (i : IndexFile) (o : Operation) (M : Name)
    (srcs : List Src) : Prop :=
  (∀ n ∈ closure (factsOf srcs) M, ∃ s ∈ srcs, nameOf s.module = n) ∧
    i.toolchain = trimText tc ∧ o.digest = h (entryFrame (factsOf srcs) M)

/-- E5: the nodes C2's decoder may visit with no read-through facts: metadata, a `let` (its body
under the value), a bound variable (its `let` value, at every use) + an application are 1 + their
parts; any other node is 1. -/
def size (e : Expr) (env : List Expr) : Nat :=
  match e with
  | .mdata _ b => 1 + size b env
  | .letE _ _ v b _ => 1 + size b (v :: env)
  | .bvar i =>
    match hv : env[i]? with
    | some v =>
      have := env_le hv
      1 + size v (env.drop (i + 1))
    | none => 1
  | .app f a => 1 + size f env + size a env
  | _ => 1
termination_by sizeOf e + envSize env
decreasing_by all_goals (simp; omega)

/-- E3: the first declaration of export 1 named `<M>.entry` (`M` = the target's entry module). -/
def EntryDecl (m : ModuleId) (v : EntryVersion) (ds : List Export.Decl) (d : Export.Decl) : Prop :=
  ds.find? (fun x => x.name == .str (entryModule m v) "entry") = some d

/-- E3 + E5: the entry stage yields `spec` exactly when `<M>.entry` is a definition with a value
whose expanded size is within the budget, C2 reads that value (`moduleForm`, no read-through
facts) as a record naming the target's id + version + `spec` = `S.<fn>` (`S` the target's spec
module, `fn` one plain component), + `S` lies in `M`'s closure `mods`. -/
def EntryOk (budget : Nat) (m : ModuleId) (v : EntryVersion) (mods : List Name)
    (ds : List Export.Decl) (spec : Name) : Prop :=
  ∃ d val payload,
    EntryDecl m v ds d ∧
      d.kind = .defn ∧
      d.value = some val ∧
      size val [] ≤ budget ∧
      decode ⟨[], [], [], [], [], [], none, .of _ _, .of _ _⟩ `Fvdep.Registry moduleForm val []
          [.str (entryModule m v) "entry"] =
        .ok payload ∧
      (entryOf (.entry (entryModule m v) payload)).id = toString m ∧
      (entryOf (.entry (entryModule m v) payload)).version = toString v ∧
      spec = (entryOf (.entry (entryModule m v) payload)).spec ∧
      (∃ fn, spec = .str (leanModule m v) fn ∧ FvdepCore.Manifest.isComponent fn.toList) ∧
      leanModule m v ∈ mods

/-- E5: the budget refusal — `<M>.entry` a definition with a value whose expanded size passes the
budget. -/
def EntryOver (budget : Nat) (m : ModuleId) (v : EntryVersion) (ds : List Export.Decl) : Prop :=
  ∃ d val, EntryDecl m v ds d ∧ d.kind = .defn ∧ d.value = some val ∧ budget < size val []

/-- U8 C5 + U4 V5a: the ABI stage yields `r` exactly when `<M>.entry` is a definition with a value
whose expanded size is within the budget, C2 reads that value (`moduleForm`, no read-through
facts) as a record whose `abi` field is absent (`r = none`) or a name `P.<x>` whose namespace
prefix `P` (fvdep's import reading, not the declaring module: contract C5) lies in `M`'s closure
`mods` (`r = some (P, P.<x>)`). -/
def AbiOk (budget : Nat) (m : ModuleId) (v : EntryVersion) (mods : List Name)
    (ds : List Export.Decl) (r : Option (Name × Name)) : Prop :=
  ∃ d val payload,
    EntryDecl m v ds d ∧
      d.kind = .defn ∧
      d.value = some val ∧
      size val [] ≤ budget ∧
      decode ⟨[], [], [], [], [], [], none, .of _ _, .of _ _⟩ `Fvdep.Registry moduleForm val []
          [.str (entryModule m v) "entry"] =
        .ok payload ∧
      ((entryOf (.entry (entryModule m v) payload)).abi = none ∧ r = none ∨
        ∃ P x,
          (entryOf (.entry (entryModule m v) payload)).abi = some (.str P x) ∧
            P ∈ mods ∧ r = some (P, .str P x))

/-- A spec constant's last component (`""` for none: E3 hands E4 `S.<fn>` alone). -/
def lastPart : Name → String
  | .str _ s => s
  | _ => ""

/-- E4: the signature stage yields `sig` exactly when the first declaration of export 2 named
`spec` is a definition whose type `sigOf` reads as `sig`'s arguments + result, `sig.op` = the
spec's last component. -/
def SigOk (spec : Name) (ds : List Export.Decl) (sig : Protocol.Sig) : Prop :=
  ∃ d,
    ds.find? (fun x => x.name == spec) = some d ∧
      d.kind = .defn ∧ Protocol.sigOf d.type = some (sig.args, sig.result) ∧ sig.op = lastPart spec

/-- E4: the type refusal — the spec a definition whose type `sigOf` refuses. -/
def SigRefused (spec : Name) (ds : List Export.Decl) : Prop :=
  ∃ d, ds.find? (fun x => x.name == spec) = some d ∧ d.kind = .defn ∧ Protocol.sigOf d.type = none

/-! ## U10 C4: a profile target -/

/-- U10 C4's E1: a profile row of `index.json` (either area) with the target's id + entry
version. -/
def ProfileListed (i : IndexFile) (p : String) (v : EntryVersion) (r : ProfileRow) : Prop :=
  r ∈ i.profiles.getD [] ∧ r.id = p ∧ r.version = v

/-- U10 C4's E2 (I1): every module of `M`'s closure over `Fvdep` + `FvdepPreview` among the
discovered modules, `index.json`'s toolchain = the tree's `lean-toolchain` trimmed, the row's digest
= `h` of I1's frame of that closure over the discovery, spelled here: H3's tag `fvdep/entry/1` over
the closure's files (`closureFilesIn`: its own claims `closureFilesInExact` +
`closureFilesInDistinct`) through both libraries. -/
def ProfileCoherent (h : ByteArray → String) (tc : String) (i : IndexFile) (r : ProfileRow)
    (M : Name) (srcs : List Src) : Prop :=
  (∀ n ∈ closureIn (factsOf srcs) [`Fvdep, `FvdepPreview] M, ∃ s ∈ srcs, nameOf s.module = n) ∧
    i.toolchain = trimText tc ∧
    r.digest =
      h
        (FvdepCore.Hash.frame "fvdep/entry/1"
          (Statuses.closureFilesIn (factsOf srcs) [`Fvdep, `FvdepPreview] M))

/-- Two lists of one length, related pairwise. -/
def Pairwise2 {α β : Type} (R : α → β → Prop) (as : List α) (bs : List β) : Prop :=
  as.length = bs.length ∧ ∀ p ∈ as.zip bs, R p.1 p.2

/-- A decoded name spelled as its row's text: plain components (P6), joined by `.` (I3). -/
def PlainAs (n : Name) (s : String) : Prop :=
  Package.Grammar.isPlainName n = true ∧ Package.Grammar.nameText n = s

/-- I3's represented fields of a deviation: its name, its text, its witness claim's name. -/
def DevSame (r : DevRow) (d : ProfileDev) : Prop :=
  d.name = r.name ∧ d.says = r.says ∧ PlainAs d.claim r.witness.claim

/-- I3's represented fields of an operation, its deviations in order. -/
def OpSame (r : OpRow) (o : ProfileOp) : Prop :=
  o.name = r.name ∧
    o.api = r.api ∧
    o.contract = contractText r.contract ∧
    PlainAs o.model r.model ∧
    o.modelSays = r.modelSays ∧
    PlainAs o.domain r.domain ∧
    o.domainSays = r.domainSays ∧
    PlainAs o.input r.input ∧
    PlainAs o.output r.output ∧
    o.adapterSays = r.adapterSays ∧
    PlainAs o.claim r.exact.claim ∧ Pairwise2 DevSame r.deviations o.deviations

/-- U10 C4's E3: a decoded entry's projection onto I3's row = the row — the entry module, the
identity texts, every operation's fields in order, `uncovered` (statuses + axioms aside; the area =
the row's own, the digest = E2's). -/
def EntrySame (r : ProfileRow) (e : ProfileEntry) : Prop :=
  Package.Grammar.nameText e.module = r.module ∧
    e.id = r.id ∧
    e.version = toString r.version ∧
    e.artifact = r.artifact ∧
    e.runtime = r.runtime ∧
    e.options = r.options ∧
    e.notes = r.notes ∧ Pairwise2 OpSame r.operations e.operations ∧ e.uncovered = r.uncovered

/-- U10 C4's E3 + E5: `<M>.entry` (its first declaration) a definition with a value whose expanded
size is within the budget, C2 reads that value (`profileForm`, no read-through facts: no registry
module's definition is read) as `payload`. -/
def ProfileDecoded (budget : Nat) (M : Name) (ds : List Export.Decl) (payload : Val) : Prop :=
  ∃ d val,
    ds.find? (fun x => x.name == .str M "entry") = some d ∧
      d.kind = .defn ∧
      d.value = some val ∧
      size val [] ≤ budget ∧
      decode ⟨[], [], [], [], [], [], none, .of _ _, .of _ _⟩ `Fvdep.Registry profileForm val []
          [.str M "entry"] =
        .ok payload

/-- U10 C4's E3: the stage yields `e` exactly when the entry decodes (`ProfileDecoded`) to the
record `e` whose projection = the row. -/
def ProfileEntryOk (budget : Nat) (r : ProfileRow) (M : Name) (ds : List Export.Decl)
    (e : ProfileEntry) : Prop :=
  ∃ payload, ProfileDecoded budget M ds payload ∧ e = profileOf (.entry M payload) ∧ EntrySame r e

/-- U10 C4's E5: the budget refusal — `<M>.entry` (its first declaration) a definition with a value
whose expanded size passes the budget. -/
def ProfileEntryOver (budget : Nat) (M : Name) (ds : List Export.Decl) : Prop :=
  ∃ d val,
    ds.find? (fun x => x.name == .str M "entry") = some d ∧
      d.kind = .defn ∧ d.value = some val ∧ budget < size val []

/-- U10 C4: an operation's partition from the models' export: the model's first declaration a
definition whose type `sigOf` reads as the signature's arguments + result, the signature named by
the operation, the step applying the model, its messages naming the operation. -/
def PartOk (ds : List Export.Decl) (o : ProfileOp) (p : Part) : Prop :=
  ∃ d,
    ds.find? (fun x => x.name == o.model) = some d ∧
      d.kind = .defn ∧
      Protocol.sigOf d.type = some (p.sig.args, p.sig.result) ∧
      p.sig.op = o.name ∧ p.fn = o.model ∧ p.stage = "evaluate " ++ o.name

/-- First occurrences, written apart from `modelRoots`: a name kept iff it is not among the names
already seen (`seen` + the kept ones before it), in order. -/
def firstOccS (seen : List Name) : List Name → List Name
  | [] => []
  | n :: ns => if n ∈ seen then firstOccS seen ns else n :: firstOccS (n :: seen) ns

/-- U10 C4: an operation's partition refused — its model absent from the models' export, not a
definition, or of a type `sigOf` cannot read — each naming the model. -/
def PartRefused (ds : List Export.Decl) (o : ProfileOp) (w : ProfileWhy) : Prop :=
  (ds.find? (fun x => x.name == o.model) = none ∧
      w = .why (.inconsistent s!"export 2 declares no {o.model}")) ∨
    (∃ d,
      ds.find? (fun x => x.name == o.model) = some d ∧
        d.kind ≠ .defn ∧ w = .why (.inconsistent s!"{o.model} is not a definition")) ∨
    ∃ d,
      ds.find? (fun x => x.name == o.model) = some d ∧
        d.kind = .defn ∧ Protocol.sigOf d.type = none ∧ w = .cannotServe o.model

/-- U10 C4: the partitions refused = the first operation (record order) whose partition is refused,
every earlier operation's partition built. -/
def PartsRefused (ds : List Export.Decl) (ops : List ProfileOp) (w : ProfileWhy) : Prop :=
  ∃ pre o post parts, ops = pre ++ o :: post ∧ Pairwise2 (PartOk ds) pre parts ∧ PartRefused ds o w

end FvdepAudit.Oracle.Resolve.Spec

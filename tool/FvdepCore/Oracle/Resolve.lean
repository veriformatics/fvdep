import FvdepCore.Export
import FvdepCore.Index.Assemble
import FvdepCore.Index.Doc
import FvdepCore.Manifest
import FvdepCore.Package.Target
import FvdepCore.Plan
import FvdepCore.Protocol.Sig

/-! The oracle's entry resolution (contract `docs/contracts/U5b-oracle.md` E1–E5), pure: the target
grammar, the target's `index.json` row, the snapshot's coherence over K's discovery, the entry
(export 1) → the spec constant, the spec (export 2) → its protocol signature. A refusal = its class;
the reason text = tested presentation. -/

namespace FvdepCore.Oracle

open Lean FvdepCore.Ids FvdepCore.Index FvdepCore.Index.Registry FvdepCore.Index.Rules
open FvdepCore.Index.Assemble

/-! ## E1 targets + rows -/

/-- `oracle`'s target: an operation `<id>@<x.y.z>`, or a profile entry `<profile>@<x.y.z>` (U10 C1:
the entry version required). -/
inductive Target where
  | op (id : ModuleId) (version : EntryVersion)
  | profile (id : String) (version : EntryVersion)
  deriving DecidableEq, Repr

/-- E1's grammar (U10 C1 + C4): an operation reference with its version, else a profile reference
(`ProfileRef`) with its entry version. -/
def Target.parse (s : String) : Option Target :=
  match ModuleRef.parse s with
  | some ⟨m, some v⟩ => some (.op m v)
  | some ⟨_, none⟩ => none
  | none =>
    match Package.ProfileRef.parse s with
    | some ⟨p, some v⟩ => some (.profile p v)
    | _ => none

def Target.text : Target → String
  | .op m v => toString (ModuleRef.mk m (some v))
  | .profile p v => toString (Package.ProfileRef.mk p (some v))

/-- E1: the target's row among `index.json`'s operations (a removed record is none; a notice
removes none). -/
def rowOf (i : IndexFile) (m : ModuleId) (v : EntryVersion) : Option Operation :=
  i.operations.find? fun o => o.id == m && o.version == v

/-- U10 C4: the target's profile row (either area; schema 1 lists none). -/
def profileRowOf (i : IndexFile) (p : String) (v : EntryVersion) : Option ProfileRow :=
  (i.profiles.getD []).find? fun r => r.id == p && r.version == v

/-! ## E2 coherence over K's discovery -/

/-- A dotted module name as a `Name` (K reads plain module names alone). -/
def nameOf (s : String) : Name := (s.splitOn ".").foldl Name.str .anonymous

/-- K2's discovery as C4's facts: each module with its imports + its source file; no declaration. -/
def factsOf (srcs : List Src) : Facts :=
  { decls := []
    modules :=
      srcs.map fun s =>
        { name := nameOf s.module
          imports := s.imports.map nameOf
          file := some s.bytes }
    entryFiles := []
    abiType := []
    specDefeq := [] }

/-- E2 over the closure of `M` in `libs` (U5b E2; U10 C4): every module of that closure among K's
discovered modules (a closure module without its source = a refusal), `index.json`'s toolchain =
the tree's `lean-toolchain` trimmed, the row's `digest` = `h` of `frame` over the discovery (another
discovery root never enters it). `none` = coherent; else the first failure's reason (`what` names
the entry). -/
def coherenceIn (h : ByteArray → String) (treeToolchain : String) (i : IndexFile) (libs : List Name)
    (frame : Facts → Name → ByteArray) (what digest : String) (M : Name) (srcs : List Src) :
    Option String :=
  match
    (closureIn (factsOf srcs) libs M).find? fun n => !srcs.any fun s => nameOf s.module == n with
  | some n => some s!"{n}, in the closure of the entry module {M}, has no source"
  | none =>
    if i.toolchain != trimText treeToolchain then
      some s!"index.json names {i.toolchain}, lean-toolchain names {trimText treeToolchain}"
    else
      let d := h (frame (factsOf srcs) M)
      if d != digest then some s!"the entry {what} hashes to {d}, index.json lists {digest}"
      else none

/-- E2: the snapshot's coherence for the target's row `o` with entry module `M` (C4: `M` + the
`Fvdep` modules its header graph reaches, hashed by C4's entry frame). -/
def coherence (h : ByteArray → String) (treeToolchain : String) (i : IndexFile) (o : Operation)
    (M : Name) (srcs : List Src) : Option String :=
  coherenceIn h treeToolchain i [`Fvdep] entryFrame s!"{o.id}@{o.version}" o.digest M srcs

/-- U10 C4's E2: the snapshot's coherence for the profile row `r` with entry module `M` (I1: `M` +
the `Fvdep` + `FvdepPreview` modules its header graph reaches, hashed by I1's frame). -/
def profileCoherence (h : ByteArray → String) (treeToolchain : String) (i : IndexFile)
    (r : ProfileRow) (M : Name) (srcs : List Src) : Option String :=
  coherenceIn h treeToolchain i profileLibs profileFrame s!"{r.id}@{r.version}" r.digest M srcs

/-! ## E3–E5 the entry + the spec -/

/-- E3–E5's refusals beyond E1 + E2. -/
inductive Why where
  /-- The snapshot contradicts itself (E3, E4's shape). -/
  | inconsistent (reason : String)
  /-- E5: the entry value's expanded size passes the budget. -/
  | budget
  /-- E4: `sigOf` refuses the spec's type. -/
  | cannotCarry
  deriving DecidableEq, Repr

/-- E5: `k` less the nodes C2's decoder may visit in `e` under the `let` values `env` (the
zeta-expanded tree: a `let` value counted at each use, metadata + applications included), `none`
once that count passes `k` — at most `k + 1` steps, whatever the export shares. -/
def within (k : Nat) (e : Expr) (env : List Expr) : Option Nat :=
  match k with
  | 0 => none
  | k + 1 =>
    match e with
    | .mdata _ b => within k b env
    | .letE _ _ v b _ => within k b (v :: env)
    | .bvar i =>
      match hv : env[i]? with
      | some v =>
        have := env_le hv
        within k v (env.drop (i + 1))
      | none => some k
    | .app f a =>
      match within k f env with
      | some k' => within k' a env
      | none => none
    | _ => some k
termination_by sizeOf e + envSize env
decreasing_by all_goals (simp; omega)

/-- C2's reading of an entry value with no read-through constant (a constant to unfold =
refused). -/
def noFacts : Facts where
  decls := []
  modules := []
  entryFiles := []
  abiType := []
  specDefeq := []
  profileFiles := []
  algebraFile := none

/-- E3 + E5: export 1's declarations → the spec constant `S.<fn>`: `M.entry` a definition with a
value, its expanded size within `budget`, decoded by C2 (`moduleForm`, no read-through facts) to a
record naming the target's id + version + a spec `S.<fn>` (`fn` one plain component) whose module
`S` lies in `M`'s closure `mods`. -/
def entrySpec (budget : Nat) (m : ModuleId) (v : EntryVersion) (mods : List Name)
    (ds : List Export.Decl) : Except Why Name :=
  let M := entryModule m v
  let S := leanModule m v
  let c := Name.str M "entry"
  match ds.find? (·.name == c) with
  | none => .error (.inconsistent s!"export 1 declares no {c}")
  | some d =>
    match d.kind, d.value with
    | .defn, some val =>
      match within budget val [] with
      | none => .error .budget
      | some _ =>
        match decode noFacts rootModule moduleForm val [] [c] with
        | .error n => .error (.inconsistent s!"{c} uses a form fvdep cannot read: {n}")
        | .ok payload =>
          let e := entryOf (.entry M payload)
          if e.id != toString m then .error (.inconsistent s!"{c} names the id {e.id}")
          else
            if e.version != toString v then
              .error (.inconsistent s!"{c} names the version {e.version}")
            else
              match e.spec with
              | .str p fn =>
                if p == S && FvdepCore.Manifest.isComponent fn.toList then
                  if mods.contains S then .ok e.spec
                  else .error (.inconsistent s!"{M} does not import {S}")
                else .error (.inconsistent s!"{c} names the spec {e.spec}, not {S}.<fn>")
              | n => .error (.inconsistent s!"{c} names the spec {n}, not {S}.<fn>")
    | _, _ => .error (.inconsistent s!"{c} is not a definition")

/-- U8 C5 + U4 V5a: export 1's declarations → the entry record's ABI shape (`none` = none): the
same read as `entrySpec` (`M.entry` a definition with a value within `budget`, decoded by C2), its
`abi` a name `P.<shape>` whose namespace prefix `P` (fvdep's import reading, not the declaring
module: contract C5) lies in `M`'s closure `mods` → (`P`, the shape). -/
def entryAbi (budget : Nat) (m : ModuleId) (v : EntryVersion) (mods : List Name)
    (ds : List Export.Decl) : Except Why (Option (Name × Name)) :=
  let M := entryModule m v
  let c := Name.str M "entry"
  match ds.find? (·.name == c) with
  | none => .error (.inconsistent s!"export 1 declares no {c}")
  | some d =>
    match d.kind, d.value with
    | .defn, some val =>
      match within budget val [] with
      | none => .error .budget
      | some _ =>
        match decode noFacts rootModule moduleForm val [] [c] with
        | .error n => .error (.inconsistent s!"{c} uses a form fvdep cannot read: {n}")
        | .ok payload =>
          match (entryOf (.entry M payload)).abi with
          | none => .ok none
          | some a =>
            match a with
            | .str P _ =>
              if mods.contains P then .ok (some (P, a))
              else .error (.inconsistent s!"{M} does not import {P}")
            | n => .error (.inconsistent s!"{c} names the ABI shape {n}, not <module>.<shape>")
    | _, _ => .error (.inconsistent s!"{c} is not a definition")

/-- A spec constant's function name (its last component). -/
def fnOf : Name → String
  | .str _ s => s
  | _ => ""

/-- E4: export 2's declarations → the spec's protocol signature (`op` = its function name): the
spec a definition whose type `sigOf` reads. -/
def specSig (spec : Name) (ds : List Export.Decl) : Except Why Protocol.Sig :=
  match ds.find? (·.name == spec) with
  | none => .error (.inconsistent s!"export 2 declares no {spec}")
  | some d =>
    if d.kind != .defn then .error (.inconsistent s!"{spec} is not a definition")
    else
      match Protocol.sigOf d.type with
      | some (args, r) => .ok ⟨fnOf spec, args, r⟩
      | none => .error .cannotCarry

/-! ## U10 C4: a profile entry + its models -/

/-- U10 C4's refusals over a profile entry: U5b's (E3's shape, E5's budget), E3's projection, E4's
model types. -/
inductive ProfileWhy where
  | why (w : Why)
  /-- The decoded entry differs from its index row. -/
  | incoherent
  /-- `sigOf` refuses this operation model's type. -/
  | cannotServe (model : Name)
  deriving DecidableEq, Repr

/-- Both lists of one length, `f` holding pairwise (index-row element first). -/
def allPairs {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && allPairs f as bs
  | _, _ => false

/-- A decoded name = its row's text: plain components (P6), joined by `.` (I3). -/
def sameName (n : Name) (s : String) : Bool :=
  Package.Grammar.isPlainName n && Package.Grammar.nameText n == s

/-- A deviation's represented fields (I3): its name, its text, its witness claim's name. -/
def sameDev (r : DevRow) (d : ProfileDev) : Bool :=
  d.name == r.name && d.says == r.says && sameName d.claim r.witness.claim

/-- An operation's represented fields (I3), its deviations in order. -/
def sameOp (r : OpRow) (o : ProfileOp) : Bool :=
  o.name == r.name && o.api == r.api && o.contract == contractText r.contract &&
    sameName o.model r.model &&
    o.modelSays == r.modelSays &&
    sameName o.domain r.domain &&
    o.domainSays == r.domainSays &&
    sameName o.input r.input &&
    sameName o.output r.output &&
    o.adapterSays == r.adapterSays &&
    sameName o.claim r.exact.claim &&
    allPairs sameDev r.deviations o.deviations

/-- U10 C4's E3: the decoded entry's projection onto I3's row = the row: every represented field
(the entry module, identity texts, per operation every field + its deviations', `uncovered`), the
statuses + axioms aside; the area = the row's own (`decodeIndex`'s locator rule), the digest = E2's
check. -/
def sameEntry (r : ProfileRow) (e : ProfileEntry) : Bool :=
  Package.Grammar.nameText e.module == r.module && e.id == r.id &&
    e.version == toString r.version &&
    e.artifact == r.artifact &&
    e.runtime == r.runtime &&
    e.options == r.options &&
    e.notes == r.notes &&
    allPairs sameOp r.operations e.operations &&
    e.uncovered == r.uncovered

/-- U10 C4's E3 + E5: export 1's declarations → the profile entry `M.entry` of row `r`: a definition
with a value, its expanded size within `budget`, decoded by C2 (`profileForm`, no read-through
facts: no registry module's definition is read, whatever the area) to a record whose projection =
the row. -/
def profileEntry (budget : Nat) (r : ProfileRow) (M : Name) (ds : List Export.Decl) :
    Except ProfileWhy ProfileEntry :=
  let c := Name.str M "entry"
  match ds.find? (·.name == c) with
  | none => .error (.why (.inconsistent s!"export 1 declares no {c}"))
  | some d =>
    match d.kind, d.value with
    | .defn, some val =>
      match within budget val [] with
      | none => .error (.why .budget)
      | some _ =>
        match decode noFacts rootModule profileForm val [] [c] with
        | .error n => .error (.why (.inconsistent s!"{c} uses a form fvdep cannot read: {n}"))
        | .ok payload =>
          let e := profileOf (.entry M payload)
          if sameEntry r e then .ok e else .error .incoherent
    | _, _ => .error (.why (.inconsistent s!"{c} is not a definition"))

/-- U10 C4: the operations' model constants in record order, each once (its first occurrence): the
models export's roots. -/
def modelRoots (ops : List ProfileOp) : List Name :=
  ops.foldl (fun acc o => if acc.contains o.model then acc else acc ++ [o.model]) []

/-- U10 C4: one partition of a batch = one operation the target serves (record order; an operation
target = its spec alone): its signature (the requests' `op` + types), the constant the evaluation
step applies, the stage its messages name. -/
structure Part where
  sig : Protocol.Sig
  fn : Name
  stage : String

/-- U10 C4: an operation's partition from the models' export: its model a definition whose type
`sigOf` reads (`op` = the operation's name). -/
def modelPart (ds : List Export.Decl) (o : ProfileOp) : Except ProfileWhy Part :=
  match ds.find? (·.name == o.model) with
  | none => .error (.why (.inconsistent s!"export 2 declares no {o.model}"))
  | some d =>
    if d.kind != .defn then .error (.why (.inconsistent s!"{o.model} is not a definition"))
    else
      match Protocol.sigOf d.type with
      | some (args, rt) => .ok ⟨⟨o.name, args, rt⟩, o.model, "evaluate " ++ o.name⟩
      | none => .error (.cannotServe o.model)

/-- U10 C4: every operation's partition, in record order (the first failure stops). -/
def modelParts (ds : List Export.Decl) : List ProfileOp → Except ProfileWhy (List Part)
  | [] => .ok []
  | o :: os =>
    match modelPart ds o with
    | .error w => .error w
    | .ok p =>
      match modelParts ds os with
      | .error w => .error w
      | .ok ps => .ok (p :: ps)

end FvdepCore.Oracle

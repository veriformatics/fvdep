import FvdepCore.Index.Statuses
import FvdepCore.Lifecycle.Classify
import FvdepCore.Package.Grammar
import FvdepCore.Phase
import FvdepCore.Plan
import FvdepCore.Workflow.Files

/-! U11 T: proof transport, pure (contract `docs/contracts/U11-updates.md` T2–T5) — the compat
forest's path between two versions (T2), the descriptor + its stops (T3), the selected library proof
sources + the files `proof_sources` frames (T4), the generated module's text (T5). The effects (the
pinned feed's read, K2's discovery) + their order = the workflow's transport stage. -/

namespace FvdepCore.Lifecycle

open FvdepCore.Ids
open FvdepCore.Index (IndexFile Status)
open FvdepCore.Project (FileObs)
open FvdepCore.Workflow (Stop irregular)

/-! ## T2 the compat forest + its paths -/

/-- T2: `w`'s parent in the compat forest — the compat edge of `w`'s first row, whatever its
status, naming a listed version below `w`. -/
def parentOf (ns : List Node) (w : EntryVersion) : Option EntryVersion :=
  match (ns.find? (·.version == w)).bind (·.parent) with
  | some (c, _) => if c.cmp w == .lt && ns.any (·.version == c) then some c else none
  | none => none

/-- A parent lands on a listed version below `w`, named by `w`'s first row. -/
theorem parentOf_some {ns : List Node} {w c : EntryVersion} (h : parentOf ns w = some c) :
    (∃ s, (ns.find? (·.version == w)).bind (·.parent) = some (c, s)) ∧
      c.cmp w = .lt ∧ ns.any (·.version == c) = true := by
  unfold parentOf at h
  split at h
  · rename_i c' s hb
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨⟨s, hb⟩, hc.1, hc.2⟩
    · cases h
  · cases h

/-- T2: `w` and its ancestors in the compat forest, nearest first (`w`, its parent, …, the top of
its tree). -/
def chain (ns : List Node) (w : EntryVersion) : List EntryVersion :=
  match h : parentOf ns w with
  | some c =>
    have : below ns c < below ns w := below_lt (parentOf_some h).2.1 (parentOf_some h).2.2
    w :: chain ns c
  | none => [w]
termination_by below ns w

/-- T2: a step's direction — `up w` leaves `w` for its parent (`w`'s compat theorem as stated:
spec_w = spec_parent), `down w` leaves `w`'s parent for `w` (its symmetric). -/
inductive Dir where
  | up
  | down
  deriving DecidableEq, Repr

/-- T2: one step of a path + the version whose compat theorem it uses. -/
structure Step where
  dir : Dir
  version : EntryVersion
  deriving DecidableEq, Repr

/-- T2: the path from `u` to `v` in the compat forest of `ns` — `u`'s chain up to its first
version on `v`'s chain (their lowest common ancestor), then down `v`'s chain to `v`; none when
either is unlisted or their trees differ (claim `pathExact`: the unique simple path). -/
def transportPath (ns : List Node) (u v : EntryVersion) : Option (List Step) :=
  if ns.any (·.version == u) && ns.any (·.version == v) then
    match (chain ns u).find? fun x => (chain ns v).contains x with
    | some l =>
      some
        (((chain ns u).takeWhile (· != l)).map (Step.mk .up) ++
          ((chain ns v).takeWhile (· != l)).reverse.map (Step.mk .down))
    | none => none
  else none

/-! ## T3 the descriptor -/

/-- T3 + T5: the recipe the descriptor names (a generation change = a new id ⇒ stale receipts). -/
def transportRecipe : String := "fvdep/transport/1"

/-- T3: a direction's word. -/
def Dir.word : Dir → String
  | .up => "up"
  | .down => "down"

/-- T3: a transport — the operation, the version the manifest's proof proves (`src`), the
manifest's version (`dst`), its proof modules sorted by name bytes, each step + its compat
theorem's locator. -/
structure Descriptor where
  id : ModuleId
  src : EntryVersion
  dst : EntryVersion
  proofModules : List String
  steps : List (Step × String)
  deriving DecidableEq, Repr

/-- T3: the descriptor's value (keys ascending: U3 J4's canonical order). -/
def Descriptor.toJson (d : Descriptor) : Json.Value :=
  .obj
    [("from", .str (toString d.src)), ("id", .str (toString d.id)),
      ("proof_modules", .arr (d.proofModules.map .str)), ("recipe", .str transportRecipe),
      ("steps",
        .arr
          (d.steps.map fun x =>
            .obj
              [("direction", .str x.1.dir.word), ("theorem", .str x.2),
                ("version", .str (toString x.1.version))])),
      ("to", .str (toString d.dst))]

/-- T3 + T4: the descriptor's canonical bytes (U3 J4's text + LF) = the `.fvdep/transport` entry. -/
def Descriptor.bytes (d : Descriptor) : ByteArray := (Json.print d.toJson).push 0x0A

/-- T3: module names sorted by name bytes (`String` order = UTF-8 byte order). -/
def byName (ms : List String) : List String := ms.mergeSort fun a b => decide (a ≤ b)

/-- T3: the feed agrees with `index.json` — the toolchain + each operation's id, version, compat
version + status, in order. -/
def coherent (f : Feed) (i : IndexFile) : Bool :=
  f.toolchain == i.toolchain &&
    f.operations.map (fun o => (o.id, o.version, o.compat.map fun c => (c.version, c.status))) ==
      i.operations.map fun o => (o.id, o.version, o.compat.map fun c => (c.version, c.status))

/-- T3: `w`'s compat locator in the feed (`w`'s first row of `m`). -/
def locatorOf (f : Feed) (m : ModuleId) (w : EntryVersion) : Option String :=
  ((f.operations.find? fun o => o.id == m && o.version == w).bind (·.compat)).bind (·.locator)

/-- T3's first stop, before the feed's read: `u` an operation of the pinned snapshot. -/
def originStop (i : IndexFile) (pin : Commit) (m : ModuleId) (u : EntryVersion) : Option Stop :=
  if i.operations.any fun o => o.id == m && o.version == u then none
  else some (.infra .schema s!"{m}@{u} is no operation of library commit {pin}")

/-- T3 after the pinned tree's `lifecycle-v1.json` read (`tree` = its directory): present +
decoded (absent, over 1 MiB or outside schema 1 = `schema`; a link, special file or fault =
`io`), coherent with `index.json`, a path from `u` to the manifest's version, each step's
locator, the manifest's names plain — else the first stop. -/
def descriptorOf (i : IndexFile) (pin : Commit) (tree : String) (e : Manifest.Entry)
    (u : EntryVersion) : FileObs → Except Stop Descriptor
  | .absent =>
    .error (.infra .schema s!"library commit {pin} holds no lifecycle-v1.json: proof_for needs it")
  | .tooLarge =>
    .error (.infra .schema s!"library commit {pin} holds a lifecycle-v1.json over 1 MiB")
  | .nonregular k => .error (.infra .io (irregular s!"{tree}/lifecycle-v1.json" k))
  | .fault r => .error (.infra .io s!"{tree}/lifecycle-v1.json could not be read: {r}")
  | .bytes b =>
    match decodeLifecycle b with
    | .error x =>
      .error
        (.infra .schema
          s!"library commit {pin} holds a lifecycle-v1.json outside schema 1: {x.render}")
    | .ok f =>
      if !coherent f i then
        .error
          (.infra .schema
            s!"library commit {pin}'s lifecycle-v1.json disagrees with its index.json")
      else
        let m := e.decl.module
        let v := e.decl.version
        match transportPath (nodesOf f m) u v with
        | none =>
          .error (.infra .schema s!"{m}: {u} and {v} share no compat chain in library commit {pin}")
        | some ss =>
          match ss.find? fun s => (locatorOf f m s.version).isNone with
          | some s =>
            .error
              (.infra .schema
                s!"{m}@{s.version}'s compat has no usable theorem in library commit {pin}")
          | none =>
            match
              (e.decl.impl.toList ++ e.decl.proof.toList ++ e.proofModules).find? fun n =>
                !Package.Grammar.isPlainText n with
            | some n =>
              .error (.infra .schema s!"{n} is no plain name: proof_for cannot transport it")
            | none =>
              .ok {
                  id := m
                  src := u
                  dst := v
                  proofModules := byName e.proofModules
                  steps := ss.map fun s => (s, (locatorOf f m s.version).getD "") }

/-! ## T4 the selected library proof sources + the proof inputs -/

/-- T4: a module whose first component is `FvdepProofs`. -/
def proofsLed (m : String) : Bool := (m.splitOn ".").head? == some "FvdepProofs"

/-- T4: the steps' proof registry modules (`FvdepProofs.Registry.<Dep>.<Op>.V<w>`), path order,
each once. -/
def registryModules (m : ModuleId) (ss : List Step) : List String :=
  (ss.map fun s =>
      Package.Grammar.nameText
        (Index.Statuses.reroot (Index.Rules.entryModule m s.version))).eraseDups

/-- T4: the selected library proof sources from K2's discovery over `roots` (the registry modules):
each discovered `FvdepProofs` module (discovery order), complete — each root + every `FvdepProofs`
module a selected one imports discovered (else `schema`, the first missing) — within S1's caps
(each file, then their total: else `io`). -/
def selection (pin : Commit) (roots : List String) (srcs : List Oracle.Src) :
    Except Stop (List (String × ByteArray)) :=
  let found := srcs.map (·.module)
  let sel := srcs.filter fun s => proofsLed s.module
  let lim : Phase.SourceLimits := {}
  match
    (roots ++ sel.flatMap fun s => s.imports.filter proofsLed).find? fun x => !found.contains x with
  | some x => .error (.infra .schema s!"library commit {pin} lacks {x}")
  | none =>
    match sel.find? fun s => lim.fileBytes < s.bytes.size with
    | some s =>
      .error
        (.infra .io
          s!"library commit {pin}'s {s.module} has {s.bytes.size} bytes, over the 1 MiB file cap")
    | none =>
      if lim.totalBytes < (sel.map (·.bytes.size)).sum then
        .error (.infra .io s!"library commit {pin}'s transport sources pass the 16 MiB total cap")
      else .ok (sel.map fun s => (s.module, s.bytes))

/-- T3 + T4: what a module's transport hands its proof inputs + phase 2 — the descriptor + the
selected library proof sources (module, bytes). -/
structure Transport where
  descriptor : Descriptor
  library : List (String × ByteArray)

/-- T4 (claim `proofInputsExact`): the files H3's `proof_sources` frame binds — the module's proof
files, + with a transport its selected library proof sources + the descriptor at
`.fvdep/transport` (a path no module has); without one, the proof files alone (every earlier
receipt's digest unchanged). -/
def proofFiles (proof : List (String × ByteArray)) : Option Transport → List (String × ByteArray)
  | none => Phase.sourceFiles proof
  | some t =>
    Phase.sourceFiles proof ++ Phase.sourceFiles t.library ++
      [(".fvdep/transport", t.descriptor.bytes)]

/-! ## T5 the generated module -/

/-- T5: a constant explicit + root-qualified (`@_root_.<components>`): the theorem's own namespace
`FvdepTransport` never captures a reference. -/
def rooted (n : String) : String := "@_root_." ++ n

/-- T5: a step's term — `@<T_w>` for `up w`, `Eq.symm @<T_w>` for `down w`. -/
def stepTerm (x : Step × String) : String :=
  match x.1.dir with
  | .up => rooted x.2
  | .down => "Eq.symm " ++ rooted x.2

/-- T5: a step's term as an argument (a `down` step's application parenthesized). -/
def stepArg (x : Step × String) : String :=
  match x.1.dir with
  | .up => rooted x.2
  | .down => "(" ++ stepTerm x ++ ")"

/-- T5: `<E>` — the steps' terms right-nested in `Eq.trans` (`rfl` for none). -/
def chainTerm : List (Step × String) → String
  | [] => "rfl"
  | [x] => stepTerm x
  | x :: xs => "Eq.trans " ++ stepArg x ++ " (" ++ chainTerm xs ++ ")"

/-- T5 (claim `transportSourceExact`): `FvdepTransport.lean` — `import` each proof module (sorted
by name bytes: the descriptor's), then each step's registry module (path order, once), a blank line,
then `theorem FvdepTransport.proof`: fn — `@Eq (type_of% @S) @I @S := Eq.trans @P (E)`; abi with
shape `A` — `@Eq (type_of% (@A @S)) @I (@A @S) := Eq.trans @P (congrArg @A (E))` (each name
`rooted`). -/
def transportSource (d : Descriptor) (impl proof spec : String) (abi : Option String) : String :=
  let target :=
    match abi with
    | some a => "(" ++ rooted a ++ " " ++ rooted spec ++ ")"
    | none => rooted spec
  let body :=
    match abi with
    | some a => "congrArg " ++ rooted a ++ " (" ++ chainTerm d.steps ++ ")"
    | none => chainTerm d.steps
  String.join
      ((d.proofModules ++ registryModules d.id (d.steps.map (·.1))).map fun m =>
        "import " ++ m ++ "\n") ++
    "\ntheorem FvdepTransport.proof : @Eq (type_of% " ++
    target ++
    ") " ++
    rooted impl ++
    " " ++
    target ++
    " :=\n  Eq.trans " ++
    rooted proof ++
    " (" ++
    body ++
    ")\n"

end FvdepCore.Lifecycle

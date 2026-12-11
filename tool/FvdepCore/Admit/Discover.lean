import FvdepCore.Admit.Observe
import FvdepCore.Index.Budget
import FvdepCore.Index.History
import FvdepCore.Manifest
import FvdepCore.Oracle.Driver

/-! U7 Part B B2 + B4 + B5 (contract `docs/contracts/U7-judge.md`), phase 1's pure stages: Σ's
modules + projections + digest; candidate discovery over e1a (the four root registry constants'
export, + the preview list's when its module is present: a provisional registry read — no module of
origin is known before the observation step, so each constant's module is guessed from its name
(`guessedModule`: a user-named private name's encoded module, `<M>.entry` in `M` for a module `M` of
the closure, a first component `FvdepPreview` in the preview registry module, every other constant
in the root registry module) — under B5's per-walk countdown, setting the candidate roots e1 exports
(each with the entry naming it) + the observation questions); B5's candidate index over Facts₁ + its
history against the base; U10 B1's profile roots, Σ's algebra + profile entry files, I4's admission
cap. Pure. -/

namespace FvdepCore.Admit

open Lean FvdepCore.Export FvdepCore.Judge FvdepCore.Index FvdepCore.Index.Registry
open FvdepCore.Index.Rules FvdepCore.Index.Command FvdepCore.Index.Assemble FvdepCore.Index.Statuses

/-! ## B2: Σ -/

/-- A name with string components as the steps spell it (components `.`-joined). -/
def dotted (n : Name) : String := ".".intercalate (FvdepCore.Oracle.Driver.parts n)

/-- C1's grammar: `A/B.lean` ↔ `A.B`, each component T3's (`[A-Za-z_][A-Za-z0-9_']*`). -/
def moduleOfPath (p : String) : Option String :=
  let cs := p.toList
  if cs.drop (cs.length - 5) == ".lean".toList && 5 < cs.length then
    let parts := FvdepCore.Ids.cut '/' (cs.take (cs.length - 5))
    if parts.all FvdepCore.Manifest.isComponent then
      some (".".intercalate (parts.map String.ofList))
    else none
  else none

/-- Σ's modules: (path, module, bytes) per captured source in path order, or the first path outside
C1's grammar (infrastructure, B2). -/
def sigmaModules (s : Sigma) : Except String (List (String × String × ByteArray)) :=
  s.files.mapM fun f =>
    match moduleOfPath f.1 with
    | some m => .ok (f.1, m, f.2)
    | none => .error f.1

/-- A module's first component. -/
def rootOf (m : String) : String := String.ofList (m.toList.takeWhile (· != '.'))

/-- B2's phase-1 projection: every module outside `FvdepProofs*`, (module, bytes). -/
def phase1 (ms : List (String × String × ByteArray)) : List (String × ByteArray) :=
  (ms.filter fun x => rootOf x.2.1 != "FvdepProofs").map fun x => (x.2.1, x.2.2)

/-- B2's phase-2 projection: the `FvdepProofs*` modules, (module, bytes). -/
def phase2 (ms : List (String × String × ByteArray)) : List (String × ByteArray) :=
  (ms.filter fun x => rootOf x.2.1 == "FvdepProofs").map fun x => (x.2.1, x.2.2)

/-- B7: Σ's phase-1 + phase-2 projections by path (the key's source digests). -/
def paths1 (ms : List (String × String × ByteArray)) : List (String × ByteArray) :=
  (ms.filter fun x => rootOf x.2.1 != "FvdepProofs").map fun x => (x.1, x.2.2)

def paths2 (ms : List (String × String × ByteArray)) : List (String × ByteArray) :=
  (ms.filter fun x => rootOf x.2.1 == "FvdepProofs").map fun x => (x.1, x.2.2)

/-- B2: Σ's digest (H3 `fvdep/admit-source/1` over `lean-toolchain` + every source). -/
def sigmaDigest (h : ByteArray → String) (s : Sigma) : String :=
  h
    (FvdepCore.Hash.frame FvdepCore.Hash.Tag.admitSource.spelling
      (("lean-toolchain", s.toolchain) :: s.files))

/-- C3 V2's entry files among Σ's paths (`Fvdep/Registry/<Dep>/<Op>/V*.lean`). -/
def entryFilesOf (ms : List (String × String × ByteArray)) : List String :=
  (ms.map (·.1)).filter isEntryFile

/-- B5: Facts₁'s modules = K2's discovery of the phase-1 closure (library modules: first component
exactly `Fvdep` or `FvdepPreview`, as `fvdep index` observes: U10 R4), each file = Σ's bytes at its
path. -/
def modFactsOf (ms : List (String × String × ByteArray)) (mods : List (String × List String)) :
    List ModFacts :=
  (mods.filter fun x => rootOf x.1 == "Fvdep" || rootOf x.1 == "FvdepPreview").map fun x =>
    { name := x.1.toName
      imports := x.2.map String.toName
      file := (ms.find? (·.2.1 == x.1)).map (·.2.2) }

/-! ## B4: candidate discovery -/

/-- The registry module a name's first component selects (U10 R4): `FvdepPreview` → the preview
registry module, any other → the root registry module — the registry module a public read-through
helper must be declared in (C2). -/
def registryGuess (n : Name) : Name :=
  if n.getRoot == `FvdepPreview then previewModule else rootModule

/-- The module inside a user-named `private` declaration's name: Lean spells a private `n` of module
`M` as `_private.<M>.0.<n>` (`mkPrivateNameCore`; `n`'s components strings), so the walk drops the
trailing string components down to a numeric `0` and returns the rest past its `_private` root.
Domain, stated: a name `<p>.0.<s>` — `<s>` zero or more string components, `<p>` rooted at
`_private` with another component — decodes to `<p>` without that root, every other name = none:
Lean's encoding gives `M`; a numeric component inside `<p>` (no module carries one) decodes to a
name no module has; a generated private name ending in a macro scope (a numeric component after the
`0`: `deriving BEq`'s fresh matcher) = none, so it takes `guessedModule`'s other rules. A guess
refuses at most (`guessedModule`). -/
def privateModule? : Name → Option Name
  | .str p _ => privateModule? p
  | .num p 0 =>
    if p.getRoot == `_private && p != `_private then some (p.replacePrefix `_private .anonymous)
    else none
  | _ => none

/-- The module a name suggests, given the phase-1 closure's library modules `ms`: a private name →
its encoded module (`privateModule?`), `<M>.entry` with `M` among `ms` → `M`, every other name →
`registryGuess` (the registry module a public read-through helper must be declared in: C2). The
provisional read takes each constant's module from this guess; its result selects e1's candidate
roots + the observation questions, so a guess can change the work or stop admission earlier (this
read's countdown or form refusal) — never admit: B5 accepts only when the authoritative read over
the observed modules of origin succeeds + equals this read in all five lists (`candidateIndex`), and
builds the candidate index from that read. The guess agrees with the observed module on the readable
forms the admission controls pin — a helper declared in its registry module, a user-named private
helper (Lean's encoding), a closure module's `<M>.entry` declared in `M` — and can differ elsewhere
without a refusal (`Fvdep.Registry.notices`, declared in `Fvdep.Registry.Notices`, is guessed into
`Fvdep.Registry`: both reads open a top-level list without an origin test). Known residual: a list
helper named `<M>.entry` for a closure module `M` other than the registry module its list reads
through is guessed into `M` (a possible collision in the read's lookup), so this read can refuse it
where `fvdep index` reads the helper (kept over entry-file modules alone, which turned a misplaced
entry module's V1 reason into this read's form refusal). A library both reads refuse can stop here
naming another constant than `fvdep index` names (this read's form refusal names the constant whose
body it cannot decode, which can be one it opened). -/
def guessedModule (ms : List Name) (n : Name) : Name :=
  match privateModule? n with
  | some m => m
  | none =>
    match n with
    | .str m "entry" => if ms.contains m then m else registryGuess n
    | _ => registryGuess n

/-- An export's declarations as facts, each in module `mod n` (types + values from the tables). -/
def factsWith (mod : Name → Name) (t : Tables) : Facts :=
  { decls :=
      (t.rawDecls.toList.flatMap entries).filterMap fun e =>
        (t.names[e.name]?).bind fun n =>
          (t.exprs[entryType e]?).map fun ty =>
            { name := n
              module := mod n
              kind := (entryKind e).toDecl
              value := (entryValue? e).bind fun i => t.exprs[i]?
              type := ty
              levelParams := (entryLevels e).filterMap fun i => t.names[i]?
              safety := .safe
              implementedBy := false
              isExtern := false
              isNoncomputable := false }
    modules := []
    entryFiles := []
    abiType := []
    specDefeq := [] }

/-- e1a's declarations as provisional facts: the guessed modules (over `mods`' names) + the phase-1
closure's library modules (the preview list's presence: U10 R4). -/
def provisionalFacts (t : Tables) (mods : List ModFacts) : Facts :=
  { factsWith (guessedModule (mods.map (·.name))) t with modules := mods }

/-- Why a registry read stopped: a form C2 cannot read, or a list past its decode budget. -/
inductive ReadFail where
  | form (c : Name)
  | budget (c : Name) (n : Nat)
  deriving DecidableEq, Repr

/-- The registry lists C2 reads, each with the registry module it reads through, in C2's order (the
preview list when its module is present: U10 R4). -/
def registryLists (F : Facts) : List (Name × Name) :=
  [(modulesName, rootModule), (profilesName, rootModule)] ++
    (if previewPresent F then [(previewProfilesName, previewModule)] else []) ++
    [(noticesName, rootModule), (removedName, rootModule)]

/-- B5's countdown over each registry list's walk (`withinF`: the decode's expanded size), then C2's
read of the lists. -/
def budgetedRaw (k : Nat) (F : Facts) : Except ReadFail RawLists :=
  match
    (registryLists F).find? fun x =>
      (defValue? F x.1).any fun v => (withinF F x.2 k v [] [x.1]).isNone with
  | some (c, _) => .error (.budget c k)
  | none =>
    match readRaw F with
    | .ok r => .ok r
    | .error c => .error (.form c)

/-- Each name once, its first occurrence (+ the entry naming it there) kept. -/
def dedupRoots : List (String × Name) → List (String × Name)
  | [] => []
  | x :: xs => x :: (dedupRoots xs).filter (·.2 != x.2)

/-- B4: the candidate roots — each listed entry's spec, obligations, ABI shape + its compat
target's spec, in registry order, each name once, with the entry (`<id>@<version>`) naming it. -/
def candidateRoots (r : RawLists) : List (String × Name) :=
  let l := Lists.ofRaw r
  dedupRoots <|
    l.entries.flatMap fun e =>
      ([e.spec] ++ e.obligations ++ e.abi.toList ++
            (e.compat.bind fun c => (listedAt? l e.id c).map (·.spec)).toList).map
        (subject e.id e.version, ·)

/-- B4 + B6 (3): the first name outside P4/T3's grammar (`isPlainName`: string components alone,
each T3's, ≤ 1,024 bytes spelled; U10 P6 reads the same) or past the 1 MiB argv bound (each name +
its separator counted from `acc`). -/
def firstBadName (acc : Nat) : List (String × Name) → Option (String × Name)
  | [] => none
  | (s, n) :: rest =>
    let acc := acc + (dotted n).utf8ByteSize + 1
    if FvdepCore.Package.Grammar.isPlainName n && decide (acc ≤ 1048576) then firstBadName acc rest
    else some (s, n)

/-- U10 B1: the names one profile operation makes e1 export, record order — its model, domain,
adapters, samples + claim, each deviation's guard, behaviour, witness + claim, then its contract's
spec (the listed operation entry its `<id>@<version>` names; none listed → none). -/
def opRoots (l : Lists) (o : ProfileOp) : List Name :=
  (opConsts o).map (·.1) ++
    ((l.entries.find? fun e => subject e.id e.version == o.contract).map (·.spec)).toList

/-- U10 B1: the profiles' candidate roots — per listed profile (published, then preview; registry
order) its operations' names with the profile naming them, then P0's constants (subject
`Fvdep.Profile.V1_0_0`) when a profile is listed. -/
def profileRoots (r : RawLists) : List (String × Name) :=
  let l := Lists.ofRaw r
  (l.profiles ++ l.previews).flatMap
      (fun p => (p.operations.flatMap (opRoots l)).map (subject p.id p.version, ·)) ++
    if (l.profiles ++ l.previews).isEmpty then []
    else FvdepCore.Package.Algebra.algebraConsts.map (algebraSubject, ·)

/-! ## B5: Facts₁ → the candidate index -/

/-- U10 P0 over Σ: the algebra file's bytes (Σ's at `Fvdep/Profile/V1_0_0.lean`; none captured =
empty bytes: P0's `differs`). -/
def algebraOf (ms : List (String × String × ByteArray)) : ByteArray :=
  ((ms.find? (·.1 == FvdepCore.Package.Algebra.algebraPath)).map (·.2.2)).getD .empty

/-- U10 P1's two profile entry trees. -/
def profileTrees : List String := ["Fvdep/Registry/Profiles/", "FvdepPreview/Registry/Profiles/"]

/-- U10 P1 over Σ: Σ's paths under the two profile entry trees (Σ holds no link: B2 refuses one). -/
def profileFilesOf (ms : List (String × String × ByteArray)) : List String :=
  (ms.map (·.1)).filter fun p => profileTrees.any fun t => t.toList.isPrefixOf p.toList

/-- U10-D: Facts₁ + Σ's profile observations (the algebra file, the profile entry files). -/
def withFiles (ms : List (String × String × ByteArray)) (o : Observed) : Observed :=
  { o with
    facts :=
      { o.facts with
        profileFiles := profileFilesOf ms
        algebraFile := some (algebraOf ms) } }

/-- U10 I4's refusal in admission: the candidate index past 1 MiB. -/
def capText (n : Nat) : String := s!"the index would pass 1 MiB ({n} bytes)"

/-- B5's countdown over a whole expression (every node, a shared subterm at each occurrence: V3's
`constsOnto` + V4's `erase` traverse trees): `k` minus its size, `none` past `k`. -/
def withinTree (k : Nat) (e : Expr) : Option Nat :=
  match k with
  | 0 => none
  | k + 1 =>
    match e with
    | .app f a | .lam _ f a _ | .forallE _ f a _ =>
      match withinTree k f with
      | some k' => withinTree k' a
      | none => none
    | .letE _ t v b _ =>
      match withinTree k t with
      | some k' =>
        match withinTree k' v with
        | some k'' => withinTree k'' b
        | none => none
      | none => none
    | .mdata _ b | .proj _ _ b => withinTree k b
    | _ => some k

/-- B5: the first library declaration (first component exactly `Fvdep` or `FvdepPreview`: the ones
C3's + U10 P's walks visit) whose type or definition value passes the countdown (a theorem's or an
opaque's value never: C3 walks definition values alone). -/
def largeDecl (k : Nat) (F : Facts) : Option Name :=
  (F.decls.find? fun d =>
        (d.module.getRoot == `Fvdep || d.module.getRoot == `FvdepPreview) &&
          ((withinTree k d.type).isNone ||
            d.kind == .defn && (d.value.map fun v => (withinTree k v).isNone) == some true)).map
    (·.name)

/-- A global B5 stop: a candidate refusal (`REFUSED <subject>: <reason>`, subject `<id>@<version>`
or
`library`) or infrastructure (a missing expected observation). -/
inductive Stop where
  | refused (subject reason : String)
  | infra (detail : String)
  deriving DecidableEq, Repr

def readStop : ReadFail → Stop
  | .form c => .refused "library" s!"the registry uses a form fvdep cannot read: {c}"
  | .budget c n => .refused "library" s!"{c} passes its decode budget of {n} nodes"

/-- C9's violation as a stop: a missing observation = infrastructure (B1), else the entry's
refusal. -/
def foundStop (f : Found) : Stop :=
  match f.2 with
  | .unobserved w => .infra s!"no {w} observed for {f.1}"
  | v => .refused f.1 v.reason

def sameRaw (a b : RawLists) : Bool :=
  a.modules == b.modules && a.profiles == b.profiles && a.previews == b.previews &&
    a.notices == b.notices &&
    a.removed == b.removed

/-- B5: Facts₁ (the join) → the candidate index + the registry lists: every library declaration
under the countdown, the authoritative registry read under the budget, the read = the provisional
one (the questions came from it: a constant whose origin is not its name's), the certificate (record
fields + the kernel), C3's rules, C4's identities + C6's assembly (phase 1: every obligation open;
its warnings concern statuses, so none prints), C6's schema stage, then U10 I4's cap on the encoded
candidate (final LF included). -/
def candidateIndex (k : Nat) (h : ByteArray → String) (tc : String) (o : Observed)
    (prov : RawLists) : Except Stop (IndexFile × Lists) :=
  match largeDecl k o.facts with
  | some c => .error (.refused "library" s!"{c} passes its decode budget of {k} nodes")
  | none =>
    match budgetedRaw k o.facts with
    | .error rf => .error (readStop rf)
    | .ok r =>
      if !sameRaw r prov then
        .error
          (.refused "library"
            ("the registry read with the observed modules of origin differs from the " ++
              "provisional read"))
      else
        match uncertified o r with
        | some c => .error (.refused "library" s!"the registry's certificate fails: {c}")
        | none =>
          match validate o.facts (Lists.ofRaw r) with
          | some f => .error (foundStop f)
          | none =>
            match assemble o.facts o.axioms (Lists.ofRaw r) tc h with
            | .error f => .error (foundStop f)
            | .ok (v, _) =>
              match IndexFile.ofJson v with
              | .error e => .error (.refused "library" (schemaLine e))
              | .ok i =>
                match encodeIndex i with
                | .error e => .error (.refused "library" (schemaLine e))
                | .ok b =>
                  if b.size ≤ indexCap then .ok (i, Lists.ofRaw r)
                  else .error (.refused "library" (capText b.size))

/-! ## B5's history: C7 against `--base` -/

/-- The entry a history line names (a notices, removed-record or divergence line = `library`; a
profile line = its profile, U10 I5 + U11 B5; a no-witness line = its id, B5). -/
def lineSubject : History.Line → String
  | .changedDigest _ i v | .vanished _ i v | .sameToolchain _ i v | .lastCommit _ i v _ _ |
    .recordToolchain _ i v _ _ => History.subject i v
  | .profileChanged _ _ i v | .profileVanished _ _ i v | .profileSameToolchain _ _ i v |
    .profileLastCommit _ _ i v _ _ | .profileToolchain _ _ i v _ _ => i ++ "@" ++ toString v
  | .noWitness _ i v => i.text ++ "@" ++ toString v
  | _ => "library"

/-- B5: C7 with the base the only baseline (`oid` = its commit; `none` = no `index.json` there):
each line in C9's order = a refusal (subject, reason) of the entry it names. -/
def baseStops (candidate : IndexFile) (oid : String) (base : Option IndexFile) :
    List (String × String) :=
  (History.history (.ok (some candidate)) ⟨oid, base.map .ok⟩ []).map fun l =>
    (lineSubject l, l.render)

end FvdepCore.Admit

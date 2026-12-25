import FvdepCore.Doc
import FvdepCore.Index.Alpha
import FvdepCore.Index.Registry
import FvdepCore.Package.Statement
import FvdepCore.Protocol.Sig

/-! Entry rules (contract `docs/contracts/U4-library.md` C3 V1–V9 + C4's file check, in C9's
order; contract `docs/contracts/U10-profiles.md` P0–P10 + P·R for the profile entries; U4's V10
retired at U10-C3): every check
of the registry lists as one row (`none` = it passes, else its violation); `validate` = the first
violation. Pure over `Facts` (C8 boundary); C8 `ValidateExact` + `ClosureExact` state it against
the order + relations written apart (`FvdepAudit.Index.Rules`). -/

namespace FvdepCore.Index.Rules

open Lean FvdepCore.Ids FvdepCore.Index.Registry FvdepCore.Package.Statement
  FvdepCore.Package.Algebra
open FvdepCore.Package.Grammar (isPackageId isOpName isDevName isPlainName isUpperComp isVPart
  capitalized ecoOf isArtifact isRuntime isOption keyOf strComps)

/-! ## Printed-name order (C9: offenders by the UTF-8 bytes of the printed name) -/

/-- Strict lexicographic order on code points (= the UTF-8 byte order of the texts). -/
def lexLt : List Char → List Char → Bool
  | [], _ :: _ => true
  | a :: as, b :: bs => a.toNat < b.toNat || (a.toNat == b.toNat && lexLt as bs)
  | _, _ => false

/-- A name as fvdep prints it. -/
def key (n : Name) : List Char := n.toString.toList

/-- The first of `xs` with no strictly smaller printed name. -/
def least : List Name → Option Name
  | [] => none
  | x :: xs => some (xs.foldl (fun m y => if lexLt (key y) (key m) then y else m) x)

/-! ## V3: compiled-code marks, reached through definition values -/

/-- The constants a term's `.const` nodes name, onto `acc` (repeats kept). -/
def constsOnto : Expr → List Name → List Name
  | .const c _, acc => c :: acc
  | .app f a, acc => constsOnto f (constsOnto a acc)
  | .lam _ t b _, acc => constsOnto t (constsOnto b acc)
  | .forallE _ t b _, acc => constsOnto t (constsOnto b acc)
  | .letE _ t v b _, acc => constsOnto t (constsOnto v (constsOnto b acc))
  | .mdata _ e, acc => constsOnto e acc
  | .proj _ _ e, acc => constsOnto e acc
  | _, acc => acc

/-- The library declaration named `c` (module first component one of `libs`). -/
def libDeclIn? (F : Facts) (libs : List Name) (c : Name) : Option Decl :=
  F.declAt.find? c fun d => libs.contains d.module.getRoot

theorem libDeclIn?_eq (F : Facts) (libs : List Name) (c : Name) :
    libDeclIn? F libs c = F.decls.find? fun d => d.name == c && libs.contains d.module.getRoot :=
  F.declAt.find?_eq c _

/-- The library declaration named `c` (module first component exactly `Fvdep`). -/
def libDecl? (F : Facts) (c : Name) : Option Decl := libDeclIn? F [`Fvdep] c

/-- The constants a declaration's code names: a definition's value (a theorem's or an opaque
constant's value is never walked). -/
def bodyConsts (d : Decl) : List Name :=
  match d.kind, d.value with
  | .defn, some v => constsOnto v []
  | _, _ => []

theorem libDeclIn_fresh {F : Facts} {libs seen : List Name} {c : Name} {d : Decl}
    (h : libDeclIn? F libs c = some d) (hc : c ∉ seen) : fresh F (c :: seen) < fresh F seen := by
  rw [libDeclIn?_eq] at h
  have hmem := List.mem_of_find?_eq_some h
  have hname : d.name = c := by
    have := List.find?_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact this.1
  unfold fresh
  apply filter_lt F.decls _ _ _ d hmem
  · simp [hname, hc]
  · simp [hname]
  · intro y _ hy
    simp only [List.mem_cons, not_or, decide_eq_true_eq] at hy ⊢
    exact hy.2

/-- The constants of the libraries `libs` reachable from `todo` through definition values, each
once, onto `seen` (a worklist: each declaration enters `seen` once). -/
def reachGo (F : Facts) (libs todo seen : List Name) : List Name :=
  match todo with
  | [] => seen
  | c :: rest =>
    if hc : c ∈ seen then reachGo F libs rest seen
    else
      match h : libDeclIn? F libs c with
      | none => reachGo F libs rest seen
      | some d =>
        have := libDeclIn_fresh h hc
        reachGo F libs (bodyConsts d ++ rest) (c :: seen)
termination_by (fresh F seen, todo.length)
decreasing_by
  all_goals
    first
    | (apply Prod.Lex.left; assumption)
    | (apply Prod.Lex.right; simp)

/-- The constants of `libs` checked from `roots` — the roots + every constant of `libs` their
definition values reach. -/
def reachIn (F : Facts) (libs roots : List Name) : List Name := reachGo F libs roots []

/-- C3 V3: the library constants checked for an entry — its roots + every library constant their
definition values reach. -/
def reach (F : Facts) (roots : List Name) : List Name := reachIn F [`Fvdep] roots

/-- The declaration Lean compiles callers of `c` from, when present (`<c>._unsafe_rec`). -/
def companion? (F : Facts) (c : Name) : Option Decl := F.decl? (.str c "_unsafe_rec")

/-- Lean's own compiled form: a definition of partial safety. -/
def leanForm (d : Decl) : Bool := d.kind == .defn && d.safety == .partial

/-- C3 V3's flags, in C9's order. -/
inductive Flag where
  | «partial»
  | «unsafe»
  | implementedBy
  | «extern»
  | «opaque»
  | «noncomputable»
  deriving DecidableEq, Repr

def Flag.all : List Flag := [.partial, .unsafe, .implementedBy, .extern, .opaque, .noncomputable]

def Flag.text : Flag → String
  | .partial => "partial"
  | .unsafe => "unsafe"
  | .implementedBy => "compiled from other code"
  | .extern => "extern"
  | .opaque => "opaque"
  | .noncomputable => "noncomputable"

/-- Whether a declaration carries a flag (contract C3 V3: Lean stores a recursive `partial def` as
an opaque constant + a partial `_unsafe_rec`; a hand-written `_unsafe_rec` replaces the code). -/
def hasFlag (F : Facts) (d : Decl) : Flag → Bool
  | .partial => d.safety == .partial || (d.kind == .opaque && (companion? F d.name).any leanForm)
  | .unsafe => d.safety == .unsafe
  | .implementedBy => d.implementedBy || (companion? F d.name).any fun x => !leanForm x
  | .extern => d.isExtern
  | .opaque => d.kind == .opaque
  | .noncomputable => d.isNoncomputable

/-- A constant of `libs` carrying `fl`. -/
def carriesIn (F : Facts) (libs : List Name) (fl : Flag) (c : Name) : Bool :=
  match libDeclIn? F libs c with
  | some d => hasFlag F d fl
  | none => false

/-- A library constant carrying `fl`. -/
def carries (F : Facts) (fl : Flag) (c : Name) : Bool := carriesIn F [`Fvdep] fl c

/-! ## Modules: closure (C4), paths, versioned names (V7) -/

/-- The observation of module `m`. -/
def modFacts? (F : Facts) (m : Name) : Option ModFacts := F.modAt.first? m

theorem modFacts?_eq (F : Facts) (m : Name) :
    modFacts? F m = F.modules.find? (·.name == m) := F.modAt.first?_eq m

/-- The observed modules not yet in `seen` (the closure walk's measure). -/
def freshMods (F : Facts) (seen : List Name) : Nat :=
  (F.modules.filter fun x => x.name ∉ seen).length

theorem modFacts_fresh {F : Facts} {seen : List Name} {m : Name} {x : ModFacts}
    (h : modFacts? F m = some x) (hm : m ∉ seen) : freshMods F (m :: seen) < freshMods F seen := by
  rw [modFacts?_eq] at h
  have hmem := List.mem_of_find?_eq_some h
  have hname : x.name = m := by simpa using List.find?_some h
  unfold freshMods
  apply filter_lt F.modules _ _ _ x hmem
  · simp [hname, hm]
  · simp [hname]
  · intro y _ hy
    simp only [List.mem_cons, not_or, decide_eq_true_eq] at hy ⊢
    exact hy.2

theorem modFacts_none {F : Facts} {seen : List Name} {m : Name} (h : modFacts? F m = none) :
    freshMods F (m :: seen) = freshMods F seen := by
  rw [modFacts?_eq] at h
  unfold freshMods
  congr 1
  apply List.filter_congr
  intro y hy
  have hne : y.name ≠ m := by
    intro e
    have := List.find?_eq_none.mp h y hy
    simp [e] at this
  simp [hne]

/-- The modules reachable from `todo` through the import edges of the modules it reaches (imports
whose first name component is one of `libs`), each once, onto `seen`; a module without an
observation joins with no edge. -/
def closureGo (F : Facts) (libs todo seen : List Name) : List Name :=
  match todo with
  | [] => seen
  | m :: rest =>
    if hm : m ∈ seen then closureGo F libs rest seen
    else
      match h : modFacts? F m with
      | none =>
        have := modFacts_none (seen := seen) h
        closureGo F libs rest (m :: seen)
      | some x =>
        have := modFacts_fresh h hm
        closureGo F libs (x.imports.filter (fun i => libs.contains i.getRoot) ++ rest) (m :: seen)
termination_by (freshMods F seen, todo.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · rw [this]
    exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.left _ _ this

/-- M + every module of `libs` reachable from it. -/
def closureIn (F : Facts) (libs : List Name) (M : Name) : List Name := closureGo F libs [M] []

/-- C4: closure(M) = M + every `Fvdep` module reachable from it. -/
def closure (F : Facts) (M : Name) : List Name := closureIn F [`Fvdep] M

/-- A name's components as path segments. -/
def pathParts : Name → List String
  | .anonymous => []
  | .str p s => pathParts p ++ [s]
  | .num p n => pathParts p ++ [toString n]

/-- C3 V2: an entry file's path (`Fvdep/Registry/<Dep>/<Op>/V*.lean`). -/
def isEntryFile (p : String) : Bool :=
  match p.splitOn "/" with
  | ["Fvdep", "Registry", _, _, f] => f.startsWith "V" && f.endsWith ".lean"
  | _ => false

/-- A module's canonical source path (C4: `<module name, . → />.lean`). -/
def modulePath (m : Name) : String := "/".intercalate (pathParts m) ++ ".lean"

/-- `V<x>_<y>_<z>` with canonical decimals (entry versions' spelling). -/
def versionedPart (s : String) : Bool :=
  match s.toList with
  | 'V' :: rest =>
    !rest.contains '.' &&
      (EntryVersion.parseChars (rest.map fun c => if c == '_' then '.' else c)).isSome
  | _ => false

/-- A versioned module: last component `V<x>_<y>_<z>`. -/
def versionedName : Name → Bool
  | .str _ s => versionedPart s
  | _ => false

/-- V7: a module entry `M`'s closure may hold (M, versioned library modules outside
`Fvdep.Registry.ProfileTypes`, `Fvdep.Registry.Types.V1`). -/
def holdsOk (M m : Name) : Bool :=
  m == M || m == `Fvdep.Registry.Types.V1 ||
    (versionedName m && !(`Fvdep.Registry.ProfileTypes).isPrefixOf m)

/-- V7: an import inside Init, Std + the library (first name component exactly one of them). -/
def importOk (i : Name) : Bool :=
  let r := i.getRoot
  r == `Init || r == `Std || r == `Fvdep

/-- V7: a closure module's imports outside Init, Std + the library. -/
def badImports (F : Facts) (m : Name) : List Name :=
  match modFacts? F m with
  | some x => x.imports.filter fun i => !importOk i
  | none => []

/-- C4: an observed regular file at the module's canonical path. -/
def regularFile (F : Facts) (m : Name) : Bool :=
  match modFacts? F m with
  | some x => x.file.isSome
  | none => false

/-! ## Entries: canonical names (V1), the spec module, observations (V5, V6) -/

/-- The entry module of an id + version (`Fvdep.Registry.<Dep>.<Op>.V<x>_<y>_<z>`). -/
def entryModule (m : ModuleId) (v : EntryVersion) : Name :=
  .str
    (.str (.str (.str (.str .anonymous "Fvdep") "Registry") (String.ofList m.dep.camel))
      (String.ofList (camelAll (m.op₀ :: m.ops))))
    (String.ofList (vPart v))

/-- An entry's id + version, when both are canonical. -/
def canonical? (e : Entry) : Option (ModuleId × EntryVersion) :=
  match ModuleId.parse e.id, EntryVersion.parse e.version with
  | some m, some v => some (m, v)
  | _, _ => none

/-- The spec module `S` of an entry (`.anonymous` when its id or version is not canonical). -/
def specModule (e : Entry) : Name :=
  match canonical? e with
  | some (m, v) => leanModule m v
  | none => .anonymous

/-- V3: `c = S.<fn>`, a definition declared in `S`. -/
def specIn (F : Facts) (c S : Name) : Bool :=
  (match c with
    | .str p _ => p == S
    | _ => false) &&
    (match libDecl? F c with
    | some d => d.kind == .defn && d.module == S
    | none => false)

/-- V3: the spec type is encodable (`sigOf`). -/
def encodable (F : Facts) (c : Name) : Bool :=
  match libDecl? F c with
  | some d => (FvdepCore.Protocol.sigOf d.type).isSome
  | none => false

/-- V4: `o = S.<name>`, a definition declared in `S` of type exactly `Prop` (the index names an
obligation by its last component: C6). -/
def propIn (F : Facts) (o S : Name) : Bool :=
  (match o with
    | .str p _ => p == S
    | _ => false) &&
    (match libDecl? F o with
    | some d => d.kind == .defn && d.module == S && alphaEq d.type (.sort .zero)
    | none => false)

/-- The first element whose key repeats an earlier element's. -/
def firstRepeatBy {α β : Type} [DecidableEq β] (k : α → β) (xs : List α) : Option α := go xs []
where go : List α → List β → Option α
    | [], _ => none
    | x :: xs, seen => if k x ∈ seen then some x else go xs (k x :: seen)

/-- The first element repeating an earlier one. -/
def firstRepeat (xs : List Name) : Option Name := firstRepeatBy id xs

/-- V5: a definition of a module `Fvdep.Abi.V<x>_<y>_<z>`. -/
def abiShape (F : Facts) (a : Name) : Bool :=
  match libDecl? F a with
  | some d =>
    d.kind == .defn &&
      (match d.module with
      | .str (.str (.str .anonymous "Fvdep") "Abi") s => versionedPart s
      | _ => false)
  | none => false

/-- The observed type of `abi spec` (`some none` = ill-typed; `none` = not observed). -/
def abiTypeOf? (F : Facts) (abi spec : Name) : Option (Option Expr) :=
  (F.abiType.find? fun x => x.1.1 == abi && x.1.2 == spec).map (·.2)

/-- The kernel's verdict on two spec types (`none` = not observed). -/
def defeqOf? (F : Facts) (spec old : Name) : Option Bool :=
  (F.specDefeq.find? fun x => x.1.1 == spec && x.1.2 == old).map (·.2)

/-- V6: the listed entry an id + version names (the first). -/
def listedAt? (l : Lists) (id version : String) : Option Entry :=
  l.entries.find? fun x => x.id == id && x.version == version

/-! ## Violations (C9 reasons) -/

inductive Violation where
  | idNotCanonical
  | versionNotCanonical
  | declaredIn (actual expected : Name)
  | listedTwice
  | unlisted (path : String)
  | specNotDefinition (spec specModule : Name)
  | specNotEncodable (spec : Name)
  | flagged (c : Name) (fl : Flag)
  | obligationNotProp (o specModule : Name)
  | obligationTwice (o : Name)
  | abiNotDefinition (abi : Name)
  | abiNotBytes (abi : Name)
  | notImported (m entry : Name)
  | compatNotEarlier (v : String)
  | compatOtherType (v : String)
  | closureHolds (m : Name)
  | closureImports (m : Name)
  | notRegularFile (m : Name) (path : String)
  | noticeNamesNothing
  | noticeReplacement (v id : String)
  | noticeReason
  | removedListed
  | removedTwice
  | removedKind (k : Kind)
  | removedDigest
  | removedLastCommit
  | removedToolchain
  | removedUnnamed
  /-- An observation the facts lack (C9: refused as load, never a pass). -/
  | unobserved (what : String)
  /-- U10 P·R's reasons, from here on. -/
  | algebraDiffers
  | algebraUndeclared (c : Name)
  | profileModule (M : Name) (lib : String)
  | holdsEntry (M : Name) (id : String)
  | unlistedProfile (path list : String)
  | notProfileEntry (path : String)
  | bothAreas (op : String)
  | inventoryDiffers (pub : String)
  | identityDiffers (pub : String)
  | publishedOps
  | previewOps
  | emptyPreview
  | opName (n : String)
  | opTwice (op : String)
  | contractNotListed (op c : String)
  | devCount (op : String)
  | devName (op d : String)
  | devTwice (op d : String)
  | uncoveredCount
  | uncoveredName (u : String)
  | uncoveredTwice (u : String)
  | uncoveredOp (u : String)
  | notPlain (op : String) (c : Name)
  | notInClosure (op : String) (c : Name)
  | hasLevels (op : String) (c : Name)
  | typeNotClosed (op : String) (c : Name)
  | claimNotProp (op : String) (c : Name)
  | claimTwice (op : String) (c : Name)
  | opFlagged (op : String) (c : Name) (fl : Flag)
  | specNotImported (op : String) (s M : Name)
  | specArity (op : String) (s : Name)
  | modelArity (op : String) (m : Name) (k n : Nat)
  | roleType (op : String) (c : Name) (role : String)
  | notServable (m : Name)
  | notExact (c : Name)
  | notWitness (c : Name) (d : String)
  | badArtifact
  | badRuntime
  | optionCount
  | badOption (o : String)
  | optionKey (k : String)
  | optionOrder
  | noteCount
  | badText (field : String)
  deriving DecidableEq, Repr

/-- C9's reason text (tested presentation). -/
def Violation.reason : Violation → String
  | .idNotCanonical => "the id is not canonical"
  | .versionNotCanonical => "the version is not canonical"
  | .declaredIn a b => s!"the entry is declared in {a}, not {b}"
  | .listedTwice => "listed twice"
  | .unlisted p => s!"its entry module {p} is not listed in Fvdep.Registry.modules"
  | .specNotDefinition n s => s!"the spec {n} is not a definition in {s}"
  | .specNotEncodable n => s!"the spec type of {n} is not encodable"
  | .flagged c fl => s!"{c} is {fl.text}"
  | .obligationNotProp o s => s!"the obligation {o} is not a Prop definition in {s}"
  | .obligationTwice o => s!"the obligation {o} is listed twice"
  | .abiNotDefinition a =>
    s!"the ABI shape {a} is not a definition in a Fvdep.Abi.V<x>_<y>_<z> module"
  | .abiNotBytes a =>
    s!"the ABI shape {a} does not take the spec to ByteArray → ByteArray or " ++
      "ByteArray → Option ByteArray"
  | .notImported m entry => s!"{m} is not imported by the entry module {entry}"
  | .compatNotEarlier v => s!"compat {v} is not an earlier listed version"
  | .compatOtherType v => s!"compat {v} has another spec type"
  | .closureHolds m => s!"its closure holds {m}"
  | .closureImports m => s!"its closure imports {m}"
  | .notRegularFile m p => s!"the closure module {m} is not a regular file at {p}"
  | .noticeNamesNothing => "the notice names no listed or removed entry"
  | .noticeReplacement v i =>
    s!"the notice replacement {v} is not a listed or removed version of {i}"
  | .noticeReason => "the notice reason must be 1 to 65536 UTF-8 bytes without control characters"
  | .removedListed => "the removed record is still listed"
  | .removedTwice => "the removed record is recorded twice"
  | .removedKind k => s!"the removed record must have kind {k.text}"
  | .removedDigest => "the removed digest must be 64 lowercase hex digits"
  | .removedLastCommit => "the removed lastCommit must be 40 lowercase hex digits"
  | .removedToolchain => "the removed toolchain must not be empty"
  | .removedUnnamed => "no notice names the removed record"
  | .unobserved w => s!"no {w} observed"
  | .algebraDiffers => "the profile algebra differs from fvdep's"
  | .algebraUndeclared c => s!"{c} is not declared in Fvdep.Profile.V1_0_0"
  | .profileModule M lib =>
    s!"its module {M} is not {lib}.Registry.Profiles.<Eco>.<Name…>.V<x>_<y>_<z>"
  | .holdsEntry M i => s!"{M} holds an entry of {i}"
  | .unlistedProfile p c => s!"its entry module {p} is not listed in {c}"
  | .notProfileEntry p => s!"{p} is not a profile entry module"
  | .bothAreas op => s!"{op} sits in both current areas"
  | .inventoryDiffers s => s!"its inventory differs from {s}'s"
  | .identityDiffers s => s!"its identity differs from {s}'s"
  | .publishedOps => "a published entry lists 1 to 64 operations"
  | .previewOps => "a preview lists at most 64 operations"
  | .emptyPreview => "an empty preview needs an earlier preview version"
  | .opName n => s!"the operation name {n} is not valid"
  | .opTwice op => s!"the operation {op} is listed twice"
  | .contractNotListed op c => s!"{op}: the contract {c} is not a listed operation entry"
  | .devCount op => s!"{op}: more than 31 deviations"
  | .devName op d => s!"{op}: the deviation name {d} is not valid"
  | .devTwice op d => s!"{op}: the deviation {d} is listed twice"
  | .uncoveredCount => "more than 1024 uncovered names"
  | .uncoveredName u => s!"the uncovered name {u} is not valid"
  | .uncoveredTwice u => s!"{u} is listed twice in uncovered"
  | .uncoveredOp u => s!"{u} is both an operation and uncovered"
  | .notPlain op c => s!"{op}: {c} is not a plain name"
  | .notInClosure op c => s!"{op}: {c} is not a definition in the entry's closure"
  | .hasLevels op c => s!"{op}: {c} has universe parameters"
  | .typeNotClosed op c => s!"{op}: the type of {c} is not closed"
  | .claimNotProp op c => s!"{op}: the claim {c} is not a Prop"
  | .claimTwice op c => s!"{op}: the claim {c} is named twice"
  | .opFlagged op c fl => s!"{op}: {c} is {fl.text}"
  | .specNotImported op s M =>
    s!"{op}: the contract's spec {s} is not imported by the entry module {M}"
  | .specArity op s => s!"{op}: the spec {s} takes neither one nor two arguments"
  | .modelArity op m k n => s!"{op}: the model {m} takes {k} arguments, its contract {n}"
  | .roleType op c role => s!"{op}: {c} does not have the type its role needs ({role})"
  | .notServable m => s!"{m} has a type the adapter protocol cannot serve"
  | .notExact c => s!"{c} does not state the exact relation fvdep builds"
  | .notWitness c d => s!"{c} does not state the witness of {d} fvdep builds"
  | .badArtifact => "the artifact is not sha256:<64 hex> or sha512:<128 hex>"
  | .badRuntime => "the runtime is not <name> <version>"
  | .optionCount => "more than 32 options"
  | .badOption o => s!"the option {o} is not <key>=<value>"
  | .optionKey k => s!"the option key {k} is repeated"
  | .optionOrder => "the options are not in byte order"
  | .noteCount => "more than 16 notes"
  | .badText f => s!"{f} must be 1 to 1024 bytes without control characters"

/-- A refusal: its subject (C9) + violation. -/
abbrev Found := String × Violation

/-- C9's line (before the line rule, applied at the output seam). -/
def render (f : Found) : String :=
  match f.2 with
  | .unobserved w => s!"Could not load the built library: no {w} observed for {f.1}."
  | v => s!"Library error: {f.1}: {v.reason}."

def subject (id version : String) : String := id ++ "@" ++ version

/-- A check: `none` when `ok`, else the violation. -/
def fail (ok : Bool) (v : Violation) : Option Violation := if ok then none else some v

/-! ## The rows, in C9 order -/

/-- C9: a listed entry in its canonical module whose file the facts do not show (load). -/
def observedFile (F : Facts) (e : Entry) : Option Violation :=
  match canonical? e with
  | some (m, v) =>
    fail (e.module != entryModule m v || F.entryFiles.contains (modulePath e.module))
      (.unobserved "entry file")
  | none => none

/-- V5's second reason: the observed application type is one of the byte shapes. -/
def abiTypeCheck (F : Facts) (a spec : Name) : Option Violation :=
  match abiTypeOf? F a spec with
  | none => some (.unobserved "ABI application type")
  | some none => some (.abiNotBytes a)
  | some (some t) => fail (alphaEq t bytesFn || alphaEq t bytesOptFn) (.abiNotBytes a)

/-- V6's first reason: an earlier (`Ids` order) listed version of the same id. -/
def compatEarlier (l : Lists) (e : Entry) (c : String) : Bool :=
  match EntryVersion.parse c, canonical? e with
  | some cv, some (_, v) => EntryVersion.cmp cv v == .lt && (listedAt? l e.id c).isSome
  | _, _ => false

/-- V6's second reason: the kernel finds the spec types defeq. -/
def compatTypeCheck (F : Facts) (l : Lists) (e : Entry) (c : String) : Option Violation :=
  match listedAt? l e.id c with
  | none => none
  | some old =>
    match defeqOf? F e.spec old.spec with
    | none => some (.unobserved "spec type comparison")
    | some b => fail b (.compatOtherType c)

/-- V5a's second row: the ABI shape's defining module inside the entry's closure `cl`. -/
def abiImported (F : Facts) (e : Entry) (cl : List Name) : Option Violation :=
  match e.abi with
  | some a =>
    match libDecl? F a with
    | some d => fail (cl.contains d.module) (.notImported d.module e.module)
    | none => none
  | none => none

/-- An entry's rows (index `i` in `modules`): V1 → V2 → V3 (reasons, then the flags in order) →
V4 → V5 → V5a → V6 → V7 → C4. -/
def entryChecks (F : Facts) (l : Lists) (i : Nat) (e : Entry) : List (Option Violation) :=
  let S := specModule e
  let r := reach F (e.spec :: e.abi.toList)
  let cl := closure F e.module
  [fail (ModuleId.parse e.id).isSome .idNotCanonical,
      fail (EntryVersion.parse e.version).isSome .versionNotCanonical,
      (match canonical? e with
      | some (m, v) => fail (e.module == entryModule m v) (.declaredIn e.module (entryModule m v))
      | none => none),
      fail (!(l.entries.take i).any fun x => x.id == e.id && x.version == e.version) .listedTwice,
      fail ((canonical? e).isSome && specIn F e.spec S) (.specNotDefinition e.spec S),
      fail (encodable F e.spec) (.specNotEncodable e.spec)] ++
    Flag.all.map (fun fl => (least (r.filter (carries F fl))).map (.flagged · fl)) ++
    [(e.obligations.find? fun o => !((canonical? e).isSome && propIn F o S)).map
        (.obligationNotProp · S),
      (firstRepeat e.obligations).map .obligationTwice,
      (match e.abi with
      | some a => fail (abiShape F a) (.abiNotDefinition a)
      | none => none),
      (match e.abi with
      | some a => abiTypeCheck F a e.spec
      | none => none),
      fail (cl.contains S) (.notImported S e.module), abiImported F e cl,
      (match e.compat with
      | some c => fail (compatEarlier l e c) (.compatNotEarlier c)
      | none => none),
      (match e.compat with
      | some c => compatTypeCheck F l e c
      | none => none),
      (least (cl.filter fun m => !holdsOk e.module m)).map .closureHolds,
      (least (cl.flatMap (badImports F))).map .closureImports,
      (least (cl.filter fun m => !regularFile F m)).map fun m => .notRegularFile m (modulePath m)]

/-- U11 B1: a registry id's class — an operation id when it parses as one, else a profile id (the
index's `entryIdOf` rule). -/
def classOf (id : String) : Kind := if (ModuleId.parse id).isSome then .operation else .profile

/-- U11 B2 + B3: (id, version) listed by a row of the id's class — an operation entry, or a profile
entry of either area. -/
def listedAs (l : Lists) (id version : String) : Bool :=
  match classOf id with
  | .operation => l.entries.any fun e => e.id == id && e.version == version
  | .profile => (l.profiles ++ l.previews).any fun p => p.id == id && p.version == version

/-- V8 (U11 B2): a listed (by a row of its class) or removed (id, version). -/
def known (l : Lists) (id version : String) : Bool :=
  listedAs l id version || l.removed.any fun r => r.id == id && r.version == version

def noticeChecks (l : Lists) (n : Notice) : List (Option Violation) :=
  [fail (known l n.id n.version) .noticeNamesNothing,
    (match n.replacement with
    | some r => fail (r != n.version && known l n.id r) (.noticeReplacement r n.id)
    | none => none),
    fail (FvdepCore.Doc.isText 65536 n.reason) .noticeReason]

/-- V9 (U11 B3; record `k` of `removed`): listed by no row of its class, recorded once, its kind =
its id's class, then its fields + a notice. -/
def removedChecks (l : Lists) (k : Nat) (r : Removed) : List (Option Violation) :=
  [fail (!listedAs l r.id r.version) .removedListed,
    fail (!(l.removed.take k).any fun x => x.id == r.id && x.version == r.version) .removedTwice,
    fail (r.kind == classOf r.id) (.removedKind (classOf r.id)),
    fail (FvdepCore.Doc.isDigest r.digest) .removedDigest,
    fail (Commit.parse r.lastCommit).isSome .removedLastCommit,
    fail (!r.toolchain.isEmpty) .removedToolchain,
    fail (l.notices.any fun n => n.id == r.id && n.version == r.version) .removedUnnamed]

/-- `Dep` → `dep`, `EncodeUrl` → `encode_url` (an id segment from its Lean module part). -/
def decamel (s : String) : String :=
  String.ofList <|
    (s.toList.foldl
        (fun (acc : List Char × Bool) c =>
          if c.isUpper then (c.toLower :: (if acc.2 then acc.1 else '_' :: acc.1), false)
          else (c :: acc.1, false))
        ([], true)).1.reverse

/-- The id + version an entry file's path spells (`Fvdep/Registry/<Dep>/<Op>/V<x>_<y>_<z>.lean`),
else the path itself. Domain = the entry files on disk (`Facts.entryFiles`: `V*.lean` paths alone):
the last five characters dropped are `.lean` there, unchecked. -/
def spelled (p : String) : String :=
  match p.splitOn "/" with
  | ["Fvdep", "Registry", dep, op, file] =>
    match file.toList with
    | 'V' :: rest =>
      let v := (rest.take (rest.length - 5)).map fun c => if c == '_' then '.' else c
      subject (decamel dep ++ "." ++ decamel op) (String.ofList v)
    | _ => p
  | _ => p

/-- Paths in UTF-8 byte order. -/
def sortPaths (ps : List String) : List String := ps.mergeSort fun a b => !lexLt b.toList a.toList

/-! ## U10 P: profile entries (contract `docs/contracts/U10-profiles.md` P0–P10 + P·R) -/

/-- P6 + P9: the libraries a profile entry's constants + closure come from (the walk follows both:
a preview module in a published entry's closure = P9's refusal). -/
def profileLibs : List Name := [`Fvdep, `FvdepPreview]

/-- An area's library (`pre` = the preview area). -/
def areaLib (pre : Bool) : String := if pre then "FvdepPreview" else "Fvdep"

/-- An area's list constant. -/
def areaList (pre : Bool) : String := areaLib pre ++ ".Registry.profiles"

/-- P0's subject. -/
def algebraSubject : String := "Fvdep.Profile.V1_0_0"

/-- P0: the algebra file = fvdep's embedded bytes (no observation = load), then each constant
declared in its module. -/
def p0Checks (F : Facts) : List (Option Violation) :=
  (match F.algebraFile with
    | some b => fail (decide (b = algebraText.toUTF8)) .algebraDiffers
    | none => some (.unobserved "algebra file")) ::
    algebraConsts.map fun c =>
      fail (F.decls.any fun d => d.name == c && d.module == algebraModule) (.algebraUndeclared c)

/-- P1's form (R3 for the area `lib`): `<lib>.Registry.Profiles`, ≥ 2 components
`[A-Z][A-Za-z0-9]*`, a canonical entry version's `V<x>_<y>_<z>`, ≤ 1,024 bytes spelled; `<P>`'s
first component = the id's ecosystem capitalized (a canonical id), the last = the entry's version
(a canonical version). -/
def profileModuleOk (lib : String) (e : ProfileEntry) : Bool :=
  match strComps e.module with
  | some (a :: r :: p :: rest) =>
    a == lib && r == "Registry" && p == "Profiles" && decide (3 ≤ rest.length) &&
      rest.dropLast.all (fun c => isUpperComp c.toList) &&
      rest.getLast?.any (fun c => isVPart c.toList) &&
      decide ((".".intercalate (a :: r :: p :: rest)).utf8ByteSize ≤ 1024) &&
      (!isPackageId e.id || rest.head?.any fun c => c.toList == capitalized (ecoOf e.id)) &&
      match EntryVersion.parse e.version with
      | some v => rest.getLast?.any fun c => c.toList == vPart v
      | none => true
  | _ => false

/-- R3's `<P>` of an entry module: its components between `Profiles` + the version. -/
def pOf (M : Name) : List String :=
  match strComps M with
  | some (_ :: _ :: _ :: rest) => rest.dropLast
  | _ => []

/-- P1 + P2 + P3 of the entry at position `j` of `all` (the published list, then the preview
list). -/
def p13Checks (F : Facts) (all : List ProfileEntry) (pre : Bool) (j : Nat) (e : ProfileEntry) :
    List (Option Violation) :=
  let earlier := all.take j
  [fail (profileModuleOk (areaLib pre) e) (.profileModule e.module (areaLib pre)),
    fail (!earlier.any fun x => x.module == e.module) .listedTwice,
    earlier.findSome?
      (fun x =>
        fail ((pOf x.module == pOf e.module) == (x.id == e.id)) (.holdsEntry x.module x.id)),
    fail (F.profileFiles.contains (modulePath e.module)) (.unobserved "entry file"),
    fail (isPackageId e.id) .idNotCanonical,
    fail (EntryVersion.parse e.version).isSome .versionNotCanonical,
    fail (!earlier.any fun x => x.id == e.id && x.version == e.version) .listedTwice]

/-- Entry-version order on texts (an unparseable text is never ordered). -/
def verLt (a b : String) : Bool :=
  match EntryVersion.parse a, EntryVersion.parse b with
  | some x, some y => x.cmp y == .lt
  | _, _ => false

/-- No entry of `x`'s id in `es` has a greater version. -/
def latestOf (es : List ProfileEntry) (x : ProfileEntry) : Bool :=
  !es.any fun y => y.id == x.id && verLt x.version y.version

/-- P4: the current published entry of an id (its latest published version; the first such). -/
def currentPub? (l : Lists) (id : String) : Option ProfileEntry :=
  l.profiles.find? fun p => p.id == id && latestOf l.profiles p

/-- P4: the current published entry `e` is checked against, when `e` is the current preview (a
preview listing ≥ 1 operation, the latest preview version of its id). -/
def currentAgainst? (l : Lists) (pre : Bool) (e : ProfileEntry) : Option ProfileEntry :=
  if pre && !e.operations.isEmpty && latestOf l.previews e then currentPub? l e.id else none

/-- An entry's inventory: its operation names + its uncovered names. -/
def invOf (e : ProfileEntry) : List String := e.operations.map (·.name) ++ e.uncovered

/-- P4 (subject = the current preview). -/
def p4Checks (l : Lists) (pre : Bool) (e : ProfileEntry) : List (Option Violation) :=
  let cur := currentAgainst? l pre e
  [cur.bind fun p =>
      e.operations.findSome? fun o =>
        fail (!p.operations.any (·.name == o.name)) (.bothAreas o.name),
    cur.bind fun p =>
      fail ((invOf p).all (invOf e).contains && (invOf e).all (invOf p).contains)
        (.inventoryDiffers (subject p.id p.version)),
    cur.bind fun p =>
      fail (p.artifact == e.artifact && p.runtime == e.runtime && p.options == e.options)
        (.identityDiffers (subject p.id p.version))]

/-- P5: the listed operation entry a contract names (`<id>@<version>`, both canonical). -/
def contractOf? (l : Lists) (c : String) : Option Entry :=
  l.entries.find? fun x => (canonical? x).isSome && subject x.id x.version == c

/-- P5. -/
def p5Checks (l : Lists) (pre : Bool) (e : ProfileEntry) : List (Option Violation) :=
  let n := e.operations.length
  [fail (pre || (decide (1 ≤ n) && decide (n ≤ 64))) .publishedOps,
    fail (!pre || decide (n ≤ 64)) .previewOps,
    fail (!pre || n != 0 || l.previews.any fun x => x.id == e.id && verLt x.version e.version)
      .emptyPreview,
    e.operations.findSome? (fun o => fail (isOpName o.name) (.opName o.name)),
    (firstRepeatBy id (e.operations.map (·.name))).map .opTwice,
    e.operations.findSome?
      (fun o => fail (contractOf? l o.contract).isSome (.contractNotListed o.name o.contract)),
    e.operations.findSome? (fun o => fail (decide (o.deviations.length ≤ 31)) (.devCount o.name)),
    e.operations.findSome?
      (fun o => o.deviations.findSome? fun d => fail (isDevName d.name) (.devName o.name d.name)),
    e.operations.findSome?
      (fun o => (firstRepeatBy id (o.deviations.map (·.name))).map (.devTwice o.name)),
    fail (decide (e.uncovered.length ≤ 1024)) .uncoveredCount,
    e.uncovered.findSome? (fun u => fail (FvdepCore.Doc.isText 256 u) (.uncoveredName u)),
    (firstRepeatBy id e.uncovered).map .uncoveredTwice,
    e.uncovered.findSome? (fun u => fail (!e.operations.any (·.name == u)) (.uncoveredOp u))]

/-- An operation's named constants in R1's field order (its deviations' after its own), each with
whether it is a claim. -/
def opConsts (o : ProfileOp) : List (Name × Bool) :=
  [(o.model, false), (o.domain, false), (o.input, false), (o.output, false), (o.samples, false),
      (o.claim, true)] ++
    o.deviations.flatMap fun d =>
      [(d.guard, false), (d.behaviour, false), (d.witness, false), (d.claim, true)]

/-- An entry's named constants, in record order, each with its operation's name. -/
def entryConsts (e : ProfileEntry) : List (String × Name × Bool) :=
  e.operations.flatMap fun o => (opConsts o).map fun c => (o.name, c.1, c.2)

/-- P6's code constants of an operation (every named constant but the claims). -/
def codeConsts (o : ProfileOp) : List Name := ((opConsts o).filter fun c => !c.2).map (·.1)

/-- P6 (b): a definition of the libraries declared in a module of the closure `cl`. -/
def inClosure (F : Facts) (cl : List Name) (c : Name) : Bool :=
  match libDeclIn? F profileLibs c with
  | some d => d.kind == .defn && cl.contains d.module
  | none => false

/-- P6 (entry module `M`, closure `cl`). -/
def p6Checks (F : Facts) (l : Lists) (cl : List Name) (e : ProfileEntry) :
    List (Option Violation) :=
  let cs := entryConsts e
  [cs.findSome? (fun c => fail (isPlainName c.2.1) (.notPlain c.1 c.2.1)),
      cs.findSome? (fun c => fail (inClosure F cl c.2.1) (.notInClosure c.1 c.2.1)),
      cs.findSome?
        (fun c =>
          fail ((libDeclIn? F profileLibs c.2.1).all (·.levelParams.isEmpty))
            (.hasLevels c.1 c.2.1)),
      cs.findSome?
        (fun c =>
          fail ((libDeclIn? F profileLibs c.2.1).all (closedAt ·.type 0))
            (.typeNotClosed c.1 c.2.1)),
      cs.findSome?
        (fun c =>
          fail (!c.2.2 || (libDeclIn? F profileLibs c.2.1).all (alphaEq ·.type (.sort .zero)))
            (.claimNotProp c.1 c.2.1)),
      (firstRepeatBy (·.2.1) (cs.filter (·.2.2))).map fun c => .claimTwice c.1 c.2.1] ++
    e.operations.flatMap
      (fun o =>
        Flag.all.map fun fl =>
          (least ((reachIn F profileLibs (codeConsts o)).filter (carriesIn F profileLibs fl))).map
            (.opFlagged o.name · fl)) ++
    [e.operations.findSome? fun o =>
        (contractOf? l o.contract).bind fun x =>
          (libDecl? F x.spec).bind fun d =>
            fail (cl.contains d.module) (.specNotImported o.name x.spec e.module)]

/-- The contract's spec of an operation + its observed type. -/
def specType? (F : Facts) (l : Lists) (o : ProfileOp) : Option (Name × Expr) :=
  (contractOf? l o.contract).bind fun x => (libDecl? F x.spec).map fun d => (x.spec, d.type)

/-- The model's observed type. -/
def modelType? (F : Facts) (o : ProfileOp) : Option Expr :=
  (libDeclIn? F profileLibs o.model).map (·.type)

/-- P7's shape of an operation (its arity clauses over the observed types). -/
def shape? (F : Facts) (l : Lists) (o : ProfileOp) : Option Shape :=
  match specType? F l o, modelType? F o with
  | some (_, st), some mt => shapeOf mt st
  | _, _ => none

/-- P7: each role constant of an operation (R1's field order, its deviations' after its own), its
role + the type the role needs. -/
def roles (s : Shape) (o : ProfileOp) : List (Name × String × Expr) :=
  [(o.domain, "domain", domainTy s), (o.input, "input", inputTy s),
      (o.output, "output", outputTy s), (o.samples, "samples", samplesTy s)] ++
    o.deviations.flatMap fun d =>
      [(d.guard, "guard", guardTy s), (d.behaviour, "behaviour", behaviourTy s),
        (d.witness, "witness", witnessTy s)]

/-- P7. -/
def p7Checks (F : Facts) (l : Lists) (e : ProfileEntry) : List (Option Violation) :=
  [e.operations.findSome?
      (fun o => (specType? F l o).bind fun p => fail (specArity p.2) (.specArity o.name p.1)),
    e.operations.findSome?
      (fun o =>
        (specType? F l o).bind fun p =>
          (modelType? F o).bind fun mt =>
            fail (!specArity p.2 || (arrows mt).1.length == (arrows p.2).1.length)
              (.modelArity o.name o.model (arrows mt).1.length (arrows p.2).1.length)),
    e.operations.findSome?
      (fun o =>
        (shape? F l o).bind fun s =>
          (roles s o).findSome? fun r =>
            fail ((libDeclIn? F profileLibs r.1).all (alphaEq ·.type r.2.2))
              (.roleType o.name r.1 r.2.1)),
    e.operations.findSome?
      (fun o =>
        (modelType? F o).bind fun mt =>
          fail (FvdepCore.Protocol.sigOf mt).isSome (.notServable o.model))]

/-- S's statements of an operation (`none`: P7 refused). -/
def built? (F : Facts) (l : Lists) (o : ProfileOp) : Option (Expr × List Expr) :=
  match specType? F l o, modelType? F o with
  | some (spec, st), some mt => build o spec mt st
  | _, _ => none

/-- A claim's value. -/
def claimValue? (F : Facts) (c : Name) : Option Expr := (libDeclIn? F profileLibs c).bind (·.value)

/-- P8: every operation's exact claim, then every deviation's witness claim. -/
def p8Checks (F : Facts) (l : Lists) (e : ProfileEntry) : List (Option Violation) :=
  [e.operations.findSome?
      (fun o =>
        (built? F l o).bind fun b =>
          fail ((claimValue? F o.claim).any (alphaEq · b.1)) (.notExact o.claim)),
    e.operations.findSome?
      (fun o =>
        (built? F l o).bind fun b =>
          (o.deviations.zip b.2).findSome? fun p =>
            fail ((claimValue? F p.1.claim).any (alphaEq · p.2)) (.notWitness p.1.claim p.1.name))]

/-- P9: what a profile entry `M`'s closure may hold: `M`, `Fvdep.Registry.ProfileTypes.V1`,
versioned `Fvdep` modules (+ `FvdepPreview`'s for a preview). -/
def profileHoldsOk (pre : Bool) (M m : Name) : Bool :=
  m == M || m == `Fvdep.Registry.ProfileTypes.V1 ||
    (versionedName m && (m.getRoot == `Fvdep || (pre && m.getRoot == `FvdepPreview)))

/-- P9: an import inside Init, Std + the two libraries. -/
def profileImportOk (i : Name) : Bool :=
  let r := i.getRoot
  r == `Init || r == `Std || r == `Fvdep || r == `FvdepPreview

/-- P9: a closure module's imports outside Init, Std + the two libraries. -/
def profileBadImports (F : Facts) (m : Name) : List Name :=
  match modFacts? F m with
  | some x => x.imports.filter fun i => !profileImportOk i
  | none => []

/-- P9 (closure `cl`). -/
def p9Checks (F : Facts) (pre : Bool) (cl : List Name) (e : ProfileEntry) :
    List (Option Violation) :=
  [(least (cl.filter fun m => !profileHoldsOk pre e.module m)).map .closureHolds,
    (least (cl.flatMap (profileBadImports F))).map .closureImports,
    (least (cl.filter fun m => !regularFile F m)).map fun m => .notRegularFile m (modulePath m)]

/-- P10: an option = `<key>=<value>` without a Unicode `Cc` (the index's option rule). -/
def optionOk (o : String) : Bool := isOption o && !o.toList.any FvdepCore.Doc.isControl

/-- P10's texts in order: each note (`note <i>`, 1-based), then per operation `api`, `modelSays`,
`domainSays`, `adapterSays` + its deviations' `says`. -/
def textFields (e : ProfileEntry) : List (String × String) :=
  e.notes.zipIdx.map (fun p => ("note " ++ toString (p.2 + 1), p.1)) ++
    e.operations.flatMap fun o =>
      [(o.name ++ ": api", o.api), (o.name ++ ": modelSays", o.modelSays),
          (o.name ++ ": domainSays", o.domainSays), (o.name ++ ": adapterSays", o.adapterSays)] ++
        o.deviations.map fun d => (o.name ++ ": " ++ d.name ++ ": says", d.says)

/-- P10. -/
def p10Checks (e : ProfileEntry) : List (Option Violation) :=
  [fail (isArtifact e.artifact) .badArtifact, fail (isRuntime e.runtime) .badRuntime,
    fail (decide (e.options.length ≤ 32)) .optionCount,
    e.options.findSome? (fun o => fail (optionOk o) (.badOption o)),
    (firstRepeatBy keyOf e.options).map (fun o => .optionKey (String.ofList (keyOf o))),
    fail (FvdepCore.Doc.ascendingStrs e.options) .optionOrder,
    fail (decide (e.notes.length ≤ 16)) .noteCount,
    (textFields e).findSome? (fun f => fail (FvdepCore.Doc.isText 1024 f.2) (.badText f.1))]

/-- A profile entry's rows (area `pre`, position `j` in the published list, then the preview list):
P1 → … → P10. -/
def profileChecks (F : Facts) (l : Lists) (pre : Bool) (j : Nat) (e : ProfileEntry) :
    List (Option Violation) :=
  let cl := closureIn F profileLibs e.module
  p13Checks F (l.profiles ++ l.previews) pre j e ++ p4Checks l pre e ++ p5Checks l pre e ++
    p6Checks F l cl e ++
    p7Checks F l e ++
    p8Checks F l e ++
    p9Checks F pre cl e ++
    p10Checks e

/-- A `V*.lean` file name. -/
def vFile (f : String) : Bool := f.startsWith "V" && f.endsWith ".lean"

/-- P1's unlisted-file rule for a path under the two profile trees: `some (some pre)` = an R3
entry-path form file of area `pre` (`Fvdep/Registry/Profiles/<A>/<B>…/V*.lean`, ≥ 2 directories
after `Profiles`; `FvdepPreview/Registry/Profiles/**/V*.lean`); `some none` = another `.lean` file
under `FvdepPreview/Registry/Profiles/`; `none` = no P1 rule (U4 V2's depth-3 files included). -/
def profilePath (p : String) : Option (Option Bool) :=
  match p.splitOn "/" with
  | "Fvdep" :: "Registry" :: "Profiles" :: rest =>
    if decide (3 ≤ rest.length) && rest.getLast?.any vFile then some (some false) else none
  | "FvdepPreview" :: "Registry" :: "Profiles" :: rest =>
    if rest.getLast?.any vFile then some (some true)
    else if rest.getLast?.any (·.endsWith ".lean") then some none else none
  | _ => none

/-- P1's unlisted profile entry files (path byte order; subject = the path). -/
def unlistedProfiles (F : Facts) (l : Lists) : List (Option Found) :=
  (sortPaths F.profileFiles).map fun p =>
    match profilePath p with
    | some (some pre) =>
      (fail ((l.profiles ++ l.previews).any (modulePath ·.module == p))
            (.unlistedProfile p (areaList pre))).map
        (p, ·)
    | some none => some (p, .notProfileEntry p)
    | none => none

/-- Every row of the registry lists, in C9 order: the entries' observed files; each entry's rows
(`modules` order); the unlisted entry files (path order); `notices`; `removed`; U10 P0 (when a
profile is listed); each published profile's rows, then each preview's (registry order); the
unlisted profile entry files (path order). -/
def checks (F : Facts) (l : Lists) : List (Option Found) :=
  l.entries.map (fun e => (observedFile F e).map (subject e.id e.version, ·)) ++
    (l.entries.zipIdx.flatMap fun p =>
      (entryChecks F l p.2 p.1).map (·.map (subject p.1.id p.1.version, ·))) ++
    (sortPaths F.entryFiles).map
      (fun p =>
        if l.entries.any (modulePath ·.module == p) then none else some (spelled p, .unlisted p)) ++
    l.notices.flatMap (fun n => (noticeChecks l n).map (·.map (subject n.id n.version, ·))) ++
    (l.removed.zipIdx.flatMap fun p =>
      (removedChecks l p.2 p.1).map (·.map (subject p.1.id p.1.version, ·))) ++
    (if l.profiles.isEmpty && l.previews.isEmpty then []
    else (p0Checks F).map (·.map (algebraSubject, ·))) ++
    (l.profiles.zipIdx.flatMap fun p =>
      (profileChecks F l false p.2 p.1).map (·.map (subject p.1.id p.1.version, ·))) ++
    (l.previews.zipIdx.flatMap fun p =>
      (profileChecks F l true (l.profiles.length + p.2) p.1).map
        (·.map (subject p.1.id p.1.version, ·))) ++
    unlistedProfiles F l

/-- C3 + C9: the first violation of the registry lists, `none` when every rule holds. -/
def validate (F : Facts) (l : Lists) : Option Found := ((checks F l).filterMap id).head?

end FvdepCore.Index.Rules

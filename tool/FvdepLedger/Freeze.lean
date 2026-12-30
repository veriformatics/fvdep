import Lean

/-! Q2's freeze digest (contract `docs/contracts/U6-profile.md` Q2; gate stage `coverage`, through
`fvdep-ledger --check … --freeze <record>`; U7 V3's verification profile + U9 S9's C shim reuse it:
`verificationSpec`, `clibSpec`): one hash over the profile's normative content — the
deep roots (every constant of the profile's spec modules + its table + types modules, the
converter's cap logic, I1's presence read, the recipes + their options, `profileId`) hashed by
type + value, each constant they reach in a profile module (`FvdepCore.Profile*`,
`FvdepAudit.Profile*`, `FvdepIO.Parse`) likewise, every other reached constant by name alone
(toolchain + shared codecs: their own claims + the toolchain commit cover them); a recursive
`partial def` = an opaque constant ⇒ its `_unsafe_rec` companion's value is hashed too; + the
claim statements' own terms (shallow: a claim names the implementation it constrains, whose
refactors leave the profile unchanged) + the toolchain's commit. `Expr.hash` ignores binder
names + docstrings: an alpha-renaming or a comment edit keeps the digest. A change without a new
version id → `ledger: profile: freeze: …`. -/

open Lean

namespace FvdepLedger.Freeze

/-- Modules whose constants are the profile's own: hashed by body when reached. -/
def profileModule (m : Name) : Bool :=
  [`FvdepCore.Profile, `FvdepAudit.Profile, `FvdepIO.Parse].any fun p => p.isPrefixOf m

/-- Modules every constant of which is a deep root. -/
def rootModules : List Name :=
  [`FvdepAudit.Profile.Walk.Spec, `FvdepAudit.Profile.Stage.Spec, `FvdepAudit.Profile.Barrier.Spec,
    `FvdepAudit.Profile.Spec, `FvdepCore.Profile.Table, `FvdepCore.Profile.Types]

/-- Named deep roots: the converter's cap logic + tie order, I1's presence read + its path rule,
the recipes + their options, T's cut as specified, the id. -/
def rootNames : List Name :=
  [`FvdepIO.Parse.loop, `FvdepIO.Parse.capAt, `FvdepIO.Parse.convert, `FvdepIO.Parse.optionsOf,
    `FvdepIO.Parse.presence, `FvdepIO.Parse.oleanAt, `FvdepCore.Build.consumer,
    `FvdepCore.Build.library, `FvdepCore.Build.libraryOptions, `FvdepCore.Profile.Role.recipe,
    `FvdepAudit.Line.Spec.cut, `FvdepCore.Profile.profileId]

/-- The claim statements: shallow roots. -/
def claimNamespace : Name := `FvdepLedger.Rows.ProfileClaims

/-- The module holding `n`. (`env.header.moduleNames` maps the whole module list at every call.) -/
def moduleOf (env : Environment) (n : Name) : Option Name :=
  env.getModuleIdxFor? n |>.bind fun i => env.header.modules[i.toNat]?.map (·.module)

/-- A constant's hashed terms: its type, its value (an opaque's + its `_unsafe_rec` companion's). -/
def terms (env : Environment) (n : Name) : List Expr :=
  match env.find? n with
  | some (.defnInfo d) => [d.type, d.value]
  | some (.opaqueInfo o) =>
    match env.find? (n ++ `_unsafe_rec) with
    | some (.defnInfo d) => [o.type, o.value, d.type, d.value]
    | _ => [o.type, o.value]
  | some (.thmInfo t) => [t.type]
  | some ci => [ci.type]
  | none => []

/-- The digest over `deep` (closure inside profile modules) + `shallow` (own terms alone); a
closure past `bound` steps fails closed (a digest over part of it would vouch for less). -/
def digest (env : Environment) (deep shallow : List Name) (bound : Nat := 1000000)
    (own : Name → Bool := profileModule) : Except String UInt64 :=
  Id.run do
    let mut seen : NameSet := {}
    let mut todo := deep
    let mut lines : Array (Name × UInt64) := #[]
    let mut steps := 0
    while !todo.isEmpty && steps < bound do
      steps := steps + 1
      match todo with
      | [] =>
        pure ()
      | n :: rest =>
        todo := rest
        unless seen.contains n do
          seen := seen.insert n
          let bodied := deep.contains n || (moduleOf env n).any own
          if bodied then
            let ts := terms env n
            lines := lines.push (n, ts.foldl (fun h e => mixHash h e.hash) 7)
            for e in ts do
              for c in e.getUsedConstants do
                unless seen.contains c do
                  todo := c :: todo
            if (env.find? (n ++ `_unsafe_rec)).isSome then
              todo := (n ++ `_unsafe_rec) :: todo
          else
            lines := lines.push (n, 0)
    if !todo.isEmpty then
      return .error s!"the closure passes {bound} steps"
    for n in shallow do
      lines := lines.push (`shallow ++ n, (terms env n).foldl (fun h e => mixHash h e.hash) 11)
    let sorted := lines.qsort fun a b => a.1.toString < b.1.toString
    return .ok (sorted.foldl (fun h x => mixHash (mixHash h (hash x.1)) x.2) (hash Lean.githash))

/-- One frozen profile: its id constant (a string literal), the modules whose constants are its own
(hashed by body when reached), its deep-root modules + names, its claim namespaces (shallow). -/
structure Spec where
  idConst : Name
  own : Name → Bool
  rootMods : List Name
  roots : List Name
  claims : List Name

/-- U6 Q2: the implementation profile. -/
def profileSpec : Spec :=
  { idConst := `FvdepCore.Profile.profileId
    own := profileModule
    rootMods := rootModules
    roots := rootNames
    claims := [claimNamespace] }

/-- U7 V3: the verification profile — the value (pins, deadlines, W, the allowlist, G5's list, the
canary digest), K's table + texts + step layout (+ the per-file cap + the helper's exit rule it
reads, + U2's kernel order K1 runs + V2 prints) + NanoDa's config, the request K hands the shared
package (`Recheck`) + that package's code as far as its re-check reaches it (`FvaRecheck` = own:
hashed by body as built, never by its names or its release tag alone) + the launch it is given
(`FvdepIO.Judge`'s `Phase.*`, `Store.*`, `keptName`, `toolsOf`, `runWith`, `outOf`), J's stages
+ J3's export roots, P4's export request (`stepCommand`'s argv, `exportSrc`'s staged roots,
`exportRequestImports`' order, the export cap), the reader (X), S/G/A's code (the statement kinds
included) + G1's inventory, K5's key + memo (`FvdepCore.Judge.Reuse`), admission's statement policy
(Part B B·Q2: which statements an entry states, each one's request, template + challenge key, the
candidate + phase-1/2 export roots; `FvdepCore.Admit` = own, so the helpers they reach hash by
body), the claims' spec modules (deep: a spec edit changes what a claim says) + their statements;
the IO interpreter (residue) + the admission plan's order (its own claims, `AdmitClaims`) outside
it. -/
def verificationSpec : Spec :=
  { idConst := `FvdepCore.Judge.verificationId
    own := fun m =>
      [`FvdepCore.Judge, `FvdepAudit.Judge, `FvdepCore.Export, `FvdepAudit.Export, `FvdepCore.Admit,
            `FvaRecheck].any
        fun p => p.isPrefixOf m
    rootMods :=
      [`FvdepCore.Judge.Profile, `FvdepCore.Judge.Kernel, `FvdepCore.Judge.Plan,
        `FvdepCore.Judge.Statement, `FvdepCore.Judge.Graph, `FvdepCore.Judge.Axioms,
        `FvdepCore.Judge.Compare, `FvdepCore.Judge.View, `FvdepCore.Judge.Template,
        `FvdepCore.Judge.Reuse, `FvdepCore.Judge.Recheck, `FvdepCore.Export, `FvdepAudit.Judge.Spec,
        `FvdepAudit.Judge.Statement.Spec, `FvdepAudit.Judge.Graph.Spec,
        `FvdepAudit.Judge.Kernel.Spec, `FvdepAudit.Export.Spec]
    roots :=
      [`FvdepCore.Judge.verification, `FvdepCore.Judge.verificationId,
        `FvdepCore.Sandbox.Limits.fileCap, `FvdepCore.Sandbox.Limits.exportCap,
        `FvdepCore.Phase.Child.helperExit, `FvdepIO.Phase.stepCommand,
        `FvdepIO.Phase.exportRequestImports, `FvdepIO.Phase.exportSrc, `FvdepCore.Evidence.kernels,
        `FvdepCore.Admit.Stmt, `FvdepCore.Admit.statementsOf, `FvdepCore.Admit.requestOf,
        `FvdepCore.Admit.templateOf, `FvdepCore.Admit.keyOf, `FvdepCore.Admit.candidateRoots,
        `FvdepCore.Admit.Plan.roots1, `FvdepCore.Admit.Plan.roots2, `FvaRecheck.recheck,
        `FvaRecheck.toAttempt, `FvaRecheck.classifyWhy, `FvaRecheck.Regex.searchBytes,
        `FvdepIO.Judge.Phase.reuseKey, `FvdepIO.Judge.Phase.run, `FvdepIO.Judge.Phase.launch,
        `FvdepIO.Judge.Phase.effects, `FvdepIO.Judge.keptName, `FvdepIO.Judge.Store.read,
        `FvdepIO.Judge.Store.write, `FvdepIO.Judge.outOf, `FvdepIO.Judge.runWith,
        `FvdepIO.Judge.toolsOf]
    claims :=
      [`FvdepLedger.Rows.ExportClaims, `FvdepLedger.Rows.JudgeClaims,
        `FvdepLedger.Rows.StatementClaims, `FvdepLedger.Rows.GraphClaims,
        `FvdepLedger.Rows.KernelClaims, `FvdepLedger.Rows.JudgePlanClaims,
        `FvdepLedger.Rows.JudgeReuseClaims] }

/-- U9 S9: the C shim's identity `fvdep/c-shim/2` — the helper + stub sources (`c/clib/`, embedded
by `FvdepCore.CLib.Shim`), the header template (H1), recipe `fvdep/c-build/1` (the commands, the
step helper's sequence, C3's verdict + deadline), the binding rule (Q) + the result class the stub
takes, P's pins (P2's manifest, P1's + P2's stop rules) + the C step's IO that applies them (P2's
observation, the view's key, validity + staging, the step's binds + U5's compile environment), the
claims on S7's names, Q + P2 (their statements); the view's K3 locking (`resolve`) + the build
record (H2: its own schema) outside it. -/
def clibSpec : Spec :=
  { idConst := `FvdepCore.CLib.shimId
    own := fun m => [`FvdepCore.CLib, `FvdepIO.CLib].any fun p => p.isPrefixOf m
    rootMods := [`FvdepCore.CLib.Shim, `FvdepCore.CLib.Recipe, `FvdepCore.CLib.Native]
    roots :=
      [`FvdepCore.CLib.shimId, `FvdepCore.CLib.recipeId, `FvdepCore.CLib.headerText,
        `FvdepCore.CLib.qualify, `FvdepCore.CLib.resultClass, `FvdepCore.CLib.fingerprintStop,
        `FvdepCore.CLib.nativeStop, `FvdepIO.CLib.observe, `FvdepIO.CLib.viewKey,
        `FvdepIO.CLib.valid, `FvdepIO.CLib.stage, `FvdepIO.CLib.step, `FvdepIO.CLib.build,
        `FvdepCore.Build.compileEnv]
    claims :=
      [`FvdepLedger.Rows.CLibClaims.stemExact, `FvdepLedger.Rows.CLibClaims.qualifyExact,
        `FvdepLedger.Rows.CLibClaims.clibPinExact] }

/-- U21 W6: the WebAssembly runtime's identity — `c/wasm/**` (embedded), the text around a slice +
the entry's line per program, the recipe's commands, the pins of the toolchain's files (every header
that the C step can open, clang + wasm-ld: `FvdepCore.CLib.Native`). What a slice holds = the
slicer's claims, not this record. -/
def wasmSpec : Spec :=
  { idConst := `FvdepCore.Wasm.runtimeId
    own := fun m => [`FvdepCore.Wasm.Runtime, `FvdepCore.Wasm.Build].contains m
    rootMods := [`FvdepCore.Wasm.Runtime, `FvdepCore.CLib.Native]
    roots :=
      [`FvdepCore.Wasm.runtimeId, `FvdepCore.Wasm.recipeId, `FvdepCore.Wasm.Build.quiet,
        `FvdepCore.Wasm.Build.text, `FvdepCore.Wasm.Build.table, `FvdepCore.Wasm.Build.unit,
        `FvdepCore.Wasm.Build.compile, `FvdepCore.Wasm.Build.link,
        `FvdepCore.Wasm.Slice.Cut.entries]
    claims := [] }

/-- A profile's id (its id constant's string literal) + its digest, or why they cannot be read. -/
def currentOf (env : Environment) (sp : Spec) : Except String (String × String) := do
  let some (.defnInfo d) := env.find? sp.idConst
    | throw s!"{sp.idConst} not found"
  let .lit (.strVal id) := d.value.consumeMData
    | throw s!"{sp.idConst} is not a string literal"
  let consts :=
    env.constants.fold (init := #[]) fun acc n _ =>
      if (moduleOf env n).any (sp.rootMods.contains ·) then acc.push n else acc
  let deep := consts.toList ++ sp.roots
  for n in deep do
    unless env.contains n do
      throw s!"root {n} not found"
  let shallow :=
    (env.constants.fold (init := #[]) fun acc n _ =>
        if sp.claims.any (·.isPrefixOf n) && !n.isInternal then acc.push n else acc).toList
  -- A claim entry (a namespace or one claim) naming nothing would drop out of the digest unseen.
  for c in sp.claims do
    unless shallow.any (c.isPrefixOf ·) do
      throw s!"claims {c} name no constant"
  let h ← digest env deep shallow (own := sp.own)
  let hex := String.ofList ((Nat.toDigits 16 h.toNat).leftpad 16 '0')
  return (id, hex)

end FvdepLedger.Freeze

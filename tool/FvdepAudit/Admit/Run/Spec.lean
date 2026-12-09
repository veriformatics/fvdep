import FvdepAudit.Index.Command.Spec
import FvdepCore.Admit.Plan

/-! `fvdep admit <dir> [--base <rev>]` written apart (contract `docs/contracts/U7-judge.md` Part B
B1–B10): a complete run as a relation over the observation answers, in B1's order — the
destinations (B10), the base (B9), the tools, the capture Σ + its toolchain (B2), the barrier (B3),
phase 1 (B4: the fills, the registry constants' roots, e1a + the provisional read + the candidate
roots + their grammar + roots check, e1, the observation), B5 (the join, the declarations' +
registry's countdowns, the authoritative read = the provisional one, the certificate, C3, C4 + C6,
C7 against the base), then one proof build, each entry (B6: zero statements, its registry module's
build, the roots + P_E + the map's checks, the theorems' grammar + roots, e2_E; B7: S → G → A per
statement by the judge's `stagesOn` over the views read once, the first stop, else K once + E5 per
statement), the loop ending
at an infrastructure outcome, then the results (B8). This unit's decisions are restated here from
the contract (`overlapS`, the projections, the countdowns, the candidate roots, the name bound, B5's
pipeline, the base's subjects, the statements, the map's checks, the key, the first-stop rule, the
verdicts). Shared with the shipped code: the claimed functions (`readTables`, `withinF`, `readRaw`,
`Lists.ofRaw`, `uncertified`, `validate`, `assemble`, `IndexFile.ofJson`, `decodeIndex`, `history`,
`questionsOf`, `observeRead`, `observed`, `requestOf` + `verdictOf` (U6), `readProofs`, `stagesOn`
(= `stages` past its two reads: `stagesSound` + `stagesComplete`),
`result`, `statementDigest`, `frame`, `render` (`admitResults`)), the data adapters (`factsWith`,
`viewOf`, `e1Names`, `proofsName`, `reroot`), the grammar + presentation (C1's `sigmaModules`,
`plainName`, `dotted`, `rootAt`, `escapeControls`, the U4/U6 refusal renderings), the effect
vocabulary. -/

namespace FvdepAudit.Admit.Run.Spec

open Lean FvdepCore FvdepCore.Admit FvdepCore.Admit.Plan FvdepCore.Evidence FvdepCore.Judge
open FvdepCore.Export FvdepCore.Index FvdepCore.Index.Registry FvdepCore.Index.Rules
open FvdepCore.Index.Statuses
open FvdepCore.Index.Command (uncertified)
open FvdepCore.Index.Assemble (assemble)
open FvdepAudit.Index.Command.Spec (Out)
open FvdepCore.Oracle (Cause)

abbrev Evs := List (FvdepCore.Eff × FvdepCore.Response)

/-! ## Texts (B3–B8, interface §3, §4, §6) -/

/-- Interface §6's spelling of a reason code. -/
def word : Code → String
  | .profileConstruct => "profile_construct"
  | .importNotAllowed => "import_not_allowed"
  | .reservedModule => "reserved_module"
  | .buildFailed => "build_failed"
  | .statementMismatch => "statement_mismatch"
  | .graphMismatch => "graph_mismatch"
  | .axiom => "axiom"
  | .kernelReject => "kernel_reject"
  | .kernelCrash => "kernel_crash"
  | .kernelTimeout => "kernel_timeout"
  | .kernelDecline => "kernel_decline"
  | .sandboxSetup => "sandbox_setup"
  | .toolMissing => "tool_missing"
  | .adapter => "adapter"
  | .fetchFailed => "fetch_failed"
  | .io => "io"
  | .internal => "internal"
  | .mismatch => "mismatch"

def infraMsg (c : Code) (d : String) : String := "infra " ++ word c ++ ": " ++ d

def causeMsg (c : Cause) : String := infraMsg (infraCode c.code) c.detail

def ioMsg (d : String) : String := infraMsg .io d

def refusedMsg (s r : String) : String := "REFUSED " ++ s ++ ": " ++ r

def kindMsg (what : String) : String := "internal: " ++ what ++ " got another effect's response"

/-! ## B10 -/

/-- A path's components. -/
def comps (p : String) : List String := (p.splitOn "/").filter fun x => decide (x ≠ "")

/-- B10: the first cache path inside the library or holding it (one's components a prefix of the
other's). -/
def overlapS (d : Dest) : Option String :=
  d.cache.find? fun c =>
    decide (comps d.library <+: comps c) || decide (comps c <+: comps d.library)

/-! ## B2: Σ's projections + digest -/

/-- A module's first component (up to its first `.`). -/
def firstComp (m : String) : String := String.ofList (m.toList.takeWhile fun c => decide (c ≠ '.'))

/-- Phase 1: every module outside `FvdepProofs*`, (module, bytes), Σ's order. -/
def proj1S (ms : List (String × String × ByteArray)) : List (String × ByteArray) :=
  (ms.filter fun x => decide (firstComp x.2.1 ≠ "FvdepProofs")).map fun x => (x.2.1, x.2.2)

/-- Phase 2: the `FvdepProofs*` modules, (module, bytes), Σ's order. -/
def proj2S (ms : List (String × String × ByteArray)) : List (String × ByteArray) :=
  (ms.filter fun x => decide (firstComp x.2.1 = "FvdepProofs")).map fun x => (x.2.1, x.2.2)

/-- The same projections by path (B7's source digests). -/
def paths1S (ms : List (String × String × ByteArray)) : List (String × ByteArray) :=
  (ms.filter fun x => decide (firstComp x.2.1 ≠ "FvdepProofs")).map fun x => (x.1, x.2.2)

def paths2S (ms : List (String × String × ByteArray)) : List (String × ByteArray) :=
  (ms.filter fun x => decide (firstComp x.2.1 = "FvdepProofs")).map fun x => (x.1, x.2.2)

/-- B2's digest: H3 `fvdep/admit-source/1` over `lean-toolchain` + every captured source. -/
def sigmaDigestS (h : ByteArray → String) (s : Sigma) : String :=
  h (FvdepCore.Hash.frame "fvdep/admit-source/1" (("lean-toolchain", s.toolchain) :: s.files))

/-! ## B4 -/

/-- The four root registry constants. -/
def registryS : List Name :=
  [`Fvdep.Registry.modules, `Fvdep.Registry.profiles, `Fvdep.Registry.notices,
    `Fvdep.Registry.removed]

/-- The library's root modules. -/
def rootsS : List String := ["Fvdep", "FvdepPreview"]

/-- B4: the module a registry constant's name suggests (`<M>.entry` → `M`, a name under the preview
registry module → that module (U10 R4), else the root registry module). -/
def guessS : Name → Name
  | .str m "entry" => m
  | n => if (`FvdepPreview.Registry).isPrefixOf n then `FvdepPreview.Registry else `Fvdep.Registry

/-- U10 B1: the preview list constant, when the phase-1 closure holds its module. -/
def previewS (fmods : List (String × List String)) : List Name :=
  if fmods.any (·.1 == "FvdepPreview.Registry") then [`FvdepPreview.Registry.profiles] else []

/-- B5 + U10 R4: the registry lists C2 reads, each with the registry module it reads through (the
preview list when its module is among the facts' modules). -/
def listsS (F : Facts) : List (Name × Name) :=
  [(`Fvdep.Registry.modules, `Fvdep.Registry), (`Fvdep.Registry.profiles, `Fvdep.Registry)] ++
    (if F.modules.any (·.name == `FvdepPreview.Registry) then
      [(`FvdepPreview.Registry.profiles, `FvdepPreview.Registry)]
    else []) ++
    [(`Fvdep.Registry.notices, `Fvdep.Registry), (`Fvdep.Registry.removed, `Fvdep.Registry)]

/-- B5's countdown: the first registry list whose value's walk (through its registry module) passes
`k`. -/
def overBudget (k : Nat) (F : Facts) : List (Name × Name) → Option Name
  | [] => none
  | (c, reg) :: cs =>
    match defValue? F c with
    | some v => if withinF F reg k v [] [c] = none then some c else overBudget k F cs
    | none => overBudget k F cs

/-- B4 + B5: each list's countdown, then C2's read. -/
def readS (k : Nat) (F : Facts) : Except ReadFail RawLists :=
  match overBudget k F (listsS F) with
  | some c => .error (.budget c k)
  | none =>
    match readRaw F with
    | .ok r => .ok r
    | .error c => .error (.form c)

/-- A read's refusal (B5's texts). -/
def readMsg : ReadFail → String
  | .form c => "the registry uses a form fvdep cannot read: " ++ toString c
  | .budget c n => toString c ++ " passes its decode budget of " ++ toString n ++ " nodes"

/-- B4: the names an entry makes e1 export: its spec, obligations, ABI shape + its compat target's
spec. -/
def namedS (l : Lists) (e : Registry.Entry) : List Name :=
  (e.spec :: e.obligations) ++ e.abi.toList ++
    (e.compat.bind fun c =>
        (l.entries.find? fun x => x.id == e.id && x.version == c).map (·.spec)).toList

/-- Each name at its first occurrence, with the entry naming it there. -/
def firstEach (xs : List (String × Name)) : List (String × Name) :=
  xs.foldl (fun acc x => if acc.any (·.2 == x.2) then acc else acc ++ [x]) []

/-- B4's candidate roots, registry order. -/
def candS (r : RawLists) : List (String × Name) :=
  firstEach
    ((Lists.ofRaw r).entries.flatMap fun e =>
      (namedS (Lists.ofRaw r) e).map fun n => (e.id ++ "@" ++ e.version, n))

/-- B4 + U10 B1: e1's candidate roots = the entries' names, then the preview list when present,
each name once. -/
def cands1S (r : RawLists) (fmods : List (String × List String)) : List (String × Name) :=
  firstEach (candS r ++ (previewS fmods).map fun n => ("library", n))

/-- A name's argv bytes (the name + its separator). -/
def argvOf (n : Name) : Nat := (dotted n).utf8ByteSize + 1

/-- B4 + B6 (3): the first name outside the grammar or whose argv bytes so far (from `acc`) pass
1 MiB. -/
def badS (acc : Nat) : List (String × Name) → Option (String × Name)
  | [] => none
  | x :: xs =>
    if !plainName x.2 || decide (1048576 < acc + argvOf x.2) then some x
    else badS (acc + argvOf x.2) xs

/-- P4's diagnostic → the root it names, else every root. -/
def missingS (imports roots : List String) (l : Option Nat) : String :=
  match l.bind (FvdepCore.Phase.rootAt imports roots) with
  | some r => r
  | none => "one of " ++ ", ".intercalate roots

/-- Each string at its first occurrence. -/
def firstStr (xs : List String) : List String :=
  xs.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- J3 + U5 P4's phase-1 roots. -/
def roots1S (cands : List Name) : List String :=
  firstStr ((mandatory.take 4 ++ [`Eq] ++ cands ++ registryS ++ mandatory.drop 4).map dotted)

/-- J3's phase-2 roots over the mapped theorems. -/
def roots2S (ts : List Name) : List String :=
  firstStr ((mandatory.take 4 ++ ts ++ mandatory.drop 4).map dotted)

/-! ## B5 -/

/-- Facts₁'s modules: K2's discovery's library modules (first component exactly `Fvdep` or
`FvdepPreview`: U10 R4), each file = Σ's bytes at its path. -/
def modFactsS (ms : List (String × String × ByteArray)) (fmods : List (String × List String)) :
    List ModFacts :=
  (fmods.filter fun x => firstComp x.1 == "Fvdep" || firstComp x.1 == "FvdepPreview").map fun x =>
    ⟨x.1.toName, x.2.map String.toName, (ms.find? (·.2.1 == x.1)).map (·.2.2)⟩

/-- C3 V2's entry files among Σ's paths (`fvdep index`'s observation rule, shared). -/
def entryFilesS (ms : List (String × String × ByteArray)) : List String :=
  (ms.map (·.1)).filter isEntryFile

/-- An expression's tree size (every node; a shared subterm at each occurrence). -/
def treeSize : Expr → Nat
  | .app f a | .lam _ f a _ | .forallE _ f a _ => treeSize f + treeSize a + 1
  | .letE _ t v b _ => treeSize t + treeSize v + treeSize b + 1
  | .mdata _ b | .proj _ _ b => treeSize b + 1
  | _ => 1

/-- B5's countdown over the declarations: the first library declaration (first component exactly
`Fvdep`) whose type or definition value passes `k` nodes (a theorem's or an opaque's value is never
counted: C3 walks definition values alone). -/
def largeS (k : Nat) (F : Facts) : Option Name :=
  (F.decls.find? fun d =>
        (d.module.getRoot == `Fvdep || d.module.getRoot == `FvdepPreview) &&
          (decide (k < treeSize d.type) ||
            d.kind == .defn && d.value.any fun v => decide (k < treeSize v))).map
    (·.name)

/-- C9's violation as B5's stop. -/
def foundS (f : Found) : Stop :=
  match f.2 with
  | .unobserved w => .infra ("no " ++ toString w ++ " observed for " ++ f.1)
  | v => .refused f.1 v.reason

/-- B5 over Facts₁ after the declarations' countdown: the authoritative read under the budget =
the provisional one, the certificate, C3, C4 + C6 (every obligation open), C6's schema stage. -/
def candidateS (k : Nat) (h : ByteArray → String) (tc : String) (o : Observed) (prov : RawLists) :
    Except Stop (IndexFile × Lists) :=
  match readS k o.facts with
  | .error rf =>
    match rf with
    | .form c => .error (.refused "library" (readMsg (.form c)))
    | .budget c n => .error (.refused "library" (readMsg (.budget c n)))
  | .ok r =>
    if
        !(r.modules == prov.modules && r.profiles == prov.profiles && r.previews == prov.previews &&
            r.notices == prov.notices &&
            r.removed == prov.removed) then
      .error
        (.refused "library"
          ("the registry read with the observed modules of origin differs from the " ++
            "provisional read"))
    else
      match uncertified o r with
      | some c => .error (.refused "library" ("the registry's certificate fails: " ++ toString c))
      | none =>
        match validate o.facts (Lists.ofRaw r) with
        | some f => .error (foundS f)
        | none =>
          match assemble o.facts o.axioms (Lists.ofRaw r) tc h with
          | .error f => .error (foundS f)
          | .ok (v, _) =>
            match IndexFile.ofJson v with
            | .error e => .error (.refused "library" (FvdepCore.Index.Command.schemaLine e))
            | .ok i => .ok (i, Lists.ofRaw r)

/-- C7's line → the entry it names (`library` for the lines naming none; U10 I5's profile line → its
profile). -/
def subjectS : History.Line → String
  | .changedDigest _ i v | .vanished _ i v | .sameToolchain _ i v | .lastCommit _ i v _ _ |
    .recordToolchain _ i v _ _ => toString i ++ "@" ++ toString v
  | .profileChanged _ _ i v | .profileVanished _ _ i v => i ++ "@" ++ toString v
  | _ => "library"

/-! ## The global stage (B1 → B5): its run, ending in the stop or the context -/

/-- A stage that ends here with `v`. -/
def Ends (evs : Evs) (r v : Except GStop Ctx) : Prop := evs = [] ∧ r = v

/-- One admission effect + its answer of kind `inj`, then `P`. -/
def Asked {β : Type} (e : Admit.Eff) (inj : β → Admit.Response) (evs : Evs) (P : β → Evs → Prop) :
    Prop := ∃ x rest, evs = (.admit e, .admit (inj x)) :: rest ∧ P x rest

/-- B4a → B5 → C7. -/
def Observed1 (x : Plan.Run) (view : String) (b1 : ByteArray) (t1 : Tables) (q : Questions)
    (rd : String) (prov : RawLists) (fmods : List (String × List String))
    (a : Except Cause ByteArray) (evs : Evs) (r : Except GStop Ctx) : Prop :=
  match a with
  | .error c => Ends evs r (.error (.fail (causeMsg c)))
  | .ok b =>
    match observeRead q rd b with
    | .error e => Ends evs r (.error (.fail (ioMsg ("the observation " ++ e.text))))
    | .ok ans =>
      match observed t1 q ans (modFactsS x.mods fmods) (entryFilesS x.mods) with
      | .error why => Ends evs r (.error (.fail (ioMsg why)))
      | .ok o =>
        match largeS x.lim.decodeNodes o.facts with
        | some c =>
          Ends evs r
            (.error
              (.refused
                [refusedMsg "library"
                    (toString c ++ " passes its decode budget of " ++ toString x.lim.decodeNodes ++
                      " nodes")]))
        | none =>
          match candidateS x.lim.decodeNodes x.h x.tc o prov with
          | .error (.refused s m) => Ends evs r (.error (.refused [refusedMsg s m]))
          | .error (.infra d) => Ends evs r (.error (.fail (ioMsg d)))
          | .ok (i, l) =>
            let ctx : Ctx := ⟨x.mods, x.digest, view, x.h b1, viewOf t1, o.facts, l, i⟩
            match x.base with
            | none => Ends evs r (.ok ctx)
            | some (oid, bi) =>
              match History.history (.ok (some i)) ⟨oid, bi.map .ok⟩ [] with
              | [] => Ends evs r (.ok ctx)
              | ls =>
                Ends evs r (.error (.refused (ls.map fun y => refusedMsg (subjectS y) y.render)))

/-- B4: e1 → the questions → the observation step. -/
def Exported1 (x : Plan.Run) (view : String) (prov : RawLists) (fmods : List (String × List String))
    (a : Except Cause (Except String ByteArray)) (evs : Evs) (r : Except GStop Ctx) : Prop :=
  match a with
  | .error c => Ends evs r (.error (.fail (causeMsg c)))
  | .ok (.error why) => Ends evs r (.error (.fail (ioMsg ("the trusted export failed: " ++ why))))
  | .ok (.ok b1) =>
    match readTables Lean.githash Lean.versionString b1 with
    | .error f =>
      Ends evs r
        (.error
          (.fail
            (ioMsg
              ("the trusted export is unreadable: line " ++ toString f.line ++ ": " ++ f.reason))))
    | .ok t1 =>
      match questionsOf (e1Names t1) prov with
      | none =>
        Ends evs r
          (.error (.fail (ioMsg "internal: a certificate literal outside the node tables")))
      | some q =>
        let rb := FvdepCore.Json.print q.toJson
        -- B4a: the request file ≤ the cap (B1: a cap passed = infrastructure), else not staged.
        if x.lim.requestBytes < rb.size then
          Ends evs r
            (.error
              (.fail
                (ioMsg
                  ("the observation request passes " ++ toString x.lim.requestBytes ++ " bytes"))))
        else
          Asked (.observe view (x.h rb) rb x.lim.observeSeconds) Admit.Response.observe evs
            (Observed1 x view b1 t1 q (x.h rb) prov fmods · · r)

/-- B4: the candidate roots' roots check → e1. -/
def Rooted1 (x : Plan.Run) (view : String) (prov : RawLists) (fmods : List (String × List String))
    (cands : List (String × Name)) (a : Except Cause (Option (Option Nat))) (evs : Evs)
    (r : Except GStop Ctx) : Prop :=
  match a with
  | .error c => Ends evs r (.error (.fail (causeMsg c)))
  | .ok none =>
    Asked (.leanexport view rootsS (roots1S (cands.map (·.2)))) Admit.Response.leanexport evs
      (Exported1 x view prov fmods · · r)
  | .ok (some l) =>
    let m := missingS rootsS (cands.map fun y => dotted y.2) l
    let s := ((cands.find? fun y => dotted y.2 == m).map (·.1)).getD "library"
    Ends evs r (.error (.refused [refusedMsg s (m ++ " names no declaration of the library")]))

/-- B4: e1a → the provisional read → the candidate roots + their grammar → their roots check. -/
def ExportedA (x : Plan.Run) (view : String) (fmods : List (String × List String))
    (a : Except Cause (Except String ByteArray)) (evs : Evs) (r : Except GStop Ctx) : Prop :=
  match a with
  | .error c => Ends evs r (.error (.fail (causeMsg c)))
  | .ok (.error why) => Ends evs r (.error (.fail (ioMsg ("the registry export failed: " ++ why))))
  | .ok (.ok b) =>
    match readTables Lean.githash Lean.versionString b with
    | .error f =>
      Ends evs r
        (.error
          (.fail
            (ioMsg
              ("the registry export is unreadable: line " ++ toString f.line ++ ": " ++ f.reason))))
    | .ok ta =>
      match
        readS x.lim.decodeNodes { factsWith guessS ta with modules := modFactsS x.mods fmods } with
      | .error rf => Ends evs r (.error (.refused [refusedMsg "library" (readMsg rf)]))
      | .ok prov =>
        match badS 0 (cands1S prov fmods) with
        | some (s, n) =>
          Ends evs r
            (.error
              (.refused
                [refusedMsg s ("the name " ++ toString n ++ " is outside the export's names")]))
        | none =>
          Asked (.roots view rootsS ((cands1S prov fmods).map fun y => dotted y.2))
            Admit.Response.roots evs (Rooted1 x view prov fmods (cands1S prov fmods) · · r)

/-- B4: the registry constants' roots check → e1a. -/
def RootedReg (x : Plan.Run) (view : String) (fmods : List (String × List String))
    (a : Except Cause (Option (Option Nat))) (evs : Evs) (r : Except GStop Ctx) : Prop :=
  match a with
  | .error c => Ends evs r (.error (.fail (causeMsg c)))
  | .ok none =>
    Asked (.leanexport view rootsS ((registryS ++ previewS fmods).map dotted))
      Admit.Response.leanexport evs (ExportedA x view fmods · · r)
  | .ok (some l) =>
    Ends evs r
      (.error
        (.refused
          [refusedMsg "library"
              ("the registry uses a form fvdep cannot read: " ++
                missingS rootsS ((registryS ++ previewS fmods).map dotted) l)]))

/-- B4: the fills → the registry constants' roots check. -/
def Filled1 (x : Plan.Run) (a : Except Cause Filled) (evs : Evs) (r : Except GStop Ctx) : Prop :=
  match a with
  | .error c => Ends evs r (.error (.fail (causeMsg c)))
  | .ok (.candidate m l) =>
    Ends evs r (.error (.refused [refusedMsg "library" (m ++ " failed to build: " ++ l)]))
  | .ok (.ok view fmods) =>
    Asked (.roots view rootsS ((registryS ++ previewS fmods).map dotted)) Admit.Response.roots evs
      (RootedReg x view fmods · · r)

/-- B3: the disposition → P5b + B3 → the fills over the same projection. -/
def Barred (x : Plan.Run) (req : FvdepCore.Profile.Request) (rd : String)
    (a : Except (Infra × String) ByteArray) (evs : Evs) (r : Except GStop Ctx) : Prop :=
  match a with
  | .error (c, d) => Ends evs r (.error (.fail (infraMsg (infraCode c) d)))
  | .ok b =>
    match FvdepCore.Profile.verdictOf req rd b with
    | .accepted _ => Asked (.fill (proj1S x.mods)) Admit.Response.fill evs (Filled1 x · · r)
    | .refused _ f =>
      Ends evs r
        (.error
          (.refused
            [refusedMsg "library"
                (f.module ++ " " ++ toString f.line ++ ":" ++ toString f.column ++ " " ++
                  " ".intercalate (f.rule :: f.detail))]))
    | .infra c d => Ends evs r (.error (.fail (infraMsg (infraCode c) d)))

/-- B2: Σ's modules + toolchain → the barrier (P5a's request over the phase-1 projection). -/
def Captured (h : ByteArray → String) (lim : Plan.Limits)
    (base : Option (String × Option IndexFile)) (fp : String) (a : Except Cause Sigma) (evs : Evs)
    (r : Except GStop Ctx) : Prop :=
  match a with
  | .error c => Ends evs r (.error (.fail (causeMsg c)))
  | .ok s =>
    match sigmaModules s with
    | .error p =>
      Ends evs r (.error (.fail (ioMsg (p ++ " is outside the library's module grammar"))))
    | .ok mods =>
      let tc := FvdepCore.Index.Command.textOfBytes s.toolchain
      if FvdepCore.Index.Assemble.trimText tc = FvdepCore.Index.Command.toolchain then
        let x : Plan.Run := ⟨h, lim, tc, base, mods, sigmaDigestS h s⟩
        let req :=
          FvdepCore.Profile.requestOf .library [] lim.profile
            ((proj1S mods).map fun y => (y.1, h y.2)) fp
        let rb := FvdepCore.Json.print req.toJson
        Asked (.barrier rb (proj1S mods)) Admit.Response.barrier evs (Barred x req (h rb) · · r)
      else
        Ends evs r
          (.error (.fail (FvdepCore.Index.Command.mismatch (FvdepCore.Index.Assemble.trimText tc))))

/-- T1 + K4 → the capture. -/
def Tooled (h : ByteArray → String) (lim : Plan.Limits) (dir : String)
    (base : Option (String × Option IndexFile)) (evs : Evs) (r : Except GStop Ctx) : Prop :=
  Asked .tools Admit.Response.tools evs fun a rest =>
    match a with
    | .error c => Ends rest r (.error (.fail (causeMsg c)))
    | .ok fp => Asked (.capture dir) Admit.Response.capture rest (Captured h lim base fp · · r)

/-- B10 → B9 (with `--base`) → the tools. -/
def GlobalRun (h : ByteArray → String) (lim : Plan.Limits) (dir : String) (rev : Option String)
    (evs : Evs) (r : Except GStop Ctx) : Prop :=
  Asked (.dest dir) Admit.Response.dest evs fun a rest =>
    match a with
    | .error why => Ends rest r (.error (.fail why))
    | .ok d =>
      match overlapS d with
      | some c =>
        Ends rest r
          (.error (.fail ("the cache directory " ++ c ++ " overlaps the library " ++ d.library)))
      | none =>
        match rev with
        | none => Tooled h lim dir none rest r
        | some rv =>
          Asked (.base dir rv) Admit.Response.base rest fun b post =>
            match b with
            | .error (.usage l) | .error (.infra l) => Ends post r (.error (.fail l))
            | .ok (oid, none) => Tooled h lim dir (some (oid, none)) post r
            | .ok (oid, some bytes) =>
              match decodeIndex bytes with
              | .error e =>
                Ends post r
                  (.error
                    (.fail
                      (ioMsg
                        ("the index.json of " ++ oid ++ " is outside schema 1: " ++ e.render))))
              | .ok i => Tooled h lim dir (some (oid, some i)) post r

/-! ## Each entry (B6, B7) -/

/-- An entry's statements: its obligations, then its compat (the target entry's id@version +
spec). -/
def stmtsS (l : Lists) (e : Registry.Entry) : List Stmt :=
  e.obligations.map .prop ++
    (e.compat.bind fun c =>
        (l.entries.find? fun x => x.id == e.id && x.version == c).map fun t =>
          .compat (t.id ++ "@" ++ t.version) t.spec).toList

/-- B6 (2): one statement's theorem from the map. -/
def theoremS (p : Proofs) : Stmt → Except MapFail Name
  | .prop o =>
    match p.obligations.filter (·.1 == o) with
    | [x] => .ok x.2
    | [] => .error (.unmapped o)
    | _ => .error (.twice o)
  | .compat _ _ =>
    match p.compat with
    | some t => .ok t
    | none => .error .noCompat

/-- B6 (2) + (4): the first statement whose theorem the map does not give — no row, two rows, or
(an obligation) a theorem an earlier obligation of the entry maps (`prior`) — else every theorem. -/
def theoremsS (p : Proofs) (ss : List Stmt) : Except MapFail (List Name) := go [] ss
where go (prior : List Name) : List Stmt → Except MapFail (List Name)
    | [] => .ok []
    | x :: xs =>
      match theoremS p x with
      | .error m => .error m
      | .ok t =>
        match x with
        | .prop o =>
          if t ∈ prior then .error (.twice o)
          else
            match go (prior ++ [t]) xs with
            | .error m => .error m
            | .ok ts => .ok (t :: ts)
        | .compat .. =>
          match go prior xs with
          | .error m => .error m
          | .ok ts => .ok (t :: ts)

/-- B6 (2): the map under B5's countdown, then each statement's theorem. -/
def mappingS (k : Nat) (F : Facts) (P : Name) (ss : List Stmt) :
    Except MapFail (Proofs × List Name) :=
  match defValue? F P with
  | none => .error .unreadable
  | some v =>
    if withinF F rootModule k v [] [P] = none then .error (.budget P k)
    else
      match readProofs F P with
      | .error _ => .error .unreadable
      | .ok p =>
        match theoremsS p ss with
        | .error m => .error m
        | .ok ts => .ok (p, ts)

def mapMsg : MapFail → String
  | .budget c n => toString c ++ " passes its decode budget of " ++ toString n ++ " nodes"
  | .unreadable => "the proof registry uses a form fvdep cannot read"
  | .unmapped o => toString o ++ " has no proof"
  | .twice o => toString o ++ " is mapped twice"
  | .noCompat => "the compat statement has no proof"

/-- C5's warning: a compat theorem mapped while the entry states no compat. -/
def warnS (s : String) (ss : List Stmt) (p : Proofs) : List String :=
  match p.compat with
  | some t =>
    if ss.any Stmt.isCompat then []
    else
      ["Warning: " ++ s ++ ": the compat theorem " ++ toString t ++
          " is ignored: no compat is declared."]
  | none => []

/-- B7: a statement's request. -/
def reqS (spec t : Name) : Stmt → Request
  | .prop o => ⟨.anonymous, o, t, none, .prop⟩
  | .compat _ old => ⟨spec, old, t, none, .compat⟩

/-- S0: a statement's template. -/
def tmplS (spec t : Name) : Stmt → Template
  | .prop o => ⟨.fn, "", dotted o, dotted t, none, .prop, none⟩
  | .compat target old => ⟨.fn, dotted spec, dotted old, dotted t, none, .compat, some target⟩

/-- B7: a statement's challenge key — the entry (canonical id + version, proof kind, the theorem),
C4's digest, Σ's phase-1 + phase-2 digests, the synthetic commit (Σ's digest's first 40 hex),
the profile, the template's digest; `none` when a field is outside its grammar. -/
def keyS (h : ByteArray → String) (p : VProfile) (c : Ctx) (e : Registry.Entry) (t : Name)
    (st : Stmt) : Option ChallengeKey := do
  let lib ← FvdepCore.Ids.Commit.parse (String.ofList (c.digest.toList.take 40))
  let m ← FvdepCore.Ids.ModuleId.parse e.id
  let v ← FvdepCore.Ids.EntryVersion.parse e.version
  some
      ⟨⟨⟨m, v, none, .proof, none, some (dotted t), none⟩,
          h (FvdepCore.Hash.frame "fvdep/entry/1" (closureFiles c.facts e.module)),
          some (h (FvdepCore.Hash.frame "fvdep/impl-sources/1" (paths1S c.mods))),
          some (h (FvdepCore.Hash.frame "fvdep/proof-sources/1" (paths2S c.mods))), none⟩,
        lib, ⟨p.id, p.allowlist⟩, statementDigest h (tmplS e.spec t st)⟩

/-- J2: one kernel's answer as U2's observation — a completed status = that kernel's own `kernel`
observation on e2, its infrastructure = `infra` (reviewer-27 A11: written apart from
`kernelObs`). -/
def kernelObsS (d2 : Digest) (k : Kernel) : KResult → Obs
  | .status s => .kernel d2 k s
  | .infra c d => .infra c d

/-- B7: a statement's observations — no implementation profile, phase 1 (e1), phase 2 (e2_E), the
judge's stages, the kernels (when the stages reached them) + `extra`. -/
def obsS (d1 d2 : Digest) (pre : Pre) (ks : List (Kernel × KResult)) (extra : List Obs) :
    List Obs :=
  [.implProfile none, .phase1 (.ok d1), .phase2 d1 (.ok d2)] ++ pre.obs ++
    (if pre.kernels then ks.map fun x => kernelObsS d2 x.1 x.2 else []) ++
    extra

/-- U2 E5 under the key → the entry's outcome (one `detail` line per listed reason). -/
def outcomeS (s : String) (key : Option ChallengeKey) (d1 d2 : Digest) (pre : Pre)
    (ks : List (Kernel × KResult)) (extra : List Obs) (lines : List String) : Admit.Outcome :=
  match key with
  | none => .infra s ⟨.internal, "a statement's challenge key is outside its grammar"⟩ []
  | some k =>
    let ds := pre.details.map FvdepCore.Profile.cutDetail ++ lines
    match result k ((obsS d1 d2 pre ks extra).map (⟨k, ·⟩)) with
    | .verdict .proven _ => .admitted s
    | .verdict _ rs => .refused s ((rs.head?.map (·.detail)).getD "") (ds.take rs.length)
    | .infra cause ns => .infra s cause (ds.take ns.length)

/-- K's answers as U2's results + J4's lines (non-accepting kernels' own). -/
def kresS (ks : List (Kernel × Except (Infra × String) KernelStatus × String)) :
    List (Kernel × KResult) :=
  ks.map fun x =>
    match x.2.1 with
    | .ok st => (x.1, .status st)
    | .error (c, d) => (x.1, .infra c d)

def klinesS (ks : List (Kernel × Except (Infra × String) KernelStatus × String)) : List String :=
  (ks.filter fun x =>
        match x.2.1 with
        | .ok .accept => false
        | .ok _ => true
        | .error _ => false).map
    (·.2.2)

/-- B7 after K: the first statement not PROVEN (statement order) decides, else ADMITTED. -/
def verdictsS (s : String) (d1 d2 : Digest) (ks : List (Kernel × KResult)) (lines : List String) :
    List (Option ChallengeKey × Pre) → Admit.Outcome
  | [] => .admitted s
  | (k, pre) :: rest =>
    match outcomeS s k d1 d2 pre ks [] lines with
    | .admitted _ => verdictsS s d1 d2 ks lines rest
    | o => o

/-- An entry stage ending here with `v`. -/
def EEnds (evs : Evs) (r v : Admit.Outcome × List String) : Prop := evs = [] ∧ r = v

/-- B7: K once on e2_E → every statement's verdict. -/
def Kerneled (j : Plan.Job) (d2 : Digest) (ps : List (Option ChallengeKey × Pre)) (ws : List String)
    (a : Except (Infra × String) (List (Kernel × Except (Infra × String) KernelStatus × String)))
    (evs : Evs) (r : Admit.Outcome × List String) : Prop :=
  match a with
  | .ok ks => EEnds evs r (verdictsS j.s j.c.d1 d2 (kresS ks) (klinesS ks) ps, ws)
  | .error (c, d) =>
    match ps with
    | (k, pre) :: _ => EEnds evs r (outcomeS j.s k j.c.d1 d2 pre [] [.infra c d] [], ws)
    | [] => EEnds evs r (.admitted j.s, ws)

/-- B7: one statement's S → G → A — the judge's stages over e1's view (the context's: e1's tables,
read once) + e2_E's (read once; unreadable = J1's statement mismatch with its line). -/
def preS (p : VProfile) (d1 d2 : Digest) (w1 : View) (t2 : Except Export.Refusal Tables)
    (r : Request) : Pre :=
  match t2 with
  | .error f =>
    ⟨[.statement d1 d2 false],
      ["the solution export is unreadable: line " ++ toString f.line ++ ": " ++ f.reason], false, 0⟩
  | .ok t => stagesOn p r d1 d2 w1 (viewOf t)

/-- B7 over e2_E: every statement's stages in order; the first that does not reach K decides, else
K once. -/
def Exported2 (j : Plan.Job) (items : List (Stmt × Name)) (ws : List String)
    (a : Except Cause (Except String ByteArray)) (evs : Evs) (r : Admit.Outcome × List String) :
    Prop :=
  match a with
  | .error k => EEnds evs r (.infra j.s ⟨infraCode k.code, k.detail⟩ [], ws)
  | .ok (.error why) =>
    EEnds evs r (.refused j.s ("the export of its proofs failed: " ++ why) [], ws)
  | .ok (.ok b2) =>
    let d2 := j.h b2
    let pres :=
      items.map fun y =>
        (keyS j.h j.p j.c j.e y.2 y.1,
          preS j.p j.c.d1 d2 j.c.w1 (readTables Lean.githash Lean.versionString b2)
            (reqS j.e.spec y.2 y.1))
    match pres.find? fun y => !y.2.kernels with
    | some (k, pre) => EEnds evs r (outcomeS j.s k j.c.d1 d2 pre [] [] [], ws)
    | none => Asked (.kernels b2 d2) Admit.Response.kernels evs (Kerneled j d2 pres ws · · r)

/-- B6 (3): the theorems' roots check → e2_E. -/
def RootedT (j : Plan.Job) (items : List (Stmt × Name)) (ws : List String)
    (a : Except Cause (Option (Option Nat))) (evs : Evs) (r : Admit.Outcome × List String) : Prop :=
  match a with
  | .error k => EEnds evs r (.infra j.s ⟨infraCode k.code, k.detail⟩ [], ws)
  | .ok none =>
    Asked (.leanexport j.cp.view [j.R] (roots2S (items.map (·.2)))) Admit.Response.leanexport evs
      (Exported2 j items ws · · r)
  | .ok (some l) =>
    EEnds evs r
      (.refused j.s (missingS [j.R] (firstStr (items.map fun y => dotted y.2)) l ++ " is absent")
          [],
        ws)

/-- B6 (2): P_E → its map + checks → the theorems' grammar → their roots check. -/
def Proved (j : Plan.Job) (ss : List Stmt) (a : Except Cause (Except String ByteArray)) (evs : Evs)
    (r : Admit.Outcome × List String) : Prop :=
  match a with
  | .error k => EEnds evs r (.infra j.s ⟨infraCode k.code, k.detail⟩ [], [])
  | .ok (.error why) =>
    EEnds evs r (.refused j.s ("the export of its proofs failed: " ++ why) [], [])
  | .ok (.ok b) =>
    match readTables Lean.githash Lean.versionString b with
    | .error f =>
      EEnds evs r
        (.refused j.s "the proof registry uses a form fvdep cannot read"
            ["the export is unreadable: line " ++ toString f.line ++ ": " ++ f.reason],
          [])
    | .ok tp =>
      match
        mappingS j.lim.decodeNodes (factsWith (fun _ => .anonymous) tp) (proofsName j.e.module)
          ss with
      | .error m => EEnds evs r (.refused j.s (mapMsg m) [], [])
      | .ok (pr, ts) =>
        let ws := warnS j.s ss pr
        match badS 0 (ts.map ("", ·)) with
        | some (_, n) =>
          EEnds evs r
            (.refused j.s ("the name " ++ toString n ++ " is outside the export's names") [], ws)
        | none =>
          Asked (.roots j.cp.view [j.R] (firstStr (ts.map dotted))) Admit.Response.roots evs
            (RootedT j (ss.zip ts) ws · · r)

/-- B6 (1): the registry's roots check → P_E. -/
def RootedP (j : Plan.Job) (ss : List Stmt) (a : Except Cause (Option (Option Nat))) (evs : Evs)
    (r : Admit.Outcome × List String) : Prop :=
  match a with
  | .error k => EEnds evs r (.infra j.s ⟨infraCode k.code, k.detail⟩ [], [])
  | .ok (some _) => EEnds evs r (.refused j.s "no proof registry" [], [])
  | .ok none =>
    Asked (.leanexport j.cp.view [j.R] [dotted (proofsName j.e.module)]) Admit.Response.leanexport
      evs (Proved j ss · · r)

/-- One entry: zero statements, its registry module's build, then its stages. -/
def EntryRun (h : ByteArray → String) (lim : Plan.Limits) (p : VProfile) (c : Ctx) (cp : Compiled)
    (e : Registry.Entry) (evs : Evs) (r : Admit.Outcome × List String) : Prop :=
  let s := e.id ++ "@" ++ e.version
  let ss := stmtsS c.lists e
  if ss = [] then EEnds evs r (.refused s "no statement to prove" [], [])
  else
    let R := dotted (reroot e.module)
    match cp.mods.lookup R with
    | none => EEnds evs r (.refused s "no proof registry" [], [])
    | some (.failed d) | some (.skipped d) =>
      EEnds evs r (.refused s ("proof build failed (" ++ d ++ ")") [], [])
    | some .ok =>
      Asked (.roots cp.view [R] [dotted (proofsName e.module)]) Admit.Response.roots evs
        (RootedP ⟨h, lim, p, c, cp, e, s, R⟩ ss · · r)

/-- An outcome's class by its constructor (B8; reviewer-27 A3: written apart from
`Outcome.isInfra` + `isRefused`, which `render` + `loop` call). -/
def infraS : Admit.Outcome → Bool
  | .infra .. => true
  | _ => false

def refusedS : Admit.Outcome → Bool
  | .refused .. => true
  | _ => false

/-- The entries in registry order; an infrastructure outcome ends the loop (it is the last). -/
def LoopRun (h : ByteArray → String) (lim : Plan.Limits) (p : VProfile) (c : Ctx) (cp : Compiled) :
    List Registry.Entry → Evs → List (Admit.Outcome × List String) → Prop
  | [], evs, rs => evs = [] ∧ rs = []
  | e :: es, evs, rs =>
    ∃ evs₁ evs₂ o,
      evs = evs₁ ++ evs₂ ∧
        EntryRun h lim p c cp e evs₁ o ∧
        if infraS o.1 then evs₂ = [] ∧ rs = [o]
        else ∃ rest, LoopRun h lim p c cp es evs₂ rest ∧ rs = o :: rest

/-- B8's writes: the results' stdout, then stderr, then the exit (`render` = B8: `admitResults`). -/
def Finished (digest pid : String) (rs : List (Admit.Outcome × List String)) (evs : Evs)
    (code : UInt32) : Prop :=
  evs =
      [(.out (Out (render digest pid rs).1), .done),
        (.err (Out (render digest pid rs).2.1), .done)] ∧
    code = (render digest pid rs).2.2

/-- B6 + B8 after the global stage: no entry; every entry stateless (no build); else one build, the
loop, the results. -/
def EntriesRun (h : ByteArray → String) (lim : Plan.Limits) (p : VProfile) (c : Ctx) (evs : Evs)
    (code : UInt32) : Prop :=
  match c.lists.entries with
  | [] => evs = [(.err (Out ["no entry to admit"]), .done)] ∧ code = 0
  | es =>
    if ∀ e ∈ es, stmtsS c.lists e = [] then
      Finished c.digest p.id
        (es.map fun e => (.refused (e.id ++ "@" ++ e.version) "no statement to prove" [], [])) evs
        code
    else
      Asked (.compile c.view (proj2S c.mods)) Admit.Response.compile evs fun a rest =>
        match a with
        | .error k => rest = [(.err (Out [causeMsg k]), .done)] ∧ code = 2
        | .ok cp =>
          ∃ evs₁ evs₂ rs,
            rest = evs₁ ++ evs₂ ∧
              LoopRun h lim p c cp es evs₁ rs ∧ Finished c.digest p.id rs evs₂ code

/-- A global stop's writes. -/
def Stopped : GStop → Evs → UInt32 → Prop
  | .refused ls, evs, code => evs = [(.out (Out ls), .done)] ∧ code = 1
  | .fail l, evs, code => evs = [(.err (Out [l]), .done)] ∧ code = 2

/-- B1–B10: a complete run of `fvdep admit` — the global stage, then its stop or the entries. -/
def AdmitRun (h : ByteArray → String) (lim : Plan.Limits) (p : VProfile) (dir : String)
    (rev : Option String) (evs : Evs) (code : UInt32) : Prop :=
  ∃ evs₁ evs₂ r,
    evs = evs₁ ++ evs₂ ∧
      GlobalRun h lim dir rev evs₁ r ∧
      match r with
      | .error g => Stopped g evs₂ code
      | .ok c => EntriesRun h lim p c evs₂ code

/-! ## B8 written apart (`admitResults`) -/

/-- An outcome's stdout lines. -/
def linesS : Admit.Outcome → List String
  | .admitted s => ["ADMITTED " ++ s]
  | .refused s r ds => refusedMsg s r :: ds.map ("  detail: " ++ ·)
  | .infra s c ds => infraMsg c.code (s ++ ": " ++ c.detail) :: ds.map ("  detail: " ++ ·)

/-- B8: stdout = each outcome's lines in order; stderr = the warnings in order, the scope line,
then the first infrastructure outcome's line; exit 2 (an infrastructure outcome) > 1 (a refusal)
> 0. -/
def Rendered (digest pid : String) (rs : List (Admit.Outcome × List String))
    (out : List String × List String × UInt32) : Prop :=
  out.1 = rs.flatMap (fun r => linesS r.1) ∧
    out.2.1 =
      rs.flatMap (·.2) ++
        ["Admitted scope: library snapshot " ++ digest ++ ", verification profile " ++ pid ++
            "; checked = each " ++
            "entry's statement closure; not published, not delivered; trusted base: fvdep trust"] ++
        (match rs.find? fun r => infraS r.1 with
        | some (.infra s c _, _) => [infraMsg c.code (s ++ ": " ++ c.detail)]
        | _ => []) ∧
    out.2.2 =
      if rs.any fun r => infraS r.1 then (2 : UInt32)
      else if rs.any fun r => refusedS r.1 then 1 else 0

end FvdepAudit.Admit.Run.Spec

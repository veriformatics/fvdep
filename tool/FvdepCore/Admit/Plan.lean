import FvdepCore.Admit.Entry
import FvdepCore.Profile.Barrier
import FvdepCore.Workflow.Files

/-! `fvdep admit <dir> [--base <rev>]` as a plan (contract `docs/contracts/U7-judge.md` Part B
B1–B10): the admission effects answer raw observations; the pure stages decide in B1's order —
destinations, the base, tools + pins, the capture Σ (+ its toolchain), the barrier, phase 1 (fills +
view, the registry constants' roots check, e1a + candidate discovery, the candidate roots' grammar +
roots check, e1, the observation), B5 (Facts₁, the candidate index, C7 against the base) — a
global stage ending at its first stop; then one proof build for every target stating a statement,
and each target's plan in order — the operation entries, the published profiles (U7's path over the
carrier: U10 B1), the previews (U10 B2: per-claim results) — (its mapping, its exports, S → G → A
per statement, the kernels once), the loop ending at the first infrastructure outcome; the results
leave together (B8). Every message = one line through interface §1's line rule. -/

namespace FvdepCore.Admit.Plan

open Lean FvdepCore FvdepCore.Admit FvdepCore.Evidence FvdepCore.Judge FvdepCore.Export
open FvdepCore.Index FvdepCore.Index.Registry FvdepCore.Index.Rules FvdepCore.Index.Statuses
open FvdepCore.Index.Command (lines stop internal textOfBytes mismatch)
open FvdepCore.Index.Assemble (trimText entryFrame profileFrame)
open FvdepCore.Oracle (Cause)
open FvdepCore.Workflow (publicOf)

/-- T's admission limits (B·Q2 measures them; the dev seam overrides): B4a's request cap =
`requestBytes` (B·Q2: 437,576 bytes at 16 entries, 2,044,988 at 112). -/
structure Limits where
  decodeNodes : Nat := 1000000
  observeSeconds : Nat := 300
  requestBytes : Nat := 33554432
  profile : FvdepCore.Profile.Limits := {}
  deriving DecidableEq, Repr

/-! ## Texts (presentation) -/

def refusedLine (s r : String) : String := s!"REFUSED {s}: {r}"

def admittedLine (s : String) : String := s!"ADMITTED {s}"

def detailLine (d : String) : String := s!"  detail: {d}"

def infraLine (c : Code) (d : String) : String := s!"infra {codeWord c}: {d}"

def causeLine (c : Cause) : String := infraLine (infraCode c.code) c.detail

/-- An infrastructure cause as a stop: `infra <code>: <detail>`. -/
def causeStop (c : Cause) : Workflow.Stop := .infra (publicOf c.code) c.detail

/-- An `io` stop: `infra io: <detail>`. -/
def ioStop (d : String) : Workflow.Stop := .infra .io d

/-- A response of another kind (no fitting run gets one). -/
def internalStop (what : String) : Workflow.Stop := .plain .internal (internal what)

def scopeLine (digest pid : String) : String :=
  s!"Admitted scope: library snapshot {digest}, verification profile {pid}; checked = each " ++
    "entry's statement closure; not published, not delivered; trusted base: fvdep trust"

def noEntry : String := "no entry to admit"

def overlapLine (c dir : String) : String := s!"the cache directory {c} overlaps the library {dir}"

/-- B3: U6 T's cause (its detail cut by J4's rule already). -/
def barrierText (f : FvdepCore.Profile.Refusal) : String :=
  s!"{f.module} {f.line}:{f.column} {" ".intercalate (f.rule :: f.detail)}"

/-! ## B10 -/

/-- `a` lies inside `b` (or is `b`): `b`'s path components a prefix of `a`'s. -/
def inside (a b : String) : Bool :=
  let comps (p : String) := (p.splitOn "/").filter (· != "")
  (comps b).isPrefixOf (comps a)

/-- B10: the first cache path inside the library or holding it. -/
def overlap (d : Dest) : Option String :=
  d.cache.find? fun c => inside c d.library || inside d.library c

/-! ## The global stage (B1 → B5) -/

/-- What the global stage hands to the entries: Σ's modules + digest, the phase-1 view, e1 (its
digest + its tables' view), Facts₁ + the registry lists + the candidate index (B5's; the dev seam's
`--candidate` prints it). -/
structure Ctx where
  mods : List (String × String × ByteArray)
  digest : String
  view : String
  d1 : Digest
  w1 : View
  facts : Facts
  lists : Lists
  index : IndexFile

/-- A global stop: refusals — (subject, reason) each, `REFUSED` lines on stdout (exit 1) —, or one
stop (its line on stderr, exit 2). -/
inductive GStop where
  | refused (ss : List (String × String))
  | fail (st : Workflow.Stop)

abbrev G := Plan (Except GStop Ctx)

def gfail (s : GStop) : G := .pure (.error s)

/-- One admission effect + its response's payload (`proj`); a response of another kind (no
fitting run gets one) = `other`. -/
def ask {α β : Type} (e : Admit.Eff) (proj : Admit.Response → Option β) (other : Plan α)
    (k : β → Plan α) : Plan α :=
  .step (.admit e) fun
    | .admit r =>
      match proj r with
      | some x => k x
      | none => other
    | _ => other

/-- The library's root modules (every phase-1 view + export imports). -/
def libRoots : List String := ["Fvdep", "FvdepPreview"]

/-- The four root registry constants (e1a's roots). -/
def registry4 : List Name := [modulesName, profilesName, noticesName, removedName]

/-- U10 R4 + B1: the preview list constant, when the phase-1 closure holds its module. -/
def previewRoots (fmods : List (String × List String)) : List Name :=
  if fmods.any (·.1 == "FvdepPreview.Registry") then [previewProfilesName] else []

/-- e1a's roots (B1): the four root registry constants, then the preview list when present. -/
def registryRoots (fmods : List (String × List String)) : List Name :=
  registry4 ++ previewRoots fmods

/-- The first occurrence of each. -/
def dedupStr : List String → List String
  | [] => []
  | x :: xs => x :: (dedupStr xs).filter (· != x)

/-- J3 + U5 P4's phase-1 order: the quotient family, `Eq`, the candidate roots, the registry
constants, the axioms + the primitives (each once). -/
def roots1 (cands : List Name) : List String :=
  dedupStr ((mandatory.take 4 ++ [`Eq] ++ cands ++ registry4 ++ mandatory.drop 4).map dotted)

/-- J3's phase-2 order over the mapped theorems: the quotient family, the theorems, the axioms + the
primitives (each once). -/
def roots2 (ts : List Name) : List String :=
  dedupStr ((mandatory.take 4 ++ ts ++ mandatory.drop 4).map dotted)

/-- The name a roots check's diagnostic names (P4's layout), else every root named. -/
def missingRoot (imports roots : List String) (l : Option Nat) : String :=
  match l.bind (FvdepCore.Phase.rootAt imports roots) with
  | some r => r
  | none => s!"one of {", ".intercalate roots}"

/-- What the stages after the capture carry: the limits, the digest function, the toolchain text,
the base (its commit + index), Σ's modules + digest. -/
structure Run where
  h : ByteArray → String
  lim : Limits
  tc : String
  base : Option (String × Option IndexFile)
  mods : List (String × String × ByteArray)
  digest : String

/-- B4a → B5 → C7: the answers' intake, the join, the candidate index, its history. -/
def onObserve (x : Run) (view : String) (b1 : ByteArray) (t1 : Tables) (q : Questions) (rd : String)
    (prov : RawLists) (fmods : List (String × List String)) : Except Cause ByteArray → G
  | .ok b =>
    match observeRead q rd b with
    | .error e => gfail (.fail (ioStop s!"the observation {e.text}"))
    | .ok a =>
      match observed t1 q a (modFactsOf x.mods fmods) (entryFilesOf x.mods) with
      | .error why => gfail (.fail (ioStop why))
      | .ok o0 =>
        let o := withFiles x.mods o0
        match candidateIndex x.lim.decodeNodes x.h x.tc o prov with
        | .error (.refused s r) => gfail (.refused [(s, r)])
        | .error (.infra d) => gfail (.fail (ioStop d))
        | .ok (i, l) =>
          let ctx : Ctx := ⟨x.mods, x.digest, view, x.h b1, viewOf t1, o.facts, l, i⟩
          match x.base with
          | none => .pure (.ok ctx)
          | some (oid, bi) =>
            match baseStops i oid bi with
            | [] => .pure (.ok ctx)
            | ss => gfail (.refused ss)
  | .error c => gfail (.fail (causeStop c))

/-- B4 after e1: the questions, then the observation step. -/
def onExport1 (x : Run) (view : String) (prov : RawLists) (fmods : List (String × List String)) :
    Except Cause (Except String ByteArray) → G
  | .ok (.ok b1) =>
    match readTables Lean.githash Lean.versionString b1 with
    | .error f =>
      gfail (.fail (ioStop s!"the trusted export is unreadable: line {f.line}: {f.reason}"))
    | .ok t1 =>
      match questionsOf (e1Names t1) prov with
      | none => gfail (.fail (ioStop "internal: a certificate literal outside the node tables"))
      | some q =>
        let rb := FvdepCore.Json.print q.toJson
        if x.lim.requestBytes < rb.size then
          gfail (.fail (ioStop s!"the observation request passes {x.lim.requestBytes} bytes"))
        else
          ask (.observe view (x.h rb) rb x.lim.observeSeconds) Admit.Response.observe?
            (gfail (.fail (internalStop "the observation")))
            (onObserve x view b1 t1 q (x.h rb) prov fmods)
  | .ok (.error why) => gfail (.fail (ioStop s!"the trusted export failed: {why}"))
  | .error c => gfail (.fail (causeStop c))

/-- B4: the candidate roots' check, then e1. -/
def onRoots1 (x : Run) (view : String) (prov : RawLists) (fmods : List (String × List String))
    (cands : List (String × Name)) : Except Cause (Option (Option Nat)) → G
  | .ok none =>
    ask (.leanexport view libRoots (roots1 (cands.map (·.2)))) Admit.Response.leanexport?
      (gfail (.fail (internalStop "export 1"))) (onExport1 x view prov fmods)
  | .ok (some l) =>
    let m := missingRoot libRoots (cands.map fun y => dotted y.2) l
    let s := ((cands.find? fun y => dotted y.2 == m).map (·.1)).getD "library"
    gfail (.refused [(s, s!"{m} names no declaration of the library")])
  | .error c => gfail (.fail (causeStop c))

/-- B4 after e1a: the provisional read under the budget, the candidate roots (U10 B1: + the preview
list when present) + their grammar, then their roots check. -/
def onExportA (x : Run) (view : String) (fmods : List (String × List String)) :
    Except Cause (Except String ByteArray) → G
  | .ok (.ok b) =>
    match readTables Lean.githash Lean.versionString b with
    | .error f =>
      gfail (.fail (ioStop s!"the registry export is unreadable: line {f.line}: {f.reason}"))
    | .ok ta =>
      match budgetedRaw x.lim.decodeNodes (provisionalFacts ta (modFactsOf x.mods fmods)) with
      | .error rf =>
        match readStop rf with
        | .refused s r => gfail (.refused [(s, r)])
        | .infra d => gfail (.fail (ioStop d))
      | .ok prov =>
        let cands :=
          dedupRoots
            (candidateRoots prov ++ (previewRoots fmods).map ("library", ·) ++ profileRoots prov)
        match firstBadName 0 cands with
        | some (s, n) => gfail (.refused [(s, s!"the name {n} is outside the export's names")])
        | none =>
          ask (.roots view libRoots (cands.map fun y => dotted y.2)) Admit.Response.roots?
            (gfail (.fail (internalStop "the roots check"))) (onRoots1 x view prov fmods cands)
  | .ok (.error why) => gfail (.fail (ioStop s!"the registry export failed: {why}"))
  | .error c => gfail (.fail (causeStop c))

/-- B4: the registry constants' roots check (an absent one = C2's form refusal), then e1a (U10 B1:
the preview list joins both when its module is present). -/
def onRootsReg (x : Run) (view : String) (fmods : List (String × List String)) :
    Except Cause (Option (Option Nat)) → G
  | .ok none =>
    ask (.leanexport view libRoots ((registryRoots fmods).map dotted)) Admit.Response.leanexport?
      (gfail (.fail (internalStop "the registry export"))) (onExportA x view fmods)
  | .ok (some l) =>
    gfail
      (.refused
        [("library",
            "the registry uses a form fvdep cannot read: " ++
              missingRoot libRoots ((registryRoots fmods).map dotted) l)])
  | .error c => gfail (.fail (causeStop c))

/-- B4: the fills + one view (a candidate's failure = its refusal), then the registry roots. -/
def onFill (x : Run) : Except Cause Filled → G
  | .ok (.ok view fmods) =>
    ask (.roots view libRoots ((registryRoots fmods).map dotted)) Admit.Response.roots?
      (gfail (.fail (internalStop "the roots check"))) (onRootsReg x view fmods)
  | .ok (.candidate m l) => gfail (.refused [("library", s!"{m} failed to build: {l}")])
  | .error c => gfail (.fail (causeStop c))

/-- B3: P5b's intake + U6 B3 over the disposition, then the fills over the same projection. -/
def onBarrier (x : Run) (req : FvdepCore.Profile.Request) (rd : String) :
    Except (Infra × String) ByteArray → G
  | .ok b =>
    match FvdepCore.Profile.verdictOf req rd b with
    | .accepted _ =>
      ask (.fill (phase1 x.mods)) Admit.Response.fill?
        (gfail (.fail (internalStop "the library build"))) (onFill x)
    | .refused _ f => gfail (.refused [("library", barrierText f)])
    | .infra c d => gfail (.fail (.infra (publicOf c) d))
  | .error (c, d) => gfail (.fail (.infra (publicOf c) d))

/-- B2: Σ's modules + toolchain, then the barrier over its phase-1 projection. -/
def onCapture (h : ByteArray → String) (lim : Limits) (base : Option (String × Option IndexFile))
    (fp : String) : Except Cause Sigma → G
  | .ok s =>
    match sigmaModules s with
    | .error p => gfail (.fail (ioStop s!"{p} is outside the library's module grammar"))
    | .ok mods =>
      let tc := textOfBytes s.toolchain
      if trimText tc = FvdepCore.Index.Command.toolchain then
        let x : Run := ⟨h, lim, tc, base, mods, sigmaDigest h s⟩
        let req :=
          FvdepCore.Profile.requestOf .library [] lim.profile
            ((phase1 mods).map fun y => (y.1, h y.2)) fp
        let rb := FvdepCore.Json.print req.toJson
        ask (.barrier rb (phase1 mods)) Admit.Response.barrier?
          (gfail (.fail (internalStop "the profile check"))) (onBarrier x req (h rb))
      else gfail (.fail (.plain .toolchain (mismatch (trimText tc))))
  | .error c => gfail (.fail (causeStop c))

/-- B1: T1 + K4, then the capture. -/
def onTools (h : ByteArray → String) (lim : Limits) (dir : String)
    (base : Option (String × Option IndexFile)) : Except Cause String → G
  | .ok fp =>
    ask (.capture dir) Admit.Response.capture? (gfail (.fail (internalStop "the library capture")))
      (onCapture h lim base fp)
  | .error c => gfail (.fail (causeStop c))

/-- The tools' step (after the destinations + the base). -/
def tools (h : ByteArray → String) (lim : Limits) (dir : String)
    (base : Option (String × Option IndexFile)) : G :=
  ask .tools Admit.Response.tools? (gfail (.fail (internalStop "the tools")))
    (onTools h lim dir base)

/-- B9: the base commit + its index (decoded: an undecodable trusted baseline = infrastructure). -/
def onBase (h : ByteArray → String) (lim : Limits) (dir : String) :
    Except BaseFail (String × Option ByteArray) → G
  | .ok (oid, none) => tools h lim dir (some (oid, none))
  | .ok (oid, some b) =>
    match decodeIndex b with
    | .error e =>
      gfail (.fail (ioStop s!"the index.json of {oid} is outside schemas 1 and 2: {e.render}"))
    | .ok i => tools h lim dir (some (oid, some i))
  | .error (.usage l) => gfail (.fail (.plain .usage l))
  | .error (.infra d) => gfail (.fail (ioStop d))

/-- B10: the destinations, then the base (when given) or the tools. -/
def onDest (h : ByteArray → String) (lim : Limits) (dir : String) (rev : Option String) :
    Except String Dest → G
  | .ok d =>
    match overlap d with
    | some c => gfail (.fail (.plain .io (overlapLine c d.library)))
    | none =>
      match rev with
      | some r =>
        ask (.base dir r) Admit.Response.base? (gfail (.fail (internalStop "the base read")))
          (onBase h lim dir)
      | none => tools h lim dir none
  | .error why => gfail (.fail (.plain .io why))

/-- The global stage: its first stop, or the context the entries need. -/
def global (h : ByteArray → String) (lim : Limits) (dir : String) (rev : Option String) : G :=
  ask (.dest dir) Admit.Response.dest? (gfail (.fail (internalStop "the destinations")))
    (onDest h lim dir rev)

/-! ## Each entry (B6, B7) -/

/-- An entry's result + its stderr warnings. -/
abbrev E := Plan (Outcome × List String)

def eout (o : Outcome) : E := .pure (o, [])

def infraOf (s : String) (c : Cause) : Outcome := .infra s ⟨infraCode c.code, c.detail⟩ []

def internalOf (s what : String) : Outcome := .infra s ⟨.internal, internal what⟩ []

/-- B7's shared key inputs for an entry whose C4 digest is `sc` (an operation's: its entry frame;
a profile's: its own C4 frame, U10 B1). -/
def keyBase (h : ByteArray → String) (p : VProfile) (c : Ctx) (sc : Digest) : Option KeyBase := do
  let lib ← FvdepCore.Ids.Commit.parse (String.ofList (c.digest.toList.take 40))
  some {
        specClosure := sc
        implSources :=
          h (FvdepCore.Hash.frame FvdepCore.Hash.Tag.implSources.spelling (paths1 c.mods))
        proofSources :=
          h (FvdepCore.Hash.frame FvdepCore.Hash.Tag.proofSources.spelling (paths2 c.mods))
        library := lib
        profile := p.evidence }

/-- What an entry's stages carry: the digest function, the limits, the profile, the context, the
proof build, the entry (a profile's carrier: U10 B1), its subject, its proof registry module +
constant (B6; U10 R3's name for a profile) + its C4 digest (the key's `specClosure`). -/
structure Job where
  h : ByteArray → String
  lim : Limits
  p : VProfile
  c : Ctx
  cp : Compiled
  e : Registry.Entry
  s : String
  R : String
  P : Name
  sc : Digest

/-- B7: the kernels once on e2_E, every statement's verdict over their vector. -/
def onKernels (j : Job) (d2 : Digest) (ps : List (Option ChallengeKey × Pre)) (ws : List String) :
    Except (Infra × String) (List (Kernel × Except (Infra × String) KernelStatus × String)) → E
  | .ok ks => .pure (judged j.s j.c.d1 d2 ps (kresults ks) (kernelLines ks), ws)
  | .error (c, d) =>
    match ps with
    | y :: _ => .pure (verdict j.s j.c.d1 d2 y.1 y.2 [] [.infra c d] [], ws)
    | [] => .pure (.admitted j.s, ws)

/-- B7 after e2_E: S → G → A per statement (the first stop = the entry's), then K. -/
def onExport2 (j : Job) (items : List (Stmt × Name)) (ws : List String) :
    Except Cause (Except String ByteArray) → E
  | .ok (.ok b2) =>
    let d2 := j.h b2
    let kb := keyBase j.h j.p j.c j.sc
    let js : List Item :=
      items.map fun y =>
        (kb.bind fun b => keyOf j.h b j.e y.2 (templateOf j.e.spec y.2 y.1),
          requestOf j.e.spec y.2 y.1)
    -- B7: e2_E parsed + indexed once, its view shared by every statement.
    let w2 := (readTables Lean.githash Lean.versionString b2).map viewOf
    match preAll (preOf j.p j.c.d1 d2 j.c.w1 w2) js with
    | .error (key, pre) => .pure (verdict j.s j.c.d1 d2 key pre [] [] [], ws)
    | .ok ps =>
      ask (.kernels b2 d2) Admit.Response.kernels? (.pure (internalOf j.s "the kernels", ws))
        (onKernels j d2 ps ws)
  | .ok (.error why) => .pure (.refused j.s s!"the export of its proofs failed: {why}" [], ws)
  | .error k => .pure (infraOf j.s k, ws)

/-- B6 (3): the mapped theorems' roots check, then e2_E. -/
def onRootsT (j : Job) (items : List (Stmt × Name)) (ws : List String) :
    Except Cause (Option (Option Nat)) → E
  | .ok none =>
    ask (.leanexport j.cp.view [j.R] (roots2 (items.map (·.2)))) Admit.Response.leanexport?
      (.pure (internalOf j.s "export 2", ws)) (onExport2 j items ws)
  | .ok (some l) =>
    .pure
      (.refused j.s s!"{missingRoot [j.R] (dedupStr (items.map fun y => dotted y.2)) l} is absent"
          [],
        ws)
  | .error k => .pure (infraOf j.s k, ws)

/-- B6 (2) after P_E: its map under the countdown + the checks, the theorems' grammar, then their
roots check. -/
def onProofs (j : Job) (ss : List Stmt) : Except Cause (Except String ByteArray) → E
  | .ok (.ok b) =>
    match readTables Lean.githash Lean.versionString b with
    | .error f =>
      eout
        (.refused j.s (MapFail.text .unreadable)
          [s!"the export is unreadable: line {f.line}: {f.reason}"])
    | .ok tp =>
      match mapping j.lim.decodeNodes (proofFacts tp) j.P ss with
      | .error m => eout (.refused j.s m.text [])
      | .ok (pr, ts) =>
        let ws := (ignoredCompat j.s ss pr).toList
        match firstBadName 0 (ts.map ("", ·)) with
        | some (_, n) => .pure (.refused j.s s!"the name {n} is outside the export's names" [], ws)
        | none =>
          ask (.roots j.cp.view [j.R] (dedupStr (ts.map dotted))) Admit.Response.roots?
            (.pure (internalOf j.s "the roots check", ws)) (onRootsT j (ss.zip ts) ws)
  | .ok (.error why) => eout (.refused j.s s!"the export of its proofs failed: {why}" [])
  | .error k => eout (infraOf j.s k)

/-- B6 (1): the proof registry's roots check, then P_E. -/
def onRootsP (j : Job) (ss : List Stmt) : Except Cause (Option (Option Nat)) → E
  | .ok none =>
    ask (.leanexport j.cp.view [j.R] [dotted j.P]) Admit.Response.leanexport?
      (eout (internalOf j.s "the proof registry export")) (onProofs j ss)
  | .ok (some _) => eout (.refused j.s "no proof registry" [])
  | .error k => eout (infraOf j.s k)

/-- B6 (1), every entry kind: its proof registry module's build, then the registry constant's roots
check, then `k`. -/
def registry (j : Job) (k : Except Cause (Option (Option Nat)) → E) : E :=
  match j.cp.mods.lookup j.R with
  | none => eout (.refused j.s "no proof registry" [])
  | some (.failed d) | some (.skipped d) => eout (.refused j.s s!"proof build failed ({d})" [])
  | some .ok =>
    ask (.roots j.cp.view [j.R] [dotted j.P]) Admit.Response.roots?
      (eout (internalOf j.s "the roots check")) k

/-- One entry (B6, B7) stating `ss`: zero statements, then its proof registry, then its stages. -/
def entryWith (j : Job) (ss : List Stmt) : E :=
  if ss.isEmpty then eout (.refused j.s "no statement to prove" []) else registry j (onRootsP j ss)

/-- One operation entry. -/
def entry (h : ByteArray → String) (lim : Limits) (p : VProfile) (c : Ctx) (cp : Compiled)
    (e : Registry.Entry) : E :=
  entryWith
    ⟨h, lim, p, c, cp, e, subject e.id e.version, dotted (reroot e.module), proofsName e.module,
      h (entryFrame c.facts e.module)⟩
    (statementsOf c.lists e)

/-- U10 B2: a published profile entry = U7's path over its carrier (its claims as `prop`
statements; R3's registry; its own C4 digest). -/
def publishedEntry (h : ByteArray → String) (lim : Limits) (p : VProfile) (c : Ctx) (cp : Compiled)
    (pe : ProfileEntry) : E :=
  entryWith
    ⟨h, lim, p, c, cp, carrier h false pe, subject pe.id pe.version, dotted (reroot pe.module),
      profileProofsName false pe.module, h (profileFrame c.facts pe.module)⟩
    ((claimsOf pe).map .prop)

/-! ## A preview entry (U10 B2) -/

/-- B2: a preview's PREVIEW line from its claims' results (its stderr: `ws` + the publish
warnings), or the entry's infrastructure. -/
def previewOut (j : Job) (pe : ProfileEntry) (ws : List String) :
    Except Outcome (List (Name × Option String)) → E
  | .error o => .pure (o, ws)
  | .ok rs =>
    .pure
      (.preview j.s rs.length (rs.filterMap fun r => r.2.map (dotted r.1, ·)),
        ws ++
          publishWarnings j.c.lists j.s pe
            (rs.filterMap fun r => if r.2.isNone then some r.1 else none))

/-- B2 (iv) after K: each mapped claim's verdict over the kernels' vector; K's own fault = the
first mapped claim's infrastructure. -/
def onPreKernels (j : Job) (pe : ProfileEntry) (d2 : Digest)
    (cs : List (Name × Option (Option ChallengeKey × Pre))) (ws : List String) :
    Except (Infra × String) (List (Kernel × Except (Infra × String) KernelStatus × String)) → E
  | .ok ks =>
    previewOut j pe ws
      (claimResults (fun x => verdict j.s j.c.d1 d2 x.1 x.2 (kresults ks) [] (kernelLines ks)) cs)
  | .error (c, d) =>
    match cs.findSome? (·.2) with
    | some x => .pure (verdict j.s j.c.d1 d2 x.1 x.2 [] [.infra c d] [], ws)
    | none => .pure (internalOf j.s "the kernels", ws)

/-- B2 (iv) after e2_E: every mapped claim's S → G → A (no first stop); one failed → no kernel
(`failedResults`); else K once. -/
def onPreExport2 (j : Job) (pe : ProfileEntry) (cs : List (Name × Option Name)) (ws : List String) :
    Except Cause (Except String ByteArray) → E
  | .ok (.ok b2) =>
    let d2 := j.h b2
    let kb := keyBase j.h j.p j.c j.sc
    let w2 := (readTables Lean.githash Lean.versionString b2).map viewOf
    let ps : List (Name × Option (Option ChallengeKey × Pre)) :=
      cs.map fun y =>
        (y.1,
          y.2.map fun t =>
            (kb.bind fun b => keyOf j.h b j.e t (templateOf j.e.spec t (.prop y.1)),
              preOf j.p j.c.d1 d2 j.c.w1 w2 (requestOf j.e.spec t (.prop y.1))))
    match (ps.filter fun y => y.2.any fun x => !x.2.kernels).head? with
    | some (f, _) => previewOut j pe ws (failedResults j.s j.c.d1 d2 f ps)
    | none =>
      ask (.kernels b2 d2) Admit.Response.kernels? (.pure (internalOf j.s "the kernels", ws))
        (onPreKernels j pe d2 ps ws)
  | .ok (.error why) => .pure (.refused j.s s!"the export of its proofs failed: {why}" [], ws)
  | .error k => .pure (infraOf j.s k, ws)

/-- B2 (iv): the mapped theorems' roots check, then e2_E. -/
def onPreRootsT (j : Job) (pe : ProfileEntry) (cs : List (Name × Option Name)) (ws : List String) :
    Except Cause (Option (Option Nat)) → E
  | .ok none =>
    ask (.leanexport j.cp.view [j.R] (roots2 (cs.filterMap (·.2)))) Admit.Response.leanexport?
      (.pure (internalOf j.s "export 2", ws)) (onPreExport2 j pe cs ws)
  | .ok (some l) =>
    .pure
      (.refused j.s s!"{missingRoot [j.R] (dedupStr ((cs.filterMap (·.2)).map dotted)) l} is absent"
          [],
        ws)
  | .error k => .pure (infraOf j.s k, ws)

/-- B2 (ii) after P_E: its map under the countdown + the checks (an unmapped claim allowed); (iii)
no mapped claim → every claim `has no proof`, no e2_E; else the mapped theorems' grammar + roots
check. -/
def onPreProofs (j : Job) (pe : ProfileEntry) (cl : List Name) :
    Except Cause (Except String ByteArray) → E
  | .ok (.ok b) =>
    match readTables Lean.githash Lean.versionString b with
    | .error f =>
      eout
        (.refused j.s (MapFail.text .unreadable)
          [s!"the export is unreadable: line {f.line}: {f.reason}"])
    | .ok tp =>
      match previewMapping j.lim.decodeNodes (proofFacts tp) j.P cl with
      | .error m => eout (.refused j.s m.text [])
      | .ok (pr, ts) =>
        let ws := (ignoredCompat j.s (cl.map .prop) pr).toList
        let mapped := ts.filterMap id
        if mapped.isEmpty then previewOut j pe ws (.ok (cl.map (·, some "has no proof")))
        else
          match firstBadName 0 (mapped.map ("", ·)) with
          | some (_, n) =>
            .pure (.refused j.s s!"the name {n} is outside the export's names" [], ws)
          | none =>
            ask (.roots j.cp.view [j.R] (dedupStr (mapped.map dotted))) Admit.Response.roots?
              (.pure (internalOf j.s "the roots check", ws)) (onPreRootsT j pe (cl.zip ts) ws)
  | .ok (.error why) => eout (.refused j.s s!"the export of its proofs failed: {why}" [])
  | .error k => eout (infraOf j.s k)

/-- B2 (ii): the registry constant's roots check, then P_E. -/
def onPreRootsP (j : Job) (pe : ProfileEntry) (cl : List Name) :
    Except Cause (Option (Option Nat)) → E
  | .ok none =>
    ask (.leanexport j.cp.view [j.R] [dotted j.P]) Admit.Response.leanexport?
      (eout (internalOf j.s "the proof registry export")) (onPreProofs j pe cl)
  | .ok (some _) => eout (.refused j.s "no proof registry" [])
  | .error k => eout (infraOf j.s k)

/-- U10 B2: a preview entry — (i) no operation: its line alone, nothing read; else its proof
registry as a published entry's (R3's preview name), then (iii) or (iv). -/
def previewEntry (h : ByteArray → String) (lim : Limits) (p : VProfile) (c : Ctx) (cp : Compiled)
    (pe : ProfileEntry) : E :=
  if pe.operations.isEmpty then eout (.previewEmpty (subject pe.id pe.version))
  else
    let j : Job :=
      ⟨h, lim, p, c, cp, carrier h true pe, subject pe.id pe.version,
        dotted (previewRoot pe.module), profileProofsName true pe.module,
        h (profileFrame c.facts pe.module)⟩
    registry j (onPreRootsP j pe (claimsOf pe))

/-! ## The entries in order (B6; U10 B1) -/

/-- What admission judges, in order: the operation entries, the published profiles, the previews
(registry order each). -/
inductive Target where
  | op (e : Registry.Entry)
  | pub (pe : ProfileEntry)
  | pre (pe : ProfileEntry)

def targets (l : Lists) : List Target :=
  l.entries.map .op ++ l.profiles.map .pub ++ l.previews.map .pre

/-- A target's plan. -/
def Target.run (h : ByteArray → String) (lim : Limits) (p : VProfile) (c : Ctx) (cp : Compiled) :
    Target → E
  | .op e => entry h lim p c cp e
  | .pub pe => publishedEntry h lim p c cp pe
  | .pre pe => previewEntry h lim p c cp pe

/-- A target stating nothing to judge (an entry or a published profile without a statement, a
preview without an operation) + its result. -/
def Target.idle (l : Lists) : Target → Option Outcome
  | .op e =>
    if (statementsOf l e).isEmpty then
      some (.refused (subject e.id e.version) "no statement to prove" [])
    else none
  | .pub pe =>
    if (claimsOf pe).isEmpty then
      some (.refused (subject pe.id pe.version) "no statement to prove" [])
    else none
  | .pre pe =>
    if pe.operations.isEmpty then some (.previewEmpty (subject pe.id pe.version)) else none

/-- Each target's plan in order; an infrastructure outcome ends the loop. -/
def loop (h : ByteArray → String) (lim : Limits) (p : VProfile) (c : Ctx) (cp : Compiled) :
    List Target → Plan (List (Outcome × List String))
  | [] => .pure []
  | t :: ts =>
    (t.run h lim p c cp).bind fun r =>
      if r.1.isInfra then .pure [r] else (loop h lim p c cp ts).bind fun rest => .pure (r :: rest)

/-! ## Results (B8) -/

/-- U10 B2: a preview's lines — every claim proven, or the unproven count + one detail line per
unproven claim (statement order). -/
def previewLines (s : String) (n : Nat) (us : List (String × String)) : List String :=
  if us.isEmpty then [s!"PREVIEW {s}: every claim proven"]
  else
    s!"PREVIEW {s}: {us.length} of {n} claims unproven" ::
      us.map fun u => detailLine s!"{u.1}: {u.2}"

/-- B8: an outcome's stdout lines. -/
def outLines : Outcome → List String
  | .admitted s => [admittedLine s]
  | .refused s r ds => refusedLine s r :: ds.map detailLine
  | .infra s c ds => infraLine c.code s!"{s}: {c.detail}" :: ds.map detailLine
  | .preview s n us => previewLines s n us
  | .previewEmpty s => [s!"PREVIEW {s}: no operations"]

/-- B8: the first infrastructure outcome's line. -/
def infraLineOf (rs : List (Outcome × List String)) : Option String :=
  rs.findSome? fun r =>
    match r.1 with
    | .infra s c _ => some (infraLine c.code s!"{s}: {c.detail}")
    | _ => none

/-- B8: the results — stdout = each outcome's lines in order; stderr = the warnings, the scope,
then (an infrastructure outcome) its line last; exit 2 > 1 > 0. -/
def render (digest pid : String) (rs : List (Outcome × List String)) :
    List String × List String × UInt32 :=
  let infra := infraLineOf rs
  (rs.flatMap fun r => outLines r.1, rs.flatMap (·.2) ++ [scopeLine digest pid] ++ infra.toList,
    if infra.isSome then 2 else if rs.any fun r => r.1.isRefused then 1 else 0)

/-- B8's writes: the results on stdout, then stderr, then the exit. -/
def finish (digest pid : String) (rs : List (Outcome × List String)) : Plan UInt32 :=
  let (o, e, code) := render digest pid rs
  .step (.out (lines o)) fun _ => .step (.err (lines e)) fun _ => .pure code

/-- B6: one proof build for every target stating a statement (none when no target states one:
each target's idle result), then the targets, then the results. -/
def entries (h : ByteArray → String) (lim : Limits) (p : VProfile) (c : Ctx) : Plan UInt32 :=
  match targets c.lists with
  | [] => stop [noEntry] 0
  | ts =>
    if ts.all fun t => (t.idle c.lists).isSome then
      finish c.digest p.id (ts.filterMap fun t => (t.idle c.lists).map (·, []))
    else
      ask (.compile c.view (phase2 c.mods)) Admit.Response.compile?
        (stop [internal "the proof build"] 2) fun
        | .ok cp => (loop h lim p c cp ts).bind (finish c.digest p.id)
        | .error k => stop [causeLine k] 2

/-- A global stop's writes. -/
def gstop : GStop → Plan UInt32
  | .refused ss => .step (.out (lines (ss.map fun y => refusedLine y.1 y.2))) fun _ => .pure 1
  | .fail st => stop [st.line] 2

/-- `fvdep admit <dir> [--base <rev>]` (`h` = the digest function, IO: SHA-256 hex; `p` = the
verification profile, `verification`). -/
def plan (h : ByteArray → String) (lim : Limits) (p : VProfile) (dir : String)
    (rev : Option String) : Plan UInt32 :=
  (global h lim dir rev).bind fun
    | .error g => gstop g
    | .ok c => entries h lim p c

/-! ## The command line -/

/-- Human-facing usage text of `fvdep admit` (CLI help). -/
def usage : String :=
  "Usage: fvdep admit <dir> [--base <rev>] [--json]\n\n" ++
    "Checks a library working copy for admission to the fvdep library.\n" ++
    "Reads the library sources in <dir> once and builds them in the sandbox.\n" ++
    "Then checks the proofs of each entry under the verification profile.\n\n" ++
    "Prints one line for each entry: ADMITTED, or REFUSED with the reason.\n" ++
    "A preview profile prints PREVIEW, with each claim that is not proven.\n" ++
    "No file under <dir> changes. fvdep's own cache can change.\n" ++
    "A later run on this machine can use from the cache what a checker accepted before\n" ++
    "for the same proofs. It prints a line when it does.\n\n" ++
    "Options:\n" ++
    "  --base <rev>  Also check that no published entry changes against the\n" ++
    "                index.json of commit <rev>.\n" ++
    "  --json        Print the result as one JSON document (schema 1).\n" ++
    "  --help        Show this help.\n"

end FvdepCore.Admit.Plan

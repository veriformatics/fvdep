import FvdepCore.Admit.Entry
import FvdepCore.Profile.Barrier

/-! `fvdep admit <dir> [--base <rev>]` as a plan (contract `docs/contracts/U7-judge.md` Part B
B1–B10): the admission effects answer raw observations; the pure stages decide in B1's order —
destinations, the base, tools + pins, the capture Σ (+ its toolchain), the barrier, phase 1 (fills +
view, the registry constants' roots check, e1a + candidate discovery, the candidate roots' grammar +
roots check, e1, the observation), B5 (Facts₁, the candidate index, C7 against the base) — a
global stage ending at its first stop; then one proof build for every entry stating a statement, and
each entry's plan in registry order (its mapping, its exports, S → G → A per statement, the kernels
once), the loop ending at the first infrastructure outcome; the results leave together (B8). Every
message = one line through interface §1's line rule. -/

namespace FvdepCore.Admit.Plan

open Lean FvdepCore FvdepCore.Admit FvdepCore.Evidence FvdepCore.Judge FvdepCore.Export
open FvdepCore.Index FvdepCore.Index.Registry FvdepCore.Index.Rules FvdepCore.Index.Statuses
open FvdepCore.Index.Command (lines stop internal textOfBytes mismatch)
open FvdepCore.Index.Assemble (trimText entryFrame)
open FvdepCore.Oracle (Cause)

/-- T's admission limits (B·Q2 measures them; the dev seam overrides): B4a's request cap =
`requestBytes` (B·Q2: the launch library's 180,589 bytes). -/
structure Limits where
  decodeNodes : Nat := 1000000
  observeSeconds : Nat := 300
  requestBytes : Nat := 1048576
  profile : FvdepCore.Profile.Limits := {}
  deriving DecidableEq, Repr

/-! ## Texts (presentation) -/

def refusedLine (s r : String) : String := s!"REFUSED {s}: {r}"

def admittedLine (s : String) : String := s!"ADMITTED {s}"

def detailLine (d : String) : String := s!"  detail: {d}"

def infraLine (c : Code) (d : String) : String := s!"infra {codeWord c}: {d}"

def causeLine (c : Cause) : String := infraLine (infraCode c.code) c.detail

def ioLine (d : String) : String := infraLine .io d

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

/-- A global stop: `REFUSED` lines on stdout (exit 1), or one stderr line (exit 2). -/
inductive GStop where
  | refused (ls : List String)
  | fail (line : String)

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
    | .error e => gfail (.fail (ioLine s!"the observation {e.text}"))
    | .ok a =>
      match observed t1 q a (modFactsOf x.mods fmods) (entryFilesOf x.mods) with
      | .error why => gfail (.fail (ioLine why))
      | .ok o =>
        match candidateIndex x.lim.decodeNodes x.h x.tc o prov with
        | .error (.refused s r) => gfail (.refused [refusedLine s r])
        | .error (.infra d) => gfail (.fail (ioLine d))
        | .ok (i, l) =>
          let ctx : Ctx := ⟨x.mods, x.digest, view, x.h b1, viewOf t1, o.facts, l, i⟩
          match x.base with
          | none => .pure (.ok ctx)
          | some (oid, bi) =>
            match baseStops i oid bi with
            | [] => .pure (.ok ctx)
            | ss => gfail (.refused (ss.map fun y => refusedLine y.1 y.2))
  | .error c => gfail (.fail (causeLine c))

/-- B4 after e1: the questions, then the observation step. -/
def onExport1 (x : Run) (view : String) (prov : RawLists) (fmods : List (String × List String)) :
    Except Cause (Except String ByteArray) → G
  | .ok (.ok b1) =>
    match readTables Lean.githash Lean.versionString b1 with
    | .error f =>
      gfail (.fail (ioLine s!"the trusted export is unreadable: line {f.line}: {f.reason}"))
    | .ok t1 =>
      match questionsOf (e1Names t1) prov with
      | none => gfail (.fail (ioLine "internal: a certificate literal outside the node tables"))
      | some q =>
        let rb := FvdepCore.Json.print q.toJson
        if x.lim.requestBytes < rb.size then
          gfail (.fail (ioLine s!"the observation request passes {x.lim.requestBytes} bytes"))
        else
          ask (.observe view (x.h rb) rb x.lim.observeSeconds) Admit.Response.observe?
            (gfail (.fail (internal "the observation")))
            (onObserve x view b1 t1 q (x.h rb) prov fmods)
  | .ok (.error why) => gfail (.fail (ioLine s!"the trusted export failed: {why}"))
  | .error c => gfail (.fail (causeLine c))

/-- B4: the candidate roots' check, then e1. -/
def onRoots1 (x : Run) (view : String) (prov : RawLists) (fmods : List (String × List String))
    (cands : List (String × Name)) : Except Cause (Option (Option Nat)) → G
  | .ok none =>
    ask (.leanexport view libRoots (roots1 (cands.map (·.2)))) Admit.Response.leanexport?
      (gfail (.fail (internal "export 1"))) (onExport1 x view prov fmods)
  | .ok (some l) =>
    let m := missingRoot libRoots (cands.map fun y => dotted y.2) l
    let s := ((cands.find? fun y => dotted y.2 == m).map (·.1)).getD "library"
    gfail (.refused [refusedLine s s!"{m} names no declaration of the library"])
  | .error c => gfail (.fail (causeLine c))

/-- B4 after e1a: the provisional read under the budget, the candidate roots (U10 B1: + the preview
list when present) + their grammar, then their roots check. -/
def onExportA (x : Run) (view : String) (fmods : List (String × List String)) :
    Except Cause (Except String ByteArray) → G
  | .ok (.ok b) =>
    match readTables Lean.githash Lean.versionString b with
    | .error f =>
      gfail (.fail (ioLine s!"the registry export is unreadable: line {f.line}: {f.reason}"))
    | .ok ta =>
      match budgetedRaw x.lim.decodeNodes (provisionalFacts ta (modFactsOf x.mods fmods)) with
      | .error rf =>
        match readStop rf with
        | .refused s r => gfail (.refused [refusedLine s r])
        | .infra d => gfail (.fail (ioLine d))
      | .ok prov =>
        let cands := dedupRoots (candidateRoots prov ++ (previewRoots fmods).map ("library", ·))
        match firstBadName 0 cands with
        | some (s, n) =>
          gfail (.refused [refusedLine s s!"the name {n} is outside the export's names"])
        | none =>
          ask (.roots view libRoots (cands.map fun y => dotted y.2)) Admit.Response.roots?
            (gfail (.fail (internal "the roots check"))) (onRoots1 x view prov fmods cands)
  | .ok (.error why) => gfail (.fail (ioLine s!"the registry export failed: {why}"))
  | .error c => gfail (.fail (causeLine c))

/-- B4: the registry constants' roots check (an absent one = C2's form refusal), then e1a (U10 B1:
the preview list joins both when its module is present). -/
def onRootsReg (x : Run) (view : String) (fmods : List (String × List String)) :
    Except Cause (Option (Option Nat)) → G
  | .ok none =>
    ask (.leanexport view libRoots ((registryRoots fmods).map dotted)) Admit.Response.leanexport?
      (gfail (.fail (internal "the registry export"))) (onExportA x view fmods)
  | .ok (some l) =>
    gfail
      (.refused
        [refusedLine "library"
            ("the registry uses a form fvdep cannot read: " ++
              missingRoot libRoots ((registryRoots fmods).map dotted) l)])
  | .error c => gfail (.fail (causeLine c))

/-- B4: the fills + one view (a candidate's failure = its refusal), then the registry roots. -/
def onFill (x : Run) : Except Cause Filled → G
  | .ok (.ok view fmods) =>
    ask (.roots view libRoots ((registryRoots fmods).map dotted)) Admit.Response.roots?
      (gfail (.fail (internal "the roots check"))) (onRootsReg x view fmods)
  | .ok (.candidate m l) => gfail (.refused [refusedLine "library" s!"{m} failed to build: {l}"])
  | .error c => gfail (.fail (causeLine c))

/-- B3: P5b's intake + U6 B3 over the disposition, then the fills over the same projection. -/
def onBarrier (x : Run) (req : FvdepCore.Profile.Request) (rd : String) :
    Except (Infra × String) ByteArray → G
  | .ok b =>
    match FvdepCore.Profile.verdictOf req rd b with
    | .accepted _ =>
      ask (.fill (phase1 x.mods)) Admit.Response.fill?
        (gfail (.fail (internal "the library build"))) (onFill x)
    | .refused _ f => gfail (.refused [refusedLine "library" (barrierText f)])
    | .infra c d => gfail (.fail (infraLine (infraCode c) d))
  | .error (c, d) => gfail (.fail (infraLine (infraCode c) d))

/-- B2: Σ's modules + toolchain, then the barrier over its phase-1 projection. -/
def onCapture (h : ByteArray → String) (lim : Limits) (base : Option (String × Option IndexFile))
    (fp : String) : Except Cause Sigma → G
  | .ok s =>
    match sigmaModules s with
    | .error p => gfail (.fail (ioLine s!"{p} is outside the library's module grammar"))
    | .ok mods =>
      let tc := textOfBytes s.toolchain
      if trimText tc = FvdepCore.Index.Command.toolchain then
        let x : Run := ⟨h, lim, tc, base, mods, sigmaDigest h s⟩
        let req :=
          FvdepCore.Profile.requestOf .library [] lim.profile
            ((phase1 mods).map fun y => (y.1, h y.2)) fp
        let rb := FvdepCore.Json.print req.toJson
        ask (.barrier rb (phase1 mods)) Admit.Response.barrier?
          (gfail (.fail (internal "the profile check"))) (onBarrier x req (h rb))
      else gfail (.fail (mismatch (trimText tc)))
  | .error c => gfail (.fail (causeLine c))

/-- B1: T1 + K4, then the capture. -/
def onTools (h : ByteArray → String) (lim : Limits) (dir : String)
    (base : Option (String × Option IndexFile)) : Except Cause String → G
  | .ok fp =>
    ask (.capture dir) Admit.Response.capture? (gfail (.fail (internal "the library capture")))
      (onCapture h lim base fp)
  | .error c => gfail (.fail (causeLine c))

/-- The tools' step (after the destinations + the base). -/
def tools (h : ByteArray → String) (lim : Limits) (dir : String)
    (base : Option (String × Option IndexFile)) : G :=
  ask .tools Admit.Response.tools? (gfail (.fail (internal "the tools"))) (onTools h lim dir base)

/-- B9: the base commit + its index (decoded: an undecodable trusted baseline = infrastructure). -/
def onBase (h : ByteArray → String) (lim : Limits) (dir : String) :
    Except BaseFail (String × Option ByteArray) → G
  | .ok (oid, none) => tools h lim dir (some (oid, none))
  | .ok (oid, some b) =>
    match decodeIndex b with
    | .error e => gfail (.fail (ioLine s!"the index.json of {oid} is outside schema 1: {e.render}"))
    | .ok i => tools h lim dir (some (oid, some i))
  | .error (.usage l) | .error (.infra l) => gfail (.fail l)

/-- B10: the destinations, then the base (when given) or the tools. -/
def onDest (h : ByteArray → String) (lim : Limits) (dir : String) (rev : Option String) :
    Except String Dest → G
  | .ok d =>
    match overlap d with
    | some c => gfail (.fail (overlapLine c d.library))
    | none =>
      match rev with
      | some r =>
        ask (.base dir r) Admit.Response.base? (gfail (.fail (internal "the base read")))
          (onBase h lim dir)
      | none => tools h lim dir none
  | .error why => gfail (.fail why)

/-- The global stage: its first stop, or the context the entries need. -/
def global (h : ByteArray → String) (lim : Limits) (dir : String) (rev : Option String) : G :=
  ask (.dest dir) Admit.Response.dest? (gfail (.fail (internal "the destinations")))
    (onDest h lim dir rev)

/-! ## Each entry (B6, B7) -/

/-- An entry's result + its stderr warnings. -/
abbrev E := Plan (Outcome × List String)

def eout (o : Outcome) : E := .pure (o, [])

def infraOf (s : String) (c : Cause) : Outcome := .infra s ⟨infraCode c.code, c.detail⟩ []

def internalOf (s what : String) : Outcome := .infra s ⟨.internal, internal what⟩ []

/-- B7's shared key inputs for entry `e`. -/
def keyBase (h : ByteArray → String) (p : VProfile) (c : Ctx) (e : Registry.Entry) :
    Option KeyBase := do
  let lib ← FvdepCore.Ids.Commit.parse (String.ofList (c.digest.toList.take 40))
  some {
        specClosure := h (entryFrame c.facts e.module)
        implSources :=
          h (FvdepCore.Hash.frame FvdepCore.Hash.Tag.implSources.spelling (paths1 c.mods))
        proofSources :=
          h (FvdepCore.Hash.frame FvdepCore.Hash.Tag.proofSources.spelling (paths2 c.mods))
        library := lib
        profile := p.evidence }

/-- What an entry's stages carry: the digest function, the limits, the profile, the context, the
proof build, the entry, its subject + its proof registry module. -/
structure Job where
  h : ByteArray → String
  lim : Limits
  p : VProfile
  c : Ctx
  cp : Compiled
  e : Registry.Entry
  s : String
  R : String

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
    let kb := keyBase j.h j.p j.c j.e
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
      match mapping j.lim.decodeNodes (proofFacts tp) (proofsName j.e.module) ss with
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
    ask (.leanexport j.cp.view [j.R] [dotted (proofsName j.e.module)]) Admit.Response.leanexport?
      (eout (internalOf j.s "the proof registry export")) (onProofs j ss)
  | .ok (some _) => eout (.refused j.s "no proof registry" [])
  | .error k => eout (infraOf j.s k)

/-- One entry (B6, B7): zero statements, its proof registry module's build, then its stages. -/
def entry (h : ByteArray → String) (lim : Limits) (p : VProfile) (c : Ctx) (cp : Compiled)
    (e : Registry.Entry) : E :=
  let s := subject e.id e.version
  let ss := statementsOf c.lists e
  if ss.isEmpty then eout (.refused s "no statement to prove" [])
  else
    let R := dotted (reroot e.module)
    match cp.mods.lookup R with
    | none => eout (.refused s "no proof registry" [])
    | some (.failed d) | some (.skipped d) => eout (.refused s s!"proof build failed ({d})" [])
    | some .ok =>
      ask (.roots cp.view [R] [dotted (proofsName e.module)]) Admit.Response.roots?
        (eout (internalOf s "the roots check")) (onRootsP ⟨h, lim, p, c, cp, e, s, R⟩ ss)

/-- Each entry's plan in registry order; an infrastructure outcome ends the loop. -/
def loop (h : ByteArray → String) (lim : Limits) (p : VProfile) (c : Ctx) (cp : Compiled) :
    List Registry.Entry → Plan (List (Outcome × List String))
  | [] => .pure []
  | e :: es =>
    (entry h lim p c cp e).bind fun r =>
      if r.1.isInfra then .pure [r] else (loop h lim p c cp es).bind fun rest => .pure (r :: rest)

/-! ## Results (B8) -/

/-- B8: an outcome's stdout lines. -/
def outLines : Outcome → List String
  | .admitted s => [admittedLine s]
  | .refused s r ds => refusedLine s r :: ds.map detailLine
  | .infra s c ds => infraLine c.code s!"{s}: {c.detail}" :: ds.map detailLine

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

/-- B6: one proof build for every entry stating a statement (none when no entry states one), then
the entries, then the results. -/
def entries (h : ByteArray → String) (lim : Limits) (p : VProfile) (c : Ctx) : Plan UInt32 :=
  match c.lists.entries with
  | [] => stop [noEntry] 0
  | es =>
    if es.all fun e => (statementsOf c.lists e).isEmpty then
      finish c.digest p.id
        (es.map fun e => (.refused (subject e.id e.version) "no statement to prove" [], []))
    else
      ask (.compile c.view (phase2 c.mods)) Admit.Response.compile?
        (stop [internal "the proof build"] 2) fun
        | .ok cp => (loop h lim p c cp es).bind (finish c.digest p.id)
        | .error k => stop [causeLine k] 2

/-- A global stop's writes. -/
def gstop : GStop → Plan UInt32
  | .refused ls => .step (.out (lines ls)) fun _ => .pure 1
  | .fail l => stop [l] 2

/-- `fvdep admit <dir> [--base <rev>]` (`h` = the digest function, IO: SHA-256 hex; `p` = the
verification profile, `v1`). -/
def plan (h : ByteArray → String) (lim : Limits) (p : VProfile) (dir : String)
    (rev : Option String) : Plan UInt32 :=
  (global h lim dir rev).bind fun
    | .error g => gstop g
    | .ok c => entries h lim p c

/-! ## The command line -/

/-- Human-facing usage text of `fvdep admit` (CLI help). -/
def usage : String :=
  "Usage: fvdep admit <dir> [--base <rev>]\n\n" ++
    "Checks a library working copy for admission to the fvdep library.\n" ++
    "Reads the library sources in <dir> once and builds them in the sandbox.\n" ++
    "Then checks the proofs of each entry under the verification profile.\n\n" ++
    "Prints one line for each entry: ADMITTED, or REFUSED with the reason.\n" ++
    "No file under <dir> changes. fvdep's own cache can change.\n\n" ++
    "Options:\n" ++
    "  --base <rev>  Also check that no published entry changes against the\n" ++
    "                index.json of commit <rev>.\n" ++
    "  --help        Show this help.\n"

end FvdepCore.Admit.Plan

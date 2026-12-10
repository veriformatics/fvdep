import FvdepCore.Admit.Discover
import FvdepCore.Judge.Plan

/-! U7 Part B B6 + B7 (contract `docs/contracts/U7-judge.md`), one entry's pure stages after its
phase-2 exports: the statements (obligations, then the compat), P_E's map (C2's `ProofsAt` under
B5's countdown) + its checks, each statement's request, template + challenge key, S → G → A per
statement on views parsed once, the kernels' vector shared by every statement, U2 E5 per statement →
the entry's outcome; U10 B1 + B2's profile parts (the claims, the carrier, a preview's map, its
per-claim results + reasons, the publish warnings). Pure. -/

namespace FvdepCore.Admit

open Lean FvdepCore.Evidence FvdepCore.Judge FvdepCore.Export FvdepCore.Index
open FvdepCore.Index.Registry FvdepCore.Index.Rules FvdepCore.Index.Statuses

/-- B6 + B7: one statement of an entry — an obligation, or its compat (the target entry's
`<id>@<version>` + spec). -/
inductive Stmt where
  | prop (o : Name)
  | compat (target : String) (old : Name)
  deriving DecidableEq, Repr

/-- An entry's statements in order: its obligations (entry order), then its compat. -/
def statementsOf (l : Lists) (e : Registry.Entry) : List Stmt :=
  e.obligations.map .prop ++
    (e.compat.bind fun c =>
        (listedAt? l e.id c).map fun t => .compat (subject t.id t.version) t.spec).toList

/-- A compat statement. -/
def Stmt.isCompat : Stmt → Bool
  | .compat .. => true
  | .prop _ => false

/-- B6 (2)'s refusals of a proof registry. -/
inductive MapFail where
  | budget (c : Name) (n : Nat)
  | unreadable
  | unmapped (o : Name)
  | twice (o : Name)
  | noCompat
  deriving DecidableEq, Repr

def MapFail.text : MapFail → String
  | .budget c n => s!"{c} passes its decode budget of {n} nodes"
  | .unreadable => "the proof registry uses a form fvdep cannot read"
  | .unmapped o => s!"{o} has no proof"
  | .twice o => s!"{o} is mapped twice"
  | .noCompat => "the compat statement has no proof"

/-- P_E's projection as facts: its declarations, no module of origin (P_E carries none ⇒ no
constant reads through: a proof registry = one literal). -/
def proofFacts (t : Tables) : Facts := factsWith (fun _ => .anonymous) t

/-- One statement's theorem from the map. -/
def theoremOf (p : Proofs) : Stmt → Except MapFail Name
  | .prop o =>
    match p.obligations.filter (·.1 == o) with
    | [] => .error (.unmapped o)
    | [x] => .ok x.2
    | _ => .error (.twice o)
  | .compat _ _ =>
    match p.compat with
    | some t => .ok t
    | none => .error .noCompat

/-- B6 (2) + (4): each statement's theorem in statement order, else the first failing check — an
obligation whose theorem an earlier obligation of the entry already maps = its `mapped twice`
(`used` = the earlier obligations' theorems). -/
def theoremsOf (p : Proofs) : List Stmt → List Name → Except MapFail (List Name)
  | [], _ => .ok []
  | s :: ss, used =>
    match theoremOf p s with
    | .error m => .error m
    | .ok t =>
      match s with
      | .prop o =>
        if used.contains t then .error (.twice o) else (theoremsOf p ss (t :: used)).map (t :: ·)
      | .compat .. => (theoremsOf p ss used).map (t :: ·)

/-- B6 (2): the map `P` under the countdown → the map + each statement's theorem (statement order),
or the first failing check. -/
def mapping (k : Nat) (F : Facts) (P : Name) (ss : List Stmt) :
    Except MapFail (Proofs × List Name) :=
  match defValue? F P with
  | none => .error .unreadable
  | some v =>
    if (withinF F rootModule k v [] [P]).isNone then .error (.budget P k)
    else
      match readProofs F P with
      | .error _ => .error .unreadable
      | .ok p => (theoremsOf p ss []).map (p, ·)

/-- C5's warning: a compat theorem mapped while the entry declares no compat statement. -/
def ignoredCompat (s : String) (ss : List Stmt) (p : Proofs) : Option String :=
  match p.compat with
  | some t => if ss.any Stmt.isCompat then none else some (Warning.ignored s t).render
  | none => none

/-- B7: a statement's judge request (theorem `t`; the entry's spec `spec`). -/
def requestOf (spec t : Name) : Stmt → Request
  | .prop o => { impl := .anonymous, spec := o, proof := t, abi := none, kind := .prop }
  | .compat _ old => { impl := spec, spec := old, proof := t, abi := none, kind := .compat }

/-- S0: a statement's template (its names spelled as the steps take them). -/
def templateOf (spec t : Name) : Stmt → Template
  | .prop o =>
    { shape := .fn
      impl := ""
      spec := dotted o
      proof := dotted t
      abi := none
      kind := .prop }
  | .compat target old =>
    { shape := .fn
      impl := dotted spec
      spec := dotted old
      proof := dotted t
      abi := none
      kind := .compat
      target := some target }

/-- B7's shared key inputs: C4's digest, Σ's projections' digests, the synthetic commit, the
profile. -/
structure KeyBase where
  specClosure : Digest
  implSources : Digest
  proofSources : Digest
  library : FvdepCore.Ids.Commit
  profile : Profile

/-- B7: a statement's challenge key (`decl` = the entry, proof kind, the theorem), `none` when the
entry's id or version is outside the canonical grammar. -/
def keyOf (h : ByteArray → String) (b : KeyBase) (e : Registry.Entry) (t : Name) (x : Template) :
    Option ChallengeKey := do
  let m ← FvdepCore.Ids.ModuleId.parse e.id
  let v ← FvdepCore.Ids.EntryVersion.parse e.version
  some {
        request :=
          { decl :=
              { module := m
                version := v
                shape := none
                kind := .proof
                impl := none
                proof := some (dotted t)
                adapter := none }
            specClosure := b.specClosure
            implSources := some b.implSources
            proofSources := some b.proofSources
            adapter := none }
        library := b.library
        profile := b.profile
        statement := statementDigest h x }

/-- B7: one statement's S → G → A over e1's view + e2_E's (each export parsed + indexed once: the
caller builds `w2` once per e2_E; an unreadable e2_E = J1's statement mismatch with its line, as
`stages` reads it). -/
def preOf (p : VProfile) (d1 d2 : Digest) (w1 : View) (w2 : Except Export.Refusal View)
    (r : Request) : Pre :=
  match w2 with
  | .error f =>
    ⟨[.statement d1 d2 false], [s!"the solution export is unreadable: line {f.line}: {f.reason}"],
      false, 0⟩
  | .ok w => stagesOn p r d1 d2 w1 w

/-- B7: a statement as judged — its challenge key (`none`: outside the key's grammar) + its
request. -/
abbrev Item := Option ChallengeKey × Request

/-- B7's order: every statement's S → G → A first, in statement order; the first that stops (no
kernel phase) ends the entry. -/
def preAll (f : Request → Pre) :
    List Item → Except (Option ChallengeKey × Pre) (List (Option ChallengeKey × Pre))
  | [] => .ok []
  | x :: xs =>
    let pre := f x.2
    if pre.kernels then (preAll f xs).map ((x.1, pre) :: ·) else .error (x.1, pre)

/-- B7: a statement's observations in E6's order (`passing`'s): no implementation profile, phase 1
(e1), phase 2 (e2_E), then the judge's. -/
def statementObs (d1 d2 : Digest) (pre : Pre) (ks : List (Kernel × KResult)) : List Obs :=
  [.implProfile none, .phase1 (.ok d1), .phase2 d1 (.ok d2)] ++ judgeObs pre d2 ks

/-- One entry's result (B8; U10 B2: a preview's line — its claim count + each unproven claim with
its reason, statement order — or an emptied preview's). -/
inductive Outcome where
  | admitted (subject : String)
  | refused (subject reason : String) (details : List String)
  | infra (subject : String) (cause : Reason) (details : List String)
  | preview (subject : String) (claims : Nat) (unproven : List (String × String))
  | previewEmpty (subject : String)
  deriving DecidableEq, Repr

/-- An outcome's kind. -/
def Outcome.isAdmitted : Outcome → Bool
  | .admitted _ => true
  | _ => false

def Outcome.isRefused : Outcome → Bool
  | .refused .. => true
  | _ => false

def Outcome.isInfra : Outcome → Bool
  | .infra .. => true
  | _ => false

/-! ## Profiles (U10 B1, B2) -/

/-- R2: a profile entry's claims in statement order (each operation's exact claim, then its
witness claims). -/
def claimsOf (pe : ProfileEntry) : List Name := pe.operations.flatMap opClaims

/-- U10 B1: a profile entry's carrier — the `Registry.Entry` the frozen key + statement code reads
(`keyOf`: its id + version alone): id = `profile.p` + the SHA-256 hex of
`<area>:<profile>@<version>` (`h`), the entry's version, the claims as obligations, no compat; its
module = the entry module, no spec, no ABI shape. -/
def carrier (h : ByteArray → String) (pre : Bool) (pe : ProfileEntry) : Registry.Entry :=
  { module := pe.module
    id :=
      "profile.p" ++
        h (FvdepCore.Index.Assemble.areaText pre ++ ":" ++ pe.id ++ "@" ++ pe.version).toUTF8
    version := pe.version
    spec := .anonymous
    obligations := claimsOf pe
    abi := none
    compat := none }

/-- U10 B2 (ii): each claim's theorem (statement order) — none (unmapped), the theorem of its one
pair, or `mapped twice` (two pairs, or a theorem an earlier claim's pair names: `used`); pairs
naming no claim are ignored. -/
def previewTheorems (p : Proofs) : List Name → List Name → Except MapFail (List (Option Name))
  | [], _ => .ok []
  | c :: cs, used =>
    match p.obligations.filter (·.1 == c) with
    | [] => (previewTheorems p cs used).map (none :: ·)
    | [x] =>
      if used.contains x.2 then .error (.twice c)
      else (previewTheorems p cs (x.2 :: used)).map (some x.2 :: ·)
    | _ => .error (.twice c)

/-- U10 B2 (ii): a preview's map `P` under the countdown → the map + each claim's theorem, or the
first failing check (`mapping`'s checks, an unmapped claim allowed). -/
def previewMapping (k : Nat) (F : Facts) (P : Name) (cs : List Name) :
    Except MapFail (Proofs × List (Option Name)) :=
  match defValue? F P with
  | none => .error .unreadable
  | some v =>
    if (withinF F rootModule k v [] [P]).isNone then .error (.budget P k)
    else
      match readProofs F P with
      | .error _ => .error .unreadable
      | .ok p => (previewTheorems p cs []).map (p, ·)

/-- U2 E5's result → the entry's outcome (J4's detail lines: one per listed reason, interface
§4). -/
def outcomeOf (s : String) (r : Result) (details : List String) : Outcome :=
  match r with
  | .verdict .proven _ => .admitted s
  | .verdict _ rs => .refused s ((rs.head?.map (·.detail)).getD "") (details.take rs.length)
  | .infra c ns => .infra s c (details.take ns.length)

/-- K's answers as U2's kernel results. -/
def kresults (ks : List (Kernel × Except (Infra × String) KernelStatus × String)) :
    List (Kernel × KResult) :=
  ks.map fun x =>
    (x.1,
      match x.2.1 with
      | .ok st => .status st
      | .error (c, d) => .infra c d)

/-- J4's kernel lines: each non-accepting kernel's own line (an accept or a kernel's infrastructure
gives none). -/
def kernelLines (ks : List (Kernel × Except (Infra × String) KernelStatus × String)) :
    List String :=
  ks.filterMap fun x =>
    match x.2.1 with
    | .ok .accept | .error _ => none
    | .ok _ => some x.2.2

/-- U2 E5 over one statement's observations (+ `extra`, after the judge's) under its key → the
entry's outcome; J4's lines = the statement's causes (cut) + the kernels' lines. -/
def verdict (s : String) (d1 d2 : Digest) (key : Option ChallengeKey) (pre : Pre)
    (ks : List (Kernel × KResult)) (extra : List Obs) (lines : List String) : Outcome :=
  match key with
  | none => .infra s ⟨.internal, "a statement's challenge key is outside its grammar"⟩ []
  | some key =>
    outcomeOf s (result key ((statementObs d1 d2 pre ks ++ extra).map (⟨key, ·⟩)))
      (pre.details.map FvdepCore.Profile.cutDetail ++ lines)

/-- U10 B2: one claim's verdict as its preview result — proven (`none`), unproven with its reason,
or the entry's infrastructure (`error`). -/
def claimResult : Outcome → Except Outcome (Option String)
  | .admitted _ => .ok none
  | .refused _ r _ => .ok (some r)
  | o => .error o

/-- U10 B2 (iii) + (iv): each claim's result in statement order — an unmapped claim `has no proof`,
a mapped one `f` of its key + stages; the first infrastructure (statement order) ends it. -/
def claimResults (f : Option ChallengeKey × Pre → Outcome) :
    List (Name × Option (Option ChallengeKey × Pre)) → Except Outcome (List (Name × Option String))
  | [] => .ok []
  | (c, none) :: rest => (claimResults f rest).map ((c, some "has no proof") :: ·)
  | (c, some x) :: rest =>
    match claimResult (f x) with
    | .error o => .error o
    | .ok r => (claimResults f rest).map ((c, r) :: ·)

/-- G passed in a stage observation. -/
def graphPassed : Obs → Bool
  | .graph _ _ b => b
  | _ => false

/-- U10 B2: a failed claim's unproven reason once S → G → A stopped it — S's or G's recorded cause
(its first detail line, J4's cut; none recorded: the verdict's reason), else (A: S + G passed) the
verdict's reason, which names the axiom. -/
def stageReason (pre : Pre) : Outcome → Outcome
  | .refused s r ds =>
    if pre.obs.any graphPassed then .refused s r ds else .refused s (ds.head?.getD r) ds
  | o => o

/-- U10 B2: a failed claim's line inside its entry's infrastructure block (its reason, the claim
named). -/
def negLine (c : Name) : Outcome → Option String
  | .refused _ r _ => some s!"{dotted c}: {r}"
  | _ => none

/-- U2's precedence inside a preview: an infrastructure outcome keeps `negs` (the failed claims'
lines) after its own detail lines; any other result stays. -/
def withNegs {α : Type} (negs : List String) : Except Outcome α → Except Outcome α
  | .error (.infra s c ds) => .error (.infra s c (ds ++ negs))
  | r => r

/-- U10 B2 (iv), a mapped claim failed S → G → A (`f`: the first; no kernel): each claim's result
— a failed claim's `stageReason`, a passing one `not judged: <f> failed`, an unmapped one `has no
proof` — or the first infrastructure (statement order) keeping the failed claims' `negLine`s
(`withNegs`). -/
def failedResults (s : String) (d1 d2 : Digest) (f : Name)
    (ps : List (Name × Option (Option ChallengeKey × Pre))) :
    Except Outcome (List (Name × Option String)) :=
  let g := fun (x : Option ChallengeKey × Pre) => stageReason x.2 (verdict s d1 d2 x.1 x.2 [] [] [])
  withNegs (ps.filterMap fun y => y.2.bind fun x => if x.2.kernels then none else negLine y.1 (g x))
    (claimResults
      (fun x => if x.2.kernels then .refused s s!"not judged: {dotted f} failed" [] else g x) ps)

/-- U10 B2: the publish warnings of a preview — when it is its id's current preview (P4's pre: the
latest preview version, listing ≥ 1 operation), per operation (record order) whose claims are all
proven. -/
def publishWarnings (l : Lists) (s : String) (pe : ProfileEntry) (proven : List Name) :
    List String :=
  if !pe.operations.isEmpty && latestOf l.previews pe then
    (pe.operations.filter fun o => (opClaims o).all proven.contains).map fun o =>
      s!"Warning: {s}: every claim of {o.name} is proven; publish it."
  else []

/-- B7 after K: each statement's verdict in statement order; the first that is not PROVEN = the
entry's outcome, else ADMITTED. -/
def judged (s : String) (d1 d2 : Digest) (ps : List (Option ChallengeKey × Pre))
    (ks : List (Kernel × KResult)) (lines : List String) : Outcome :=
  match
    ps.findSome? fun x =>
      let o := verdict s d1 d2 x.1 x.2 ks [] lines
      if o.isAdmitted then none else some o with
  | some o => o
  | none => .admitted s

end FvdepCore.Admit

import FvdepCore.Admit.Discover
import FvdepCore.Judge.Plan

/-! U7 Part B B6 + B7 (contract `docs/contracts/U7-judge.md`), one entry's pure stages after its
phase-2 exports: the statements (obligations, then the compat), P_E's map (C2's `ProofsAt` under
B5's countdown) + its checks, each statement's request, template + challenge key, S → G → A per
statement on views parsed once, the kernels' vector shared by every statement, U2 E5 per statement →
the entry's outcome. Pure. -/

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

/-- One entry's result (B8). -/
inductive Outcome where
  | admitted (subject : String)
  | refused (subject reason : String) (details : List String)
  | infra (subject : String) (cause : Reason) (details : List String)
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

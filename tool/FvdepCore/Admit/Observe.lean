import FvdepCore.Admit.Wire
import FvdepCore.Index.Command
import FvdepCore.Judge.View

/-! U7 Part B B4a + B5 (contract `docs/contracts/U7-judge.md`), the supervisor's side of the
observation step: the questions (built from e1's declarations + the provisional registry read, the
same ones `fvdep index`'s in-process filler asks), the intake of the driver's answers (canonical +
bound to this very request) and the join → `Observed` = `fvdep index`'s pure pipeline input
(`judge`: C2's authoritative read, the certificate, `validate`). Pure. -/

namespace FvdepCore.Admit

open Lean FvdepCore.Export FvdepCore.Judge FvdepCore.Index FvdepCore.Index.Registry
open FvdepCore.Index.Rules FvdepCore.Index.Command

/-! ## Questions -/

/-- (a): every declaration of e1, in the reader's order (e1 is closed under references, so every
constant a rule can look up through it is here). -/
def e1Names (t : Tables) : List Name :=
  (t.rawDecls.toList.flatMap entries).filterMap fun e => t.names[e.name]?

/-- The questions `fvdep index`'s filler asks over the same registry lists
(`FvdepIO.Index.observe`): (b) each entry's (ABI shape, spec), (c) each compat entry's (spec, target
spec), (d) the certificate's literals as tables (`none`: a literal outside the table subset), (e)
the six record types (U10 R4: the profile, operation + deviation records). -/
def questionsOf (names : List Name) (r : RawLists) : Option Questions := do
  let l := Lists.ofRaw r
  let certificate ← (certificate r).mapM fun x => (table (listLiteral x.2.1 x.2.2)).map (x.1, ·)
  some {
        names
        abi := l.entries.filterMap fun e => e.abi.map fun a => (a, e.spec)
        compat :=
          l.entries.filterMap fun e =>
            e.compat.bind fun c => (listedAt? l e.id c).map fun old => (e.spec, old.spec)
        certificate
        records :=
          [modulesName, profilesName, noticesName, removedName].flatMap fun c =>
            (listType c).map (·.1) }

/-! ## Intake (B4a: canonical, this request's digest, one answer per question) -/

/-- Why the answers fail intake (rendered `the observation <text>`: infrastructure `io`). -/
inductive IntakeError where
  | malformed
  | digest
  | count (what : String) (asked answered : Nat)
  deriving DecidableEq, Repr

def IntakeError.text : IntakeError → String
  | .malformed => "document is not canonical fvdep/observe/1"
  | .digest => "answers another request"
  | .count w a b => s!"answers {b} {w} questions of {a}"

/-- The answers to `q` (request digest `d`) in `b`, or the first failing check: canonical J of
well-formed answers, then the digest, then each list's count in the questions' order. -/
def observeRead (q : Questions) (d : String) (b : ByteArray) : Except IntakeError Answers :=
  match readAnswers b with
  | none => .error .malformed
  | some a =>
    if a.request != d then .error .digest
    else
      if a.names.length != q.names.length then .error (.count "name" q.names.length a.names.length)
      else
        if a.abi.length != q.abi.length then .error (.count "ABI" q.abi.length a.abi.length)
        else
          if a.compat.length != q.compat.length then
            .error (.count "compat" q.compat.length a.compat.length)
          else
            if a.certificate.length != q.certificate.length then
              .error (.count "certificate" q.certificate.length a.certificate.length)
            else
              if a.records.length != q.records.length then
                .error (.count "record" q.records.length a.records.length)
              else .ok a

/-! ## The join (B5's Facts₁: e1's types + values ⋈ O's answers ⋈ K2's modules ⋈ Σ's files) -/

def DKind.toDecl : DKind → DeclKind
  | .defn => .defn
  | .thm => .thm
  | .axiom => .axiom
  | .opaque => .opaque
  | .quot => .quot
  | .induct => .induct
  | .ctor => .ctor
  | .recursor => .recursor

def DSafety.toDecl : DSafety → Registry.Safety
  | .safe => .safe
  | .unsafe => .unsafe
  | .partial => .partial

/-- An e1 record's kind, type index + value index (definitions, theorems, opaques). -/
def entryKind : Judge.Entry → DKind
  | .axiom .. => .axiom
  | .defn .. => .defn
  | .thm .. => .thm
  | .opaque .. => .opaque
  | .quot .. => .quot
  | .induct _ => .induct
  | .ctor _ => .ctor
  | .recursor _ => .recursor

def entryType : Judge.Entry → Nat
  | .axiom _ _ _ ty => ty
  | .defn _ _ _ _ _ ty _ => ty
  | .thm _ _ _ ty _ => ty
  | .opaque _ _ _ _ ty _ => ty
  | .quot _ _ _ ty => ty
  | .induct x => x.type
  | .ctor c => c.type
  | .recursor r => r.type

def entryValue? : Judge.Entry → Option Nat
  | .defn _ _ _ _ _ _ v => some v
  | .thm _ _ _ _ v => some v
  | .opaque _ _ _ _ _ v => some v
  | _ => none

/-- An e1 record's universe parameters (name indices; U10 R4). -/
def entryLevels : Judge.Entry → List Nat
  | .axiom _ lps _ _ => lps
  | .defn _ _ lps _ _ _ _ => lps
  | .thm _ lps _ _ _ => lps
  | .opaque _ _ lps _ _ _ => lps
  | .quot _ lps _ _ => lps
  | .induct x => x.levelParams
  | .ctor c => c.levelParams
  | .recursor r => r.levelParams

/-- A partial-safety companion as a declaration: O answers its module, kind + safety (C3 V3 reads
those alone: `companion?` → `leanForm`); it is outside e1 (no definition value names it), so its
type + value are not observed — `Sort 0` + none, which no rule reads. -/
def companionDecl (n : Name) (c : Name × DKind × DSafety) : Registry.Decl :=
  { name := .str n "_unsafe_rec"
    module := c.1
    kind := c.2.1.toDecl
    value := none
    type := .sort .zero
    levelParams := []
    safety := c.2.2.toDecl
    implementedBy := false
    isExtern := false
    isNoncomputable := false }

/-- One e1 constant ⋈ its answer: the declaration + its companion's (when the answer names one),
or why the two disagree. -/
def joinOne (t : Tables) (n : Name) (e : Judge.Entry) (a : Option NameAnswer) :
    Except String (Registry.Decl × List Registry.Decl) :=
  match a with
  | none => .error s!"the observation lacks {n}, a constant of the trusted export"
  | some a =>
    if entryKind e != a.kind then .error s!"the observation disagrees with the export on {n}'s kind"
    else
      match t.exprs[entryType e]?, (entryLevels e).mapM fun i => t.names[i]? with
      | none, _ => .error s!"the trusted export lacks {n}'s type"
      | some _, none => .error s!"the trusted export lacks {n}'s universe parameters"
      | some ty, some lps =>
        let d : Registry.Decl :=
          { name := n
            module := a.module
            kind := a.kind.toDecl
            value := (entryValue? e).bind fun i => t.exprs[i]?
            type := ty
            levelParams := lps
            safety := a.safety.toDecl
            implementedBy := a.implementedBy
            isExtern := a.isExtern
            isNoncomputable := a.isNoncomputable }
        .ok (d, a.companion.toList.map (companionDecl n))

/-- B5 (reviewer-26 J11-2): e1's own declarations first, then each synthetic companion no e1 row
already declares — a first-name lookup (`libDecl?`) meets a real row before any synthetic one. -/
def withCompanions (mains comps : List Registry.Decl) : List Registry.Decl :=
  mains ++ comps.filter fun c => !mains.any (·.name == c.name)

/-- B5: `Observed` from e1, the questions + their answers, K2's modules (imports) + Σ's files. -/
def observed (t : Tables) (q : Questions) (a : Answers) (mods : List ModFacts)
    (entryFiles : List String) : Except String Observed := do
  let es := (t.rawDecls.toList.flatMap entries).filterMap fun e => (t.names[e.name]?).map (·, e)
  let ds ← (es.zip a.names).mapM fun x => joinOne t x.1.1 x.1.2 x.2
  pure {
        facts :=
          { decls := withCompanions (ds.map (·.1)) (ds.flatMap (·.2))
            modules := mods
            entryFiles
            abiType := (q.abi.zip a.abi).map fun x => (x.1, x.2.toFacts)
            specDefeq := (q.compat.zip a.compat).filterMap fun x => x.2.map (x.1, ·) }
        axioms := []
        fields := q.records.zip a.records
        certified := (q.certificate.zip a.certificate).map fun x => (x.1.1, x.2) }

end FvdepCore.Admit

import FvdepCore.Index.Alpha
import FvdepCore.Json.Decode
import FvdepCore.Json.Print

/-! U7 Part B B4a (contract `docs/contracts/U7-judge.md`): the observation step's two documents —
the questions (`request.json`, `fvdep/observe-request/1`) the supervisor builds from e1 + the
provisional registry read, and the answers (`out/observe.json`, `fvdep/observe/1`) the driver
prints — as canonical J texts read back exactly (another spelling, a member outside the layout or a
value outside its `ok` check = refused). One source: fvdep compiles it + the observation driver
embeds its text (with J's codec + `FvdepCore.Index.Alpha`), so both sides print + read through
these functions. -/

namespace FvdepCore.Admit

open Lean FvdepCore.Json FvdepCore.Index.Rules

/-! ## Names -/

/-- A name's components, root first: a string as itself, a number as an integer. -/
def comps : Name → List Value
  | .anonymous => []
  | .str p s => comps p ++ [.str s]
  | .num p n => comps p ++ [.int n]

def nameJson (n : Name) : Value := .arr (comps n)

/-- A name back from its components (root first), extending `acc`. -/
def nameGo (acc : Name) : List Value → Option Name
  | [] => some acc
  | .str s :: rest => nameGo (.str acc s) rest
  | .int n :: rest => if 0 ≤ n then nameGo (.num acc n.toNat) rest else none
  | _ :: _ => none

def nameOf : Value → Option Name
  | .arr cs => nameGo .anonymous cs
  | _ => none

/-- Within J's bounds: each string component ≤ 65,536 bytes, each number ≤ 2^53 − 1. -/
def nameOk : Name → Bool
  | .anonymous => true
  | .str p s => nameOk p && decide (s.utf8ByteSize ≤ 65536)
  | .num p n => nameOk p && decide (n ≤ maxInt)

/-! ## Certificate literals (C2's `listLiteral`: applications, constants at zero levels, string
literals) as node tables — each child an earlier node's index, the root the last node: a flat J
value whatever the literal's depth (J's depth bound is 32) -/

inductive Node where
  | app (f a : Nat)
  | const (c : Name) (zeros : Nat)
  | str (s : String)
  deriving DecidableEq, Repr

/-- One node's expression after the earlier nodes' (`none`: an index not earlier than its node). -/
def nodeStep (acc : Array Expr) : Node → Option (Array Expr)
  | .app f a => do
    let x ← acc[f]?
    let y ← acc[a]?
    some (acc.push (.app x y))
  | .const c k => some (acc.push (.const c (List.replicate k .zero)))
  | .str s => some (acc.push (.lit (.strVal s)))

/-- The expressions of a table's nodes, in order. -/
def nodeExprs (ns : List Node) : Option (Array Expr) := ns.foldlM nodeStep #[]

/-- The literal a table denotes: its last node's expression. -/
def literal (ns : List Node) : Option Expr := (nodeExprs ns).bind fun xs => xs.back?

/-- The zero level, by its shape (`Level`'s `==` is the kernel's: no law to reason with). -/
def isZero : Level → Bool
  | .zero => true
  | _ => false

/-- A literal's table, children first (`none` outside the subset: another level, literal or node
kind). Its accumulator = an array: a node costs one push however long the table is. -/
def tableGo (acc : Array Node) : Expr → Option (Array Node)
  | .app f a => do
    let acc ← tableGo acc f
    let i := acc.size - 1
    let acc ← tableGo acc a
    let j := acc.size - 1
    some (acc.push (.app i j))
  | .const c us => if us.all isZero then some (acc.push (.const c us.length)) else none
  | .lit (.strVal s) => some (acc.push (.str s))
  | _ => none

def table (e : Expr) : Option (List Node) := (tableGo #[] e).map (·.toList)

def Node.toJson : Node → Value
  | .app f a => .arr [.str "app", .int f, .int a]
  | .const c k => .arr [.str "const", nameJson c, .int k]
  | .str s => .arr [.str "str", .str s]

def Node.ofJson : Value → Option Node
  | .arr [.str "app", .int f, .int a] => if 0 ≤ f ∧ 0 ≤ a then some (.app f.toNat a.toNat) else none
  | .arr [.str "const", c, .int k] => do
    let c ← nameOf c
    if 0 ≤ k then
      some (.const c k.toNat)
    else
      none
  | .arr [.str "str", .str s] => some (.str s)
  | _ => none

def Node.ok : Node → Bool
  | .app f a => decide (f ≤ maxInt) && decide (a ≤ maxInt)
  | .const c k => nameOk c && decide (k ≤ maxInt)
  | .str s => decide (s.utf8ByteSize ≤ 65536)

/-! ## The questions (`request.json`) -/

/-- B4a's questions: (a) every e1 declaration's name; (b) each entry's (ABI shape, spec) pair; (c)
each compat pair (spec, the target's spec); (d) each registry list `certificate` writes back, with
its canonical literal; (e) the registry record types whose fields C2's certificate compares. -/
structure Questions where
  names : List Name
  abi : List (Name × Name)
  compat : List (Name × Name)
  certificate : List (Name × List Node)
  records : List Name
  deriving DecidableEq, Repr

def questionsFormat : String := "fvdep/observe-request/1"

def pairJson (p : Name × Name) : Value := .arr [nameJson p.1, nameJson p.2]

def pairOf : Value → Option (Name × Name)
  | .arr [a, b] => do
    let a ← nameOf a
    let b ← nameOf b
    some (a, b)
  | _ => none

def certJson (x : Name × List Node) : Value := .arr [nameJson x.1, .arr (x.2.map Node.toJson)]

def certOf : Value → Option (Name × List Node)
  | .arr [c, .arr ns] => do
    let c ← nameOf c
    let ns ← ns.mapM Node.ofJson
    some (c, ns)
  | _ => none

def Questions.toJson (q : Questions) : Value :=
  .obj
    [("abi", .arr (q.abi.map pairJson)), ("certificate", .arr (q.certificate.map certJson)),
      ("compat", .arr (q.compat.map pairJson)), ("format", .str questionsFormat),
      ("names", .arr (q.names.map nameJson)), ("records", .arr (q.records.map nameJson))]

def Questions.ofJson : Value → Option Questions
  |
  .obj
      [("abi", .arr ab), ("certificate", .arr ce), ("compat", .arr co), ("format", .str f),
        ("names", .arr ns), ("records", .arr rs)] =>
    if f = questionsFormat then do
      let ab ← ab.mapM pairOf
      let ce ← ce.mapM certOf
      let co ← co.mapM pairOf
      let ns ← ns.mapM nameOf
      let rs ← rs.mapM nameOf
      some ⟨ns, ab, co, ce, rs⟩
    else none
  | _ => none

def Questions.ok (q : Questions) : Bool :=
  q.names.all nameOk && q.abi.all (fun p => nameOk p.1 && nameOk p.2) &&
    q.compat.all (fun p => nameOk p.1 && nameOk p.2) &&
    q.certificate.all (fun x => nameOk x.1 && x.2.all Node.ok) &&
    q.records.all nameOk

/-- The questions whose canonical J text `b` is, else `none` (the driver's intake). -/
def readQuestions (b : ByteArray) : Option Questions := do
  let v ← (decode b).toOption
  let q ← Questions.ofJson v
  if q.ok && b.data == (print q.toJson).data then
    some q
  else
    none

/-! ## The answers (`out/observe.json`) -/

/-- A declaration's kind as the environment reports it (`Lean.ConstantInfo`'s constructors). -/
inductive DKind where
  | defn
  | thm
  | «axiom»
  | «opaque»
  | quot
  | induct
  | ctor
  | recursor
  deriving DecidableEq, Repr

/-- A declaration's safety (`isUnsafe`, else `isPartial`). -/
inductive DSafety where
  | safe
  | «unsafe»
  | «partial»
  deriving DecidableEq, Repr

/-- (a)'s answer for a present name: its module of origin, kind, safety + marks, and its
partial-safety companion `<c>._unsafe_rec` (module, kind, safety) when present. -/
structure NameAnswer where
  module : Name
  kind : DKind
  safety : DSafety
  implementedBy : Bool
  isExtern : Bool
  isNoncomputable : Bool
  companion : Option (Name × DKind × DSafety)
  deriving DecidableEq, Repr

/-- B4a's answers, one per question in the questions' order: (a) `none` = absent from the
environment; (b) V5's class; (c) V6's kernel defeq of the two specs' types (`none` = a spec absent);
(d) the certificate (the literal type-checks at the constant's type + is defeq to it); (e) the
record type's fields (`none` = not a structure) — under the request's digest. -/
structure Answers where
  request : String
  names : List (Option NameAnswer)
  abi : List AbiType
  compat : List (Option Bool)
  certificate : List Bool
  records : List (Option (List String))
  deriving DecidableEq, Repr

def answersFormat : String := "fvdep/observe/1"

def DKind.text : DKind → String
  | .defn => "defn"
  | .thm => "thm"
  | .axiom => "axiom"
  | .opaque => "opaque"
  | .quot => "quot"
  | .induct => "induct"
  | .ctor => "ctor"
  | .recursor => "recursor"

def DKind.ofText : String → Option DKind
  | "defn" => some .defn
  | "thm" => some .thm
  | "axiom" => some .axiom
  | "opaque" => some .opaque
  | "quot" => some .quot
  | "induct" => some .induct
  | "ctor" => some .ctor
  | "recursor" => some .recursor
  | _ => none

def DSafety.text : DSafety → String
  | .safe => "safe"
  | .unsafe => "unsafe"
  | .partial => "partial"

def DSafety.ofText : String → Option DSafety
  | "safe" => some .safe
  | "unsafe" => some .unsafe
  | "partial" => some .partial
  | _ => none

def abiText : AbiType → String
  | .bytes => "bytes"
  | .bytesOpt => "bytes-option"
  | .other => "other"
  | .illTyped => "ill-typed"

def abiOfText : String → Option AbiType
  | "bytes" => some .bytes
  | "bytes-option" => some .bytesOpt
  | "other" => some .other
  | "ill-typed" => some .illTyped
  | _ => none

def abiJson (x : AbiType) : Value := .str (abiText x)

def abiOf : Value → Option AbiType
  | .str s => abiOfText s
  | _ => none

def boolOf : Value → Option Bool
  | .bool b => some b
  | _ => none

def strOf : Value → Option String
  | .str s => some s
  | _ => none

def optBoolJson : Option Bool → Value
  | none => .null
  | some b => .bool b

def optBoolOf : Value → Option (Option Bool)
  | .null => some none
  | .bool b => some (some b)
  | _ => none

def companionJson : Option (Name × DKind × DSafety) → Value
  | none => .null
  | some (m, k, s) => .obj [("kind", .str k.text), ("module", nameJson m), ("safety", .str s.text)]

def companionOf : Value → Option (Option (Name × DKind × DSafety))
  | .null => some none
  | .obj [("kind", .str k), ("module", m), ("safety", .str s)] => do
    let k ← DKind.ofText k
    let m ← nameOf m
    let s ← DSafety.ofText s
    some (some (m, k, s))
  | _ => none

def NameAnswer.toJson (a : NameAnswer) : Value :=
  .obj
    [("companion", companionJson a.companion), ("extern", .bool a.isExtern),
      ("implementedBy", .bool a.implementedBy), ("kind", .str a.kind.text),
      ("module", nameJson a.module), ("noncomputable", .bool a.isNoncomputable),
      ("safety", .str a.safety.text)]

def NameAnswer.ofJson : Value → Option NameAnswer
  |
  .obj
      [("companion", c), ("extern", .bool e), ("implementedBy", .bool i), ("kind", .str k),
        ("module", m), ("noncomputable", .bool n), ("safety", .str s)] =>
    do
    let c ← companionOf c
    let k ← DKind.ofText k
    let m ← nameOf m
    let s ← DSafety.ofText s
    some ⟨m, k, s, i, e, n, c⟩
  | _ => none

def NameAnswer.ok (a : NameAnswer) : Bool := nameOk a.module && a.companion.all fun c => nameOk c.1

def nameAnswerJson : Option NameAnswer → Value
  | none => .null
  | some a => a.toJson

def nameAnswerOf : Value → Option (Option NameAnswer)
  | .null => some none
  | v => (NameAnswer.ofJson v).map some

def fieldsJson : Option (List String) → Value
  | none => .null
  | some fs => .arr (fs.map Value.str)

def fieldsOf : Value → Option (Option (List String))
  | .null => some none
  | .arr fs => (fs.mapM strOf).map some
  | _ => none

def Answers.toJson (a : Answers) : Value :=
  .obj
    [("abi", .arr (a.abi.map abiJson)), ("certificate", .arr (a.certificate.map .bool)),
      ("compat", .arr (a.compat.map optBoolJson)), ("format", .str answersFormat),
      ("names", .arr (a.names.map nameAnswerJson)), ("records", .arr (a.records.map fieldsJson)),
      ("request", .str a.request)]

def Answers.ofJson : Value → Option Answers
  |
  .obj
      [("abi", .arr ab), ("certificate", .arr ce), ("compat", .arr co), ("format", .str f),
        ("names", .arr ns), ("records", .arr rs), ("request", .str rq)] =>
    if f = answersFormat then do
      let ab ← ab.mapM abiOf
      let ce ← ce.mapM boolOf
      let co ← co.mapM optBoolOf
      let ns ← ns.mapM nameAnswerOf
      let rs ← rs.mapM fieldsOf
      some ⟨rq, ns, ab, co, ce, rs⟩
    else none
  | _ => none

def Answers.ok (a : Answers) : Bool :=
  decide (a.request.utf8ByteSize ≤ 65536) && a.names.all (fun x => x.all NameAnswer.ok) &&
    a.records.all fun r => r.all fun fs => fs.all fun f => decide (f.utf8ByteSize ≤ 65536)

/-- The answers whose canonical J text `b` is, else `none` (the supervisor's intake, before B4a's
binding checks). -/
def readAnswers (b : ByteArray) : Option Answers := do
  let v ← (decode b).toOption
  let a ← Answers.ofJson v
  if a.ok && b.data == (print a.toJson).data then
    some a
  else
    none

end FvdepCore.Admit

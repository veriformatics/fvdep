import FvdepIO.CompiledCode
import FvdepLedger.Freeze
import FvdepLedger.Types

/-! Ledger checker (gate stage `coverage`; contract `docs/contracts/U2-core.md` L1–L7). Loads the
ledger module's environment from the build, decodes the ledger value from its elaborated term,
checks every row against that environment, replays the owned modules through the toolchain's
`leanchecker`, and renders `docs/verification.md` (`--write`) or compares it (`--check`). -/

open Lean

namespace FvdepLedger.Check

open FvdepLedger.Freeze (moduleOf)

/-! ## Decoding literal ledger values -/

/-- Bound on nested references between ledger values: rows are shallow, a list costs one level per
element ⇒ the row registry (the longest list) sets it. -/
def fuel : Nat := 4096

/-- A metadata wrapper dropped, a reference to another ledger value replaced by its definition. -/
def unfold (env : Environment) : Expr → Expr
  | .mdata _ e => e
  | e@(.const n _) =>
    match env.find? n with
    | some (.defnInfo d) => d.value
    | _ => e
  | e => e

def str (env : Environment) : Nat → Expr → Except String String
  | 0, _ => .error "ledger values nest too deeply"
  | f + 1, e =>
    match unfold env e with
    | .lit (.strVal s) => .ok s
    | e =>
      match e.getAppFn.constName?, e.getAppArgs with
      | some ``HAppend.hAppend, #[_, _, _, _, a, b] | some ``String.append, #[a, b] => do
        return (← str env f a) ++ (← str env f b)
      | _, _ => .error s!"not a string literal: {e}"

/-- `Lean.Name.mkStr1` … `mkStrN` = the elaborated form of a double-backtick name. -/
def isMkStrN : Name → Bool
  | .str ``Lean.Name s => s.startsWith "mkStr" && s.length > 5
  | _ => false

def name (env : Environment) : Nat → Expr → Except String Name
  | 0, _ => .error "ledger values nest too deeply"
  | f + 1, e =>
    let e := unfold env e
    match e.getAppFn.constName?, e.getAppArgs with
    | some ``Name.anonymous, #[] => .ok .anonymous
    | some ``Name.str, #[p, s] | some ``Name.mkStr, #[p, s] => do
      return .str (← name env f p) (← str env f s)
    | some c, args =>
      if isMkStrN c then do
        let parts ← args.toList.mapM (str env f)
        return parts.foldl Name.str .anonymous
      else .error s!"not a name literal: {e}"
    | none, _ => .error s!"not a name literal: {e}"

def list {α : Type} (env : Environment) (item : Expr → Except String α) :
    Nat → Expr → Except String (List α)
  | 0, _ => .error "ledger values nest too deeply"
  | f + 1, e =>
    let e := unfold env e
    match e.getAppFn.constName?, e.getAppArgs with
    | some ``List.nil, #[_] => .ok []
    | some ``List.cons, #[_, h, t] => do
      return (← item h) :: (← list env item f t)
    | _, _ =>
      match e with
      -- A long list literal elaborates in chunks, each bound by a `have`.
      | .letE _ _ v b _ => list env item f (b.instantiate1 v)
      | _ => .error s!"not a list literal: {e}"

/-- The arguments of a structure literal built by `ctor` (`arity` fields, no parameters). -/
def fields (env : Environment) (ctor : Name) (arity : Nat) (e : Expr) :
    Except String (Array Expr) :=
  let e := unfold env e
  if e.getAppFn.constName? == some ctor && e.getAppNumArgs == arity then .ok e.getAppArgs
  else .error s!"not a {ctor} literal: {e}"

def residue (env : Environment) (e : Expr) : Except String Residue := do
  let a ← fields env ``Residue.mk 5 e
  return {
      id := ← str env fuel a[0]!
      what := ← str env fuel a[1]!
      reason := ← str env fuel a[2]!
      ruling := ← str env fuel a[3]!
      boundary := ← list env (name env fuel) fuel a[4]! }

/-- A `(statement, theorem)` pair literal. -/
def pair (env : Environment) (e : Expr) : Except String (Name × Name) :=
  let e := unfold env e
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``Prod.mk, #[_, _, a, b] => do
    return (← name env fuel a, ← name env fuel b)
  | _, _ => .error s!"not a pair literal: {e}"

def row (env : Environment) (e : Expr) : Except String Row := do
  let a ← fields env ``Row.mk 9 e
  let strs := list env (str env fuel) fuel
  let names := list env (name env fuel) fuel
  return {
      component := ← name env fuel a[0]!
      contract := ← str env fuel a[1]!
      claim := ← str env fuel a[2]!
      claims := ← list env (pair env) fuel a[3]!
      subject := ← name env fuel a[4]!
      path := ← names a[5]!
      noCaller := ← str env fuel a[6]!
      residue := ← strs a[7]!
      unproven := ← strs a[8]! }

def rootValue (env : Environment) (e : Expr) : Except String Root := do
  let a ← fields env ``Root.mk 3 e
  return {
      main := ← name env fuel a[0]!
      interpreter := ← name env fuel a[1]!
      plan := ← name env fuel a[2]! }

def stepValue (env : Environment) (e : Expr) : Except String StepSource := do
  let a ← fields env ``StepSource.mk 4 e
  return {
      driver := ← name env fuel a[0]!
      embedded := ← name env fuel a[1]!
      call := ← name env fuel a[2]!
      classes := ← list env (name env fuel) fuel a[3]! }

def compiledValue (env : Environment) (e : Expr) : Except String CompiledSource := do
  let a ← fields env ``CompiledSource.mk 2 e
  return { text := ← name env fuel a[0]!, module := ← name env fuel a[1]! }

def ledger (env : Environment) (e : Expr) : Except String Ledger := do
  let a ← fields env ``Ledger.mk 9 e
  return {
      main := ← name env fuel a[0]!
      interpreter := ← name env fuel a[1]!
      plan := ← name env fuel a[2]!
      libs := ← list env (name env fuel) fuel a[3]!
      rows := ← list env (row env) fuel a[4]!
      residue := ← list env (residue env) fuel a[5]!
      extraRoots := ← list env (rootValue env) fuel a[6]!
      steps := ← list env (stepValue env) fuel a[7]!
      compiled := ← list env (compiledValue env) fuel a[8]! }

/-- `List (Lean.Name × String)`: L1's embedded list type. -/
def textList (t : Expr) : Bool :=
  match t.consumeMData.getAppFn.constName?, t.consumeMData.getAppArgs with
  | some ``List, #[p] =>
    match p.getAppFn.constName?, p.getAppArgs with
    | some ``Prod, #[a, b] => a.isConstOf ``Lean.Name && b.isConstOf ``String
    | _, _ => false
  | _, _ => false

/-- A step's embedded modules: the names of the `embedded` definition's (module name, text) list
literal, the definition of type `List (Lean.Name × String)` (the texts are the driver's, compared
with the files by `lake test`). -/
def embeddedNames (env : Environment) (n : Name) : Except String (List Name) :=
  match env.find? n with
  | some (.defnInfo d) =>
    if textList d.type then
      list env
        (fun e =>
          match (unfold env e).getAppFn.constName?, (unfold env e).getAppArgs with
          | some ``Prod.mk, #[_, _, m, _] => name env fuel m
          | _, _ => .error s!"not a (module, text) pair literal: {e}")
        fuel d.value
    else .error "not a List (Lean.Name × String) definition"
  | _ => .error "not a definition"

/-- Every shipped executable's root: `fvdep`'s first, then the ledger's extra roots. -/
def roots (l : Ledger) : List Root :=
  { main := l.main, interpreter := l.interpreter, plan := l.plan } :: l.extraRoots

/-! ## The environment's code graph -/

/-- The modules fvdep ships + answers for: `Main`, every module under a root starting with `Fvdep`,
the pinned package `fvaRecheck` (its code runs inside the kernel phase). -/
def ownedModule (m : Name) : Bool :=
  m == `Main || m.getRoot == `FvaRecheck || m.getRoot.toString.startsWith "Fvdep"

def owned (env : Environment) (n : Name) : Bool := (moduleOf env n).any ownedModule

/-- The constants `c`'s executed body names: a definition's value; a `partial def`'s — opaque to the
kernel — through its `_unsafe_rec` companion (whose recursive calls name companions). A theorem's
proof is no executed code. -/
def bodyUses (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.defnInfo d) => d.value.getUsedConstants
  | some (.opaqueInfo _) =>
    match env.find? (Compiler.mkUnsafeRecName c) with
    | some (.defnInfo d) =>
      d.value.getUsedConstants.map fun u => (Compiler.isUnsafeRecName? u).getD u
    | _ => #[]
  | _ => #[]

/-- Shipped code: a definition or a `partial def`. -/
def isCode (env : Environment) (n : Name) : Bool :=
  match env.find? n with
  | some (.defnInfo _) => true
  | some (.opaqueInfo _) => env.contains (Compiler.mkUnsafeRecName n)
  | _ => false

/-- Owned constants reachable from `roots` (the roots included) through executed bodies, never
through the body of one `stop` names. -/
def closure (env : Environment) (roots : List Name) (stop : Name → Bool := fun _ => false) :
    NameSet :=
  Id.run do
    let mut todo := roots.toArray
    let mut seen : NameSet := {}
    while h : todo.size > 0 do
      let c := todo[todo.size - 1]
      todo := todo.pop
      if seen.contains c || !owned env c then
        continue
      if env.contains c then
        seen := seen.insert c
        unless stop c do
          for u in bodyUses env c do
            unless seen.contains u do
              todo := todo.push u
    return seen

/-- Compiler + elaborator auxiliaries (matchers, `casesOn`/`recOn`/`brecOn`, `noConfusion`,
`_proof_` names): each sits in its parent's closure, so coverage reports the parent. A private
definition is judged by its user name: `_private` alone makes none of them. -/
def auxiliary (env : Environment) (n : Name) : Bool :=
  ((privateToUserName? n).getD n).isInternal || isAuxRecursor env n || isNoConfusion env n ||
    Meta.isMatcherCore env n

def mentions (e : Expr) (n : Name) : Bool := e.getUsedConstants.contains n

/-! ## Checks -/

/-- One finding: where (a row's component or `root`), its code (contract L8), the detail. -/
structure Finding where
  place : String
  code : String
  detail : String

def Finding.line (f : Finding) : String := s!"ledger: {f.place}: {f.code}: {f.detail}"

def stdAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- A root's `main` value = `fun a => interpreter (plan a)` (metadata ignored). -/
def rootShaped (r : Root) : Expr → Bool
  | .mdata _ e => rootShaped r e
  | .lam _ _ body _ =>
    match body.consumeMData with
    | .app (.const i _) arg =>
      match arg.consumeMData with
      | .app (.const p _) (.bvar 0) => i == r.interpreter && p == r.plan
      | _ => false
    | _ => false
  | _ => false

/-- A statement's proposition: the value of a `Prop` definition. -/
def statementOf (env : Environment) (n : Name) : Option Expr :=
  match env.find? n with
  | some (.defnInfo d) => if d.type == .sort .zero then some d.value else none
  | _ => none

def statementsOf (env : Environment) (r : Row) : List Expr :=
  r.claims.filterMap fun c => statementOf env c.1

/-- The functions of a compiled source that other C calls: the words of its text from `Entries:` to
the next full stop, below the module's name. -/
def entriesOf (env : Environment) (s : CompiledSource) : List Name :=
  let text := ((env.find? s.text).bind (·.value?)).bind fun v => (str env fuel v).toOption
  match (text.getD "").splitOn "Entries:" with
  | _ :: rest :: _ =>
    let line := ((rest.splitOn ".").headD "").replace "\n" " " |>.replace ";" ""
    (line.splitOn " ").filter (!·.isEmpty) |>.map s.module.str
  | _ => []

/-- What a row's claims answer for: its subject, + in a row of a compiled source every entry of that
source which one of its statements names. -/
def about (env : Environment) (l : Ledger) (r : Row) : List Name :=
  let stmts := statementsOf env r
  let sources := l.compiled.filter fun s => r.noCaller == "compiled" && s.module == r.component
  r.subject :: sources.flatMap fun s => (entriesOf env s).filter fun n => stmts.any (mentions · n)

/-- The spec's `## Decisions` section (rulings count only there; it may open the file). -/
def decisionsOf (spec : String) : String :=
  match ("\n" ++ spec).splitOn "\n## Decisions\n" with
  | [_, rest] => (rest.splitOn "\n## ").headD ""
  | _ => ""

/-- An open Tasks row for `unit` in the spec text (`- [ ] <unit> …`). -/
def openUnit (spec unit : String) : Bool :=
  !unit.isEmpty && (spec.splitOn "\n").any fun l => l.startsWith s!"- [ ] {unit} "

/-- L4: a path from a root to the subject whose every edge holds (a root's `main` → its interpreter
or plan; another edge = reachable + a statement of the row mentioning both ends). -/
def pathOk (env : Environment) (l : Ledger) (r : Row) : Bool :=
  let stmts := statementsOf env r
  r.path.head?.any (fun h => (roots l).any (·.main == h)) && r.path.getLast? == some r.subject &&
    (r.path.zip r.path.tail).all fun e =>
      match (roots l).find? (·.main == e.1) with
      | some rt => e.2 == rt.interpreter || e.2 == rt.plan
      | none =>
        (closure env [e.1]).contains e.2 && stmts.any fun s => mentions s e.1 && mentions s e.2

/-- L5: why `c`'s compiled code is not its checked term's (`reach` = `csimpReach env`; Lean's own
`c._unsafe_rec`, a partial definition, is `c`'s recursion: any other is compiled in `c`'s place). -/
def compiledFlags (env : Environment) (reach : NameMap Name) (c : Name) : List String :=
  let info := env.find? c
  FvdepIO.CompiledCode.swaps env reach c ++ (if isExtern env c then ["@[extern]"] else []) ++
    ((env.find? (c.str "_unsafe_rec")).toList.filter fun x =>
          !(x matches .defnInfo _ && x.isPartial)).map
      (fun x => s!"compiled from {x.name}") ++
    (if info.any ConstantInfo.isPartial then ["partial"] else []) ++
    (if info.any ConstantInfo.isUnsafe then ["unsafe"] else []) ++
    match info with
    | some (.opaqueInfo _) => ["opaque"]
    | _ => []

/-- L1 + L2 for one step: its findings + its entries — a step's program runs its generated call +
every instance of its classes the embedded modules declare (its elaboration picks among them by the
spec's types). `reach` = the roots' closure. -/
def stepCheck (env : Environment) (reach : NameSet) (st : StepSource) :
    Array Finding × Array Name :=
  Id.run do
    let mut out : Array Finding := #[]
    let mut stepEntries : Array Name := #[]
    unless reach.contains st.driver do
      out := out.push ⟨"root", "step", s!"{st.driver}: no root reaches the step's driver"⟩
    unless (closure env [st.driver]).contains st.embedded do
      out := out.push ⟨"root", "step", s!"{st.driver} never reads {st.embedded}"⟩
    match embeddedNames env st.embedded with
    | .error e =>
      out := out.push ⟨"root", "step", s!"{st.embedded}: {e}"⟩
    | .ok ms =>
      let inStep (n : Name) : Bool := (moduleOf env n).any ms.contains
      for m in ms do
        match env.getModuleIdx? m with
        | none =>
          out := out.push ⟨"root", "step", s!"{m}: no module of the environment"⟩
        | some i =>
          if ownedModule m then
            for n in env.header.moduleData[i]!.constNames do
              if let some ci := env.find? n then
                let cls := ci.type.getForallBody.getAppFn.constName?
                if Meta.isInstanceCore env n && cls.any st.classes.contains then
                  stepEntries := stepEntries.push n
          else
            out := out.push ⟨"root", "step", s!"{m}: not an owned module"⟩
      unless (closure env [st.driver]).contains st.call do
        out := out.push ⟨"root", "step", s!"{st.driver} never reads {st.call}"⟩
      match name env fuel (.const st.call []) with
      | .error e =>
        out := out.push ⟨"root", "step", s!"{st.call}: {e}"⟩
      | .ok c =>
        if inStep c && env.find? c matches some (.defnInfo _) then
          stepEntries := stepEntries.push c
        else
          out := out.push ⟨"root", "step", s!"{c}: no definition of the step's modules"⟩
      for c in st.classes do
        unless inStep c && isClass env c do
          out := out.push ⟨"root", "step", s!"{c}: no class of the step's modules"⟩
    return (out, stepEntries)

/-- L1 for one compiled source: its findings. `reach` = the roots' closure. -/
def sourceCheck (env : Environment) (l : Ledger) (reach : NameSet) (s : CompiledSource) :
    Array Finding :=
  Id.run do
    let mut out : Array Finding := #[]
    let entries := entriesOf env s
    let rows := l.rows.filter fun r => r.component == s.module && r.noCaller == "compiled"
    let stmts := rows.flatMap (statementsOf env)
    unless reach.contains s.text do
      out := out.push ⟨"root", "emitted", s!"{s.text}: no root reaches the compiled text"⟩
    if entries.isEmpty then
      out := out.push ⟨"root", "emitted", s!"{s.text} names no entry"⟩
    for n in entries do
      unless owned env n && env.find? n matches some (.defnInfo _) do
        out := out.push ⟨"root", "emitted", s!"{n}: no definition of an owned module"⟩
      unless stmts.any (mentions · n) do
        out :=
          out.push ⟨"root", "emitted", s!"{n}: in no statement of a compiled row of {s.module}"⟩
    return out

/-- The code fvdep runs: the roots' closure, the steps', the compiled sources'; `found` = what is
wrong with the steps + the sources themselves. -/
structure Executed where
  reach : NameSet
  stepReach : NameSet
  sourceReach : NameSet
  found : Array Finding

def executed (env : Environment) (l : Ledger) : Executed :=
  let reach := closure env ((roots l).map (·.main))
  let checks := l.steps.map (stepCheck env reach)
  { reach
    stepReach := closure env (checks.flatMap (·.2.toList))
    sourceReach := closure env (l.compiled.flatMap (entriesOf env))
    found :=
      checks.foldl (fun out c => out ++ c.1) #[] ++
        l.compiled.toArray.flatMap (sourceCheck env l reach) }

def Executed.contains (x : Executed) (n : Name) : Bool :=
  x.reach.contains n || x.stepReach.contains n || x.sourceReach.contains n

/-- L2–L5 for one ledger; `x` = its executed code, `axioms` = each claim theorem's axioms (computed
in `CoreM`). -/
def findings (env : Environment) (l : Ledger) (x : Executed) (spec : String)
    (axioms : NameMap (Array Name)) : Array Finding :=
  Id.run do
    let mut out : Array Finding := #[]
    let root := "root"
    let rs := roots l
    let mains := rs.map (·.main)
    -- L4 root shape, per root
    for rt in rs do
      match env.find? rt.main with
      | some (.defnInfo d) =>
        unless rootShaped rt d.value do
          out :=
            out.push ⟨root, "root", s!"{rt.main} is not `fun a => {rt.interpreter} ({rt.plan} a)`"⟩
      | _ =>
        out := out.push ⟨root, "root", s!"{rt.main} is not a definition"⟩
    let ⟨reach, stepReach, sourceReach, found⟩ := x
    let csimps := FvdepIO.CompiledCode.csimpReach env
    out := out ++ found
    -- Coverage counts definitions (constructors + types are data shapes); auxiliary ones (matchers,
    -- `_proof_`, `_eq_`) sit in their parent's closure.
    let further := stepReach.toList ++ sourceReach.toList.filter (!stepReach.contains ·)
    let code :=
      (reach.toList ++ further.filter (!reach.contains ·)).filter fun c =>
        !mains.contains c && !auxiliary env c && isCode env c
    let residueIds := l.residue.map (·.id)
    -- L2 coverage
    let covered := closure env ((l.rows.flatMap (about env l)).filter (!mains.contains ·))
    for c in code do
      unless covered.contains c do
        out := out.push ⟨root, "uncovered", s!"{c}: reachable, outside every row's subject"⟩
    let components := l.rows.map (·.component)
    let entries := closure env ((l.rows.filter (pathOk env l)).map (·.subject))
    let mut needRow : NameSet := {}
    for c in code do
      if let some m := moduleOf env c then
        needRow := needRow.insert m
    for (m, d) in env.header.moduleNames.zip env.header.moduleData do
      if l.libs.any (·.isPrefixOf m) then
        let defines := d.constNames.any fun n => !auxiliary env n && isCode env n
        if defines then
          needRow := needRow.insert m
    for m in needRow.toList do
      unless components.contains m do
        out := out.push ⟨root, "module", s!"{m} defines shipped code, is no row's component"⟩
    -- per row
    for r in l.rows do
      let place := toString r.component
      match env.find? r.subject with
      | none =>
        out := out.push ⟨place, "subject", s!"{r.subject} does not exist"⟩
      | some _ =>
        unless moduleOf env r.subject == some r.component do
          out := out.push ⟨place, "subject", s!"{r.subject} is not defined in {r.component}"⟩
      if mains.contains r.subject then
        out := out.push ⟨place, "subject", s!"the root {r.subject} is no row subject"⟩
      -- L3 claims
      let mut stmts : Array Expr := #[]
      for (st, th) in r.claims do
        match statementOf env st with
        | none =>
          out := out.push ⟨place, "statement", s!"{st} is not a Prop definition"⟩
        | some prop =>
          stmts := stmts.push prop
          match env.find? th with
          | some (.thmInfo t) =>
            let lps :=
              match env.find? st with
              | some ci => ci.levelParams
              | none => []
            unless t.type == prop && t.levelParams.length == lps.length do
              out := out.push ⟨place, "statement", s!"the type of {th} is not the statement {st}"⟩
            let bad := (axioms.find? th).getD #[] |>.filter (!stdAxioms.contains ·)
            unless bad.isEmpty do
              out := out.push ⟨place, "axiom", s!"{th} depends on {bad.toList}"⟩
          | _ =>
            out := out.push ⟨place, "theorem", s!"{th} is not a theorem"⟩
      if !r.claims.isEmpty && !stmts.any (mentions · r.subject) then
        out := out.push ⟨place, "about", s!"no statement of the row mentions {r.subject}"⟩
      if r.claims.isEmpty && r.unproven.isEmpty then
        out := out.push ⟨place, "waiver", "a row without claims needs an unproven residue id"⟩
      for i in r.residue ++ r.unproven do
        unless residueIds.contains i do
          out := out.push ⟨place, "residue", s!"{i} names no residue entry"⟩
      -- L4 path + noCaller
      if r.path.isEmpty then
        match r.noCaller with
        | "support" =>
          unless entries.contains r.subject do
            out :=
              out.push ⟨place, "nocaller", s!"support: {r.subject} under no row with a valid path"⟩
        | "step" =>
          unless stepReach.contains r.subject do
            out := out.push ⟨place, "nocaller", s!"step: {r.subject} inside no step's modules"⟩
        | "compiled" =>
          unless sourceReach.contains r.subject do
            out := out.push ⟨place, "nocaller", s!"compiled: {r.subject} in no compiled source"⟩
        | "" =>
          out := out.push ⟨place, "nocaller", "an empty path needs noCaller"⟩
        | unit =>
          unless openUnit spec unit do
            out := out.push ⟨place, "nocaller", s!"{unit} has no open Tasks row"⟩
          if stepReach.contains r.subject || sourceReach.contains r.subject then
            out := out.push ⟨place, "nocaller", s!"{unit}: {r.subject} runs already"⟩
        if r.noCaller != "support" && reach.contains r.subject then
          out := out.push ⟨place, "nocaller", s!"{r.subject} is reachable: list its path"⟩
      else
        unless r.noCaller.isEmpty do
          out := out.push ⟨place, "nocaller", "a row with a path has no noCaller"⟩
        unless r.path.head?.any mains.contains && r.path.getLast? == some r.subject do
          out :=
            out.push
              ⟨place, "path",
                s!"the path must run from {" or ".intercalate (mains.map toString)} to {r.subject}"⟩
        for (a, b) in r.path.zip r.path.tail do
          if let some rt := rs.find? (·.main == a) then
            unless b == rt.interpreter || b == rt.plan do
              out :=
                out.push ⟨place, "path", s!"{rt.main} calls {rt.interpreter} + {rt.plan} alone"⟩
          else
            unless (closure env [a]).contains b do
              out := out.push ⟨place, "edge", s!"{b} is unreachable from {a}"⟩
            unless stmts.any fun s => mentions s a && mentions s b do
              out := out.push ⟨place, "edge", s!"no statement relates {a} to {b}"⟩
      -- L5 compiled = checked
      unless r.claims.isEmpty do
        let cited := r.residue ++ r.unproven
        let allowed := (l.residue.filter (cited.contains ·.id)).flatMap (·.boundary)
        let starts :=
          about env l r ++
            r.path.filter fun p => !rs.any fun rt => p == rt.main || p == rt.interpreter
        -- A boundary `partial def`'s body is its residue's; a boundary definition's callees stay.
        let stop (c : Name) : Bool := allowed.contains c && env.find? c matches some (.opaqueInfo _)
        for c in (closure env starts stop).toList do
          unless allowed.contains c do
            let flags := compiledFlags env csimps c
            unless flags.isEmpty do
              out := out.push ⟨place, "compiled", s!"{c} is {", ".intercalate flags}"⟩
    -- L3 rulings
    let decisions := decisionsOf spec
    for e in l.residue do
      unless !e.ruling.isEmpty && (decisions.splitOn e.ruling).length > 1 do
        out := out.push ⟨root, "ruling", s!"residue {e.id}: its ruling is absent from Decisions"⟩
    return out

/-- A `(string, string)` pair literal. -/
def strPair (env : Environment) (e : Expr) : Except String (String × String) :=
  let e := unfold env e
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``Prod.mk, #[_, _, a, b] => do
    return (← str env fuel a, ← str env fuel b)
  | _, _ => .error s!"not a pair literal: {e}"

/-- U7 B·T T2: `fvdep trust`'s shipped reasons (`FvdepCore.Trust.residues`) against the ledger's
residue registry — the same ids in the same order, each reason one nonempty line of printable ASCII
without a backtick (no Lean identifier reaches the user's text). -/
def trustFindings (env : Environment) (l : Ledger) : Array Finding :=
  Id.run do
    let mk (code d : String) : Finding := ⟨"trust", code, d⟩
    let decl := `FvdepCore.Trust.residues
    let some v := (env.find? decl).bind (·.value?)
      | return #[mk "ids" s!"{decl} not found"]
    match list env (strPair env) fuel v with
    | .error e =>
      return #[mk "ids" s!"{decl} is not a literal list: {e}"]
    | .ok rs =>
      let mut out := #[]
      let got := rs.map (·.1)
      let want := l.residue.map (·.id)
      unless got == want do
        let i := ((got.zip want).findIdx? fun (a, b) => a != b).getD (min got.length want.length)
        out :=
          out.push
            (mk "ids"
              (s!"{decl} lists {got.length} ids, the registry {want.length}; " ++
                s!"first difference at {i + 1}: {(got[i]?).getD "(none)"} vs " ++
                s!"{(want[i]?).getD "(none)"}"))
      for (i, t) in rs do
        unless !t.isEmpty && t.all fun c => 32 ≤ c.toNat && c.toNat < 127 && c != '`' do
          out :=
            out.push
              (mk "text" s!"{i}: not one nonempty line of printable ASCII without a backtick")
      return out

/-! ## Axioms, replay, rendering -/

/-- Statements print whole: deep terms never collapse to `⋯`. -/
def coreContext : Core.Context :=
  { fileName := "<ledger>", fileMap := default,
    options := ({} : Options).setBool `pp.deepTerms true }

def runCore {α : Type} (env : Environment) (x : CoreM α) : IO α := do
  let (a, _) ← x.toIO coreContext { env }
  return a

/-- Each claim theorem's axioms. -/
def axiomsOf (env : Environment) (l : Ledger) : IO (NameMap (Array Name)) := do
  let mut m : NameMap (Array Name) := {}
  for r in l.rows do
    for (_, th) in r.claims do
      if env.find? th matches some (.thmInfo _) then
        m := m.insert th (← runCore env (collectAxioms (m := CoreM) th))
  return m

/-- L6's search path: the files of `env`'s modules alone (the toolchain's stay in the sysroot),
linked into `dir`. -/
def linkModules (env : Environment) (sysroot dir : System.FilePath) : IO Unit := do
  for m in env.header.moduleNames do
    let olean ← findOLean m
    unless olean.toString.startsWith (sysroot.toString ++ "/") do
      let to := modToFilePath dir m "olean"
      if let some parent := to.parent then
        IO.FS.createDirAll parent
      for part in ["olean", "olean.server", "olean.private", "ir"] do
        if ← (olean.withExtension part).pathExists then
          IO.FS.hardLink (olean.withExtension part) (to.withExtension part)

/-- L6: the toolchain's `leanchecker` with every owned module of `env` as a target. It takes each
module of its search path at or below a target's name, the `.olean` that a removed module left in a
warm build included → its search path = `linkModules`'s. -/
def replay (env : Environment) : IO (Array Finding) := do
  let mods := env.header.moduleNames.filter ownedModule |>.map toString
  let sysroot ← findSysroot
  let dir : System.FilePath := ".lake" / "build" / s!"replay.{← IO.Process.getPID}"
  let r ←
    try
      linkModules env sysroot dir
      IO.Process.output
          { cmd := (sysroot / "bin" / "leanchecker").toString
            args := mods
            env := #[("LEAN_PATH", some dir.toString)] }
    finally
      if ← dir.pathExists then
        IO.FS.removeDirAll dir
  if r.exitCode == 0 then
    return #[]
  let strip (l : String) : String :=
    let cs := (l.toList.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace
    String.ofList cs.reverse
  let lines := (r.stdout ++ "\n" ++ r.stderr).splitOn "\n" |>.map strip |>.filter (!·.isEmpty)
  let first := (lines.find? fun l => (l.splitOn "(kernel)").length > 1).getD (lines.headD "")
  return #[⟨"root", "replay", s!"leanchecker rc {r.exitCode}: {first}"⟩]

def hex (n : UInt64) : String := "0x" ++ String.ofList (Nat.toDigits 16 n.toNat)

def pp (env : Environment) (e : Expr) : IO String := do
  let f ← runCore env (Meta.MetaM.run' (Meta.ppExpr e))
  return f.pretty 100

def code (n : Name) : String := s!"`{n}`"

/-! ### Claim side: what a statement rests on beside the executed code -/

/-- A constructor or recursor stands for its inductive type. -/
def shapeOf (env : Environment) (n : Name) : Name :=
  match env.find? n with
  | some (.ctorInfo c) => c.induct
  | some (.recInfo r) => r.getMajorInduct
  | _ => n

/-- What constant `n` says: its type + value, an inductive type's type + its constructors'; a
theorem = nothing (a proof is no content). -/
def bodyOf (env : Environment) (n : Name) : List Expr :=
  match env.find? n with
  | some (.thmInfo _) => []
  | some (.inductInfo i) => i.type :: i.ctors.flatMap (Freeze.terms env)
  | _ => Freeze.terms env n

/-- The owned constants outside the executed code that `prop` reaches through their bodies (never
through an executed one's), sorted, each with its body's hash: an edit of one moves what the
statement says while its own term stays. -/
def claimSide (env : Environment) (x : Executed) (prop : Expr) : Array (Name × UInt64) :=
  Id.run do
    let runs (n : Name) : Bool :=
      x.contains n ||
        match env.find? n with
        | some (.inductInfo i) => i.ctors.any x.contains
        | _ => false
    let mut todo := prop.getUsedConstants
    let mut seen : NameSet := {}
    let mut out : Array (Name × UInt64) := #[]
    while h : todo.size > 0 do
      let n := shapeOf env todo[todo.size - 1]
      todo := todo.pop
      if seen.contains n || !owned env n || runs n then
        continue
      seen := seen.insert n
      let body := bodyOf env n
      unless body.isEmpty do
        out := out.push (n, body.foldl (fun h e => mixHash h e.hash) 7)
        for e in body do
          todo := todo ++ e.getUsedConstants
    return out.qsort fun a b => a.1.toString < b.1.toString

/-- L7's claim-side line: the definitions by name (their auxiliaries' bodies count in the hash
alone) + one hash over every body. -/
def claimSideLine (env : Environment) (x : Executed) (prop : Expr) : String :=
  let side := claimSide env x prop
  let shown :=
    side.toList.filterMap fun p =>
      let n := (privateToUserName? p.1).getD p.1
      if auxiliary env p.1 then none else some (code n)
  if side.isEmpty then "  Claim side: none.\n"
  else
    let h := side.foldl (fun h p => mixHash (mixHash h (hash p.1)) p.2) 11
    s!"  Claim side (hash {hex h}): {", ".intercalate shown}.\n"

/-- L7: the doc's bytes. -/
def render (env : Environment) (l : Ledger) (x : Executed) (decl : Name) : IO String := do
  let reason (i : String) : String :=
    match l.residue.find? (·.id == i) with
    | some e => s!"`{i}` ({e.what})"
    | none => s!"`{i}`"
  let ids (xs : List String) : String :=
    if xs.isEmpty then "none" else ", ".intercalate (xs.map reason)
  let mut out :=
    "# Coverage ledger (generated; agent-read)\n\n" ++
        s!"Generated by `fvdep-ledger --write` from `{decl}` (contract " ++
        "`docs/contracts/U2-core.md` L1–L8); gate stage `coverage` regenerates it + compares " ++
        "the bytes. Edit the rows, then run `bash tools/ledger-doc.sh`.\n\n" ++
        "Per row: `Residue` = the residue ids its claims assume; `Unproven (residue)` = the " ++
        "residue standing in for a part of the component with no theorem; a part tested as " ++
        "presentation (text a person reads, which no verdict, exit code or write reads back) is " ++
        "named in the claim. Per statement: `Claim side` = fvdep's own definitions it rests on " ++
        "outside the executed code, + one hash over their bodies: a moved hash = what the " ++
        "statement says may have moved, its faithfulness review is owed.\n\n" ++
        "".intercalate
          ((roots l).map fun rt =>
            s!"Root: {code rt.main} = {code rt.interpreter} (interpreter) applied to " ++
              s!"{code rt.plan} (shape checked).\n") ++
        "".intercalate
          (l.steps.map fun st =>
            let ms :=
              match embeddedNames env st.embedded with
              | .ok ms => ", ".intercalate (ms.map code)
              | .error e => e
            let c :=
              match name env fuel (.const st.call []) with
              | .ok c => code c
              | .error e => e
            s!"Step: {code st.driver} writes a sandbox step's program from the texts of {ms} " ++
              s!"({code st.embedded}; their import lines dropped), calling {c} " ++
              s!"({code st.call}).\n") ++
      "".intercalate
        (l.compiled.map fun s =>
          s!"Compiled: {code s.text} = Lean's C of {code s.module}; other C calls " ++
            s!"{", ".intercalate ((entriesOf env s).map code)}.\n")
  for r in l.rows do
    out :=
      out ++ s!"\n## {code r.component}\n\n- Contract: {r.contract}\n- Claim: {r.claim}\n" ++
        s!"- Subject: {code r.subject}\n"
    out :=
      out ++
        if !r.path.isEmpty then s!"- Path: {" → ".intercalate (r.path.map code)}\n"
        else
          match r.noCaller with
          | "support" => "- Path: none (a supporting component)\n"
          | "step" => "- Path: none (run inside a sandbox step)\n"
          | "compiled" => "- Path: none (run as the C that fvdep ships)\n"
          | unit => s!"- Path: none yet (wired by {unit})\n"
    for (st, th) in r.claims do
      let prop := (statementOf env st).getD (.const st [])
      out :=
        out ++ s!"- Statement {code st} (hash {hex prop.hash}), proved by {code th}:\n\n" ++
          s!"  ```lean\n  {"\n  ".intercalate ((← pp env prop).splitOn "\n")}\n  ```\n" ++
          claimSideLine env x prop
    let cited := r.residue ++ r.unproven
    let boundary := (l.residue.filter (cited.contains ·.id)).flatMap (·.boundary)
    let uninterpreted := (closure env (about env l r)).toList.filter boundary.contains |>.map code
    let uninterpreted := if uninterpreted.isEmpty then "none" else ", ".intercalate uninterpreted
    out :=
      out ++ s!"- Uninterpreted: {uninterpreted}\n" ++
        s!"- Residue: {ids r.residue}\n- Unproven (residue): {ids r.unproven}\n"
  out := out ++ "\n## Trusted residue\n\n"
  for e in l.residue do
    out := out ++ s!"- `{e.id}` — {e.what}: {e.reason} (ruling: \"{e.ruling}\")\n"
  return out

/-! ## Command line -/

/-- A frozen identity (contract U6 Q2, U7 V3, U9 S9): its findings' label, what it names, its digest
spec, the contract clause, the flag that re-records it. -/
structure Frozen where
  label : String
  noun : String
  spec : Freeze.Spec
  cite : String
  flag : String

def profileFrozen : Frozen :=
  ⟨"profile", "implementation profile", Freeze.profileSpec, "contract U6 Q2", "--freeze-write"⟩

def verificationFrozen : Frozen :=
  ⟨"verification", "verification profile", Freeze.verificationSpec, "contract U7 V3",
    "--vfreeze-write"⟩

def clibFrozen : Frozen := ⟨"clib", "C shim", Freeze.clibSpec, "contract U9 S9", "--cfreeze-write"⟩

def wasmFrozen : Frozen :=
  ⟨"wasm", "WebAssembly runtime", Freeze.wasmSpec, "contract U21 W6", "--wfreeze-write"⟩

structure Args where
  write : Bool
  doc : System.FilePath
  module : Name := `FvdepLedger.Rows
  ledger : Name := `FvdepLedger.Rows.ledger
  spec : System.FilePath := "../.agent/spec.md"
  /-- Each record checked (or written: `true`) against its identity's digest. -/
  freezes : List (Frozen × System.FilePath × Bool) := []
  /-- `--*freeze-print`: the identity whose record line alone is printed. -/
  print : Option Frozen := none
  trust : Bool := false

def usage : String :=
  "usage: fvdep-ledger (--check|--write) <doc> [--module <M>] [--ledger <decl>] [--spec <file>] " ++
    "[--freeze <record> | --freeze-write <record>] " ++
    "[--vfreeze <record> | --vfreeze-write <record>] " ++
    "[--cfreeze <record> | --cfreeze-write <record>] " ++
    "[--wfreeze <record> | --wfreeze-write <record>] [--trust] | " ++
    "(--freeze-print | --vfreeze-print | --cfreeze-print | --wfreeze-print) [--module <M>] | " ++
    "--source <root module>... | --source-files <file>..."

def printing (fz : Frozen) : Args := { write := false, doc := "", print := some fz }

/-- `a` with one more record, checked (`false`) or written (`true`). -/
def Args.record (a : Args) (fz : Frozen) (f : System.FilePath) (wr : Bool) : Args :=
  { a with freezes := a.freezes ++ [(fz, f, wr)] }

def parse : List String → Option Args → Option Args
  | [], acc => acc
  | "--check" :: d :: rest, none => parse rest (some { write := false, doc := d })
  | "--write" :: d :: rest, none => parse rest (some { write := true, doc := d })
  | "--freeze-print" :: rest, none => parse rest (some (printing profileFrozen))
  | "--vfreeze-print" :: rest, none => parse rest (some (printing verificationFrozen))
  | "--cfreeze-print" :: rest, none => parse rest (some (printing clibFrozen))
  | "--wfreeze-print" :: rest, none => parse rest (some (printing wasmFrozen))
  | "--module" :: m :: rest, some a => parse rest (some { a with module := m.toName })
  | "--ledger" :: n :: rest, some a => parse rest (some { a with ledger := n.toName })
  | "--spec" :: f :: rest, some a => parse rest (some { a with spec := f })
  | "--freeze" :: f :: rest, some a => parse rest (some (a.record profileFrozen f false))
  | "--freeze-write" :: f :: rest, some a => parse rest (some (a.record profileFrozen f true))
  | "--vfreeze" :: f :: rest, some a => parse rest (some (a.record verificationFrozen f false))
  | "--vfreeze-write" :: f :: rest, some a => parse rest (some (a.record verificationFrozen f true))
  | "--cfreeze" :: f :: rest, some a => parse rest (some (a.record clibFrozen f false))
  | "--cfreeze-write" :: f :: rest, some a => parse rest (some (a.record clibFrozen f true))
  | "--wfreeze" :: f :: rest, some a => parse rest (some (a.record wasmFrozen f false))
  | "--wfreeze-write" :: f :: rest, some a => parse rest (some (a.record wasmFrozen f true))
  | "--trust" :: rest, some a => parse rest (some { a with trust := true })
  | _, _ => none

/-- `t` without its line feeds (a record line as printed in a finding). -/
def oneLine (t : String) : String := String.ofList (t.toList.filter (· != '\n'))

/-- The first line where `a` and `b` differ (1-based), when they differ. -/
def firstDiff (a b : String) : Option Nat :=
  let la := a.splitOn "\n"
  let lb := b.splitOn "\n"
  if a == b then none
  else
    let i := ((la.zip lb).findIdx? fun (x, y) => x != y).getD (min la.length lb.length)
    some (i + 1)

unsafe def main (argv : List String) : IO UInt32 := do
  let some a := parse argv none
    |
    IO.eprintln usage
    return 2
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let env ←
    try
      importModules #[{ module := a.module }] {} (loadExts := true)
    catch e =>
      IO.eprintln s!"ledger: usage: cannot load {a.module}: {e}"
      return 2
  if let some fz := a.print then
    match Freeze.currentOf env fz.spec with
    | .ok (id, hex) =>
      IO.println s!"{id} {hex}"
      return 0
    | .error e =>
      IO.eprintln s!"ledger: {fz.label}: freeze: {e}"
      return 2
  let some ci := env.find? a.ledger
    |
    IO.eprintln s!"ledger: usage: {a.ledger} not found in {a.module}"
    return 2
  let some v := ci.value?
    |
    IO.eprintln s!"ledger: usage: {a.ledger} has no value"
    return 2
  let l ←
    match ledger env v with
    | .ok l =>
      pure l
    | .error e =>
      IO.eprintln s!"ledger: usage: {a.ledger} is not a literal ledger: {e}"
      return 2
  let spec ←
    try
      IO.FS.readFile a.spec
    catch e =>
      IO.eprintln s!"ledger: usage: cannot read {a.spec}: {e}"
      return 2
  let x := executed env l
  let mut fs := findings env l x spec (← axiomsOf env l)
  -- U6 Q2, U7 V3, U9 S9: each frozen identity's record = its id + the digest of its content.
  for (fz, fr, wr) in a.freezes do
    match Freeze.currentOf env fz.spec with
    | .error e =>
      fs := fs.push ⟨fz.label, "freeze", e⟩
    | .ok (id, hex) =>
      let line := s!"{id} {hex}\n"
      if wr then
        IO.FS.writeFile fr line
      else
        let old ←
          try
            IO.FS.readFile fr
          catch _ =>
            pure ""
        unless old == line do
          fs :=
            fs.push
              ⟨fz.label, "freeze",
                s!"{fr} records {oneLine old}, the {fz.noun} is {oneLine line}: a rule " ++
                  s!"or datum changed under the same id — a new version id + requalification " ++
                  s!"({fz.cite}), or a review-ruled re-record (`{fz.flag}`)"⟩
  -- U7 B·T T2: `fvdep trust`'s reasons = the registry's ids, one plain line each.
  if a.trust then
    fs := fs ++ trustFindings env l
  let report (fs : Array Finding) : IO UInt32 := do
    for f in fs do
      IO.eprintln f.line
    return 1
  unless fs.isEmpty do
    return (← report fs)
  let text ← render env l x a.ledger
  unless a.write do
    let old ←
      try
        IO.FS.readFile a.doc
      catch _ =>
        pure ""
    if let some n := firstDiff old text then
      let why := s!"{a.doc} differs from the ledger at line {n}; run --write"
      return (← report #[⟨"root", "doc", why⟩])
  -- L6 last: it costs more than every other check together + a red needs one finding.
  let forged ← replay env
  unless forged.isEmpty do
    return (← report forged)
  if a.write then
    IO.FS.writeFile a.doc text
  return 0

end FvdepLedger.Check

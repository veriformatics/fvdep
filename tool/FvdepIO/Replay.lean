import Lean.Replay

/-! The kernel over every declaration of an environment's own modules (contract
`docs/contracts/U4-library.md` C1 (5); ledger residue `lean-env`). The toolchain's `leanchecker`
loads one environment per module; here the declarations are added in dependency order once, without
checking, and each is then checked by the toolchain's own `Kernel.Environment.replay` in the
environment that stood before it — on every core, since those environments share their structure.
A check rests on earlier declarations alone, each checked likewise: the order cannot carry a cycle,
+ a wrong order is a missing constant, refused by the kernel. An inductive family is checked as it
is added: the kernel makes its constructors + recursors, `replay` compares them. A name's lookup
gives one body, but Lean loads two modules that prove one theorem apart
(`Environment.subsumesInfo`): each body of such a name is checked where the name's one stands, its
uses part of the order. -/

namespace FvdepIO.Replay

open Lean

/-- The names several modules declare: every body, each with its module. -/
abbrev Repeats := Std.HashMap Name (Array (Name × ConstantInfo))

/-- `Repeats` of the modules `ms`. -/
def repeatsOf (ms : Array (Name × ModuleData)) : Repeats :=
  let (_, twice) :=
    ms.foldl (init := (({}, {}) : Std.HashSet Name × Std.HashSet Name)) fun s m =>
      m.2.constNames.foldl (init := s) fun (once, twice) n =>
        if once.contains n then (once, twice.insert n) else (once.insert n, twice)
  if twice.isEmpty then {}
  else
    ms.foldl (init := {}) fun r m =>
      m.2.constants.foldl (init := r) fun r c =>
        if twice.contains c.name then r.alter c.name fun v => some ((v.getD #[]).push (m.1, c))
        else r

/-- What the order is read from: each declaration by name, each inductive family's constants under
its first type, the repeated names' bodies. -/
structure Source where
  consts : Std.HashMap Name ConstantInfo
  made : Std.HashMap Name (Array ConstantInfo)
  repeats : Repeats

/-- The inductive type a constructor or recursor is filed under: its family's first. -/
def familyOf (consts : Std.HashMap Name ConstantInfo) : ConstantInfo → Option Name
  | .inductInfo v => v.all.head?
  | .ctorInfo v =>
    match consts[v.induct]? with
    | some (.inductInfo i) => i.all.head?
    | _ => none
  | .recInfo v => v.all.head?
  | _ => none

def Source.of (cs : Array ConstantInfo) (repeats : Repeats) : Source :=
  let consts := cs.foldl (fun m c => m.insert c.name c) {}
  let made :=
    cs.foldl (init := ({} : Std.HashMap Name (Array ConstantInfo))) fun m c =>
      match familyOf consts c with
      | some f => m.alter f fun v => some ((v.getD #[]).push c)
      | none => m
  ⟨consts, made, repeats⟩

/-- `n`'s group (itself, or its inductive family) after every group a body of it names; the groups
so far + the names seen. `unsafe` + `partial` declarations stay out, as in the toolchain's `replay`:
a safe one naming them meets a missing constant. -/
partial def visit (src : Source) (n : Name) :
    StateM (Std.HashSet Name × Array (Array ConstantInfo)) Unit := do
  let some ci := src.consts[n]? | return
  if (← get).1.contains n || ci.isUnsafe || ci.isPartial then
    return
  let group := ((familyOf src.consts ci).bind (src.made[·]?)).getD #[ci]
  modify fun s => (s.1.insertMany (group.map (·.name)), s.2)
  for c in group do
    for u in c.getUsedConstantsAsSet do
      visit src u
    for (_, body) in src.repeats.getD c.name #[] do
      for u in body.getUsedConstantsAsSet do
        visit src u
  modify fun s => (s.1, s.2.push group)

/-- Every group of `cs`, each after those it names. -/
def order (cs : Array ConstantInfo) (repeats : Repeats) : Array (Array ConstantInfo) :=
  let src := Source.of cs repeats
  ((cs.forM fun c => visit src c.name).run ({}, #[])).2.2

/-- A group of one that is no inductive family's, as the declaration the kernel adds. -/
def single? (group : Array ConstantInfo) : Option Declaration :=
  match group.toList with
  | [.defnInfo v] => some (.defnDecl v)
  | [.thmInfo v] => some (.thmDecl v)
  | [.axiomInfo v] => some (.axiomDecl v)
  | [.opaqueInfo v] => some (.opaqueDecl v)
  | _ => none

/-- A rejection: the group's first declaration, its module where a repeated name needs it, the
toolchain's text. -/
structure Rejected where
  name : Name
  module : Option Name
  text : String

/-- The toolchain's check of `group` in `before`: the environment with it, or the rejection. -/
def check (group : Array ConstantInfo) (before : Kernel.Environment)
    (module : Option Name := none) : IO (Except Rejected Kernel.Environment) := do
  match ← (before.replay (group.foldl (fun m c => m.insert c.name c) {})).toBaseIO with
  | .ok e =>
    return .ok e
  | .error e =>
    return .error ⟨(group[0]?.map (·.name)).getD .anonymous, module, toString e⟩

/-- `cs` over `base`: the names the kernel accepted — every body of a repeated one —, or the first
rejection in the added order. -/
def run (base : Kernel.Environment) (cs : Array ConstantInfo) (repeats : Repeats := {}) :
    IO (Except Rejected (List Name)) := do
  let groups := order cs repeats
  let mut env := base
  let mut checks := #[]
  for group in groups do
    let before := env
    for c in group do
      for (m, body) in repeats.getD c.name #[] do
        checks := checks.push (← IO.asTask (check #[body] before m))
    match single? group with
    | some d =>
      checks := checks.push (← IO.asTask (check group before))
      -- A theorem the base holds too = `replay`'s case (the statements compared), nothing to add.
      if group.all (fun c => (before.find? c.name).isNone) then
        if let .ok next := before.addDeclWithoutChecking d then
          env := next
    | none =>
      let done ← check group before
      checks := checks.push (.pure (.ok done))
      match done with
      | .ok next =>
        env := next
      | .error _ =>
        break
  for t in checks do
    if let .error e← IO.ofExcept (← IO.wait t) then
      return .error e
  return .ok (groups.flatMap (·.map (·.name))).toList

end FvdepIO.Replay

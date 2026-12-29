import Fvdep.Registry
import Lean
import Statements.Change

/-! `statements check`, run in `steps/`, reads the library's registry and the compiled modules, and
checks the form of each contract version (`docs/contracts/U14-statements.md`):

- it opens with a statement `Correct`, and everything that the statement uses stands above the
  heading "The simplest program" of its module, everything else that the program uses stands below;
- it proves, as its obligation `oneResult`, that a program is correct exactly when it equals the
  simplest program (`oneResultBytes`: the same for the byte-array form of the contract);
- each part of the statement has a proof in `Statements` that the statement needs it.

`statements export` prints the statements, the simplest programs and the proven examples as JSON,
for the page. -/

open Lean Meta Statements

/-- The versions from before this form. No other version is exempt. -/
def older : List String :=
  ["base64.encode", "base64.decode", "base64.encode_url", "base64.decode_url", "semver.parse",
    "semver.compare", "regexp.escape"]

abbrev Entry := Fvdep.Registry.Types.V1.Module

def Entry.label (e : Entry) : String := s!"{e.id}@{e.version}"

def entries : List Entry :=
  Fvdep.Registry.modules.filter fun e => !(e.version == "1.0.0" && older.contains e.id)

abbrev M := StateRefT (Array String) MetaM

def finding (e : Entry) (text : String) : M Unit := modify (·.push s!"{e.label}: {text}")

/-- A declaration of the library with a place in a source file. `prop`: it is a proposition about
its arguments, so it is a statement or a part of one. -/
structure Place where
  name : Name
  module : Name
  first : Position
  last : Position
  prop : Bool

def moduleOf (n : Name) : MetaM (Option Name) := do
  let env ← getEnv
  return (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!

/-- The place of `n` when it is a written declaration of a library module. A generated one has no
place of its own. A field or a constructor stands inside the declaration of its type. -/
def placeOf (n : Name) : MetaM (Option Place) := do
  let env ← getEnv
  if n.isInternalDetail || env.isProjectionFn n || (env.find? n).any (·.isCtor) then
    return none
  let some m ← moduleOf n | return none
  unless m.getRoot == `Fvdep do
    return none
  let some r ← findDeclarationRangesCore? n | return none
  let prop ← forallTelescope (← getConstInfo n).type fun _ sort => return sort == .sort .zero
  return some ⟨n, m, r.range.pos, r.range.endPos, prop⟩

/-- The library's written declarations that `roots` reach, the roots included. -/
partial def reach (roots : List Name) : MetaM (Array Place) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := roots
  let mut out : Array Place := #[]
  while true do
    match todo with
    | [] =>
      break
    | n :: rest =>
      todo := rest
      if seen.contains n then
        continue
      seen := seen.insert n
      let some i := env.getModuleIdxFor? n | continue
      unless env.header.moduleNames[i.toNat]!.getRoot == `Fvdep do
        continue
      if let some p← placeOf n then
        out := out.push p
      let info ← getConstInfo n
      todo := info.getUsedConstantsAsSet.toList ++ todo
  let index (m : Name) : Nat := (env.getModuleIdx? m).elim 0 (·.toNat)
  return out.qsort fun a b =>
      index a.module < index b.module || (a.module == b.module && a.first.lt b.first)

/-- The line of the heading that opens the program part of a module. -/
def heading (m : Name) : MetaM (Option Nat) := do
  let docs := (getModuleDoc? (← getEnv) m).getD #[]
  return (docs.find? fun d => d.doc.trimAscii.startsWith "## The simplest program").map
      (·.declarationRange.pos.line)

structure Sheet where
  entry : Entry
  statement : Array Place
  program : Array Place

def valueOf (n : Name) : MetaM (Option Expr) := do
  match (← getEnv).find? n with
  | some (.defnInfo i) =>
    return some i.value
  | _ =>
    return none

/-- `correct` is a statement about programs of the type of `spec`, and the obligation `only` says
that a program is correct exactly when it equals `spec`. -/
def pair (e : Entry) (correct only : Name) (spec : Expr) : M Unit := do
  let program ← inferType spec
  let some info := (← getEnv).find? correct | finding e s!"no statement {correct}"
  let .forallE _ about (.sort .zero) _ := info.type
    | finding e s!"{correct} is no statement about one program"
  unless about == program do
    finding e s!"{correct} is about another type than {← ppExpr spec}"
    return
  let wanted ←
    withLocalDeclD `f program fun f => do
        mkForallFVars #[f] (mkIff (mkApp (mkConst correct) f) (← mkEq f spec))
  match ← valueOf only with
  | none =>
    finding e s!"no obligation {only}"
  | some value =>
    unless value == wanted do
      finding e s!"{only} is not: a program is correct exactly when it equals the simplest program"
  unless e.obligations.contains only do
    finding e s!"{only} is not among the obligations"

/-- The form of one entry, and what its page shows. -/
def form (e : Entry) : M Sheet := do
  let here := e.spec.getPrefix
  let correct := here ++ `Correct
  let bytes := here ++ `CorrectBytes
  pair e correct (here ++ `oneResult) (mkConst e.spec)
  let mut roots := [correct]
  let env ← getEnv
  match e.abi with
  | some shape =>
    pair e bytes (here ++ `oneResultBytes) (mkApp (mkConst shape) (mkConst e.spec))
    roots := roots ++ [bytes]
  | none =>
    if env.contains bytes then
      finding e s!"{bytes} is there, but the entry has no ABI shape"
  let statement ← reach (roots.filter env.contains)
  if statement.any (·.name == e.spec) then
    finding e s!"the statement uses {e.spec}, the simplest program"
  let program := (← reach [e.spec]).filter fun p => !statement.any (·.name == p.name)
  for p in statement do
    if let some line← heading p.module then
      if line < p.first.line then
        finding e s!"the statement uses {p.name}, which stands below the heading of the program"
  for p in program do
    if let some line← heading p.module then
      if p.first.line < line then
        finding e
            s!"{p.name} stands above the heading of the program, but the statement does not use it"
  if (← heading (← moduleOf e.spec).get!).isNone then
    finding e s!"{(← moduleOf e.spec).get!} has no heading \"The simplest program\""
  return ⟨e, statement, program⟩

/-- A theorem of `Statements` about a changed statement. -/
structure Need where
  statement : Name
  part : Nat
  change : Change
  becomes : String
  proof : Name
  args : Array Expr

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The theorems of `Statements` that `changed%` states, each one rebuilt from the statement that it
names. -/
def needs (statements : Array Name) : M (Array Need) := do
  let env ← getEnv
  let mut out := #[]
  let mut made : NameMap (Array Form) := {}
  for s in statements do
    made := made.insert s (← changedForms s)
  for i in [0:env.header.moduleNames.size] do
    unless env.header.moduleNames[i]!.getRoot == `Statements do
      continue
    for n in env.header.moduleData[i]!.constNames do
      let some (.thmInfo info) := env.find? n | continue
      let sides : List Expr :=
        match info.type.getAppFnArgs with
        | (``And, #[l, r]) => [l, r].map fun x => if x.isAppOfArity ``Not 1 then x.appArg! else x
        | _ => []
      for side in sides do
        let .const s [] := side.getAppFn | continue
        for f in (made.find? s).getD #[] do
          if disagree s side.getAppArgs f == info.type then
            let axioms ← collectAxioms n
            if axioms.all allowed.contains then
              out := out.push ⟨s, f.part, f.change, f.becomes, n, side.getAppArgs⟩
            else
              modify (·.push s!"{n}: an axiom outside the standard three")
  return out

/-- Every change of every statement the entries use, against the proofs. -/
def covered (sheets : Array Sheet) : M (Array Need) := do
  let mut statements : Array Name := #[]
  for s in sheets do
    for p in s.statement do
      if p.prop && !statements.contains p.name then
        statements := statements.push p.name
  let found ← needs statements
  for s in statements do
    for f in ← changedForms s do
      unless found.any fun n => n.statement == s && n.part == f.part && n.change == f.change do
        modify (·.push s!"{s}: no proof that it needs part {f.part} ({f.change.name})")
  return found

def placeJson (p : Place) : Json :=
  .mkObj
    [("name", p.name.toString), ("module", p.module.toString), ("prop", p.prop),
      ("lines", .arr #[p.first.line, p.last.line])]

def identJson : Fvdep.Semver.Version.V1_0_0.Ident → Json
  | .num n => .mkObj [("num", n)]
  | .alnum word => .mkObj [("alnum", String.ofList word)]

/-- An argument of a proven example as a person reads it: a definition (an alphabet, a program) by
its name and place, a text, bytes, or a version. -/
def argJson (x : Expr) : MetaM (Option Json) := do
  if let .const n _ := x then
    let some m ← moduleOf n | return none
    let some r ← findDeclarationRangesCore? n | return none
    return some <|
        .mkObj
          [("name", n.toString), ("module", m.toString),
            ("lines", .arr #[r.range.pos.line, r.range.endPos.line])]
  let type ← whnfR (← inferType x)
  if type == mkApp (mkConst ``List [.zero]) (mkConst ``Char) then
    return some (.str (String.ofList (← unsafe evalExpr (List Char) type x)))
  else if type == mkApp (mkConst ``List [.zero]) (mkConst ``UInt8) then
    let bytes ← unsafe evalExpr (List UInt8) type x
    return some (.mkObj [("bytes", toJson (bytes.map (·.toNat)))])
  else if type == mkConst ``Fvdep.Semver.Version.V1_0_0.Version then
    let v ← unsafe evalExpr Fvdep.Semver.Version.V1_0_0.Version type x
    return some <|
        .mkObj
          [("major", v.major), ("minor", v.minor), ("patch", v.patch),
            ("pre", toJson (v.pre.map identJson)), ("build", toJson (v.build.map String.ofList))]
  else
    return none

def needJson (n : Need) : M Json := do
  let args ←
    n.args.mapM fun x => do
        if let some json← argJson x then
          return json
        modify (·.push s!"{n.proof}: no way to show {← ppExpr x}")
        return .null
  return .mkObj
      [("statement", n.statement.toString), ("part", n.part), ("change", n.change.name),
        ("becomes", n.becomes), ("proof", n.proof.toString), ("at", .arr args)]

def sheetJson (s : Sheet) : MetaM Json := do
  let type ← ppExpr (← getConstInfo s.entry.spec).type
  return .mkObj
      [("id", s.entry.id), ("version", s.entry.version), ("spec", s.entry.spec.toString),
        ("type", type.pretty), ("abi", s.entry.abi.elim .null (.str ·.toString)),
        ("statement", .arr (s.statement.map placeJson)),
        ("program", .arr (s.program.map placeJson))]

def run (print : Bool) : MetaM UInt32 := do
  let act : M Json := do
    let sheets ← entries.toArray.mapM form
    let found :=
      (← covered sheets).qsort fun a b =>
        a.statement.lt b.statement || (a.statement == b.statement && a.proof.lt b.proof)
    return .mkObj
        [("schema", 1), ("operations", .arr (← sheets.mapM fun s => sheetJson s)),
          ("needs", .arr (← found.mapM fun n => needJson n))]
  let (json, findings) ← act.run #[]
  for f in findings do
    IO.eprintln s!"statements: {f}"
  if !findings.isEmpty then
    return 1
  if print then
    IO.println json.pretty
  else
    IO.println s!"statements: {entries.length} contract versions"
  return 0

unsafe def main (args : List String) : IO UInt32 := do
  let print ←
    match args with
    | ["check"] =>
      pure false
    | ["export"] =>
      pure true
    | _ =>
      IO.eprintln "usage: statements check | export"
      return 2
  initSearchPath (← findSysroot) [".lake/build/lib/lean", "../.lake/build/lib/lean"]
  enableInitializersExecution
  let env ←
    importModules #[{ module := `Statements }, { module := `Fvdep.Registry }] {} (loadExts := true)
  let ctx : Core.Context := { fileName := "<statements>", fileMap := default }
  let ((code, _), _) ← ((run print).run {} {}).toIO ctx { env }
  return code

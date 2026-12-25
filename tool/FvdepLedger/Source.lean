import FvdepIO.CompiledCode
import Lean.Parser.Module
import Lean.Util.Path

/-! The source rule beside L5 (contract U2; `fvdep-ledger --source`, stage `lean-build`): what can
change a module's compiled code + leaves the built environment no mark is refused in its source.
Read from Lean's own syntax tree: the parser that builds the module decides what is code, a comment
or a string. -/

namespace FvdepLedger.Source

open Lean

/-- The attributes a shipped module may use: `extern` + `implemented_by` = marks L5 reads, the rest
leave the code its term's. None `local` or `scoped`: a `local csimp` changes its own module's code
alone + stores nothing. -/
def attributes : List Name := [`extern, `implemented_by, `inline, `noinline, `simp]

/-- The commands a shipped module may hold: none runs code at elaboration or adds syntax whose
expansion could carry another. -/
def commands : List Name :=
  [``Parser.Command.declaration, ``Parser.Command.namespace, ``Parser.Command.section,
    ``Parser.Command.end, ``Parser.Command.open, ``Parser.Command.variable,
    ``Parser.Command.moduleDoc]

/-- The options a shipped module may set: bounds of the elaborator. -/
def options : List Name := [`maxHeartbeats, `maxRecDepth]

/-- Terms + tactics that run a program at elaboration. -/
def programs : List Name := [``Lean.byElab, ``Parser.Tactic.runTac]

/-- The parser's view of every toolchain module at once. A module importing less has fewer keywords:
a text it reads otherwise is a parse error here, never a silent difference. -/
unsafe def parserEnv : IO Environment := do
  enableInitializersExecution
  importModules (#[`Init, `Std, `Lean, `Lake].map fun m => { module := m }) {} (loadExts := true)

/-- The last component of a syntax kind (`Lean.Parser.Command.initialize` → `initialize`). -/
def short : Name → String
  | .str _ s => s
  | n => n.toString

/-- An attribute instance's findings: its kind (`local`, `scoped`), its name. -/
def ofAttribute (x : Syntax) : List String :=
  let name :=
    if x[1].isOfKind ``Parser.Attr.simple then x[1][0].getId else Name.mkSimple (short x[1].getKind)
  let kind := x[0][0][0]
  (if kind.isMissing then [] else [s!"attribute {short kind.getKind} {name}"]) ++
    if attributes.contains name then [] else [s!"attribute {name}"]

/-- A node's own findings, wherever it stands. -/
def ofNode (x : Syntax) : List String :=
  if x.isOfKind ``Parser.Term.attrInstance then ofAttribute x
  else
    if programs.contains x.getKind then [s!"program {short x.getKind}"]
    else
      if
          x.isOfKind ``Parser.Command.set_option || x.isOfKind ``Parser.Term.set_option ||
            x.isOfKind ``Parser.Tactic.set_option then
        if options.contains x[1].getId then [] else [s!"option {x[1].getId}"]
      else
        if x.isIdent && x.getId.components.contains `_unsafe_rec then [s!"name {x.getId}"] else []

/-- A command's findings: its kind off the list (`mutual` + `… in …` hold further commands). -/
partial def ofCommand (x : Syntax) : List (Syntax × String) :=
  if x.isOfKind ``Parser.Command.mutual then x[1].getArgs.toList.flatMap ofCommand
  else
    if x.isOfKind ``Parser.Command.in then ofCommand x[0] ++ ofCommand x[2]
    else
      if commands.contains x.getKind || x.isOfKind ``Parser.Command.set_option then []
      else [(x, s!"command {short x.getKind}")]

/-- One module text's findings, each with its line. -/
partial def problems (env : Environment) (name text : String) : IO (Array (Nat × String)) := do
  let input := Parser.mkInputContext text name
  let line (x : Syntax) : Nat := (input.fileMap.toPosition (x.getPos?.getD 0)).line
  let (_, s, log) ← Parser.parseHeader input
  let rec go (s : Parser.ModuleParserState) (log : MessageLog) (acc : Array (Nat × String)) :
    Array (Nat × String) :=
    let (x, s, log) := Parser.parseCommand input { env, options := {} } s log
    if Parser.isTerminalCommand x then
      let unread := log.toArray.filter (·.severity matches .error)
      acc ++ unread.map fun m => (m.pos.line, "unread: Lean's parser refuses the text")
    else
      Id.run do
        let mut acc := acc ++ (ofCommand x).toArray.map fun (y, m) => (line y, m)
        for y in x.topDown do
          acc := acc ++ (ofNode y).toArray.map (line y, ·)
        go s log acc
  return go s log #[]

/-- The modules outside the toolchain that the programs `roots` import, from the built environment.
-/
def shipped (roots : List Name) : IO (List Name) := do
  let mut found : NameSet := {}
  for root in roots do
    let env ← importModules #[{ module := root }] {}
    for m in env.header.moduleNames do
      unless FvdepIO.CompiledCode.ofToolchain m do
        found := found.insert m
  return found.toList

/-- Findings of the texts `files`, each under its label; how many. -/
unsafe def report (files : List (String × System.FilePath)) : IO Nat := do
  let env ← parserEnv
  let mut n := 0
  for (label, path) in files do
    for (line, what) in ← problems env label (← IO.FS.readFile path) do
      n := n + 1
      IO.eprintln s!"ledger: {label}: source: line {line}: {what}"
  return n

/-- `--source ROOT…`: every module the programs import; `--source-files FILE…`: these texts. -/
unsafe def main (roots : List Name) (texts : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let path ← getSrcSearchPath
  let mut files := texts.map fun t => (t, System.FilePath.mk t)
  let mut missing := 0
  for m in ← shipped roots do
    match ← path.findModuleWithExt "lean" m with
    | some f =>
      files := files ++ [(m.toString, f)]
    | none =>
      missing := missing + 1
      IO.eprintln s!"ledger: {m}: source: no source file on LEAN_SRC_PATH"
  let n ← report files
  IO.println s!"source: {files.length} modules, {n + missing} findings"
  return if n + missing == 0 then 0 else 1

end FvdepLedger.Source

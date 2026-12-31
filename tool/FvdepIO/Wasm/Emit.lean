import FvdepCore.Hash.Frame
import Lean

/-! Step T's program (contract `docs/contracts/U21-wasm.md` T1 to T3; residue `wasm-build`: tested):
C names in, the C of the modules of Init + Std that define them out. No toolchain ships that C →
each module is compiled anew from the toolchain's source, + the compiled form that comes with it
must equal the installed one. The driver embeds this text + runs it over the pinned toolchain alone;
`run` = its `main`. -/

namespace FvdepIO.Wasm.Emit

open Lean

/-- A declaration's C name. -/
def symbolOf (env : Environment) (n : Name) : String :=
  match getExportNameFor? env n with
  | some (.str .anonymous s) => s
  | _ => getSymbolStem env n

/-- A declaration with its code + its module's place. -/
structure Compiled where
  decl : IR.Decl
  place : Nat

/-- Every declaration of the loaded modules that has code: the others = C of the runtime. -/
def compiled (env : Environment) : Std.HashMap Name Compiled :=
  Id.run do
    let mut all := ∅
    for i in [0:env.header.modules.size] do
      for d in IR.declMapExt.getModuleIREntries env i do
        if d matches .fdecl .. then
          all := all.insert d.name ⟨d, i⟩
    return all

/-- The declaration behind each C name. -/
def symbols (env : Environment) (all : Std.HashMap Name Compiled) : Std.HashMap String Name :=
  all.fold (fun t n _ => t.insert (symbolOf env n) n) ∅

/-- The declarations that the code of `starts` reaches, `starts` included. One that only names a C
function (`@[extern "f"]`) leads to the one that is exported by that name (`@[export f]`), if any.
-/
def reached (env : Environment) (all : Std.HashMap Name Compiled)
    (bySymbol : Std.HashMap String Name) (starts : List Name) : List (Name × Compiled) :=
  Id.run do
    let mut todo := starts
    let mut seen : NameSet := {}
    let mut found := []
    repeat
      match todo with
      | [] =>
        break
      | n :: rest =>
        todo := rest
        if seen.contains n then
          continue
        seen := seen.insert n
        match all[n]? with
        | some c =>
          found := (n, c) :: found
          todo := (IR.collectUsedDecls env [c.decl]).toList ++ todo
        | none =>
          todo := ((getExternNameFor env `c n).bind (bySymbol[·]?)).toList ++ todo
    return found.reverse

/-- `<root>/A/B<ending>` for the module `A.B`. -/
def fileOf (root : System.FilePath) (m : Name) (ending : String) : System.FilePath :=
  root / ("/".intercalate (m.components.map toString) ++ ending)

/-- T2: what holds the code of a module's declarations, the ownership of every argument included. -/
def forms : List String := [".ir", ".ir.sig"]

/-- T1 + T2 for one module: its C, or why there is none. -/
def make (sysroot work : System.FilePath) (m : Name) : IO (Except String ByteArray) := do
  let root := sysroot / "src" / "lean"
  let source := fileOf root m ".lean"
  unless ← source.pathExists do
    return .error s!"absent {m}"
  let new := fileOf work m
  if let some dir := (new "").parent then
    IO.FS.createDirAll dir
  let out ←
    IO.Process.output
        { cmd := (sysroot / "bin" / "lean").toString
          args :=
            #["-R", root.toString, "-o", (new ".olean").toString, "-c", (new ".c").toString,
              source.toString]
          -- A panic of the C emitter leaves the compiled form equal + the exit code 0.
          env := #[("LEAN_ABORT_ON_PANIC", some "1")] }
  unless out.exitCode == 0 do
    return .error s!"differs {m}"
  for f in forms do
    let equal ←
      try
        pure
            ((← IO.FS.readBinFile (new f)) ==
              (← IO.FS.readBinFile (fileOf (sysroot / "lib" / "lean") m f)))
      catch _ =>
        pure false
    unless equal do
      return .error s!"differs {m}"
  let text ← IO.FS.readBinFile (new ".c")
  for f in [".olean", ".olean.private", ".olean.server", ".c"] ++ forms do
    if ← (new f).pathExists then
      IO.FS.removeFile (new f)
  return .ok text

/-- How many modules are compiled at once: the slowest one needs 1.9 GB. -/
def atOnce : Nat := 4

/-- `make` for each module, a few at once: the files in the modules' order, or the first of them
that failed (all are made even then: which one is told must not depend on the clock). -/
def makeAll (sysroot work : System.FilePath) (ms : List Name) :
    IO (Except String (List (String × ByteArray))) := do
  let left ← IO.mkRef ms
  let made ← IO.mkRef ({} : NameMap (Except String ByteArray))
  let worker : IO Unit := do
    repeat
      let some m ← left.modifyGet fun l => (l.head?, l.tail) | break
      let got ← make sysroot work m
      made.modify (·.insert m got)
  let tasks ← (List.range atOnce).mapM fun _ => IO.asTask (prio := .dedicated) worker
  for t in tasks do
    IO.ofExcept t.get
  let got ← made.get
  return ms.mapM fun m =>
      ((got.find? m).getD (.error s!"differs {m}")).map fun text =>
        (toString (fileOf "c" m ".c"), text)

/-- The answer to the names of `requests` (one a line), framed into `answer`: `found` = every C name
that the files must define (those asked for that have code, + those that their code reaches), `c/…`
= the files; or `stop` = the module that ended it. -/
def run (requests work answer : System.FilePath) : IO UInt32 := do
  let sysroot ← findSysroot
  initSearchPath sysroot
  let env ←
    importModules
        #[{ module := `Init, importAll := true, isMeta := true },
          { module := `Std, importAll := true, isMeta := true }]
        {}
  let all := compiled env
  let bySymbol := symbols env all
  let asked := (← IO.FS.readFile requests).splitOn "\n"
  let got := reached env all bySymbol (asked.filterMap (bySymbol[·]?))
  let places := (got.map (·.2.place)).toArray.qsort (· < ·) |>.toList.eraseDups
  let modules := places.map fun i => env.header.moduleNames[i]!
  let files ←
    match ← makeAll sysroot work modules with
    | .error why =>
      pure [("stop", why.toUTF8)]
    | .ok files =>
      let found := "\n".intercalate (got.map fun g => symbolOf env g.1)
      pure (("found", found.toUTF8) :: files)
  IO.FS.writeBinFile answer (FvdepCore.Hash.frame "fvdep/wasm-c/1" files)
  return 0

end FvdepIO.Wasm.Emit

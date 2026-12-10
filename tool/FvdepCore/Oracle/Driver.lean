import FvdepCore.Oracle.Sample

/-! The evaluation step's source (contract `docs/contracts/U5b-oracle.md` W0, W5, V3; residue
`oracle-driver`): the entry module + version imports, then `Protocol/Types.lean` + `Wire.lean`
after their import lines (`embedded`) — their text as fvdep was built (`include_str`; this module
imports Sample, which imports Wire, so an edit of any embedded file rebuilds it; `lake test` checks
the embedded text = the files' bytes: Q4) — then a `main` answering `requests.txt` line by line
into `/fvdep/work/out/replies.txt`. U10 C6's sample step: the same layout + `Sample.lean`
(`sampleEmbedded`), a `main` writing `Sample.emit` over one operation's model, samples +
witnesses (`sampleText`). -/

namespace FvdepCore.Oracle.Driver

/-- `FvdepCore/Protocol/Types.lean` as fvdep was built with it. -/
def typesText : String := include_str ".." / "Protocol" / "Types.lean"

/-- `FvdepCore/Oracle/Wire.lean` as fvdep was built with it. -/
def wireText : String := include_str "Wire.lean"

/-- The modules whose text the driver embeds, each with its full text (the program holds it after
its import lines; the ledger's `StepSource` reads the names; `lake test` compares each text with
its file). -/
def embedded : List (Lean.Name × String) :=
  [(`FvdepCore.Protocol.Types, typesText), (`FvdepCore.Oracle.Wire, wireText)]

/-- `t` after its leading `import` lines (W0: the driver states its own imports). -/
def afterImports (t : String) : String :=
  "\n".intercalate ((t.splitOn "\n").dropWhile fun l => l.startsWith "import ")

/-- A name's string components, in order. -/
def parts : Lean.Name → List String
  | .str p s => parts p ++ [s]
  | .num p _ => parts p
  | .anonymous => []

/-- A name as Lean source: each component `«»`-quoted (plain components hold no `»`), so a keyword
component stays an identifier. -/
def quoted (n : Lean.Name) : String := ".".intercalate ((parts n).map fun c => "«" ++ c ++ "»")

/-- W5: the program's one call (the ledger's `StepSource` reads it: the step's reach starts
here). -/
def call : Lean.Name := ``FvdepCore.Oracle.Wire.answer

/-- W5: `main` = each line of `requests.txt` (cwd `/fvdep/src`) answered by `call (@spec)` (`spec` =
the constant the step applies: an operation's spec, or U10 C4's profile operation model), one result
line each, into `/fvdep/work/out/replies.txt`. -/
def mainText (spec : Lean.Name) : String :=
  "def main : IO Unit := do\n" ++ "  let input ← IO.FS.readFile \"requests.txt\"\n" ++
    "  let out ← IO.FS.Handle.mk \"/fvdep/work/out/replies.txt\" .write\n" ++
    "  for line in (input.splitOn \"\\n\").dropLast do\n" ++
    "    out.putStr (" ++
    quoted call ++
    " (@" ++
    quoted spec ++
    ") line ++ \"\\n\")\n" ++
    "  out.flush\n"

/-- V3: the driver for entry module `M` + the constant `spec` it applies (an operation's spec;
U10 C4: a profile operation's model, `M` = the profile entry module). -/
def driverText (M spec : Lean.Name) : String :=
  "import " ++ quoted M ++ "\nimport Fvdep.Semver.Version.V1_0_0\n" ++
    String.join (embedded.map fun m => afterImports m.2 ++ "\n") ++
    mainText spec

/-! ## U10 C6: the sample step's source -/

/-- `FvdepCore/Oracle/Sample.lean` as fvdep was built with it (this module imports it: an edit
rebuilds this one). -/
def sampleModText : String := include_str "Sample.lean"

/-- U10 C6: the modules the sample driver embeds, each with its full text (V3's, then
`Sample.lean`; the ledger's `StepSource` reads the names; `lake test` compares each text with its
file). -/
def sampleEmbedded : List (Lean.Name × String) :=
  [(`FvdepCore.Protocol.Types, typesText), (`FvdepCore.Oracle.Wire, wireText),
    (`FvdepCore.Oracle.Sample, sampleModText)]

/-- U10 C6: the sample program's one call (the ledger's `StepSource` reads it: the step's reach
starts here). -/
def sampleCall : Lean.Name := ``FvdepCore.Oracle.Sample.emit

/-- U10 C6: `main` = `sampleCall (@model) (@samples) [(@w₁), …]` (the witnesses in record order)
written whole to `/fvdep/work/out/replies.txt`. -/
def sampleMain (model samples : Lean.Name) (witnesses : List Lean.Name) : String :=
  "def main : IO Unit := do\n" ++
    "  let out ← IO.FS.Handle.mk \"/fvdep/work/out/replies.txt\" .write\n" ++
    "  out.putStr (" ++
    quoted sampleCall ++
    " (@" ++
    quoted model ++
    ") (@" ++
    quoted samples ++
    ") [" ++
    ", ".intercalate (witnesses.map fun w => "(@" ++ quoted w ++ ")") ++
    "])\n" ++
    "  out.flush\n"

/-- U10 C6: the sample driver for profile entry module `M` + one operation's model, samples +
witnesses (V3's step layout: the entry module + W's version module imported). -/
def sampleText (M model samples : Lean.Name) (witnesses : List Lean.Name) : String :=
  "import " ++ quoted M ++ "\nimport Fvdep.Semver.Version.V1_0_0\n" ++
    String.join (sampleEmbedded.map fun m => afterImports m.2 ++ "\n") ++
    sampleMain model samples witnesses

end FvdepCore.Oracle.Driver

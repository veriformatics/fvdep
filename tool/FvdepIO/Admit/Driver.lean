import FvdepCore.Oracle.Driver
import FvdepIO.Observe

/-! U7 Part B B4a: the observation step's program (residue `observe-driver`) — `import Lean` alone
(no candidate module shapes its elaboration), then J's codec, `FvdepCore.Index.Alpha`,
`FvdepCore.Admit.Wire`, `FvdepIO.CompiledCode` + `FvdepIO.Observe` after their import lines
(`embedded`: their text as fvdep was built; the library `FvdepEmbed` `needs` the files, so an edit
of any rebuilds this module; `lake test` checks each text = its file's bytes), then a `main` =
`FvdepIO.Observe.run` under the request's digest. -/

namespace FvdepIO.Admit.Driver

open FvdepCore.Oracle.Driver (afterImports quoted)

def valueText : String := include_str ".." / ".." / "FvdepCore" / "Json" / "Value.lean"

def decodeText : String := include_str ".." / ".." / "FvdepCore" / "Json" / "Decode.lean"

def printText : String := include_str ".." / ".." / "FvdepCore" / "Json" / "Print.lean"

def alphaText : String := include_str ".." / ".." / "FvdepCore" / "Index" / "Alpha.lean"

def wireText : String := include_str ".." / ".." / "FvdepCore" / "Admit" / "Wire.lean"

def compiledCodeText : String := include_str ".." / "CompiledCode.lean"

def observeText : String := include_str ".." / "Observe.lean"

/-- The modules whose text the program embeds, in dependency order (the ledger's `StepSource` reads
the names; `lake test` compares each text with its file). -/
def embedded : List (Lean.Name × String) :=
  [(`FvdepCore.Json.Value, valueText), (`FvdepCore.Json.Decode, decodeText),
    (`FvdepCore.Json.Print, printText), (`FvdepCore.Index.Alpha, alphaText),
    (`FvdepCore.Admit.Wire, wireText), (`FvdepIO.CompiledCode, compiledCodeText),
    (`FvdepIO.Observe, observeText)]

/-- The program's one call (the ledger's `StepSource` reads it: the step's reach starts here). -/
def call : Lean.Name := ``FvdepIO.Observe.run

/-- The program for request digest `d` (hex), answers written to `out`. -/
def driverText (d out : String) : String :=
  "import Lean\n" ++ String.join (embedded.map fun m => afterImports m.2 ++ "\n") ++
    "def main : IO UInt32 := " ++
    quoted call ++
    " " ++
    d.quote ++
    " " ++
    out.quote ++
    "\n"

end FvdepIO.Admit.Driver

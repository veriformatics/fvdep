import FvdepCore.Oracle.Driver

/-! Step T's program as the sandbox runs it (contract `docs/contracts/U21-wasm.md` T1; residue
`wasm-build`): `import Lean` alone, then the frame + `FvdepIO.Wasm.Emit` after their import lines
(`embedded`: their text as fvdep was built; the library `FvdepEmbed` `needs` the files, so an edit
of either rebuilds this module; `lake test` checks each text = its file's bytes), then a `main` =
its one call. -/

namespace FvdepCore.Wasm.Driver

open FvdepCore.Oracle.Driver (afterImports quoted)

def frameText : String := include_str ".." / "Hash" / "Frame.lean"

def emitText : String := include_str ".." / ".." / "FvdepIO" / "Wasm" / "Emit.lean"

/-- The modules whose text the program embeds, in dependency order (the ledger's `StepSource` reads
the names). -/
def embedded : List (Lean.Name × String) :=
  [(`FvdepCore.Hash.Frame, frameText), (`FvdepIO.Wasm.Emit, emitText)]

/-- The program's one call (the ledger's `StepSource` reads it: the step's reach starts here). -/
def call : Lean.Name := `FvdepIO.Wasm.Emit.run

/-- The program: the request beside it, the modules made in `/fvdep/work/made`, the answer in the
frame's directory. -/
def driverText : String :=
  "import Lean\n" ++ String.join (embedded.map fun m => afterImports m.2 ++ "\n") ++
    "def main : IO UInt32 := " ++
    quoted call ++
    " \"requests.txt\" \"/fvdep/work/made\" \"/fvdep/work/out/replies.txt\"\n"

/-- T4: the step's deadline in seconds. -/
def deadline : Nat := 600

end FvdepCore.Wasm.Driver

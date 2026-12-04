import FvdepCore.CLib
import FvdepCore.Oracle.Resolve

/-! `fvdep-dev clib` (contract `docs/contracts/U9-clib.md` N): `qualify --impl <constant>
<c file>…` = Q's reader alone over phase-1 C files, each file's module = its path below the working
directory (`A/B.c` = `A.B`, the phase-1 IR layout): stdout = the bound symbol, its form + the
initializer (exit 0), or Q5's line (exit 2). -/

namespace FvdepDev.CLib

open FvdepCore.CLib

/-- The module a phase-1 C file holds: its path relative to the working directory, `.c` dropped,
each `/` a name separator (the phase-1 IR layout); none for another path. -/
def moduleOf (p : String) : Option Lean.Name :=
  if p.endsWith ".c" then
    let comps := (String.ofList p.toList.dropLast.dropLast).splitOn "/"
    if comps.any fun c => c.isEmpty || c == "." || c == ".." then none
    else some (comps.foldl Lean.Name.str .anonymous)
  else none

def formWord : Form → String
  | .direct => "direct"
  | .boxed => "boxed"

def usage : String := "Usage: fvdep-dev clib qualify --impl <constant> <c file>...\n"

def qualifyFiles (impl : String) (paths : List String) : IO UInt32 := do
  let mut fs : Array (Lean.Name × ByteArray) := #[]
  for p in paths do
    let b ← IO.FS.readBinFile p
    match moduleOf p with
    | some m =>
      fs := fs.push (m, b)
    | none =>
      IO.eprintln s!"fvdep-dev: {p} is no module path (<A>/<B>.c below the working directory)"
      return 2
  match qualify (FvdepCore.Oracle.nameOf impl) fs.toList with
  | .ok b =>
    IO.println s!"{b.symbol} {formWord b.form} {b.init}"
    return 0
  | .error w =>
    IO.println s!"the compiled implementation {impl} has no form fvdep can bind: {w}"
    return 2

def run : List String → IO UInt32
  | "qualify" :: "--impl" :: impl :: p :: ps => qualifyFiles impl (p :: ps)
  | _ => do
    IO.eprint usage
    return 2

end FvdepDev.CLib

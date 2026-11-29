import FvdepCore.Cli
import FvdepIO.Run

/-! U7 Part B G's B5 oracle seam: `fvdep-dev admit <dir> --candidate` — the shipped plan's global
stage (B10 → B5) through the shipped interpreter, then the candidate index B5 built (canonical J),
never an entry's proofs; a global stop = `fvdep admit`'s own lines + exit code. -/

namespace FvdepDev.Admit

open FvdepCore

def usage : String := "usage: fvdep-dev admit <dir> --candidate\n"

/-- The global stage, then its candidate index on stdout (exit 0), else its stop's writes. -/
def candidatePlan (dir : String) : Plan UInt32 :=
  (Admit.Plan.global Cli.sha {} dir none).bind fun
    | .error g => Admit.Plan.gstop g
    | .ok c =>
      match (FvdepCore.Index.encodeIndex c.index).toOption.bind String.fromUTF8? with
      | some s => .step (.out (if s.endsWith "\n" then s else s ++ "\n")) fun _ => .pure 0
      | none => .step (.err "fvdep-dev: the candidate index does not encode\n") fun _ => .pure 2

def run : List String → IO UInt32
  | [dir, "--candidate"] => FvdepIO.executeWith none (candidatePlan dir)
  | _ => do
    IO.eprint usage
    return 2

end FvdepDev.Admit

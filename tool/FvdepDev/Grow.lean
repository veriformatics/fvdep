import FvdepIO.Grow

/-! `fvdep-dev grow --now <t>[,<t>…] <args>…` (contract `docs/contracts/U13-growth.md` B6 + T2): the
shipped `fvdep-grow` plan + interpreter, each clock read answered by the next listed time (POSIX
seconds), the last repeating. Never shipped. -/

namespace FvdepDev.Grow

def usage : String := "usage: fvdep-dev grow --now <t>[,<t>...] <fvdep-grow arguments>...\n"

/-- The listed times: nonempty, each a canonical decimal. -/
def times (s : String) : Option (List Nat) :=
  let parts := s.splitOn ","
  let ns := parts.filterMap fun p => FvdepCore.Ids.parseNat p.toList
  if ns.length == parts.length && !ns.isEmpty then some ns else none

def run : List String → IO UInt32
  | "--now" :: ts :: rest =>
    match times ts with
    | some ns => FvdepIO.Grow.executeWith (some ns) (FvdepCore.Grow.Cli.plan rest)
    | none => do
      IO.eprint usage
      return 2
  | _ => do
    IO.eprint usage
    return 2

end FvdepDev.Grow

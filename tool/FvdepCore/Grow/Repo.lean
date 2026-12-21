import FvdepCore.Library

/-! G1's growth repository (contract `docs/contracts/U13-growth.md` G1, G2): its path, a growth
git call's argv (hooks off, the repository named: no discovery walks up from an absent or broken
one, then the subcommand), environment (U5b L3's list for a local repository +
`GIT_NO_REPLACE_OBJECTS=1`) + time, how a run ended, its failure texts — shared by G2's + G4's
reads (`Base`) and the commit step's refs phase (`commitOn`: `Run` imports this module, `Base`
imports `Run`). -/

namespace FvdepCore.Grow.Base

open FvdepCore FvdepCore.Library

/-- G1: the growth repository. -/
def repo (root : String) : String := root ++ "/repo.git"

/-- G1: a growth git call's argv — hooks off, the repository named, then `sub`. -/
def args (root : String) (sub : List String) : List String :=
  ["-c", "core.hooksPath=/dev/null", "--git-dir=" ++ repo root] ++ sub

/-- G1: a growth git call's environment — U5b L3's list for a local repository (the caller's
`PATH`, `LC_ALL=C`, no system or global config, no prompt or askpass, `HOME` = the repository) +
`GIT_NO_REPLACE_OBJECTS=1` (U13-G: a pushed replace ref would otherwise substitute a commit). -/
def env (repo : String) (path : Option String) : List String :=
  gitEnv repo repo path none none ++ ["GIT_NO_REPLACE_OBJECTS=1"]

/-- G1: a git read's time (seconds). -/
def secs : Nat := 60

/-- A git run that ended by itself within its bounds: its exit, stdout + stderr; else why it did
not (it could not start, its deadline, its output bound, a signal). -/
def ended : Grow.GitObs → Except String (Nat × ByteArray × ByteArray)
  | .unstarted why => .error why
  | .ran exit timedOut out over err =>
    if timedOut then .error "git passed its deadline"
    else
      if over then .error "git printed more than its output bound"
      else
        match exit with
        | some n => .ok (n, out, err)
        | none => .error "git died by a signal"

/-- A failed exit's reason: its first nonblank stderr line, else its code. -/
def exitText (n : Nat) (err : ByteArray) : String := (firstLine "" err).getD s!"git exited with {n}"

def readText (root why : String) : String :=
  s!"io: the growth repository {repo root} could not be read: {why}"

def writeText (root why : String) : String :=
  s!"io: the growth repository {repo root} could not be written: {why}"

end FvdepCore.Grow.Base

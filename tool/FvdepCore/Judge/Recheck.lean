import FvdepCore.Judge.Profile

/-! U7 K through the shared package `fvaRecheck` (contract `docs/contracts/U7-judge.md` K1, K3,
K4): one request — the three kernels as the package describes a kernel, their pins, arguments,
config, limits + rules, the policy (all three accept, no decline), the staged export with its
digest, no canary — + how each of its attempts answers U2. Pure; the package's runner = residue
`recheck-runner`. -/

namespace FvdepCore.Judge

open FvdepCore.Evidence FvdepCore.Sandbox

/-- The package's name of a kernel (its policy `Policy.fvdep` requires these three). -/
def kernelId : Kernel → String
  | .lean => "leanchecker"
  | .conLeche => "con-leche"
  | .nanoda => "nanoda"

/-- A kernel's implementation family. -/
def lineageOf : Kernel → String
  | .lean => "lean"
  | .conLeche => "con-leche"
  | .nanoda => "nanoda"

/-- The first place `pat` occurs in a text: what stands before it + after it. -/
def splitAt? (pat : List Char) : List Char → Option (List Char × List Char)
  | [] => if pat.isEmpty then some ([], []) else none
  | c :: cs =>
    if pat.isPrefixOf (c :: cs) then some ([], (c :: cs).drop pat.length)
    else (splitAt? pat cs).map fun x => (c :: x.1, x.2)

/-- A config's text as the package's template: the export's path named, the rest verbatim. -/
def pieceTemplate (text : String) : List FvaRecheck.Piece :=
  match splitAt? e2Path.toList text.toList with
  | some (a, b) => [.lit (String.ofList a), .exportPath, .lit (String.ofList b)]
  | none => [.lit text]

/-- K1: a kernel's arguments, the staged files named. -/
def piecesOf (threads : Nat) : Kernel → List (List FvaRecheck.Piece)
  | .lean => [[.lit "--from-export"], [.exportPath]]
  | .conLeche => [[.lit "--verified"], [.lit ("--jobs=" ++ num threads)], [.exportPath]]
  | .nanoda => [[.configPath]]

/-- K3: NanoDa's config as a template; the others have none. -/
def configOf (p : VProfile) : Kernel → Option (List FvaRecheck.Piece)
  | .nanoda =>
    some
      (pieceTemplate
        (FvdepCore.Index.Command.textOfBytes (nanodaConfig p.allowlist p.nanoda.threads)))
  | _ => none

/-- A step's limits as the package names them. It has no word for U5's work, frame + file caps (K5's
key holds the whole `Limits`); U5 sets no address-space limit + bounds what is kept, not a
stream. -/
def packageLimits (p : VProfile) (k : Kernel) : FvaRecheck.Limits :=
  { deadlineMs := (p.kernel k).deadline * 1000
    graceMs := none
    asBytes := FvaRecheck.maxBytes
    stack := .default
    outputBytes := FvaRecheck.maxBytes
    keepBytes := p.step.diagnosticBytes
    tmpBytes := p.step.tmpBytes }

/-- A kernel's executable + its SHA-256: the toolchain's binary under K4's pin, or D3's stub (its
host path + its own digest). -/
def exeOf (p : VProfile) (stub : Option (String × String)) (k : Kernel) : FvaRecheck.Loc × String :=
  match stub with
  | some (path, sha) => (.absolute path, sha)
  | none => (.sysroot ("bin/" ++ kernelBin k), (p.kernel k).sha256)

/-- A kernel as the package describes it. -/
def packageKernel (p : VProfile) (stub : Option (String × String)) (k : Kernel) :
    FvaRecheck.Kernel :=
  let exe := exeOf p stub k
  { id := kernelId k
    lineage := lineageOf k
    exe := exe.1
    pins := [exe]
    argv := piecesOf (p.kernel k).threads k
    config := configOf p k
    env := [("LEAN_ABORT_ON_PANIC", "1")]
    capture := .split
    proof := packageLimits p k
    canary := packageLimits p k
    rules := rulesOf k }

/-- K1: one kernel phase as a request — the export at `e2` (its digest the frozen export's), each
kernel alone in U2's order; `work` = the caller's private directory. -/
def request (p : VProfile) (sys work e2 digest : String) (stubs : List (Kernel × String × String)) :
    FvaRecheck.Request :=
  { sysroot := sys
    profile :=
      { kernels := kernels.map fun k => packageKernel p (stubs.lookup k) k
        proofJobs := 1
        canaryJobs := 1 }
    selected := kernels.map kernelId
    exportFile := some ⟨e2, digest⟩
    policy := .fvdep
    canaries := none
    mode := .full
    work }

/-- The infrastructure a request ended in before any attempt: a pin = K4's `tool_missing`, the
staging = `io`. -/
def causeOf (c : FvaRecheck.Cause) : Infra × String :=
  match c.kind with
  | .pin => (.toolMissing, c.msg)
  | _ => (.io, "the export could not be staged: " ++ c.msg)

end FvdepCore.Judge

import FvdepCore.Judge.Plan
import FvdepCore.Judge.Reuse
import FvdepIO.Sandbox
import FvdepIO.Sha256

/-! U7 K1 + K4 (contract `docs/contracts/U7-judge.md`): the kernel phase's IO — K4's pins (T1's
fingerprint + the three kernel binaries' SHA-256 against the profile), e2 + NanoDa's config staged
into a fresh source directory (e2's digest checked on staging), then each kernel alone through U5's
runner in U2's order, every one run whatever another reported; K2 judges each observation
(residues `kernels`, `sandbox-spawn`, `toolchain-install`). -/

namespace FvdepIO.Judge

open FvdepCore.Evidence FvdepCore.Judge

/-- K2's view of U5's frame: the child's status, the data files it carried, a full tmpfs. -/
def kframeOf : FvdepIO.Sandbox.Received → KFrame
  | .ok out => .ok out.status.child out.files.length (out.status.workFull || out.status.tmpFull)
  | .overflow => .overflow
  | .invalid => .invalid

/-- The step's largest resident set (KiB), 0 without a frame (Q1's measure, never judged). -/
def peakOf : FvdepIO.Sandbox.Received → Nat
  | .ok out => out.status.peakKiB
  | _ => 0

/-- K2's input from one observation: both streams as kept, `whole` = no byte dropped. -/
def kernelRunOf (deadline : Nat) (o : FvdepIO.Sandbox.Observation) : KernelRun :=
  { outcome := o.outcome
    frame := kframeOf o.frame
    stdout := o.stdout.kept
    stderr := o.stderr.kept
    whole := o.stdout.dropped == 0 && o.stderr.dropped == 0
    deadline }

/-- K4: kernel `k`'s binary under the toolchain at `sys` — its SHA-256 hex, or why it is missing;
`none` = D3's stub (its own pin skipped). -/
def digest1 (sys : System.FilePath) (stubs : List Kernel) (k : Kernel) :
    IO (Option (Except String String)) := do
  if stubs.contains k then
    return none
  let path := sys / "bin" / kernelBin k
  unless ← path.pathExists do
    return some (.error s!"the kernel binary {path} is missing")
  return some (.ok (FvdepCore.Hash.hex (← FvdepIO.Hash.sha256File path)))

/-- K4 in its order while acquired: T1's fingerprint, then each kernel binary hashed + compared in
turn (`pinCheck`'s texts); `none` = the pins hold. -/
def pins (sys : System.FilePath) (fingerprint : String) (p : VProfile) (stubs : List Kernel) :
    IO (Option String) := do
  if let some why := pinCheck p fingerprint fun _ => none then
    return some why
  for k in kernels do
    if let some h← digest1 sys stubs k then
      match h with
      | .error e =>
        return some e
      | .ok d =>
        if let some why := pinCheck p fingerprint fun j => if j == k then some d else none then
          return some why
  return none

/-- K1: a fresh source directory `dir` = e2's bytes (the copy re-read + hashed = `digest`, the
frozen export's), NanoDa's config (both 0644) + D3's stubs (0755). -/
def stage (dir e2 : System.FilePath) (digest : String) (p : VProfile)
    (stubs : List (Kernel × System.FilePath)) : IO (Except String Unit) := do
  if ← dir.pathExists then
    IO.FS.removeDirAll dir
  IO.FS.createDirAll dir
  let target := dir / "e2.ndjson"
  IO.FS.writeBinFile target (← IO.FS.readBinFile e2)
  let got := FvdepCore.Hash.hex (← FvdepIO.Hash.sha256File target)
  if got != digest then
    return .error s!"the staged e2 has SHA-256 {got}; the frozen export's is {digest}"
  IO.FS.writeBinFile (dir / "nanoda.json") (nanodaConfig p.allowlist p.nanoda.threads)
  for f in [target, dir / "nanoda.json"] do
    IO.setAccessRights f
        { user := { read := true, write := true }
          group := { read := true }
          other := { read := true } }
  for (k, path) in stubs do
    let t := dir / ("stub-" ++ kernelBin k)
    IO.FS.writeBinFile t (← IO.FS.readBinFile path)
    IO.setAccessRights t
        { user := { read := true, write := true, execution := true }
          group := { read := true, execution := true }
          other := { read := true, execution := true } }
  return .ok ()

/-- U5's runner as K1 calls it: a step's spec + limits → its observation (a test injects
another). -/
abbrev StepRunner :=
  FvdepCore.Sandbox.Spec → FvdepCore.Sandbox.Limits → IO (Except String FvdepIO.Sandbox.Observation)

/-- One kernel's step as K1 ran it: K2's result, J4's line, its wall-clock in ms + its largest
resident set in KiB (Q1's measures; 0 = no process ran, or no frame came back). -/
structure KernelOut where
  kernel : Kernel
  result : KResult
  line : String
  ms : Nat
  peakKiB : Nat

/-- K1: kernel `k`'s one step — its binary the toolchain's, or D3's stub staged in `src` — judged
by K2, with J4's line (the kernel's own message); an exception = that kernel's infrastructure. -/
def runKernel (step : StepRunner) (sys stepDir src : System.FilePath) (p : VProfile)
    (stubs : List Kernel) (k : Kernel) : IO KernelOut := do
  let t0 ← IO.monoMsNow
  let bin := if stubs.contains k then stubPath k else kernelPath k
  let spec :=
    kernelSpec sys.toString stepDir.toString src.toString p.step (p.kernel k).threads k bin
  let r ←
    tryCatch
        (do
          match ← step spec (p.limits k) with
          | .ok o =>
            let kr := kernelRunOf (p.kernel k).deadline o
            pure (kernelStatus k kr, kernelLine kr, peakOf o.frame)
          | .error e =>
            pure (.infra .sandboxSetup e, e, 0))
        fun ex => pure (.infra .io s!"the kernel step failed: {ex}", s!"{ex}", 0)
  return ⟨k, r.1, r.2.1, (← IO.monoMsNow) - t0, r.2.2⟩

/-- K1: each kernel alone in U2's order — every one run whatever another reported. -/
def kernelPhaseWith (step : StepRunner) (sys stepDir src : System.FilePath) (p : VProfile)
    (stubs : List Kernel) : IO (List KernelOut) :=
  kernels.mapM (runKernel step sys stepDir src p stubs)

/-- K5's key for kernel `k` on the staged e2 `digest`: T1's fingerprint, the kernel's pinned
binary digest, its step with the call's own host directories as fixed placeholders (the bytes
staged there are keyed by their digests: e2's + the config's), its limits, the kernel. -/
def reuseKey (sys : System.FilePath) (fingerprint : String) (p : VProfile) (digest : String)
    (k : Kernel) : FvdepCore.Judge.ReuseKey :=
  { invocation :=
      { fingerprint
        pin := (p.kernel k).sha256
        spec := kernelSpec sys.toString "" "" p.step (p.kernel k).threads k (kernelPath k)
        limits := p.limits k
        config := FvdepIO.Hash.sha256Hex (nanodaConfig p.allowlist p.nanoda.threads) }
    kernel := k
    e2 := digest }

/-- K1 + K5: each kernel in U2's order; an answer the command's memo holds for its key answers it
with no process, a miss runs its step + is recorded (a completed status alone: `Memo.record`). -/
def kernelPhaseMemo (step : StepRunner) (sys stepDir src : System.FilePath) (fingerprint : String)
    (p : VProfile) (digest : String) (memo : FvdepCore.Judge.Memo) :
    IO (List KernelOut × FvdepCore.Judge.Memo) := do
  let mut out := []
  let mut m := memo
  for k in kernels do
    let key := reuseKey sys fingerprint p digest k
    match m.lookup key with
    | some (r, line) =>
      out := out ++ [⟨k, r, line, 0, 0⟩]
    | none =>
      let o ← runKernel step sys stepDir src p [] k
      m := m.record key (o.result, o.line)
      out := out ++ [o]
  return (out, m)

/-- The kernel phase: K4's pins, the staged source directory `src`, then the three steps;
infrastructure before any step = `.error (code, detail)`. -/
def runWith (step : StepRunner) (sys stepDir src : System.FilePath) (fingerprint : String)
    (p : VProfile) (e2 : System.FilePath) (digest : String)
    (stubs : List (Kernel × System.FilePath)) : IO (Except (Infra × String) (List KernelOut)) := do
  let stubKs := stubs.map (·.1)
  if let some why← pins sys fingerprint p stubKs then
    return .error (.toolMissing, why)
  match ← stage src e2 digest p stubs with
  | .error e =>
    return .error (.io, e)
  | .ok () =>
    return .ok (← kernelPhaseWith step sys stepDir src p stubKs)

/-- K5's kernel phase for one command: K4's pins + K1's staging on every call (a hit never skips
them), then `kernelPhaseMemo` over the command's memo. -/
def runMemoWith (step : StepRunner) (sys stepDir src : System.FilePath) (fingerprint : String)
    (p : VProfile) (e2 : System.FilePath) (digest : String) (memo : FvdepCore.Judge.Memo) :
    IO (Except (Infra × String) (List KernelOut × FvdepCore.Judge.Memo)) := do
  if let some why← pins sys fingerprint p [] then
    return .error (.toolMissing, why)
  match ← stage src e2 digest p [] with
  | .error e =>
    return .error (.io, e)
  | .ok () =>
    return .ok (← kernelPhaseMemo step sys stepDir src fingerprint p digest memo)

/-- The kernel phase through U5's runner. -/
def run (bwrap : String) (sys stepDir src : System.FilePath) (fingerprint : String) (p : VProfile)
    (e2 : System.FilePath) (digest : String) (stubs : List (Kernel × System.FilePath)) :
    IO (Except (Infra × String) (List KernelOut)) :=
  runWith (fun spec lim => FvdepIO.Sandbox.run bwrap spec lim) sys stepDir src fingerprint p e2
    digest stubs

/-- K5's kernel phase through U5's runner. -/
def runMemo (bwrap : String) (sys stepDir src : System.FilePath) (fingerprint : String)
    (p : VProfile) (e2 : System.FilePath) (digest : String) (memo : FvdepCore.Judge.Memo) :
    IO (Except (Infra × String) (List KernelOut × FvdepCore.Judge.Memo)) :=
  runMemoWith (fun spec lim => FvdepIO.Sandbox.run bwrap spec lim) sys stepDir src fingerprint p e2
    digest memo

/-- At most `cap` bytes of the file at `path` through one handle: a `cap + 1`-th byte ends the
read as over the cap (the file is never read whole first); a read failure = its error text. -/
def readCapped (path : System.FilePath) (cap : Nat) : IO (Except String ByteArray) :=
  tryCatch
    (IO.FS.withFile path .read fun h => do
      let mut acc := ByteArray.empty
      repeat
        let chunk ← h.read 1048576
        if chunk.isEmpty then
          break
        acc := acc ++ chunk
        if cap < acc.size then
          return .error s!"{path.fileName.getD ""} passes the export cap of {cap} bytes"
      return .ok acc)
    fun e => pure (.error s!"{e}")

/-- J1 + X8: an export's bytes, read once (at most `cap` bytes: T's export cap) + checked against
the digest its phase recorded. -/
def readExport (path : System.FilePath) (digest : String)
    (cap : Nat := ({} : FvdepCore.Sandbox.Limits).exportCap) : IO Read := do
  match ← readCapped path cap with
  | .error why =>
    return .error why
  | .ok b =>
    let h := FvdepIO.Hash.sha256Hex b
    if h != digest then
      return .error s!"{path.fileName.getD ""} has SHA-256 {h}; its phase recorded {digest}"
    return .ok b

/-- J's result: the observations (U2 E2), J4's causes in U2's reason order, W's units S + G took,
the kernels' steps (empty unless K ran). -/
structure JudgeOut where
  obs : List Obs
  details : List String
  used : Nat
  kernels : List KernelOut

/-- J: the judge over one request's frozen exports (`e1`, `e2` + the digests their phases
recorded): the stages, then — reached — the kernel phase on e2; J4's causes = S's or G's cause, A's
failing names, then each non-accepting kernel's own line, each cut to 1,024 bytes (T's
`cutDetail`; the kernel lines are cut in bytes already). -/
def judge (bwrap : String) (sys step src : System.FilePath) (fingerprint : String) (p : VProfile)
    (r : Request) (e1 e2 : System.FilePath) (d1 d2 : String)
    (stubs : List (Kernel × System.FilePath) := [])
    (cap : Nat := ({} : FvdepCore.Sandbox.Limits).exportCap) : IO JudgeOut := do
  let b1 ← readExport e1 d1 cap
  let b2 ← readExport e2 d2 cap
  let pre := stages p Lean.githash Lean.versionString r d1 d2 b1 b2
  let causes := pre.details.map FvdepCore.Profile.cutDetail
  if !pre.kernels then
    return ⟨pre.obs, causes, pre.used, []⟩
  match ← run bwrap sys step src fingerprint p e2 d2 stubs with
  | .error (c, d) =>
    return ⟨pre.obs ++ [.infra c d], causes, pre.used, []⟩
  | .ok ks =>
    let lines :=
      ks.filterMap fun x =>
        match x.result with
        | .status .accept | .infra .. => none
        | _ => some x.line
    return ⟨judgeObs pre d2 (ks.map fun x => (x.kernel, x.result)), causes ++ lines, pre.used, ks⟩

end FvdepIO.Judge

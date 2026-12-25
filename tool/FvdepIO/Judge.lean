import Fvdep.Version
import FvdepCore.Judge.Plan
import FvdepCore.Judge.Recheck
import FvdepCore.Judge.Reuse
import FvdepIO.RunDir
import FvdepIO.Sandbox
import FvdepIO.Sha256
import FvdepIO.Sys

/-! U7 K1, K4 + K5 (contract `docs/contracts/U7-judge.md`): the kernel phase's IO — K4's pins (T1's
fingerprint + the three kernel binaries' SHA-256 against the profile), then one request to the
shared package `fvaRecheck` (it validates, compares the pins, stages + hashes the export, renders
NanoDa's config, launches each kernel alone, classifies), its launch = the command's memo over
U5's runner (residues `kernels`, `recheck-runner`, `sandbox-spawn`, `toolchain-install`). -/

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
turn (`pinCheck`'s texts) → the digests read, by path; an error = the first pin that fails. -/
def pins (sys : System.FilePath) (fingerprint : String) (p : VProfile) (stubs : List Kernel) :
    IO (Except String (List (String × String))) := do
  if let some why := pinCheck p fingerprint fun _ => none then
    return .error why
  let mut read := []
  for k in kernels do
    if let some h← digest1 sys stubs k then
      match h with
      | .error e =>
        return .error e
      | .ok d =>
        if let some why := pinCheck p fingerprint fun j => if j == k then some d else none then
          return .error why
        read := read ++ [((sys / "bin" / kernelBin k).toString, d)]
  return .ok read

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

/-- K5b: where admission keeps accepted answers across commands (one file per key) + whether this
command has said that it uses one. -/
structure Store where
  dir : System.FilePath
  told : IO.Ref Bool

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

/-- A key's file: named by the key's digest, its content the key in full (`keptRead`). -/
def keptName (k : FvdepCore.Judge.ReuseKey) : String := FvdepIO.Hash.sha256Hex k.bytes

/-- The accept kept for `k`; an absent, unreadable or other file = none. -/
def Store.read (s : Store) (k : FvdepCore.Judge.ReuseKey) : IO (Option FvaRecheck.Observation) := do
  match ← readCapped (s.dir / keptName k) 1048576 with
  | .ok b =>
    return keptRead k b
  | .error _ =>
    return none

/-- One stderr line, once a command, when an answer comes from the store (among its progress: before
every result). -/
def Store.tell (s : Store) : IO Unit := do
  unless ← s.told.get do
    s.told.set true
    let dir := FvdepCore.Doc.escapeControls s.dir.toString
    RunDir.warn s!"kernel verdicts of earlier fvdep commands on this machine are in use ({dir})"

/-- `k`'s answer kept when it is an accept, through U3's atomic replacement (F2); a failed write
keeps nothing (the next command runs the kernel again). -/
def Store.write (s : Store) (k : FvdepCore.Judge.ReuseKey) (o : FvaRecheck.Observation) : IO Unit :=
  do
  let some b := keptWrite k o | return
  tryCatch
      (do
        IO.FS.createDirAll s.dir
        let (some dir, some name) :=
          (FvdepIO.Sys.Path.ofString? s.dir.toString,
            FvdepIO.Sys.Name.ofString? (keptName k)) | return
        discard (FvdepIO.Sys.replace dir name b))
      fun _ => pure ()

/-- One kernel phase's fixed parts: U5's runner, the package's names for what runs a step (its
identity's launcher: bwrap + the step helper), the toolchain + the helper's directory, T1's
fingerprint, the profile, the frozen export's digest, D3's stubs (kernel, host path, SHA-256),
K5b's store when the command has one. -/
structure Phase where
  step : StepRunner
  tools : FvaRecheck.Tools
  sys : System.FilePath
  stepDir : System.FilePath
  fingerprint : String
  profile : VProfile
  digest : String
  stubs : List (Kernel × String × String)
  store : Option Store := none

/-- K5's key for kernel `k` on the staged e2: the profile's id, T1's fingerprint, the kernel's
pinned binary digest, its step with the call's own host directories as fixed placeholders (the bytes
staged there are keyed by their digests: e2's + the config's), its limits, the package's identity of
the invocation, the kernel. -/
def Phase.reuseKey (r : Phase) (k : Kernel) (identity : String) : FvdepCore.Judge.ReuseKey :=
  let p := r.profile
  { invocation :=
      { profile := p.id
        fingerprint := r.fingerprint
        pin := (p.kernel k).sha256
        spec := kernelSpec r.sys.toString "" "" p.step (p.kernel k).threads k (kernelPath k)
        limits := p.limits k
        config := FvdepIO.Hash.sha256Hex (nanodaConfig p.allowlist p.nanoda.threads)
        identity }
    kernel := k
    e2 := r.digest }

/-- K1: kernel `k`'s one step over the package's stage `src` — its binary the toolchain's, or D3's
stub copied there — as the package's observation; an exception = that kernel's
infrastructure. -/
def Phase.run (r : Phase) (src : System.FilePath) (k : Kernel) : IO FvaRecheck.Observation := do
  let p := r.profile
  let t0 ← IO.monoMsNow
  let failed (e : FvaRecheck.End) : FvaRecheck.Observation :=
    { «end» := e, out := .none, err := .none, wallMs := 0 }
  let o ←
    tryCatch
        (do
          let bin ←
            match r.stubs.lookup k with
            | none =>
              pure (kernelPath k)
            | some (path, _) =>
              let t := src / ("stub-" ++ kernelBin k)
              IO.FS.writeBinFile t (← IO.FS.readBinFile path)
              IO.setAccessRights t
                  { user := { read := true, write := true, execution := true }
                    group := { read := true, execution := true }
                    other := { read := true, execution := true } }
              pure (stubPath k)
          let spec :=
            kernelSpec r.sys.toString r.stepDir.toString src.toString p.step (p.kernel k).threads k
              bin
          match ← r.step spec (p.limits k) with
          | .ok o =>
            pure (observationOf k (kernelRunOf (p.kernel k).deadline o) 0 (peakOf o.frame))
          | .error e =>
            pure (failed (.setup e)))
        fun ex => pure (failed (.protocol s!"the kernel step failed: {ex}"))
  return { o with wallMs := (← IO.monoMsNow) - t0 }

/-- K5 at the package's launch, past its pin check + the staged copy's digest: an answer the
command's memo holds for the key, else one K5b's store keeps for it, hands back its observation with
no process (its measures 0); a miss runs the step + is recorded (a completed status alone:
`Memo.record`; in the store an accept alone: `keptWrite`; a stub's in neither). -/
def Phase.launch (r : Phase) (memo : IO.Ref FvdepCore.Judge.Memo) (inv : FvaRecheck.Invocation) :
    IO (Except String FvaRecheck.Observation) := do
  let unknown := s!"{inv.kernel.id} is not a kernel of the verification profile"
  let some k := kernels.find? (kernelId · == inv.kernel.id) | return .error unknown
  let some src := inv.input.parent | return .error s!"{inv.input} has no directory"
  if (r.stubs.lookup k).isSome then
    return .ok (← r.run src k)
  let key := r.reuseKey k inv.identity
  match (← memo.get).lookup key with
  | some (_, o) =>
    return .ok
        { o with
          wallMs := 0, statusRecords := .empty }
  | none =>
    if let some s := r.store then
      if let some o← s.read key then
        s.tell
        memo.modify (·.record key (key.judge o, o))
        return .ok o
    let o ← r.run src k
    memo.modify (·.record key (kernelStatus k (r.profile.kernel k).deadline o, o))
    if let some s := r.store then
      s.write key o
    return .ok o

/-- The package's effects: a digest K4 has just read is not read again, every other file is hashed
here; the copies = the package's own; no canary cache; its launch = K5's memo over K1's step. -/
def Phase.effects (r : Phase) (read : List (String × String)) (memo : IO.Ref FvdepCore.Judge.Memo) :
    FvaRecheck.Effects
    where
  hash f :=
    match read.lookup f.toString with
    | some d => pure (.ok d)
    | none =>
      tryCatch (return .ok (FvdepCore.Hash.hex (← FvdepIO.Hash.sha256File f))) fun e =>
        return .error (toString e)
  copy := FvaRecheck.copyFile
  cacheRead _ := pure none
  cacheWrite _ _ := pure ()
  launch := r.launch memo

/-- One attempt as K1's caller reads it: K2's result, J4's line, the two measures. -/
def outOf (deadline : Nat) (k : Kernel) (a : FvaRecheck.Attempt) : KernelOut :=
  match attemptResult deadline a, a.origin with
  | some r, .run o =>
    let line :=
      match r with
      | .infra _ d => d
      | .status _ => kernelLine o.out.bytes o.err.bytes
    ⟨k, r, line, o.wallMs, ((String.fromUTF8? o.statusRecords).bind (·.toNat?)).getD 0⟩
  | _, .failed why => ⟨k, .infra .io why, why, 0, 0⟩
  | _, _ => ⟨k, .infra .io "the kernel gave no answer", "", 0, 0⟩

/-- The kernel phase through the shared package: K4's pins, then its re-check of the export at `e2`
under `work` (its request validated, the pins compared, the copy it stages hashed, each kernel
launched alone in U2's order whatever another reported); infrastructure before any step =
`.error (code, detail)`. -/
def runWith (step : StepRunner) (tools : FvaRecheck.Tools) (sys stepDir work : System.FilePath)
    (fingerprint : String) (p : VProfile) (e2 : System.FilePath) (digest : String)
    (stubs : List (Kernel × System.FilePath)) (memo : IO.Ref FvdepCore.Judge.Memo)
    (store : Option Store := none) : IO (Except (Infra × String) (List KernelOut)) := do
  match ← pins sys fingerprint p (stubs.map (·.1)) with
  | .error why =>
    return .error (.toolMissing, why)
  | .ok read =>
    let stubs ←
      stubs.mapM fun (k, f) =>
          return (k, f.toString, FvdepCore.Hash.hex (← FvdepIO.Hash.sha256File f))
    let r : Phase := ⟨step, tools, sys, stepDir, fingerprint, p, digest, stubs, store⟩
    let req := request p sys.toString work.toString e2.toString digest stubs
    let answers (attempts : List FvaRecheck.Attempt) : List KernelOut :=
      kernels.map fun k =>
        match attempts.find? (·.kernel == kernelId k) with
        | some a => outOf (p.kernel k).deadline k a
        | none => ⟨k, .infra .io "the kernel gave no answer", "", 0, 0⟩
    match ← FvaRecheck.recheck req tools (r.effects read memo) with
    | .invalid ps =>
      return .error
          (.io,
            "the kernel request is invalid: " ++
              ", ".intercalate (ps.map fun x => s!"{x.scope} {x.code} {x.subject}"))
    | .infra causes [] _ =>
      return .error ((causes.head?.map causeOf).getD (.io, "the kernel phase gave no cause"))
    | .infra _ attempts _ | .checked attempts _ _ _ =>
      return .ok (answers attempts)

/-- The package's launcher as fvdep has it: bwrap runs the step + `fvdep-step` stands where the
package's own shell, supervisor + limits tools would. Its identity names both by digest, never by
path: each command links the helper into its own run directory. -/
def toolsOf (bwrap : String) (stepDir : System.FilePath) : IO FvaRecheck.Tools := do
  let info (name : String) (path : System.FilePath) : IO FvaRecheck.ToolInfo :=
    return {
        name
        path := ""
        version := Fvdep.version
        sha256 := FvdepCore.Hash.hex (← FvdepIO.Hash.sha256File path) }
  let helper ← info "fvdep-step" (stepDir / "fvdep-step")
  return {
      bash := helper
      env := helper
      timeout := helper
      prlimit := helper
      hash :=
        { name := "HACL* SHA-256, in process"
          path := ""
          version := Fvdep.version
          sha256 := "" }
      bwrap := some (← info "bwrap" bwrap) }

/-- The kernel phase through U5's runner, over the command's memo (+ K5b's store); `tools` =
`toolsOf`'s, hashed once per command. -/
def runMemo (bwrap : String) (tools : FvaRecheck.Tools) (sys stepDir work : System.FilePath)
    (fingerprint : String) (p : VProfile) (e2 : System.FilePath) (digest : String)
    (stubs : List (Kernel × System.FilePath)) (memo : IO.Ref FvdepCore.Judge.Memo)
    (store : Option Store := none) : IO (Except (Infra × String) (List KernelOut)) := do
  runWith (fun spec lim => FvdepIO.Sandbox.run bwrap spec lim) tools sys stepDir work fingerprint p
      e2 digest stubs memo store

/-- One request's kernel phase (no other request's answers). -/
def run (bwrap : String) (sys stepDir work : System.FilePath) (fingerprint : String) (p : VProfile)
    (e2 : System.FilePath) (digest : String) (stubs : List (Kernel × System.FilePath)) :
    IO (Except (Infra × String) (List KernelOut)) := do
  runMemo bwrap (← toolsOf bwrap stepDir) sys stepDir work fingerprint p e2 digest stubs
      (← IO.mkRef [])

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

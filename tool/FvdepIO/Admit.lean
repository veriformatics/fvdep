import FvdepCore.Admit.Plan
import FvdepCore.Library
import FvdepIO.Admit.Driver
import FvdepIO.Cache
import FvdepIO.Git
import FvdepIO.Judge
import FvdepIO.Phase
import FvdepIO.Profile
import FvdepIO.Snapshot
import FvdepIO.Tools

/-! `fvdep admit`'s effects (contract `docs/contracts/U7-judge.md` Part B; residues `cache-fs`,
`project-snapshot`, `sandbox-spawn`, `step-helper`, `bwrap`, `lean-toolchain`, `kernels`, `git`,
`observe-driver`): each effect → its raw observation; the plan decides. One run directory per
command on the cache's filesystem (`<cache>/runs/…`) holds the views + every step's inputs (each
written from Σ's bytes); it goes at the end. -/

namespace FvdepIO.Admit

open FvdepCore FvdepCore.Admit
open FvdepCore.Oracle (Cause)

/-- The command's state once T1 ran: the run directory, the cache setting, the toolchain, K5's
memo. -/
structure State where
  run : Option FvdepIO.RunDir := none
  env : Option FvdepIO.Cache.Env := none
  sys : Option System.FilePath := none
  fp : String := ""
  memo : FvdepCore.Judge.Memo := []
  /-- The kernel phase's launcher (`FvdepIO.Judge.toolsOf`), hashed at the first phase. -/
  launcher : Option FvaRecheck.Tools := none
  /-- Phase 2's view: its handle → (the library view, phase 2's frozen artifacts). -/
  views : List (String × System.FilePath × System.FilePath) := []
  /-- The parse child staged in `<run>/step` (once per command). -/
  parse : Bool := false
  /-- K5b: every kernel verdict comes from a run of this command (the dev seam's measurements). -/
  fresh : Bool := false
  /-- Whether the command has said that kernel verdicts come from K5b's store. -/
  told : Bool := false
  /-- The cache root set by the command (`fvdep-grow admit`: U13 A5's `<state>/cache`); none =
  `FvdepIO.Tools.cacheRoot`'s. -/
  cache : Option System.FilePath := none

def noCache : String := "no cache directory (FVDEP_CACHE, XDG_CACHE_HOME + HOME unset)"

/-- The command's cache root: its own when set (`State.cache`), else `FvdepIO.Tools.cacheRoot`'s. -/
def cacheOf (st : State) : IO (Option System.FilePath) :=
  match st.cache with
  | some c => pure (some c)
  | none => FvdepIO.Tools.cacheRoot

/-- `p` canonicalized, nothing created: a relative path taken under the working directory; its
longest existing prefix by `realpath`, the absent rest appended by name (`.` dropped, `..` = the
parent: none of it exists, so nothing is followed — `mkdir -p`'s own reading). -/
def canonical (p : System.FilePath) : IO System.FilePath := do
  let cwd ← IO.currentDir
  let abs := if p.isAbsolute then p else cwd / p
  let cs := (abs.toString.splitOn "/").filter (· != "")
  let mut k := cs.length
  repeat
    let pre : System.FilePath := ⟨"/" ++ "/".intercalate (cs.take k)⟩
    if k == 0 || (← pre.pathExists) then
      let base ← IO.FS.realPath pre
      return (cs.drop k).foldl
          (fun (d : System.FilePath) c =>
            if c == "." then d else if c == ".." then d.parent.getD d else d / c)
          base
    k := k - 1
  return abs

/-- B10: the cache's subtrees some command writes below, relative to its root. -/
def cacheSubtrees : List System.FilePath :=
  ["runs", "build/v1/entries", "build/v1/tmp", "build/v1/locks", "toolchains/v1", "helper",
    "library/v2", "verdict/v1"]

/-- B10 + U8 W1: `<dir>` + the cache root (`canonical`: an absent root = where it will be created) +
every write-bearing cache subtree likewise (an absent one can lie below a linked parent); a
failure = its reason. -/
def destOf (st : State) (dir : String) : IO (Except String Dest) := do
  tryCatch
      (do
        let lib ← IO.FS.realPath dir
        let some root ← cacheOf st | return .error noCache
        let mut cs := #[(← canonical root).toString]
        for s in cacheSubtrees do
          cs := cs.push (← canonical (root / s)).toString
        return .ok ⟨lib.toString, cs.toList⟩)
      fun e => return .error s!"{dir} could not be resolved: {e}"

/-- B10: `destOf`, a failure as admission's `infra io` line. -/
def dest (st : State) (dir : String) : IO Admit.Response := do
  return .dest ((← destOf st dir).mapError ("infra io: " ++ ·))

/-- The command's run directory (created once, on the cache's filesystem). -/
def runDir (st : IO.Ref State) (root : System.FilePath) : IO System.FilePath := do
  match (← st.get).run with
  | some r =>
    return r.dir
  | none =>
    let r ← FvdepIO.Phase.runDir root
    st.modify fun x => { x with run := some r }
    return r.dir

/-- T1 (bwrap, the toolchain, the helper, the fingerprint) + K4 (the kernels' pins against
`verification`) when `pins`. -/
def toolsWith (st : IO.Ref State) (pins : Bool) : IO (Except Cause String) := do
  let some root ← cacheOf (← st.get) | return .error ⟨.io, noCache⟩
  let bwrap ←
    match ← FvdepIO.Tools.preflightBwrap with
    | .ok b =>
      pure b
    | .error e =>
      return .error ⟨.toolMissing, e⟩
  let run ← runDir st root
  match ← FvdepIO.Tools.tools root run with
  | .error e =>
    return .error ⟨.toolMissing, e⟩
  | .ok (sys, fp) =>
    if pins then
      if let .error why← FvdepIO.Judge.pins sys fp FvdepCore.Judge.verification [] then
        return .error ⟨.toolMissing, why⟩
    let env ← FvdepIO.Tools.env root run {} bwrap sys (run / "step") fp
    st.modify fun x =>
        { x with
          env := some { env with trace := none }, sys := some sys, fp }
    return .ok fp

/-- T1 + K4 (admission's). -/
def tools (st : IO.Ref State) : IO Admit.Response := do
  return .tools (← toolsWith st true)

/-- B2: the library's sources, read once (`FvdepIO.Snapshot.capture`). -/
def capture (dir : String) : IO Admit.Response := do
  match ← FvdepIO.Snapshot.capture dir with
  | .ok s =>
    return .capture (.ok s)
  | .error d =>
    return .capture (.error ⟨.io, d⟩)

/-- U6 P6's parse-step deadline. -/
def barrierSeconds : Nat := 120

/-- B3 + U8 C4: U6's parse step over `files` with P5a's request bytes (staged in `src`, default
`<run>/profile-src`) → P5c's disposition; the parse child staged once per command. -/
def barrierIn (st : IO.Ref State) (src : Option System.FilePath) (req : ByteArray)
    (files : List (String × ByteArray)) :
    IO (Except (FvdepCore.Evidence.Infra × String) ByteArray) := do
  let s ← st.get
  let (some env, some sys, some run) := (s.env, s.sys, s.run.map (·.dir))
    | return .error (.io, "the tools were not prepared")
  unless s.parse do
    match ← FvdepIO.Profile.installParse run none with
    | .error e =>
      return .error (.toolMissing, e)
    | .ok () =>
      st.modify fun x => { x with parse := true }
  let lim : FvdepCore.Sandbox.Limits := { deadline := barrierSeconds }
  let r ← FvdepIO.Profile.runStep env.bwrap sys run req files lim src
  return FvdepCore.Profile.disposition lim.deadline lim.frameBytes r

/-- B3: U6's parse step over the phase-1 projection with P5a's request bytes → P5c's
disposition. -/
def barrier (st : IO.Ref State) (req : ByteArray) (files : List (String × ByteArray)) :
    IO Admit.Response := do
  return .barrier (← barrierIn st none req files)

/-- B4: K2's discovery over Σ's phase-1 projection + K3's fills of `Fvdep` + `FvdepPreview` (the
library recipe) + one view; a candidate's own failure (a module that does not build, an import graph
K2 refuses) = `Filled.candidate`. -/
def fill (st : IO.Ref State) (files : List (String × ByteArray)) : IO Admit.Response := do
  let s ← st.get
  let (some env, some run) :=
    (s.env, s.run.map (·.dir)) | return .fill (.error ⟨.io, "the tools were not prepared"⟩)
  let roots := ["Fvdep", "FvdepPreview"]
  let failed (f : FvdepIO.Cache.Failure) : Admit.Response :=
    match f.candidate with
    | some (m, l) => .fill (.ok (.candidate m l))
    | none => .fill (.error ⟨f.code, f.detail⟩)
  match ← FvdepIO.Cache.discoverIn files roots with
  | .error f =>
    return failed f
  | .ok srcs =>
    match ← FvdepIO.Cache.buildFrom env srcs roots with
    | .error f =>
      return failed f
    | .ok es =>
      let dir := run / "view1"
      match ← FvdepIO.Cache.view env dir (es.map fun x => (x.key, x.manifest)) with
      | .ok () =>
        return .fill
            (.ok
              (.ok dir.toString
                (srcs.toList.map fun x => (x.module, x.header.imports.map (·.module)))))
      | .error f =>
        return .fill (.error ⟨f.code, f.detail⟩)

/-- A step's observation, three ways: passed (its frame's `file`), the step's own failure (B1's
reason + its first error diagnostic: the candidate's), or infrastructure. -/
inductive Out where
  | pass (files : List (String × ByteArray))
  | failed (reason : String) (diag : Option FvdepCore.Bundle.Diag)
  | infra (c : Cause)

/-- One step over `view` (inputs under a fresh directory of the run; U5's runner + P5's verdict). -/
def step (s : State) (env : FvdepIO.Cache.Env) (run : System.FilePath) (view : String)
    (stepKind : FvdepCore.Phase.Step) (pre cmd : List String) (extra : List (String × String))
    (fam : List String) (lim : FvdepCore.Sandbox.Limits) (write : System.FilePath → IO Unit)
    (file : String) (untilMs : Option Nat := none) : IO Out := do
  -- U5 P1: an already-expired phase window starts no step (the runner's own timed-out verdict).
  if let some u := untilMs then
    if u ≤ (← IO.monoMsNow) then
      match
        FvdepCore.Phase.stepVerdict stepKind
          { outcome := .timedOut, frame := .missing, exhausted := false, diagnostic := "" } with
      | .infra code d =>
        return .infra ⟨code, d⟩
      | _ =>
        return .infra ⟨.io, "the phase deadline was exceeded"⟩
  let n ← env.counter.modifyGet fun k => (k, k + 1)
  let src := run / s!"step-{n}"
  let own := run / s!"prior-{n}"
  IO.FS.createDirAll src
  let (lib, prior) ←
    match s.views.lookup view with
    | some vp =>
      pure vp
    | none =>
      do
        IO.FS.createDirAll own
        pure ((view : System.FilePath), own)
  write src
  let ran ←
    try
      FvdepIO.Phase.stepRun ⟨env, env.recipe, lim, ""⟩ src lib.toString prior pre cmd extra lim
          untilMs
    finally
      RunDir.drop [src, own]
  match ran with
  | .error why =>
    return .infra ⟨.sandboxSetup, why⟩
  | .ok obs =>
    let res := FvdepIO.Cache.result fam obs
    let over :=
      match obs.frame with
      | .ok o => o.files.any fun f => f.1 == file && lim.exportCap < f.2.size
      | _ => false
    match FvdepCore.Phase.stepVerdict stepKind { res with exhausted := res.exhausted || over } with
    | .pass =>
      match obs.frame with
      | .ok o =>
        return .pass o.files
      | _ =>
        return .infra ⟨.io, "a passing step without its frame"⟩
    | .failed reason =>
      return .failed reason (obs.firstOut <|> obs.firstErr)
    | .infra code d =>
      return .infra ⟨code, d⟩

/-- U5 P4: a roots check over `view` (`FvdepRoots.lean` = the imports + one `#check` per root). -/
def roots (st : IO.Ref State) (view : String) (imports rs : List String) : IO Admit.Response := do
  let s ← st.get
  let (some env, some run) :=
    (s.env, s.run.map (·.dir)) | return .roots (.error ⟨.io, "the tools were not prepared"⟩)
  let write (src : System.FilePath) : IO Unit :=
    IO.FS.writeFile (src / "FvdepRoots.lean") (FvdepCore.Phase.rootsSource imports rs)
  let (pre, cmd, extra, fam, _) :=
    FvdepIO.Phase.stepCommand env.recipe .consumerRoots imports rs false
  match ← step s env run view .consumerRoots pre cmd extra fam {} write "" with
  | .pass _ =>
    return .roots (.ok none)
  | .failed _ d =>
    return .roots (.ok (some (d.bind (·.line))))
  | .infra c =>
    return .roots (.error c)

/-- U5 P4: an export step over `view` (the candidate's failed export = its reason). -/
def leanexport (st : IO.Ref State) (view : String) (imports rs : List String) : IO Admit.Response :=
  do
  let s ← st.get
  let (some env, some run) := (s.env, s.run.map (·.dir))
    | return .leanexport (.error ⟨.io, "the tools were not prepared"⟩)
  let (pre, cmd, extra, fam, _) := FvdepIO.Phase.stepCommand env.recipe .exportStep imports rs false
  match
    ←
      step s env run view .exportStep pre cmd extra fam {} (FvdepIO.Phase.exportSrc · rs)
          "export.ndjson" with
  | .pass fs =>
    match fs.lookup "export.ndjson" with
    | some b =>
      return .leanexport (.ok (.ok b))
    | none =>
      return .leanexport (.error ⟨.io, "the export framed no export.ndjson"⟩)
  | .failed reason _ =>
    return .leanexport (.ok (.error reason))
  | .infra c =>
    return .leanexport (.error c)

/-- B4a's output cap: `out/observe.json` ≤ 16 MiB. -/
def observeBytes : Nat := 16777216

/-- B4a: the observation driver over `view` — `Driver.lean` (for request digest `digest`) +
`request.json` beside it, `lean --run Driver.lean` under `seconds`, `out/observe.json` framed. -/
def observe (st : IO.Ref State) (view digest : String) (request : ByteArray) (seconds : Nat) :
    IO Admit.Response := do
  let s ← st.get
  let (some env, some run) := (s.env, s.run.map (·.dir))
    | return .observe (.error ⟨.io, "the tools were not prepared"⟩)
  let write (src : System.FilePath) : IO Unit := do
    IO.FS.writeFile (src / "Driver.lean")
        (FvdepIO.Admit.Driver.driverText digest "/fvdep/work/out/observe.json")
    IO.FS.writeBinFile (src / "request.json") request
  let lim : FvdepCore.Sandbox.Limits := { deadline := seconds }
  match
    ←
      step s env run view .exportStep ["--mkdir", "out"] ["lean", "--run", "Driver.lean"] []
          ["observe.json"] lim write "observe.json" with
  | .pass fs =>
    match fs.lookup "observe.json" with
    | some b =>
      if observeBytes < b.size then
        return .observe (.error ⟨.io, s!"the observation passes {observeBytes} bytes"⟩)
      return .observe (.ok b)
    | none =>
      return .observe (.error ⟨.io, "the observation step framed no observe.json"⟩)
  | .failed reason _ =>
    return .observe (.error ⟨.io, s!"the observation step failed: {reason}"⟩)
  | .infra c =>
    return .observe (.error c)

/-- K4 + K1 + K5: e2 staged at `e2path` (re-hashed against `digest`), each kernel alone through U5's
runner under `dir` in U2's order — every one run whatever another reported — unless the command's
memo answers its key (`FvdepIO.Judge.runMemo`: a hit starts no process); `e2path` + `dir` go once
the phase has answered (U5 P0: an admission runs two phases an entry); `seen` gets each kernel's
own observation, its wall included (B·Q2's measurement seam, `fvdep-dev admit --measure`);
`store` = K5b's (admission's alone). -/
def kernelsAt (seen : List FvdepIO.Judge.KernelOut → IO Unit) (st : IO.Ref State)
    (e2path dir : System.FilePath) (e2 : ByteArray) (digest : String)
    (store : Option FvdepIO.Judge.Store := none) :
    IO
      (Except (FvdepCore.Evidence.Infra × String)
        (List
          (FvdepCore.Evidence.Kernel ×
            Except (FvdepCore.Evidence.Infra × String) FvdepCore.Evidence.KernelStatus ×
            String))) :=
  do
  let s ← st.get
  let (some env, some sys) := (s.env, s.sys) | return .error (.io, "the tools were not prepared")
  IO.FS.writeBinFile e2path e2
  let memo ← IO.mkRef s.memo
  let tools ←
    match s.launcher with
    | some t =>
      pure t
    | none =>
      FvdepIO.Judge.toolsOf env.bwrap env.helper
  st.modify fun x => { x with launcher := some tools }
  let ran ←
    try
      FvdepIO.Judge.runMemo env.bwrap tools sys env.helper dir s.fp FvdepCore.Judge.verification
          e2path digest [] memo store
    finally
      RunDir.drop [e2path, dir]
  match ran with
  | .error (c, d) =>
    return .error (c, d)
  | .ok ks =>
    let kept ← memo.get
    st.modify fun x => { x with memo := kept }
    seen ks
    return .ok
        (ks.map fun k =>
          (k.kernel,
            (match k.result with
            | .status x => .ok x
            | .infra c d => .error (c, d)),
            k.line))

/-- `kernelsAt` under the command's run directory, one staged e2 per call, over K5b's store. -/
def kernelsWith (seen : List FvdepIO.Judge.KernelOut → IO Unit) (st : IO.Ref State) (e2 : ByteArray)
    (digest : String) : IO Admit.Response := do
  let s ← st.get
  let (some env, some run) := (s.env, s.run.map (·.dir))
    | return .kernels (.error (.io, "the tools were not prepared"))
  let n ← env.counter.modifyGet fun k => (k, k + 1)
  let told ← IO.mkRef s.told
  let store := if s.fresh then none else some ⟨env.root / "verdict" / "v1", told⟩
  let r ← kernelsAt seen st (run / s!"e2-{n}.ndjson") (run / s!"kernels-{n}") e2 digest store
  let told ← told.get
  st.modify fun x => { x with told }
  return .kernels r

/-- `kernelsWith`, nothing seen (`perform`'s). -/
def kernels (st : IO.Ref State) (e2 : ByteArray) (digest : String) : IO Admit.Response :=
  kernelsWith (fun _ => pure ()) st e2 digest

/-- U5 P1's phase-2 deadline, for each compile (B6: the library's proof modules grow with it). -/
def phase2Seconds : Nat := 600

/-- B6: the `FvdepProofs*` modules compiled in K2's dependency order against the phase-1 view
(library recipe, a deadline each), each frame's artifacts frozen under phase 2's directory. A module
fails alone (its header does not parse, it imports a proof module Σ lacks, it sits on an import
cycle, its compile exits nonzero: K2's text or the step's reason); a module importing a failed or
skipped one is skipped with the failure it inherits; the phase-2 view = (the view, those
artifacts). -/
def compile (st : IO.Ref State) (view : String) (files : List (String × ByteArray)) :
    IO Admit.Response := do
  let s ← st.get
  let (some env, some run) := (s.env, s.run.map (·.dir))
    | return .compile (.error ⟨.io, "the tools were not prepared"⟩)
  let prior := run / "phase2"
  IO.FS.createDirAll prior
  let isProof (m : String) : Bool := rootOf m == "FvdepProofs"
  let mut results : Array (String × ModResult) := #[]
  let mut srcs : Array FvdepIO.Cache.Source := #[]
  -- A module failing before its compile stays a node without imports: K2 plans around it, its
  -- importers inherit its failure.
  let mut nodes : Array FvdepCore.Build.Node := #[]
  for (m, bytes) in files do
    match ← FvdepIO.Header.observe (FvdepCore.Phase.stem m ++ ".lean") bytes with
    | .error why =>
      results := results.push (m, .failed why)
      nodes := nodes.push { name := m, imports := [] }
    | .ok h =>
      let imps := (h.imports.map (·.module)).filter isProof
      match imps.find? fun i => !files.any (·.1 == i) with
      | some t =>
        results := results.push (m, .failed (FvdepIO.Cache.refusalText (.missing (some m) t)))
        nodes := nodes.push { name := m, imports := [] }
      | none =>
        srcs := srcs.push { module := m, bytes, header := h }
        nodes := nodes.push { name := m, imports := imps }
  -- K2's `stuck` = the modules on a cycle + every module importing one: each fails with K2's text,
  -- the rest (their imports inside the rest) plan again.
  let mut stuck : List String := []
  if let .error (.stuck ms) := FvdepCore.Build.plan nodes.toList (files.map (·.1)) then
    stuck := ms
  for m in stuck do
    results := results.push (m, .failed (FvdepIO.Cache.refusalText (.stuck stuck)))
  let keep := nodes.toList.filter fun x => !stuck.contains x.name
  let order ←
    match FvdepCore.Build.plan keep (keep.map (·.name)) with
    | .ok o =>
      pure o
    | .error r =>
      return .compile (.error ⟨.io, s!"phase 2's import graph: {FvdepIO.Cache.refusalText r}"⟩)
  for m in order do
    if results.any (·.1 == m) then
      continue
    let some x := srcs.find? (·.module == m) | continue
    let inherited :=
      (x.header.imports.map (·.module)).findSome? fun i =>
        match results.toList.lookup i with
        | some (.failed d) | some (.skipped d) => some d
        | _ => none
    if let some d := inherited then
      results := results.push (m, .skipped d)
      continue
    let (pre, cmd, extra, fam, _) :=
      FvdepIO.Phase.stepCommand env.recipe (.compile m) [] [] x.header.isModule
    let write (src : System.FilePath) : IO Unit := do
      let f := src / (FvdepCore.Phase.stem m ++ ".lean")
      if let some p := f.parent then
        IO.FS.createDirAll p
      IO.FS.writeBinFile f x.bytes
    let s' := { s with views := s.views ++ [("phase1+2", ((view : System.FilePath), prior))] }
    let untilMs := (← IO.monoMsNow) + phase2Seconds * 1000
    match
      ← step s' env run "phase1+2" (.compile m) pre cmd extra fam {} write "" (some untilMs) with
    | .pass fs =>
      for (path, bytes) in fs do
        let f := prior / path
        if let some p := f.parent then
          IO.FS.createDirAll p
        IO.FS.writeBinFile f bytes
      results := results.push (m, .ok)
    | .failed reason d =>
      results := results.push (m, .failed (FvdepCore.Bundle.diagText d reason))
    | .infra c =>
      return .compile (.error c)
  let handle := "phase2"
  st.modify fun y => { y with views := y.views ++ [(handle, ((view : System.FilePath), prior))] }
  return .compile (.ok ⟨handle, results.toList⟩)

/-- B9: one git run in `dir`'s repository (U5b L3's fixed environment, the run directory as `HOME`,
no replace objects, no lazy fetch, no optional locks), stdout ≤ `cap` bytes, under 60 s. -/
def git (run : System.FilePath) (args : List String) (cap : Nat) (stdinPath : String := "") :
    IO (Except String FvdepIO.Git.Run) := do
  let deadline := (← IO.monoMsNow) + 60000
  let env :=
    FvdepCore.Library.gitEnv "" run.toString (← IO.getEnv "PATH") none none ++
      ["GIT_NO_REPLACE_OBJECTS=1", "GIT_NO_LAZY_FETCH=1", "GIT_OPTIONAL_LOCKS=0"]
  FvdepIO.Git.run "git" env args stdinPath deadline cap 65536

/-- A git run's stdout when it exited 0 + printed exactly one LF-ended line: that line. -/
def gitOut (r : Except String FvdepIO.Git.Run) : Option String :=
  match r with
  | .ok x =>
    if x.exit == some 0 && !x.outOver then
      match (String.fromUTF8? x.out).map (·.splitOn "\n") with
      | some [l, ""] => some l
      | _ => none
    else none
  | .error _ => none

/-- A 40-hex OID. -/
def isOid (o : String) : Bool := o.length == 40 && o.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- B9: `--base <rev>` → its commit + `index.json` there (`none` = absent). -/
def base (st : IO.Ref State) (dir rev : String) : IO Admit.Response := do
  let some root ← cacheOf (← st.get) | return .base (.error (.infra s!"{noCache}"))
  let run ← runDir st root
  let lib ←
    tryCatch
        (do
          pure (some (← IO.FS.realPath dir)))
        fun _ => pure none
  let notTop := BaseFail.usage s!"{dir} is not the top of its git work tree"
  let some top := gitOut (← git run ["-C", dir, "rev-parse", "--show-toplevel"] 65536)
    | return .base (.error notTop)
  if lib.map (·.toString) != some top then
    return .base (.error notTop)
  let shallow := gitOut (← git run ["-C", dir, "rev-parse", "--is-shallow-repository"] 64)
  if shallow == some "true" then
    return .base (.error (.infra s!"{dir} is a shallow clone: C7 needs the base's history"))
  if shallow != some "false" then
    return .base (.error (.infra s!"git could not inspect {dir}"))
  let noCommit := BaseFail.usage s!"--base {rev} names no commit of {dir}"
  let some oid :=
    gitOut
      (← git run ["-C", dir, "rev-parse", "--verify", "--end-of-options", rev ++ "^{commit}"] 256)
    | return .base (.error noCommit)
  if !isOid oid then
    return .base (.error noCommit)
  let tree ←
    git run
        ["--no-replace-objects", "--no-lazy-fetch", "-C", dir, "ls-tree", "-l", "-z", "--full-tree",
          oid, "--", "index.json"]
        65536
  let listed :=
    match tree with
    | .ok x => if x.exit == some 0 && !x.outOver then FvdepCore.Library.parseTree x.out else none
    | .error _ => none
  let some entries := listed
    | return .base (.error (.infra s!"the tree of {oid} could not be listed"))
  match entries with
  | [] =>
    return .base (.ok (oid, none))
  | [e] =>
    let regular := e.mode == "100644".toUTF8.toList || e.mode == "100755".toUTF8.toList
    if !(e.path == "index.json" && e.kind == .blob && regular) then
      return .base (.error (.infra s!"index.json at {oid} is not a regular file"))
    let some size := e.size
      | return .base (.error (.infra s!"index.json at {oid} has no size"))
    if 1048576 < size then
      return .base (.error (.infra s!"index.json at {oid} passes 1 MiB"))
    let req := run / "base-request"
    IO.FS.writeBinFile req (⟨e.oid.toArray⟩ ++ ⟨#[0]⟩)
    match
      ←
        git run ["--no-replace-objects", "--no-lazy-fetch", "-C", dir, "cat-file", "--batch", "-Z"]
            (size + 4096) req.toString with
    | .ok x =>
      match FvdepCore.Library.parseBatch [⟨"index.json", e.oid, size⟩] x.out, x.exit with
      | some [b], some 0 =>
        return .base (.ok (oid, some b))
      | _, _ =>
        return .base (.error (.infra s!"git's batch output for {oid} is malformed"))
    | .error why =>
      return .base (.error (.infra s!"{why}"))
  | _ =>
    return .base (.error (.infra s!"the tree of {oid} lists more than index.json"))

/-- One admission effect. -/
def perform (st : IO.Ref State) : Admit.Eff → IO Admit.Response
  | .dest dir => do
    dest (← st.get) dir
  | .base dir rev => base st dir rev
  | .tools => tools st
  | .capture dir => capture dir
  | .barrier req files => barrier st req files
  | .fill files => fill st files
  | .roots view imports rs => roots st view imports rs
  | .leanexport view imports rs => leanexport st view imports rs
  | .observe view digest request seconds => observe st view digest request seconds
  | .compile view files => compile st view files
  | .kernels e2 digest => kernels st e2 digest

/-- The end of the command: the cache's pins released, the run directory removed. -/
def cleanup (st : IO.Ref State) : IO Unit := do
  let s ← st.get
  if let some env := s.env then
    try
      FvdepIO.Cache.unpinAll env
    catch _ =>
      pure ()
  if let some run := s.run then
    run.release

end FvdepIO.Admit

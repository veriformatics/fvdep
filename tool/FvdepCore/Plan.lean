import FvdepCore.Build
import FvdepCore.Evidence
import FvdepCore.Index.Registry
import FvdepCore.Library.Limits
import FvdepCore.Manifest.Tree
import FvdepCore.Phase.Result
import FvdepCore.Profile.Types
import FvdepCore.Project

/-! Effect plans (contract `docs/contracts/U2-core.md` X1): what fvdep does, as data. A command
builds a `Plan`; `FvdepIO.execute` runs it; theorems quantify over every response an effect may get
(`Runs`), so they hold whatever the file system or the terminal does. Effects + responses are plain
(not indexed by a response type): inverting a run then never meets an equation between two types. -/

namespace FvdepCore.Index

open Lean FvdepCore.Index.Registry

/-- Why `libraryFacts` (contract U4 C1) produced no observations: the build's first error line, or
the load's reason. -/
inductive FactsFailure where
  | build (line : String)
  | load (reason : String)

/-- `replay`'s outcome (U4 C1): the declarations the kernel accepted, or the module of the first one
it rejected + its line. -/
inductive KernelReplay where
  | accepted (names : List Name)
  | rejected (module line : String)

/-- `libraryFacts`' observations (U4 C8 boundary): the facts (C2–C5; ABI application types +
spec-type comparisons included), the axioms each `FvdepProofs` theorem rests on, the structure
fields of the registry record types, and the kernel's verdict on each certificate literal (C2: by
list constant). -/
structure Observed where
  facts : Facts
  axioms : List (Name × List Name)
  fields : List (Name × Option (List String))
  certified : List (Name × Bool)

end FvdepCore.Index

namespace FvdepCore.Oracle

/-- A bounded read (stdin): its bytes, absent, more than the cap, or the failure's reason. -/
inductive FileRead where
  | bytes (b : ByteArray)
  | absent
  | tooLarge
  | failed (reason : String)

/-- U5b L: a served snapshot: its commit, published tree, the notice (a head served after a
transport failure), `lean-toolchain`'s + `index.json`'s bytes. -/
structure Snap where
  commit : String
  tree : String
  notice : Option String
  toolchain : ByteArray
  index : ByteArray

/-- One library module as K's discovery read it (K2): its name, source bytes + direct imports. -/
structure Src where
  module : String
  bytes : ByteArray
  imports : List String

/-- An infrastructure cause (U5 P5, K): its interface code + detail. -/
structure Cause where
  code : FvdepCore.Evidence.Infra
  detail : String

end FvdepCore.Oracle

namespace FvdepCore.Admit

open FvdepCore.Oracle (Cause)

/-- B10's observation: `<dir>` + every existing write-bearing cache path, each canonicalized
(an absent cache path = its nearest existing ancestor). -/
structure Dest where
  library : String
  cache : List String

/-- B2's capture: `lean-toolchain`'s bytes + every captured source as (path, bytes), in path
order. -/
structure Sigma where
  toolchain : ByteArray
  files : List (String × ByteArray)

/-- B4's fills: a candidate's own failure (the module + Lean's first error line, or K2's refusal of
its import graph), or one view + K2's discovery (each module's direct imports). -/
inductive Filled where
  | candidate (module line : String)
  | ok (view : String) (mods : List (String × List String))

/-- B6: one `FvdepProofs*` module's compile — built, its own failure, or skipped for a failed import
(the failure it inherits: the first failed module its imports reach, in K2 order). -/
inductive ModResult where
  | ok
  | failed (detail : String)
  | skipped (detail : String)

/-- B6's compile steps: the phase-2 view + each module's outcome (K2 order). -/
structure Compiled where
  view : String
  mods : List (String × ModResult)

/-- B9's failure: the caller's argument (usage: its line) or infrastructure (`io`: its detail). -/
inductive BaseFail where
  | usage (line : String)
  | infra (detail : String)

/-- `fvdep admit`'s effects (contract U7 Part B): each answers its raw observation. -/
inductive Eff where
  /-- B10: `<dir>` + the cache's write-bearing paths resolved. -/
  | dest (dir : String)
  /-- B9: `--base <rev>`'s commit + its `index.json` (`none` = absent there). -/
  | base (dir rev : String)
  /-- B1: T1's tools + K4's pins (the toolchain fingerprint back). -/
  | tools
  /-- B2: the library sources, captured once. -/
  | capture (dir : String)
  /-- B3: U6's parse step over `files` (module, bytes) with P5a's request bytes → P5c's
  disposition. -/
  | barrier (request : ByteArray) (files : List (String × ByteArray))
  /-- B4: K2 + K3 over `files` (module, bytes): the fills of `Fvdep` + `FvdepPreview`, one view. -/
  | fill (files : List (String × ByteArray))
  /-- U5 P4: a roots check over `view`. -/
  | roots (view : String) (imports roots : List String)
  /-- U5 P4: an export step over `view`. -/
  | leanexport (view : String) (imports roots : List String)
  /-- B4a: the observation driver over `view` for the request digest `digest` (`request.json` beside
  it, `seconds`). -/
  | observe (view digest : String) (request : ByteArray) (seconds : Nat)
  /-- B6: the compile steps over `files` (module, bytes: `FvdepProofs*`) against `view`. -/
  | compile (view : String) (files : List (String × ByteArray))
  /-- K1 + K4: the three kernels on `e2` (its SHA-256 = `digest`). -/
  | kernels (e2 : ByteArray) (digest : String)

/-- What an admission effect answered. -/
inductive Response where
  | dest (r : Except String Dest)
  | base (r : Except BaseFail (String × Option ByteArray))
  | tools (r : Except Cause String)
  | capture (r : Except Cause Sigma)
  | barrier (r : Except (FvdepCore.Evidence.Infra × String) ByteArray)
  | fill (r : Except Cause Filled)
  /-- `none` = every root present; `some l` = the check failed, its first diagnostic's line. -/
  | roots (r : Except Cause (Option (Option Nat)))
  /-- The inner error = the candidate's export failed (its reason). -/
  | leanexport (r : Except Cause (Except String ByteArray))
  | observe (r : Except Cause ByteArray)
  | compile (r : Except Cause Compiled)
  /-- Per kernel in U2's order: its status or its own infrastructure + J4's line. -/
  |
  kernels
    (r :
      Except (FvdepCore.Evidence.Infra × String)
        (List
          (FvdepCore.Evidence.Kernel ×
            Except (FvdepCore.Evidence.Infra × String) FvdepCore.Evidence.KernelStatus × String)))

/-! Each response kind's payload (`none` = another kind). -/

def Response.dest? : Response → Option (Except String Dest)
  | .dest r => some r
  | _ => none

def Response.base? : Response → Option (Except BaseFail (String × Option ByteArray))
  | .base r => some r
  | _ => none

def Response.tools? : Response → Option (Except Cause String)
  | .tools r => some r
  | _ => none

def Response.capture? : Response → Option (Except Cause Sigma)
  | .capture r => some r
  | _ => none

def Response.barrier? : Response → Option (Except (FvdepCore.Evidence.Infra × String) ByteArray)
  | .barrier r => some r
  | _ => none

def Response.fill? : Response → Option (Except Cause Filled)
  | .fill r => some r
  | _ => none

def Response.roots? : Response → Option (Except Cause (Option (Option Nat)))
  | .roots r => some r
  | _ => none

def Response.leanexport? : Response → Option (Except Cause (Except String ByteArray))
  | .leanexport r => some r
  | _ => none

def Response.observe? : Response → Option (Except Cause ByteArray)
  | .observe r => some r
  | _ => none

def Response.compile? : Response → Option (Except Cause Compiled)
  | .compile r => some r
  | _ => none

def Response.kernels? :
    Response →
      Option
        (Except (FvdepCore.Evidence.Infra × String)
          (List
            (FvdepCore.Evidence.Kernel ×
              Except (FvdepCore.Evidence.Infra × String) FvdepCore.Evidence.KernelStatus × String)))
  | .kernels r => some r
  | _ => none

/-- The responses an admission effect may get: its own kind. -/
def Fits : Eff → Response → Prop
  | .dest _, .dest _ => True
  | .base _ _, .base _ => True
  | .tools, .tools _ => True
  | .capture _, .capture _ => True
  | .barrier _ _, .barrier _ => True
  | .fill _, .fill _ => True
  | .roots _ _ _, .roots _ => True
  | .leanexport _ _ _, .leanexport _ => True
  | .observe _ _ _ _, .observe _ => True
  | .compile _ _, .compile _ => True
  | .kernels _ _, .kernels _ => True
  | _, _ => False

end FvdepCore.Admit

namespace FvdepCore.Workflow

open FvdepCore.Oracle (Cause)

/-- C6: one module's phases (U5 P1–P8 over the pinned tree as its library): the frozen sources
(implementation, proof: (module, bytes)), the spec module + constant, the ABI shape (module,
constant), J3's export roots + the trusted ones (absent → infrastructure). -/
structure PhaseReq where
  tree : String
  impl : List (String × ByteArray)
  proof : List (String × ByteArray)
  specModule : String
  spec : String
  abi : Option (String × String)
  roots1 : List String
  roots2 : List String
  trusted : List String

/-- C6: what the phases observed (U5 P5: phase 1, the handoff, phase 2, infrastructure) + the frozen
exports' bytes when built (e1, e2: the plan re-hashes each against its observation). -/
structure PhaseOut where
  obs : List FvdepCore.Evidence.Obs
  e1 : Option ByteArray
  e2 : Option ByteArray

/-- K1: what taking the writer lock answered — held (to the run's end), another fvdep writer holds
it, a node at `.fvdep-writer.lock` that is no regular file (never opened), a fault. -/
inductive GuardObs where
  | held
  | busy
  | nonregular (kind : FvdepCore.Phase.Kind)
  | fault (reason : String)

/-- C10: how the adapter's process ended — the step helper's frame (its exit code, its signal, a
spawn it refused), the runner's deadline, or output under `/fvdep/work` past the frame's cap (the
adapter alone writes there beside its stdout file). -/
inductive AdapterEnd where
  | exited (code : Nat)
  | signaled (signal : Nat)
  | notStarted (reason : String)
  | deadline
  | overflow
  deriving DecidableEq, Repr

/-- C10: the adapter step as observed — the frame's digest (argv + the named files, captured before
the run), the named files' digest after it (`none` = a re-read refused), how the process ended, its
stdout (at most `replyBytes` + 1 bytes: `RLIMIT_FSIZE`), its stderr's first line. -/
structure AdapterObs where
  frame : String
  after : Option String
  ended : AdapterEnd
  replies : ByteArray
  diag : String

/-- U9 O1: what `--out` is (`lstat`, never followed). -/
inductive OutKind where
  | absent
  | directory
  | link
  | other
  deriving DecidableEq, Repr

/-- U9 O1: the requested `--out` resolved (the existing prefix resolved, the rest appended:
compared) + its kind, the cache root as given (printed) + resolved. The plan names `--out` by the
spelling it requested. -/
structure OutObs where
  outPath : String
  kind : OutKind
  cache : String
  cachePath : String

/-- U9 O1: why the IO left `--out` + the cache root unobserved — no cache root configured (its
message, whole) | a fault examining them (its raw reason: the plan's line names `--out` by the
spelling it requested). -/
inductive OutFault where
  | cache (msg : String)
  | examine (reason : String)

/-- U9 R3: a `.c` file R froze (its record: path, size, SHA-256) + its bytes read back. -/
structure CFile where
  record : FvdepCore.Build.FileRec
  bytes : ByteArray

/-- U9 R: phase 1 alone — its observation, the implementation modules' frozen `.c` + the `.c` of
the phase-1 view's library entries (K6's manifests). -/
structure Phase1Out where
  obs : FvdepCore.Evidence.Obs
  impl : List CFile
  library : List CFile

/-- U9 P2: the closed view as staged — its path, a toolchain file that refused it, or a fault. -/
inductive ViewObs where
  | view (path : String)
  | toolchain (detail : String)
  | fault (k : Cause)

/-- U9 C: the C step as observed — P5's view of it + the files its frame held. -/
structure CBuilt where
  result : FvdepCore.Phase.StepResult
  framed : List (String × ByteArray)

/-- U11 L1: a library source's store — the anchored source (U5b L1), its key, its directory
`<cache>/library/v2/<key>`. -/
structure StoreId where
  source : String
  key : String
  dir : String
  deriving DecidableEq, Repr

/-- U11 L5: the store lock as taken — held, still held by another process past `lockSeconds`, or a
fault (its reason). -/
inductive LockObs where
  | held
  | stayedLocked
  | fault (why : String)
  deriving DecidableEq, Repr

/-- U12 E1: the scanned directory + the cache root, each resolved once through its existing
components (the cache root's absent rest appended by name: nothing created). -/
structure Place where
  dir : String
  cache : String
  deriving DecidableEq, Repr

/-- U12 E1 (a): why the scanned directory is unusable — it does not exist, it is no directory, it
cannot be searched, no cache root is configured (its message), a fault (its reason). -/
inductive PlaceFault where
  | absent
  | notDirectory
  | denied
  | noCache (msg : String)
  | fault (reason : String)
  deriving DecidableEq, Repr

/-- The project workflow's effects (contract `docs/contracts/U8-workflow.md`; each module's
effects carry its index `i`: its own run namespace, C6). -/
inductive Eff where
  /-- W1: the project directory + the cache's write-bearing paths resolved (U7 B10's). -/
  | dest (dir : String)
  /-- C2: S1's one capture of `mods` (module names: `A/B.lean` each) under `dir`. -/
  | capture (dir : String) (mods : List String)
  /-- C2: T1's tools (+ K4's kernel pins when `pins`) → the toolchain fingerprint. -/
  | tools (pins : Bool)
  /-- C4: the pinned tree's library modules + their header imports (P5a's consumer rows). -/
  | rows (tree : String)
  /-- C3: K's discovery of the modules `roots` reach in `tree` (sources + imports). -/
  | closure (i : Nat) (tree : String) (roots : List String)
  /-- C5: the fills of that closure + one view (its handle back). -/
  | view (i : Nat) (tree : String) (roots : List String)
  /-- C5: an export step over the view (E3's registry entry). -/
  | leanexport (i : Nat) (view : String) (imports roots : List String)
  /-- C4: U6's parse step over `files` (module, bytes) with P5a's request bytes → P5c's
  disposition. -/
  | barrier (i : Nat) (request : ByteArray) (files : List (String × ByteArray))
  /-- C6: module `i`'s phases. -/
  | phases (i : Nat) (req : PhaseReq)
  /-- C6: K1 + K4, the three kernels on `e2` (its SHA-256 = `digest`; K5's memo). -/
  | kernels (i : Nat) (e2 : ByteArray) (digest : String)
  /-- The receipts' check time: UTC, read once (K1). -/
  | clock
  /-- K1: the writer lock `<dir>/.fvdep-writer.lock` (U3 F), held from its answer to the run's end:
  the interpreter runs the rest of the plan inside the lock's scope. -/
  | guard (dir : String)
  /-- C7: a differential module's library view (the fills of `roots`' closure + one view; no
  barrier: no consumer Lean runs). -/
  | diffView (i : Nat) (tree : String) (roots : List String)
  /-- C7: an export step over a differential module's view (E3's registry entry, E4's spec). -/
  | diffExport (i : Nat) (view : String) (imports roots : List String)
  /-- C7: the pinned oracle's answers — U5b V3's evaluation step over the view (`driver` +
  `requests`, deadline `seconds`). -/
  | evaluate (i : Nat) (view driver : String) (requests : ByteArray) (seconds : Nat)
  /-- C10: the adapter step — `argv` run contained in the project `dir` on the request lines. -/
  | adapter (i : Nat) (dir : String) (argv : List String) (requests : ByteArray)
  /-- C10 (S1): the adapter frame's digest — `argv` + the named files under the project `dir`. -/
  | frame (dir : String) (argv : List String)
  /-- U9 O1: `out` (the plan's given spelling: `--out`, else `<project>/fvdep-build`) + the cache
  root, before any cache write. -/
  | outDir (out : String)
  /-- U9 P2: each native pin's observation (pin order) + the toolchain's root. -/
  | natives
  /-- U9 P2: the closed view of the native pins (its path back). -/
  | sysview
  /-- U9 R: module `i`'s phase 1 alone + the `.c` it froze + its view's library entries' `.c`. -/
  | phase1 (i : Nat) (req : PhaseReq)
  /-- U9 C: module `i`'s C step over the closed view `view`, `files` (module, bytes), `cmds`. -/
  | cbuild (i : Nat) (view : String) (files : List (String × ByteArray)) (cmds : List (List String))
  /-- U9 O2: `out` created when absent (one `mkdir`; its parent must exist). -/
  | outMake (out : String)
  /-- U9 O2: `<out>/.fvdep-build.lock` held from its answer to the run's end (the interpreter runs
  the rest of the plan inside its scope); `out` re-checked a directory under it. -/
  | outGuard (out : String)
  /-- U9 O2 (1): `<out>/fvdep-build.json` removed (absent: nothing) + `out` synced. -/
  | outRemove (out : String)
  /-- U9 O2 (2) + (3): `<out>/<name>` replaced by `bytes` (U3 F2) in the guarded `out`. -/
  | outPut (out name : String) (bytes : ByteArray)
  /-- U11 L1: the library source's store (`FVDEP_LIBRARY_URL` anchored at the working directory;
  the cache root's `library/v2/<key>`). -/
  | store
  /-- U11 L5: the store lock `<dir>/lock` within `seconds`, held until `storeUnlock` (the
  interpreter releases one still held at the run's end); the store's stale temps go once held. -/
  | storeLock (dir : String) (seconds : Nat)
  /-- U11 L5: the unlock of `dir`'s store lock (its release = the interpreter's: residue
  `workflow-io`). -/
  | storeUnlock (dir : String)
  /-- U11 F1: the head's feed alone — the fetched commit + its `lifecycle-v1.json` bytes (L3's git
  rules). -/
  | feed (source : String) (lim : FvdepCore.Library.Limits)
  /-- U11 L5: `<dir>/lifecycle.json` replaced by `bytes` (U3 F2) in the locked store. -/
  | recordPut (dir : String) (bytes : ByteArray)
  /-- U12 E1: the scanned directory `dir` resolved + checked a searchable directory, + the cache
  root resolved (nothing created). -/
  | place (dir : String)

/-- What a workflow effect answered. -/
inductive Response where
  | dest (r : Except String FvdepCore.Admit.Dest)
  | capture (r : Except String (List (String × ByteArray)))
  | tools (r : Except Cause String)
  | rows (r : Except String (List FvdepCore.Profile.LibModule))
  | closure (r : Except String (List FvdepCore.Oracle.Src))
  | view (r : Except Cause String)
  | leanexport (r : Except Cause ByteArray)
  | barrier (r : Except (FvdepCore.Evidence.Infra × String) ByteArray)
  | phases (r : Except Cause PhaseOut)
  |
  kernels
    (r :
      Except (FvdepCore.Evidence.Infra × String)
        (List
          (FvdepCore.Evidence.Kernel ×
            Except (FvdepCore.Evidence.Infra × String) FvdepCore.Evidence.KernelStatus × String)))
  | clock (t : String)
  | guard (r : GuardObs)
  | evaluate (r : Except Cause ByteArray)
  | adapter (r : Except Cause AdapterObs)
  | frame (r : Except Cause String)
  | outDir (r : Except OutFault OutObs)
  | natives (r : Except Cause (String × List (Option String)))
  | sysview (r : ViewObs)
  | phase1 (r : Except Cause Phase1Out)
  | cbuild (r : Except Cause CBuilt)
  | written (r : Except String Unit)
  | store (r : Except String StoreId)
  | storeLock (r : LockObs)
  | feed (r : Except String (String × ByteArray))
  | place (r : Except PlaceFault Place)

/-- The responses a workflow effect may get: its own kind. -/
def Fits : Eff → Response → Prop
  | .dest _, .dest _ => True
  | .capture _ _, .capture _ => True
  | .tools _, .tools _ => True
  | .rows _, .rows _ => True
  | .closure _ _ _, .closure _ => True
  | .view _ _ _, .view _ => True
  | .leanexport _ _ _ _, .leanexport _ => True
  | .barrier _ _ _, .barrier _ => True
  | .phases _ _, .phases _ => True
  | .kernels _ _ _, .kernels _ => True
  | .clock, .clock _ => True
  | .guard _, .guard _ => True
  | .diffView _ _ _, .view _ => True
  | .diffExport _ _ _ _, .leanexport _ => True
  | .evaluate _ _ _ _ _, .evaluate _ => True
  | .adapter _ _ _ _, .adapter _ => True
  | .frame _ _, .frame _ => True
  | .outDir _, .outDir _ => True
  | .natives, .natives _ => True
  | .sysview, .sysview _ => True
  | .phase1 _ _, .phase1 _ => True
  | .cbuild _ _ _ _, .cbuild _ => True
  | .outMake _, .written _ => True
  | .outGuard _, .guard _ => True
  | .outRemove _, .written _ => True
  | .outPut _ _ _, .written _ => True
  | .store, .store _ => True
  | .storeLock _ _, .storeLock _ => True
  | .storeUnlock _, .written _ => True
  | .feed _ _, .feed _ => True
  | .recordPut _ _, .written _ => True
  | .place _, .place _ => True
  | _, _ => False

/-! Each response kind's payload (`none` = another kind). -/

def Response.dest? : Response → Option (Except String FvdepCore.Admit.Dest)
  | .dest r => some r
  | _ => none

def Response.capture? : Response → Option (Except String (List (String × ByteArray)))
  | .capture r => some r
  | _ => none

def Response.tools? : Response → Option (Except Cause String)
  | .tools r => some r
  | _ => none

def Response.rows? : Response → Option (Except String (List FvdepCore.Profile.LibModule))
  | .rows r => some r
  | _ => none

def Response.closure? : Response → Option (Except String (List FvdepCore.Oracle.Src))
  | .closure r => some r
  | _ => none

def Response.view? : Response → Option (Except Cause String)
  | .view r => some r
  | _ => none

def Response.leanexport? : Response → Option (Except Cause ByteArray)
  | .leanexport r => some r
  | _ => none

def Response.barrier? : Response → Option (Except (FvdepCore.Evidence.Infra × String) ByteArray)
  | .barrier r => some r
  | _ => none

def Response.phases? : Response → Option (Except Cause PhaseOut)
  | .phases r => some r
  | _ => none

def Response.kernels? :
    Response →
      Option
        (Except (FvdepCore.Evidence.Infra × String)
          (List
            (FvdepCore.Evidence.Kernel ×
              Except (FvdepCore.Evidence.Infra × String) FvdepCore.Evidence.KernelStatus × String)))
  | .kernels r => some r
  | _ => none

def Response.clock? : Response → Option String
  | .clock t => some t
  | _ => none

def Response.guard? : Response → Option GuardObs
  | .guard r => some r
  | _ => none

def Response.evaluate? : Response → Option (Except Cause ByteArray)
  | .evaluate r => some r
  | _ => none

def Response.adapter? : Response → Option (Except Cause AdapterObs)
  | .adapter r => some r
  | _ => none

def Response.frame? : Response → Option (Except Cause String)
  | .frame r => some r
  | _ => none

def Response.outDir? : Response → Option (Except OutFault OutObs)
  | .outDir r => some r
  | _ => none

def Response.natives? : Response → Option (Except Cause (String × List (Option String)))
  | .natives r => some r
  | _ => none

def Response.sysview? : Response → Option ViewObs
  | .sysview r => some r
  | _ => none

def Response.phase1? : Response → Option (Except Cause Phase1Out)
  | .phase1 r => some r
  | _ => none

def Response.cbuild? : Response → Option (Except Cause CBuilt)
  | .cbuild r => some r
  | _ => none

def Response.written? : Response → Option (Except String Unit)
  | .written r => some r
  | _ => none

def Response.store? : Response → Option (Except String StoreId)
  | .store r => some r
  | _ => none

def Response.storeLock? : Response → Option LockObs
  | .storeLock r => some r
  | _ => none

def Response.feed? : Response → Option (Except String (String × ByteArray))
  | .feed r => some r
  | _ => none

def Response.place? : Response → Option (Except PlaceFault Place)
  | .place r => some r
  | _ => none

end FvdepCore.Workflow

namespace FvdepCore.Grow

/-- S1: the state root as `lstat` saw it — a directory, absent, anything else (a link included:
never followed), or a fault (its reason). -/
inductive RootKind where
  | dir
  | absent
  | other
  | fault (why : String)
  deriving DecidableEq, Repr

/-- S3: a lock file as taken (`flock`, non-blocking; created empty when absent, never removed) —
held (until its `unlock` or the run's end), held elsewhere, or a fault (its reason). -/
inductive LockObs where
  | held
  | busy
  | fault (why : String)
  deriving DecidableEq, Repr

/-- I7: one `curl` run as observed — it could not start (its reason), or ran: its exit code (`none`
= a signal ended it), whether the backstop killed its process group (past its time or output
bound), stdout (the written status) + stderr's head. -/
inductive HttpObs where
  | unstarted (why : String)
  | ran (exit : Option Nat) (killed : Bool) (out err : ByteArray)

/-- G1: one `git` run as observed — it could not start (its reason), or ran: its exit code (`none`
= a signal ended it), whether its deadline killed its process group, stdout (at most its cap),
whether stdout passed that cap (the group killed) + stderr's first 4 KiB. -/
inductive GitObs where
  | unstarted (why : String)
  | ran (exit : Option Nat) (timedOut : Bool) (out : ByteArray) (over : Bool) (err : ByteArray)

/-- A2: an immutable file's publish — created (written once), present (U5 S1's read of what lies
there, at most the bytes' size: nothing written), or a fault. -/
inductive PubObs where
  | created
  | present (o : FvdepCore.Project.FileObs)
  | fault (why : String)

/-- F3: one entry of a listed directory — its name (bytes, as `readdir` gave it), its type as
`fstatat` saw it without following a link, its size. -/
structure DirEntry where
  name : List UInt8
  kind : FvdepCore.Phase.Kind
  bytes : Nat
  deriving DecidableEq, Repr

/-- F3: a directory below the root as listed — absent (it or a directory on its way), not a
directory (it or one on its way a link or another non-directory), more entries than the cap, a
fault (its reason), or its entries. -/
inductive Listing where
  | absent
  | notDir
  | over
  | fault (why : String)
  | entries (es : List DirEntry)

/-- `fvdep-grow`'s own effects (contract `docs/contracts/U13-growth.md`; residues `growth-io` +
`http`). -/
inductive Eff where
  /-- S1: `FVDEP_GROWTH_STATE`'s value (`none` = unset). -/
  | setting
  /-- S1: the state root examined (`lstat`, never followed). -/
  | examine (root : String)
  /-- S1: the absent state root created (one `mkdir`, mode 0750; its parent must exist). -/
  | mkroot (root : String)
  /-- B6: the clock (POSIX seconds). -/
  | now
  /-- S3: the lock file `path` taken, non-blocking (created empty when absent). -/
  | lock (path : String)
  /-- S3: the lock of `path` released. -/
  | unlock (path : String)
  /-- F2: `<root>/state.json` replaced by `bytes` (U3 F2, mode 0644). -/
  | putState (root : String) (bytes : ByteArray)
  /-- F1: `statvfs(path)`'s free bytes for an unprivileged writer (`f_bavail · f_frsize`). -/
  | free (path : String)
  /-- A2: a fresh staging directory `<root>/stage/<unique>/` (`stage/` + it mode 0700), its
  `.owner` lock held until `unstage` or the run's end; the answer = `<unique>`. -/
  | stage (root : String)
  /-- A2: the staging directory `dir` removed (its files, then itself), then its `.owner` lock
  released. -/
  | unstage (dir : String)
  /-- I7: one `curl` request of `url` into `<dir>/answer` (an earlier answer removed first): at
  most `cap` bytes, `secs` seconds. -/
  | http (url : String) (cap secs : Nat) (dir : String)
  /-- K2: the monotonic clock (milliseconds). -/
  | mono
  /-- A2: the immutable file `<dir>/<name>` published once — absent = written (temp, fsync,
  rename, directory fsync; mode 0644; `dir` created when absent, mode 0750); present = read back,
  nothing written. -/
  | publish (dir name : String) (bytes : ByteArray)
  /-- F3: every staging + admission directory under `<root>` whose `.owner` lock is free
  removed. -/
  | sweep (root : String)
  /-- G1: one `git` run, stdin empty — `args` = its whole argv after `git` (the plan's: G1's
  options first), the environment = `Base.env repo` (U5b L3's list for the local repository
  `repo` + `GIT_NO_REPLACE_OBJECTS=1`), at most `cap` bytes of stdout, `secs` seconds. -/
  | git (repo : String) (args : List String) (cap secs : Nat)
  /-- F3: `<root>/<rel>` listed: `root` opened, each component of `rel` opened below it without
  following a link, its names (more than `cap` = `over`), each `fstatat`ed without following. -/
  | list (root : String) (rel : List String) (cap : Nat)
  /-- A3: `<root>/<rel>` removed, never through a link — a link or another non-directory on the
  way, or a link or a special file at its end = a fault; absent = nothing; a directory = removed
  whole (its links removed themselves), a regular file = unlinked. -/
  | remove (root : String) (rel : List String)
  /-- A3: each component of `<root>/<rel>` a directory — present = kept; absent = created (mode
  0700), then its parent `fsync`'d; a link or another kind = a fault. -/
  | mkdir (root : String) (rel : List String)
  /-- A3: `<root>/<rel>/<name>` = `bytes` (U3 F2's replace: temp, fsync, rename, directory fsync),
  then mode 0600. -/
  | put (root : String) (rel : List String) (name : String) (bytes : ByteArray)
  /-- A5: a fresh admission directory `<root>/admit/<n>-<unique>/` (`admit/` + it mode 0700), its
  `.owner` lock held until `unstage` or the run's end; the answer = `<n>-<unique>`. -/
  | admitDir (root : String) (n : Nat)
  /-- A5 + F3: attempt `n`'s leftover admission directories removed — each `<root>/admit/<n>-…`
  entry (not dot-led, not a link) whose `.owner` lock is free. -/
  | reclaim (root : String) (n : Nat)
  /-- A5: the cache root of the admission effects that follow (`FVDEP_CACHE`'s place) = `dir`. -/
  | admitCache (dir : String)

/-- What a growth effect answered. -/
inductive Response where
  | setting (v : Option String)
  | examine (k : RootKind)
  | now (t : Nat)
  | lock (r : LockObs)
  | written (r : Except String Unit)
  | free (r : Except String Nat)
  | staged (r : Except String String)
  | http (o : HttpObs)
  | mono (ms : Nat)
  | published (o : PubObs)
  | git (o : GitObs)
  | listed (l : Listing)

/-- The responses a growth effect may get: its own kind. -/
def Fits : Eff → Response → Prop
  | .setting, .setting _ => True
  | .examine _, .examine _ => True
  | .mkroot _, .written _ => True
  | .now, .now _ => True
  | .lock _, .lock _ => True
  | .unlock _, .written _ => True
  | .putState _ _, .written _ => True
  | .free _, .free _ => True
  | .stage _, .staged _ => True
  | .unstage _, .written _ => True
  | .http _ _ _ _, .http _ => True
  | .mono, .mono _ => True
  | .publish _ _ _, .published _ => True
  | .sweep _, .written _ => True
  | .git _ _ _ _, .git _ => True
  | .list _ _ _, .listed _ => True
  | .remove _ _, .written _ => True
  | .mkdir _ _, .written _ => True
  | .put _ _ _ _, .written _ => True
  | .admitDir _ _, .staged _ => True
  | .reclaim _ _, .written _ => True
  | .admitCache _, .written _ => True
  | _, _ => False

/-! Each response kind's payload (`none` = another kind). -/

def Response.setting? : Response → Option (Option String)
  | .setting v => some v
  | _ => none

def Response.examine? : Response → Option RootKind
  | .examine k => some k
  | _ => none

def Response.now? : Response → Option Nat
  | .now t => some t
  | _ => none

def Response.lock? : Response → Option LockObs
  | .lock r => some r
  | _ => none

def Response.written? : Response → Option (Except String Unit)
  | .written r => some r
  | _ => none

def Response.free? : Response → Option (Except String Nat)
  | .free r => some r
  | _ => none

def Response.staged? : Response → Option (Except String String)
  | .staged r => some r
  | _ => none

def Response.http? : Response → Option HttpObs
  | .http o => some o
  | _ => none

def Response.mono? : Response → Option Nat
  | .mono t => some t
  | _ => none

def Response.published? : Response → Option PubObs
  | .published o => some o
  | _ => none

def Response.git? : Response → Option GitObs
  | .git o => some o
  | _ => none

def Response.listed? : Response → Option Listing
  | .listed l => some l
  | _ => none

end FvdepCore.Grow

namespace FvdepCore

/-- The project files fvdep writes (Decisions `Data formats`; `index` = a library working copy's
`index.json`, contract U4 C1; `lifecycle` = its `lifecycle-v1.json`, U11 A3). -/
inductive ProjectFile where
  | lock
  | manifest
  | index
  | lifecycle
  deriving DecidableEq, Repr

/-- One effect. Output writes have no failure response: a failed write of fvdep's own output
interrupts the run (`docs/interface.md` §2: exit 2). An ordinary file failure is an `Except` the
plan handles. -/
inductive Eff where
  | out (s : String)
  | err (s : String)
  | read (f : ProjectFile)
  | replace (f : ProjectFile) (bytes : ByteArray)
  /-- U4 C1: is the working directory a library working copy (`lean-toolchain` +
  `Fvdep/Registry.lean`), + `lean-toolchain`'s bytes. -/
  | probe
  /-- U4 C1 `libraryFacts`: build the working copy afresh, load it, observe it. -/
  | libraryFacts
  /-- U4 C1 `replay`: the kernel over every declaration of the loaded library. -/
  | replay
  /-- U5b P1: `fvdep.toml` as `lstat` sees it in `--project <dir>`, else in each ancestor of the
  working directory, nearest first. -/
  | project (explicit : Option String)
  /-- U8 Q2: the project file `name` in `dir` (U5 S1's `openat` + `fstat`; at most `cap` bytes:
  more = `tooLarge`). -/
  | file (dir name : String) (cap : Nat)
  /-- U3 T1: Lake's parse of `fvdep.toml`'s text, then `ofLake`. -/
  | parse (text : String)
  /-- U5b L: the snapshot of `pin` (`none` = the source's head) under the library limits. -/
  | snapshot (pin : Option String) (lim : FvdepCore.Library.Limits)
  /-- U5b E2 + K2: the library modules `roots` reach in the served tree (sources + imports). -/
  | closure (tree : String) (roots : List String)
  /-- U5b O1 + K: T1's tools, the closure of `roots` filled, one view (its handle back). -/
  | view (tree : String) (roots : List String)
  /-- U5b E3–E4 + U5 P4: an export step over the view `view`. -/
  | leanexport (view : String) (imports roots : List String)
  /-- U5b V1: stdin to its end, at most `cap` bytes. -/
  | stdin (cap : Nat)
  /-- U5b V3: the evaluation step over the view `view` (`driver` + `requests`, `seconds`). -/
  | evaluate (view : String) (driver : String) (requests : ByteArray) (seconds : Nat)
  /-- Bytes on stdout (the oracle's replies). -/
  | outBytes (b : ByteArray)
  /-- `fvdep admit`'s effects (contract U7 Part B). -/
  | admit (e : FvdepCore.Admit.Eff)
  /-- The project workflow's effects (contract U8). -/
  | workflow (e : FvdepCore.Workflow.Eff)
  /-- `fvdep-grow`'s effects (contract U13). -/
  | grow (e : FvdepCore.Grow.Eff)

/-- What an effect answered. -/
inductive Response where
  | done
  | read (r : Except String (Option ByteArray))
  | replace (r : Except String Unit)
  /-- `none` = no library working copy here; `some` = `lean-toolchain`'s bytes. -/
  | probe (r : Except String (Option ByteArray))
  | facts (r : Except FvdepCore.Index.FactsFailure FvdepCore.Index.Observed)
  | replay (r : Except String FvdepCore.Index.KernelReplay)
  | project (seen : FvdepCore.Project.Seen)
  | file (r : FvdepCore.Project.FileObs)
  | parse (r : Except FvdepCore.Manifest.ParseError FvdepCore.Manifest.Tree)
  | snapshot (r : Except FvdepCore.Library.Refusal FvdepCore.Oracle.Snap)
  | closure (r : Except String (List FvdepCore.Oracle.Src))
  | view (r : Except FvdepCore.Oracle.Cause String)
  | leanexport (r : Except FvdepCore.Oracle.Cause ByteArray)
  | stdin (r : FvdepCore.Oracle.FileRead)
  | evaluate (r : Except FvdepCore.Oracle.Cause ByteArray)
  | admit (r : FvdepCore.Admit.Response)
  | workflow (r : FvdepCore.Workflow.Response)
  | grow (r : FvdepCore.Grow.Response)

/-- The responses an effect may get: `done` for an output write, a read result for a read, a
replace result for a replace, an observation effect's own kind for it. -/
def Fits : Eff → Response → Prop
  | .out _, .done | .err _, .done => True
  | .read _, .read _ => True
  | .replace _ _, .replace _ => True
  | .probe, .probe _ => True
  | .libraryFacts, .facts _ => True
  | .replay, .replay _ => True
  | .project _, .project _ => True
  | .file _ _ _, .file _ => True
  | .parse _, .parse _ => True
  | .snapshot _ _, .snapshot _ => True
  | .closure _ _, .closure _ => True
  | .view _ _, .view _ => True
  | .leanexport _ _ _, .leanexport _ => True
  | .stdin _, .stdin _ => True
  | .evaluate _ _ _ _, .evaluate _ => True
  | .outBytes _, .done => True
  | .admit e, .admit r => FvdepCore.Admit.Fits e r
  | .workflow e, .workflow r => FvdepCore.Workflow.Fits e r
  | .grow e, .grow r => FvdepCore.Grow.Fits e r
  | _, _ => False

/-- A program over `Eff`: a result, or one effect + what to do with its response. -/
inductive Plan (α : Type) where
  | pure (a : α)
  | step (e : Eff) (k : Response → Plan α)

namespace Plan

def bind {α β : Type} : Plan α → (α → Plan β) → Plan β
  | .pure a, f => f a
  | .step e k, f => .step e fun r => bind (k r) f

instance : Monad Plan where
  pure := .pure
  bind := bind

/-- `Runs p evs r`: running `p` may perform exactly the effects of `evs`, each getting the response
beside it (any response that fits), and end with `r`: `some a` when it completes, `none` when
interrupted (a failed output write, a signal) after that prefix. -/
inductive Runs {α : Type} : Plan α → List (Eff × Response) → Option α → Prop where
  | done (a : α) : Runs (.pure a) [] (some a)
  | stop (e : Eff) (k : Response → Plan α) : Runs (.step e k) [] none
  |
  step (e : Eff) (k : Response → Plan α) (resp : Response) (evs : List (Eff × Response))
    (r : Option α) : Fits e resp → Runs (k resp) evs r → Runs (.step e k) ((e, resp) :: evs) r

/-- A finished plan: no effect, its value. -/
theorem runs_pure_iff {α : Type} (a : α) (evs : List (Eff × Response)) (r : Option α) :
    Runs (.pure a) evs r ↔ evs = [] ∧ r = some a := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact .done a

/-- One step: interrupted before the effect, or the effect with a fitting response, then the
rest. -/
theorem runs_step_iff {α : Type} (e : Eff) (k : Response → Plan α) (evs : List (Eff × Response))
    (r : Option α) :
    Runs (.step e k) evs r ↔
      evs = [] ∧ r = none ∨
        ∃ resp rest, evs = (e, resp) :: rest ∧ Fits e resp ∧ Runs (k resp) rest r := by
  constructor
  · intro h
    cases h with
    | stop => exact .inl ⟨rfl, rfl⟩
    | step _ _ resp rest _ hf hr => exact .inr ⟨resp, rest, rfl, hf, hr⟩
  · rintro (⟨rfl, rfl⟩ | ⟨resp, rest, rfl, hf, hr⟩)
    · exact .stop e k
    · exact .step e k resp rest r hf hr

theorem fits_out (s : String) (resp : Response) : Fits (.out s) resp ↔ resp = .done := by
  cases resp <;> simp [Fits]

theorem fits_err (s : String) (resp : Response) : Fits (.err s) resp ↔ resp = .done := by
  cases resp <;> simp [Fits]

theorem fits_outBytes (b : ByteArray) (resp : Response) :
    Fits (.outBytes b) resp ↔ resp = .done := by cases resp <;> simp [Fits]

/-- A completed run of `p >>= f` = a completed run of `p`, then a completed run of `f` on its
value. -/
theorem runs_bind_some {α β : Type} (p : Plan α) (f : α → Plan β) (evs : List (Eff × Response))
    (b : β) :
    Runs (p.bind f) evs (some b) ↔
      ∃ evs₁ evs₂ a, evs = evs₁ ++ evs₂ ∧ Runs p evs₁ (some a) ∧ Runs (f a) evs₂ (some b) := by
  induction p generalizing evs with
  | pure a =>
    constructor
    · intro h
      exact ⟨[], evs, a, rfl, .done a, h⟩
    · rintro ⟨e₁, e₂, a', rfl, hp, hf⟩
      cases hp
      exact hf
  | step e k ih =>
    constructor
    · intro h
      cases h with
      | step _ _ resp rest _ hf
        hr =>
        obtain ⟨e₁, e₂, a, rfl, hp, hq⟩ := (ih resp rest).mp hr
        exact ⟨(e, resp) :: e₁, e₂, a, rfl, .step e k resp e₁ (some a) hf hp, hq⟩
    · rintro ⟨e₁, e₂, a, rfl, hp, hq⟩
      cases hp with
      | step _ _ resp rest _ hf hr =>
        exact
          .step e _ resp (rest ++ e₂) (some b) hf
            ((ih resp (rest ++ e₂)).mpr ⟨rest, e₂, a, rfl, hr, hq⟩)

/-- An interrupted run of `p >>= f` = an interrupted run of `p`, or a completed run of `p` followed
by an interrupted run of `f` on its value. -/
theorem runs_bind_none {α β : Type} (p : Plan α) (f : α → Plan β) (evs : List (Eff × Response)) :
    Runs (p.bind f) evs none ↔
      Runs p evs none ∨
        ∃ evs₁ evs₂ a, evs = evs₁ ++ evs₂ ∧ Runs p evs₁ (some a) ∧ Runs (f a) evs₂ none := by
  induction p generalizing evs with
  | pure a =>
    constructor
    · intro h
      exact .inr ⟨[], evs, a, rfl, .done a, h⟩
    · rintro (hp | ⟨e₁, e₂, a', rfl, hp, hf⟩)
      · cases hp
      · cases hp
        exact hf
  | step e k ih =>
    constructor
    · intro h
      cases h with
      | stop => exact .inl (.stop e k)
      | step _ _ resp rest _ hf
        hr =>
        rcases (ih resp rest).mp hr with hp | ⟨e₁, e₂, a, rfl, hp, hq⟩
        · exact .inl (.step e k resp rest none hf hp)
        · exact .inr ⟨(e, resp) :: e₁, e₂, a, rfl, .step e k resp e₁ (some a) hf hp, hq⟩
    · rintro (hp | ⟨e₁, e₂, a, rfl, hp, hq⟩)
      · cases hp with
        | stop => exact .stop e _
        | step _ _ resp rest _ hf hr =>
          exact .step e _ resp rest none hf ((ih resp rest).mpr (.inl hr))
      · cases hp with
        | step _ _ resp rest _ hf hr =>
          exact
            .step e _ resp (rest ++ e₂) none hf
              ((ih resp (rest ++ e₂)).mpr (.inr ⟨rest, e₂, a, rfl, hr, hq⟩))

end Plan

end FvdepCore

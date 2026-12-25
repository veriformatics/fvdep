import FvdepCore.Hash.Frame
import FvdepCore.Json.Decode
import FvdepCore.Json.Print
import FvdepCore.Judge.Kernel

/-! K5 (contract `docs/contracts/U7-judge.md` Part B K5): one command's memo of kernel answers —
keyed by the complete invocation context, the kernel + the staged e2's digest; a completed status
alone is kept, the first one recorded per key answers it. K5b: admission's accepted answers kept
across commands, one file per key. -/

namespace FvdepCore.Judge

open FvdepCore.Evidence FvdepCore.Sandbox

/-- One kernel run's complete invocation context: the verification profile's id (the rules this
fvdep reads a run by), T1's installation fingerprint, the kernel's pinned binary digest, the step it
runs (`kernelSpec`: mounts, environment, argv, tmpfs sizes), its step limits (the deadline among
them), the staged config's digest (NanoDa's; empty for none) + the package's identity of the
invocation (its version + sources, pins, arguments, limits, rules, launcher) — the profile's id
alone is no key (an override changes the rest). -/
structure Invocation where
  profile : String
  fingerprint : String
  pin : String
  spec : FvdepCore.Sandbox.Spec
  limits : FvdepCore.Sandbox.Limits
  config : String
  identity : String
  deriving DecidableEq

/-- K5's key. -/
structure ReuseKey where
  invocation : Invocation
  kernel : Kernel
  e2 : String
  deriving DecidableEq

/-- A kernel's answer: its result + the observation it was read from (a hit hands the package that
observation again: the same result). -/
abbrev Answer := KResult × FvaRecheck.Observation

/-- Completed statuses alone are recordable: infrastructure + a timeout are never reused. -/
def recordable : KResult → Bool
  | .status .accept | .status .reject | .status .crash | .status (.decline _) => true
  | .status (.timeout _) | .infra .. => false

/-- One command's memo: the recorded answers in their order. -/
abbrev Memo := List (ReuseKey × Answer)

def Memo.lookup (m : Memo) (k : ReuseKey) : Option Answer := (m.find? (·.1 == k)).map (·.2)

/-- A run's answer recorded once: an unrecordable result or a key already answered leaves `m`. -/
def Memo.record (m : Memo) (k : ReuseKey) (a : Answer) : Memo :=
  if recordable a.1 && (m.lookup k).isNone then m ++ [(k, a)] else m

/-- The memo a command's answers build, in order: each an actual pinned run's, or the accept K5b's
store kept for its key. -/
def Memo.ofEvents (es : List (ReuseKey × Answer)) : Memo :=
  es.foldl (fun m e => m.record e.1 e.2) []

/-! ## K5b: accepted answers across commands -/

/-- A key as lists of texts: its texts + numbers, the two optional caps, the step's binds,
environment + arguments. -/
def ReuseKey.tables (k : ReuseKey) : List (List String) :=
  let i := k.invocation
  let l := i.limits
  [[i.profile, i.fingerprint, i.pin, i.config, i.identity, kernelBin k.kernel, k.e2, num l.deadline,
      num l.workBytes, num l.tmpBytes, num l.diagnosticBytes, num l.frameBytes,
      num i.spec.workBytes, num i.spec.tmpBytes],
    l.fileBytes.toList.map num, l.exportBytes.toList.map num,
    i.spec.ro.flatMap fun b => [b.1, b.2.path], i.spec.env.flatMap fun e => [e.1, e.2], i.spec.argv]

/-- The key's bytes: `tables` as a canonical JSON text. -/
def ReuseKey.bytes (k : ReuseKey) : ByteArray :=
  FvdepCore.Json.print (.arr (k.tables.map fun t => .arr (t.map .str)))

/-- The lists of texts a JSON text holds. -/
def tablesOf (b : ByteArray) : Option (List (List String)) :=
  match FvdepCore.Json.decode b with
  | .ok (.arr ts) =>
    ts.mapM fun
      | .arr xs => xs.mapM (·.asStr?)
      | _ => none
  | _ => none

/-- What a kept accept hands the package: exit 0 with the stdout kept, nothing past stderr's
notes. -/
def keptAccept (out : ByteArray) : FvaRecheck.Observation :=
  { «end» := .exited 0, out := keptOf out.data.toList true, err := keptOf [] true, wallMs := 0 }

/-- K2's result of `o` under `k`'s own deadline. -/
def ReuseKey.judge (k : ReuseKey) (o : FvaRecheck.Observation) : KResult :=
  kernelStatus k.kernel k.invocation.limits.deadline o

/-- A kept file read for `k`: it answers when it holds `k`'s own bytes, they name `k` in full + its
stdout is `k`'s kernel accepting under K2's table; every other file = no answer. -/
def keptRead (k : ReuseKey) (b : ByteArray) : Option FvaRecheck.Observation :=
  match FvdepCore.Hash.unframe b with
  | some (t, [(a, key), (c, out)]) =>
    if
        t = FvdepCore.Hash.Tag.verdict.spelling ∧
          a = "key" ∧
          c = "out" ∧
          key = k.bytes ∧
          tablesOf key = some k.tables ∧ k.judge (keptAccept out) = .status .accept then
      some (keptAccept out)
    else none
  | _ => none

/-- The file that keeps `o`, `k`'s answer: an accept alone, + one `keptRead` answers `k` with. -/
def keptWrite (k : ReuseKey) (o : FvaRecheck.Observation) : Option ByteArray :=
  let b :=
    FvdepCore.Hash.frame FvdepCore.Hash.Tag.verdict.spelling
      [("key", k.bytes), ("out", o.out.bytes)]
  if k.judge o = .status .accept ∧ (keptRead k b).isSome then some b else none

end FvdepCore.Judge

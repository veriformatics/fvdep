import FvaRecheck.Run
import FvdepCore.Evidence
import FvdepCore.Index.Command
import FvdepCore.Phase
import FvdepCore.Profile.Check
import FvdepCore.Sandbox

/-! U7 K (contract `docs/contracts/U7-judge.md` K1–K3): one kernel step's layout (K1), its status
(K2: the shared package `fvaRecheck`'s classifier over K2's rules) + NanoDa's config (K3). Pure;
the step itself = U5's runner (residue `sandbox-spawn`), the kernels' own verdicts = residue
`kernels`. -/

namespace FvdepCore.Judge

open FvdepCore.Evidence FvdepCore.Phase FvdepCore.Sandbox

/-! ## K1 -/

/-- K1's export path inside the step (the staged e2). -/
def e2Path : String := "/fvaRecheck/src/export"

/-- K1's NanoDa config path inside the step. -/
def nanodaPath : String := "/fvaRecheck/src/nanoda.config"

/-- K1 + K4: a kernel's binary under the toolchain's `bin`. -/
def kernelBin : Kernel → String
  | .lean => "leanchecker"
  | .conLeche => "con-leche"
  | .nanoda => "nanoda_bin"

/-- K1: a kernel's command with its binary at `bin`. -/
def kernelArgvAt (bin : String) (threads : Nat) (k : Kernel) : List String :=
  bin ::
    match k with
    | .lean => ["--from-export", e2Path]
    | .conLeche => ["--verified", "--jobs=" ++ num threads, e2Path]
    | .nanoda => [nanodaPath]

/-- K1: a kernel's binary inside the step = under the toolchain's `bin` at `/fvdep/sysroot`. -/
def kernelPath (k : Kernel) : String := "/fvdep/sysroot/bin/" ++ kernelBin k

/-- K1: a kernel's command. -/
def kernelArgv (threads : Nat) (k : Kernel) : List String := kernelArgvAt (kernelPath k) threads k

/-- D3: a stub kernel's binary inside the step = staged beside e2 (a test seam; never PROVEN). -/
def stubPath (k : Kernel) : String := "/fvaRecheck/src/stub-" ++ kernelBin k

/-- K1: one kernel step — the toolchain at `/fvdep/sysroot`, the helper at `/fvdep/step`, the
package's stage (e2 + NanoDa's config) at `/fvaRecheck/src`, the path its arguments name, + at
`/fvdep/src`, every step's working directory (U5 R1); nothing else (no project or proof view); the
environment = `LEAN_ABORT_ON_PANIC=1` alone; the helper's per-file cap, then the kernel's command
(its binary at `bin`: the toolchain's, or D3's stub). -/
def kernelSpec (sysroot step src : String) (lim : Limits) (threads : Nat) (k : Kernel)
    (bin : String := kernelPath k) : Spec :=
  { ro := [(sysroot, .sysroot), (step, .step), (src, .src), (src, .recheck)]
    env := [("LEAN_ABORT_ON_PANIC", "1")]
    workBytes := lim.workBytes
    tmpBytes := lim.tmpBytes
    argv := ["--file-bytes", num lim.fileCap, "--"] ++ kernelArgvAt bin threads k }

/-! ## K2 -/

/-- K2's view of the step's frame: unreadable, over its cap, or the child's status + the data files
it carried + whether a tmpfs was full in the helper's sample after the child. -/
inductive KFrame where
  | invalid
  | overflow
  | ok (child : Child) (files : Nat) (full : Bool)
  deriving DecidableEq, Repr

/-- K2's input: one kernel step as U5 observed it + the two streams as kept (`whole` = no byte
dropped from either) + the step's deadline in seconds. -/
structure KernelRun where
  outcome : Outcome
  frame : KFrame
  stdout : ByteArray
  stderr : ByteArray
  whole : Bool
  deadline : Nat

/-- K2's result: infrastructure (exit 2, never a verdict) or the kernel's status (U2's). -/
inductive KResult where
  | infra (code : Infra) (detail : String)
  | status (s : KernelStatus)
  deriving DecidableEq, Repr

/-- A result without its texts (the claims' view: the details = tested presentation). -/
inductive KShape where
  | infra (code : Infra)
  | accept
  | reject
  | crash
  | timeout (seconds : Nat)
  | decline
  deriving DecidableEq, Repr

def KResult.shape : KResult → KShape
  | .infra c _ => .infra c
  | .status .accept => .accept
  | .status .reject => .reject
  | .status .crash => .crash
  | .status (.timeout s) => .timeout s
  | .status (.decline _) => .decline

/-- `b`'s bytes = `s`'s UTF-8. -/
def bytesAre (s : String) (b : ByteArray) : Bool := b.data.toList == s.toUTF8.data.toList

/-- `b`'s bytes begin with `p`'s UTF-8. -/
def bytesStart (p : String) (b : ByteArray) : Bool := p.toUTF8.data.toList.isPrefixOf b.data.toList

def isDigitByte (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

def leanAccept : String := "Lean default kernel accepts the solution\n"

def leanReject : String := "Lean default kernel rejects the solution: "

def quotReject : String := "Quotient post-check rejects the solution: "

def conAcceptHead : String := "con-leche: accepted "

def conAcceptTail : String := " declarations (--verified)\n"

def conReject : String := "con-leche: invalid:"

def conDecline : String := "con-leche: not implemented yet:"

/-- con-leche's decline while it reads the export (`conDecline` = while it checks). -/
def conDeclined : String := "con-leche: declined:"

/-- con-leche's name on each of its stderr lines. -/
def conHead : String := "con-leche: "

/-- con-leche's receipt after `conHead` + a count: the records it moved ahead of the pinned `Nat`
operations they ground, then their names. -/
def conHoist : String := " declarations hoisted ahead of the pinned Nat operations they ground: "

/-- con-leche's run statistics (phases, workers, peak memory, slowest checks): stderr lines ahead
of its verdict's, each beginning so. -/
def conStats : String := "con-leche: stats:"

def nanodaReject : String := "Error: export file declares unpermitted axiom"

/-- The bytes after the first LF (`none`: no LF). -/
def afterLf : List UInt8 → Option (List UInt8)
  | [] => none
  | b :: rest => if b == 10 then some rest else afterLf rest

theorem afterLf_length : ∀ {xs rest : List UInt8}, afterLf xs = some rest → rest.length < xs.length
  | [], _, h => nomatch h
  | b :: xs, rest, h => by
    unfold afterLf at h
    split at h
    · cases h
      exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (afterLf_length h)

/-- A stream beginning with con-leche's receipt (`conHoist` after one or more decimal digits). -/
def isReceipt (xs : List UInt8) : Bool :=
  let r := xs.drop conHead.toUTF8.data.toList.length
  conHead.toUTF8.data.toList.isPrefixOf xs && !(r.takeWhile isDigitByte).isEmpty &&
    conHoist.toUTF8.data.toList.isPrefixOf (r.dropWhile isDigitByte)

/-- con-leche's stderr after its notes: the leading lines that are its receipt or its statistics +
end at their LF dropped. -/
def skipNotes (xs : List UInt8) : List UInt8 :=
  if conStats.toUTF8.data.toList.isPrefixOf xs || isReceipt xs then
    match h : afterLf xs with
    | some rest =>
      have := afterLf_length h
      skipNotes rest
    | none => xs
  else xs
termination_by xs.length

/-- con-leche's accept line: `con-leche: accepted <N> declarations (--verified)` + LF, N = one or
more decimal digits. -/
def isConAccept (b : ByteArray) : Bool :=
  let xs := b.data.toList
  let p := conAcceptHead.toUTF8.data.toList
  let q := conAcceptTail.toUTF8.data.toList
  p.isPrefixOf xs && q.isSuffixOf xs && p.length + q.length < xs.length &&
    ((xs.drop p.length).take (xs.length - p.length - q.length)).all isDigitByte

/-- A stream's lines, split at LF in bytes (each line decoded alone: a later invalid byte never
re-decodes an earlier line). -/
def splitLf : List UInt8 → List (List UInt8)
  | [] => [[]]
  | b :: rest =>
    if b == 10 then [] :: splitLf rest
    else
      match splitLf rest with
      | l :: ls => (b :: l) :: ls
      | [] => [[b]]

def lineText (l : List UInt8) : String :=
  FvdepCore.Index.Command.textOfBytes (ByteArray.mk l.toArray)

/-- A decline's detail: the kernel's first stderr line after its notes, its run time (` t=…`)
cut — two equal declines must compare equal (U2's conflict check, K5's reuse) —, at most 1,024
bytes. -/
def declineDetail (err : ByteArray) : String :=
  let l := lineText ((splitLf (skipNotes err.data.toList)).headD [])
  let core :=
    match l.splitOn " t=" with
    | [] => l
    | [x] => x
    | parts => " t=".intercalate parts.dropLast
  FvdepCore.Profile.cutDetail core

/-! ### Through `fvaRecheck`

The shared package judges a run from its end + its two streams under a kernel's rules: K2's table as
rules, U5's observation as its `End` (`setup` = U5's setup failures, `protocol` = fvdep's own frame
checks: the two infrastructure codes, each with its text). -/

/-- The bytes a rule compares with. -/
def ruleBytes (s : String) : List UInt8 := s.toUTF8.data.toList

/-- K2's per-kernel table as the package's rules (first match wins; none = crash): accept (exit 0,
both streams whole, stdout exactly the kernel's accept, stderr empty), reject (exit 1, the
kernel's rejection first on its stream), con-leche's decline (exit 2; its detail =
`declineDetail`, read apart). con-leche's stderr reaches the rules after its notes. -/
def rulesOf : Kernel → List FvaRecheck.Rule
  | .lean =>
    [⟨[0],
        [.complete .out, .complete .err, .eq .out .whole (ruleBytes leanAccept),
          .eq .err .whole []],
        .accept⟩,
      ⟨[1], [.prefixAny .out .whole [ruleBytes leanReject, ruleBytes (leanAccept ++ quotReject)]],
        .reject⟩]
  | .conLeche =>
    [⟨[0],
        [.complete .out, .complete .err,
          .digitsBetween .out .whole (ruleBytes conAcceptHead) (ruleBytes conAcceptTail),
          .eq .err .whole []],
        .accept⟩,
      ⟨[1], [.prefixAny .err .whole [ruleBytes conReject]], .reject⟩,
      ⟨[2], [.prefixAny .err .whole [ruleBytes conDecline, ruleBytes conDeclined]],
        .decline { source := .none }⟩]
  | .nanoda =>
    [⟨[0], [.complete .out, .complete .err, .eq .out .whole [], .eq .err .whole []], .accept⟩,
      ⟨[1], [.prefixAny .err .whole [ruleBytes nanodaReject]], .reject⟩]

/-- K2's order before the table, as the package's end of a run: U5's setup + protocol failures, the
deadline, an unreadable or over-cap frame, a status the helper contradicts, a data file, a full
tmpfs, a child that never started; a signal = its exit code past 128. -/
def endOf (r : KernelRun) : FvaRecheck.End :=
  match r.outcome with
  | .setupFailed d => .setup d
  | .protocol => .setup "the step reported two exit codes"
  | .timedOut => .timedOut
  | .exited n =>
    match r.frame with
    | .invalid => .protocol "the step helper failed"
    | .overflow => .protocol "the step's outputs exceeded their cap"
    | .ok child files full =>
      if child.helperExit != n then .protocol "the step helper failed"
      else
        if files != 0 then .protocol "the kernel step wrote a file"
        else
          if full then .protocol "the step exceeded a size cap"
          else
            match child with
            | .notStarted why => .protocol s!"the step did not start: {why}"
            | .signaled s => .exited (128 + s)
            | .exited c => .exited c

/-- A stream as the package keeps it: its bytes, whole when no byte was dropped. -/
def keptOf (b : List UInt8) (whole : Bool) : FvaRecheck.Kept :=
  { bytes := ⟨b.toArray⟩, total := b.length, complete := whole }

/-- con-leche's stderr past its notes; the other kernels' as it is. -/
def pastNotes (k : Kernel) (err : ByteArray) : List UInt8 :=
  match k with
  | .conLeche => skipNotes err.data.toList
  | _ => err.data.toList

/-- One kernel run as the package reads it; its wall-clock (ms) + largest resident set (KiB) are
measures, never judged. -/
def observationOf (k : Kernel) (r : KernelRun) (ms kib : Nat) : FvaRecheck.Observation :=
  { «end» := endOf r
    out := keptOf r.stdout.data.toList r.whole
    err := keptOf (pastNotes k r.stderr) r.whole
    wallMs := ms
    statusRecords := (num kib).toUTF8 }

/-- K2's result from an observation + the status the package gave it; `deadline` = the step's. -/
def resultOf (deadline : Nat) (o : FvaRecheck.Observation) (s : Option FvaRecheck.Status) :
    KResult :=
  match o.end with
  | .setup d => .infra .sandboxSetup d
  | .protocol d => .infra .io d
  | .timedOut | .exited _ =>
    match s with
    | some .accept => .status .accept
    | some .reject => .status .reject
    | some (.decline _) => .status (.decline (declineDetail o.err.bytes))
    | some .timeout => .status (.timeout deadline)
    | some .crash | none => .status .crash

/-- K2's result of a package attempt (`none`: no run stands behind it). -/
def attemptResult (deadline : Nat) (a : FvaRecheck.Attempt) : Option KResult :=
  match a.origin with
  | .run o => some (resultOf deadline o a.status)
  | _ => none

/-- K2 (total): one kernel step's result = the package's classifier over kernel `k`'s rules on the
step's observation; `deadline` = the step's. -/
def kernelStatus (k : Kernel) (deadline : Nat) (o : FvaRecheck.Observation) : KResult :=
  resultOf deadline o
    (FvaRecheck.classifyWhy FvaRecheck.Regex.searchBytes (rulesOf k)
        { «end» := o.end, out := o.out.stream, err := o.err.stream }).1

/-- J4: a kernel's own message — the first nonblank line of its stderr (con-leche's notes
skipped), else of its stdout, at most 1,024 bytes (`(no output)` when both are blank). -/
def kernelLine (out err : ByteArray) : String :=
  let firstOf (b : List UInt8) : Option String :=
    (splitLf b).findSome? fun l =>
      let t := lineText l
      if FvdepCore.Index.Assemble.trimText t != "" then some t else none
  FvdepCore.Profile.cutDetail
    (((firstOf (skipNotes err.data.toList)).orElse fun _ => firstOf out.data.toList).getD
      "(no output)")

/-! ## K3 -/

/-- K3: NanoDa's config: the staged export, the allowlist as permitted axioms, an unpermitted one
declared anywhere = a hard error, `threads` workers, Nat + String extensions. -/
def nanodaValue (allowlist : List String) (threads : Nat) : FvdepCore.Json.Value :=
  .obj
    [("export_file_path", .str e2Path), ("nat_extension", .bool true),
      ("num_threads", .int threads), ("permitted_axioms", .arr (allowlist.map .str)),
      ("string_extension", .bool true), ("unpermitted_axiom_hard_error", .bool true),
      ("use_stdin", .bool false)]

/-- K3: the config file's bytes (canonical J). -/
def nanodaConfig (allowlist : List String) (threads : Nat) : ByteArray :=
  FvdepCore.Json.print (nanodaValue allowlist threads)

end FvdepCore.Judge

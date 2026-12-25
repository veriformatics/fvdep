import FvdepCore.Judge.Kernel

/-! K2's table written out as one function (contract `docs/contracts/U7-judge.md` K2): the middle
step of the proof that the shipped `kernelStatus` — the package's classifier over `rulesOf` —
meets `Kernel/Spec.lean`; nothing ships it. -/

namespace FvdepAudit.Judge.Kernel.Table

open FvdepCore.Evidence FvdepCore.Phase FvdepCore.Sandbox FvdepCore.Judge

/-- K2's accept per kernel + exit code: leanchecker 0 + exactly its accept line, con-leche 0 +
exactly its accept line, NanoDa 0 + no stdout; stderr empty (con-leche's: nothing past its
notes). -/
def acceptsB : Kernel → Nat → ByteArray → ByteArray → Bool
  | .lean, 0, out, err => bytesAre leanAccept out && bytesAre "" err
  | .conLeche, 0, out, err => isConAccept out && (skipNotes err.data.toList).isEmpty
  | .nanoda, 0, out, err => bytesAre "" out && bytesAre "" err
  | _, _, _, _ => false

/-- K2's reject: leanchecker 1 + its rejection (or the accept line, then the quotient post-check's
rejection) on stdout; con-leche 1 + `invalid` on stderr after its notes; NanoDa 1 + an
unpermitted axiom on stderr. -/
def rejectsB : Kernel → Nat → ByteArray → ByteArray → Bool
  | .lean, 1, out, _ => bytesStart leanReject out || bytesStart (leanAccept ++ quotReject) out
  | .conLeche, 1, _, err => conReject.toUTF8.data.toList.isPrefixOf (skipNotes err.data.toList)
  | .nanoda, 1, _, err => bytesStart nanodaReject err
  | _, _, _, _ => false

/-- K2's decline: con-leche 2 + `not implemented yet` or `declined` on stderr after its notes. -/
def declinesB : Kernel → Nat → ByteArray → Bool
  | .conLeche, 2, err =>
    conDecline.toUTF8.data.toList.isPrefixOf (skipNotes err.data.toList) ||
      conDeclined.toUTF8.data.toList.isPrefixOf (skipNotes err.data.toList)
  | _, _, _ => false

/-- K2's per-kernel table over the child's exit code + its streams: an accept (both streams whole),
else a reject, else a decline, else a crash. -/
def kernelTable (k : Kernel) (code : Nat) (out err : ByteArray) (whole : Bool) : KernelStatus :=
  if whole && acceptsB k code out err then .accept
  else
    if rejectsB k code out err then .reject
    else if declinesB k code err then .decline (declineDetail err) else .crash

/-- K2 (total, in order): U5's step observation first — setup + protocol failures, an unreadable or
over-cap frame, a status the helper contradicts, a data file, a full tmpfs, a child that never
started → infrastructure; the deadline → `timeout`; a signal → crash; then the kernel's table. -/
def tableStatus (k : Kernel) (r : KernelRun) : KResult :=
  match r.outcome with
  | .setupFailed d => .infra .sandboxSetup d
  | .protocol => .infra .sandboxSetup "the step reported two exit codes"
  | .timedOut => .status (.timeout r.deadline)
  | .exited n =>
    match r.frame with
    | .invalid => .infra .io "the step helper failed"
    | .overflow => .infra .io "the step's outputs exceeded their cap"
    | .ok child files full =>
      if child.helperExit != n then .infra .io "the step helper failed"
      else
        if files != 0 then .infra .io "the kernel step wrote a file"
        else
          if full then .infra .io "the step exceeded a size cap"
          else
            match child with
            | .notStarted why => .infra .io s!"the step did not start: {why}"
            | .signaled _ => .status .crash
            | .exited c => .status (kernelTable k c r.stdout r.stderr r.whole)

end FvdepAudit.Judge.Kernel.Table

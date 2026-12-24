import FvdepCore.Judge.Kernel

/-! Spec for K2's status table (contract `docs/contracts/U7-judge.md` K2), written from the contract
apart from `FvdepCore.Judge.kernelStatus`'s code: which step observations are infrastructure,
which exit code + stream contents each kernel's accept, reject + decline need (the kernels' texts =
the code's named constants, reviewed data against K2). -/

namespace FvdepAudit.Judge.Kernel.Spec

open FvdepCore.Evidence FvdepCore.Phase FvdepCore.Sandbox FvdepCore.Judge

/-- A string's UTF-8 bytes. -/
def utf8 (s : String) : List UInt8 := s.toUTF8.data.toList

/-- K2: the step ran clean + its child exited `c` — bwrap's exit = the frame's, no data file, no
full tmpfs. -/
def Exited (r : KernelRun) (c : Nat) : Prop :=
  r.outcome = .exited c ∧ r.frame = .ok (.exited c) 0 false

/-- U5 R8: the helper's exit code for its child's status — the child's own code, 128 + its signal,
127 for a child that never started (written from R8, apart from `Child.helperExit`). -/
def helperCode : Child → Nat
  | .exited c => c
  | .signaled s => 128 + s
  | .notStarted _ => 127

/-- K2's infrastructure + its code: a setup or protocol failure (`sandboxSetup`), or an exit whose
frame is unreadable, over its cap, or reports a status the helper's exit contradicts, a data file, a
full tmpfs or a child that never started (`io`). -/
def IsInfra (r : KernelRun) (code : Infra) : Prop :=
  ((∃ d, r.outcome = .setupFailed d) ∨ r.outcome = .protocol) ∧ code = .sandboxSetup ∨
    (∃ n,
        r.outcome = .exited n ∧
          (r.frame = .invalid ∨
            r.frame = .overflow ∨
            ∃ ch f full,
              r.frame = .ok ch f full ∧
                (helperCode ch ≠ n ∨ f ≠ 0 ∨ full = true ∨ ∃ w, ch = .notStarted w))) ∧
      code = .io

/-- A line of con-leche's receipt: `conHead`, decimal digits, `conHoist`, then any text (the moved
records' names: neither they nor the count's agreement with them bear on a verdict). -/
def ReceiptLine (l : List UInt8) : Prop :=
  ∃ ds names : List UInt8,
    ds ≠ [] ∧ (∀ d ∈ ds, 48 ≤ d ∧ d ≤ 57) ∧ l = utf8 conHead ++ ds ++ utf8 conHoist ++ names

/-- con-leche's notes: whole lines (each ended by LF), every one its receipt or a line of its
statistics (beginning with `conStats`). -/
def NoteLines (xs : List UInt8) : Prop :=
  ∃ ls : List (List UInt8),
    (∀ l ∈ ls, (utf8 conStats <+: l ∨ ReceiptLine l) ∧ 10 ∉ l) ∧
      xs = (ls.map fun l => l ++ [10]).flatten

/-- con-leche's stderr = its notes, then a text beginning with `p`. -/
def AfterNotes (p : String) (err : List UInt8) : Prop :=
  ∃ notes rest, NoteLines notes ∧ utf8 p <+: rest ∧ err = notes ++ rest

/-- K2's accept per kernel + exit code: leanchecker 0 + exactly its accept line, con-leche 0 +
exactly `con-leche: accepted <digits> declarations (--verified)` + LF, NanoDa 0 + nothing; stderr
empty (con-leche's: its notes alone). -/
def Accepts : Kernel → Nat → ByteArray → ByteArray → Prop
  | .lean, 0, out, err => out.data.toList = utf8 leanAccept ∧ err.data.toList = []
  | .conLeche, 0, out, err =>
    (∃ ds : List UInt8,
        ds ≠ [] ∧
          (∀ d ∈ ds, 48 ≤ d ∧ d ≤ 57) ∧
          out.data.toList = utf8 conAcceptHead ++ ds ++ utf8 conAcceptTail) ∧
      NoteLines err.data.toList
  | .nanoda, 0, out, err => out.data.toList = [] ∧ err.data.toList = []
  | _, _, _, _ => False

/-- K2's reject per kernel + exit code: leanchecker 1 + stdout beginning with its rejection, or with
the accept line followed by the quotient post-check's rejection; con-leche 1 + stderr = its
notes, then `invalid`; NanoDa 1 + stderr beginning with an unpermitted axiom. -/
def Rejects : Kernel → Nat → ByteArray → ByteArray → Prop
  | .lean, 1, out, _ =>
    utf8 leanReject <+: out.data.toList ∨ utf8 leanAccept ++ utf8 quotReject <+: out.data.toList
  | .conLeche, 1, _, err => AfterNotes conReject err.data.toList
  | .nanoda, 1, _, err => utf8 nanodaReject <+: err.data.toList
  | _, _, _, _ => False

/-- K2's decline: con-leche 2 + stderr = its notes, then `not implemented yet` (while it checks) or
`declined` (while it reads). -/
def Declines : Kernel → Nat → ByteArray → Prop
  | .conLeche, 2, err =>
    AfterNotes conDecline err.data.toList ∨ AfterNotes conDeclined err.data.toList
  | _, _, _ => False

end FvdepAudit.Judge.Kernel.Spec

import FvdepAudit.Oracle.Spec
import FvdepCore.Protocol

/-! Spec of the sample step's output (contract `docs/contracts/U10-profiles.md` C6), written apart
from `FvdepCore.Oracle.SampleRead`: the count line + each record's two lines (W1's arguments line,
W2's result line) as UTF-8, every line LF-terminated; a record well-formed under the signature. -/

namespace FvdepAudit.Oracle.SampleRead.Spec

open FvdepCore.Protocol FvdepAudit.Oracle.Spec FvdepAudit.Oracle.Wire.Spec

-- The layouts rest on core's noncomputable UTF-8 encoder: no spec runs.
noncomputable section

/-- C6: the count line's bytes: the canonical decimal of `s`. -/
def countBytes (s : Nat) : List UInt8 := (String.ofList (dec s)).toUTF8.data.toList

/-- C6: an arguments line's bytes: W1's layout of the values. -/
def argsBytes (xs : List Val) : List UInt8 := (argsLayout xs).toUTF8.data.toList

/-- C6: the records' lines: per record its arguments line, then its result line. -/
def recordLines (rs : List (List Val × Reply)) : List (List UInt8) :=
  rs.flatMap fun r => [argsBytes r.1, lineBytes r.2]

/-- C6: the output's lines for `s` samples + the records `rs`: the count line, then the records'. -/
def outLines (s : Nat) (rs : List (List Val × Reply)) : List (List UInt8) :=
  countBytes s :: recordLines rs

/-- C6: a record well-formed under `sig`: its values of the argument types in order, its reply one
the result type admits. -/
def RecordOk (sig : Sig) (r : List Val × Reply) : Prop :=
  r.1.map Val.ty = sig.args ∧ Typed sig.result r.2

end

end FvdepAudit.Oracle.SampleRead.Spec

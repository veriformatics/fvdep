import FvdepCore.Oracle
import FvdepCore.Protocol

/-! The supervisor's reader of the sample step's output (contract `docs/contracts/U10-profiles.md`
C6; claim `sampleReadExact`): the canonical sample count s ∈ 1–4,096, then exactly s + w records,
each = W1's arguments line (values of the signature's argument types) + W2's result line (a reply
the result type admits), every line LF-terminated, nothing after the last record. The order of the
inputs (samples, then witnesses) is the driver's: the reader sees values alone. -/

namespace FvdepCore.Oracle.SampleRead

open FvdepCore.Protocol

/-- C6: the most samples one operation's step may emit. -/
def maxSamples : Nat := 4096

/-- C6: why the sample step's output is refused (each = infra `io`). -/
inductive Fault where
  | count
  | ends (k : Nat)
  | malformed (k : Nat)
  | after
  deriving DecidableEq, Repr

/-- C6's refusal texts (tested presentation; `k` = the record's 1-based rank). -/
def Fault.text : Fault → String
  | .count => s!"has no sample count from 1 to {maxSamples}"
  | .ends k => s!"ends before record {k}"
  | .malformed k => s!"has a malformed record {k}"
  | .after => "continues after its last record"

/-- C6: the count line (without its LF): strict UTF-8, at most 4 characters (checked before any
numeric read), a canonical decimal from 1 to `maxSamples`. -/
def countLine (l : ByteArray) : Option Nat :=
  match String.fromUTF8? l with
  | some t =>
    if t.length ≤ 4 then
      match Wire.readDecimal t.toList with
      | some s => if Wire.decimal s == t.toList && 1 ≤ s && s ≤ maxSamples then some s else none
      | none => none
    else none
  | none => none

/-- C6: an arguments line (without its LF): UTF-8, then W1's `decodeArgs` against `ts`. -/
def argsLine (ts : List Ty) (l : ByteArray) : Option (List Val) :=
  (String.fromUTF8? l).bind (Wire.decodeArgs ts)

/-- C6 from offset `i`: `n` more records (`k` = the next one's 1-based rank), each = an arguments
line read against `ts`, then a result line read against `rt` (V4's `parseLine`), both
LF-terminated — a line without its LF = `ends k`, a line its reader refuses = `malformed k`, in
reading order; after the last, the bytes' end. -/
def recordsFrom (ts : List Ty) (rt : RTy) (b : ByteArray) (k : Nat) :
    Nat → Nat → Except Fault (List (List Val × Reply))
  | i, 0 => if i == b.size then .ok [] else .error .after
  | i, n + 1 =>
    let e1 := Export.lineEnd b i
    if e1 < b.size then
      match argsLine ts (b.extract i e1) with
      | some xs =>
        let e2 := Export.lineEnd b (e1 + 1)
        if e2 < b.size then
          match parseLine rt (b.extract (e1 + 1) e2) with
          | some r => ((xs, r) :: ·) <$> recordsFrom ts rt b (k + 1) (e2 + 1) n
          | none => .error (.malformed k)
        else .error (.ends k)
      | none => .error (.malformed k)
    else .error (.ends k)

/-- C6: the sample step's output `b` for an operation of signature `sig` with `w` witnesses —
its records in order (each: the input's values + the model's reply), or the first fault. -/
def read (sig : Sig) (w : Nat) (b : ByteArray) : Except Fault (List (List Val × Reply)) :=
  let e := Export.lineEnd b 0
  if e < b.size then
    match countLine (b.extract 0 e) with
    | some s => recordsFrom sig.args sig.result b 1 (e + 1) (s + w)
    | none => .error .count
  else .error .count

end FvdepCore.Oracle.SampleRead

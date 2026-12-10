import FvdepCore.Oracle.SampleRead
import FvdepFuzz.Oracle

/-! Fuzz target `sample-read` (contract U10 C6): byte 0 even = raw (bytes 2.. through
`SampleRead.read` under the signature + witness count byte 1 picks: no panic, no hang; an accepted
output prints back to the very bytes, else panic); odd = generated (records of the signature's
types built from the rest, printed as the count line + W1 + W2 lines, read back: a refusal or
another reading panics). -/

namespace FvdepFuzz

open FvdepCore.Protocol FvdepCore.Oracle

/-- The bytes `SampleRead.read` accepts for `s` samples + the records `rs`. -/
def samplePrint (s : Nat) (rs : List (List Val × Reply)) : ByteArray :=
  (toString s ++ "\n" ++
      String.join
        (rs.map fun r => Wire.encodeArgs r.1 ++ "\n" ++ Wire.resultLine r.2 ++ "\n")).toUTF8

/-- A signature of one or two argument types + a result type, from `n`. -/
def sampleSig (n : Nat) : Sig :=
  ⟨"op", if n % 2 == 0 then [tyOf (n / 2)] else [tyOf (n / 2), tyOf (n / 14)], rtyOf (n / 4)⟩

@[export fvdep_fuzz_sample_read]
def sampleReadTarget (b : ByteArray) : UInt8 :=
  let sig := sampleSig (byteAt b 1)
  let w := byteAt b 1 % 3
  if byteAt b 0 % 2 == 0 then
    let body := b.extract 2 b.size
    match SampleRead.read sig w body with
    | .ok rs =>
      if samplePrint (rs.length - w) rs == body then 0
      else panic! "sample-read: an accepted output misprints"
    | .error _ => 0
  else
    let s := byteAt b 2 % 5 + 1
    let rs : List (List Val × Reply) :=
      (List.range (s + w)).map fun k =>
        let xs := sig.args.mapIdx fun j t => valOf b t (3 + k * 4 + j * 2)
        let r : Reply :=
          match sig.result with
          | .plain t => .ok (valOf b t (5 + k))
          | .option t => if byteAt b (6 + k) % 2 == 0 then .ok (valOf b t (5 + k)) else .err
        (xs, r)
    match SampleRead.read sig w (samplePrint s rs) with
    | .ok got => if got == rs then 0 else panic! "sample-read: a generated output reads otherwise"
    | .error _ => panic! "sample-read: a generated output was refused"

end FvdepFuzz

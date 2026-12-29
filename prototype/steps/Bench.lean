import Steps
import Fvdep.Base64.Rfc4648.V1_0_0

open Steps.Base64

/-- Pseudorandom bytes (xorshift, fixed seed). -/
def input (n : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity n
  let mut x : UInt64 := 88172645463325252
  for _ in [0:n] do
    x := x ^^^ (x <<< 13)
    x := x ^^^ (x >>> 7)
    x := x ^^^ (x <<< 17)
    out := out.push x.toUInt8
  return out

/-- A list program between byte arrays, so that every step reads and writes the same data. -/
def encoder (f : List UInt8 → List Char) (b : ByteArray) : ByteArray :=
  (String.ofList (f b.toList)).toUTF8

def decoder (f : List Char → Option (List UInt8)) (b : ByteArray) : ByteArray :=
  match (String.fromUTF8? b).bind fun s => f s.toList with
  | some l => ⟨l.toArray⟩
  | none => .empty

def plain (f : ByteArray → Option ByteArray) (b : ByteArray) : ByteArray := (f b).getD .empty

def steps : List (String × (ByteArray → ByteArray)) :=
  [("encode/1", encoder Encode.S1.encode), ("encode/2", encoder Encode.S2.encode),
    ("encode/3", encoder Encode.S3.encode), ("encode/4", Encode.S4.encode),
    ("encode/5", Encode.S5.encode),
    ("encode/6", Encode.S6.encode), ("encode/7", Encode.S7.encode),
    ("decode/1", decoder Decode.S1.decode), ("decode/2", decoder Decode.S2.decode),
    ("decode/3", decoder Decode.S3.decode), ("decode/4", plain Decode.S4.decode),
    ("decode/5", plain Decode.S5.decode)]

@[noinline] def run (f : ByteArray → ByteArray) (b : ByteArray) : IO ByteArray := pure (f b)

/-- `bench STEP BYTES ROUNDS` → one line: step, bytes, best nanoseconds, output size. -/
def main (args : List String) : IO UInt32 := do
  let [name, bytes, rounds] := args | IO.eprintln "usage: bench STEP BYTES ROUNDS"; return 2
  let some f := steps.lookup name | IO.eprintln s!"no step {name}"; return 2
  -- BYTES = the size of what the step reads: four characters of text for three bytes.
  let decode := name.startsWith "decode"
  let raw := input (if decode then bytes.toNat! / 4 * 3 else bytes.toNat!)
  let data := if decode then Encode.S5.encode raw else raw
  let want := if decode then raw else Encode.S5.encode raw
  let mut best := 0
  for round in [0:rounds.toNat!] do
    let start ← IO.monoNanosNow
    let out ← run f data
    let stop ← IO.monoNanosNow
    if out != want then IO.eprintln s!"{name}: wrong result"; return 1
    if round = 0 || stop - start < best then best := stop - start
  IO.println s!"{name} {bytes} {best} {want.size}"
  return 0

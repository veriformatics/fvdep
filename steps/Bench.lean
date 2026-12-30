import Bench.Arms

/-! The measuring program of the steps (`docs/contracts/U16-measurement.md` M1, M3, M5, H1).
`measure.py` starts one process of it for each measurement and holds everything that lasts longer
than one process: the inputs, the order, the record.

- `bench list`: the programs in it, by their keys.
- `bench answers <case> <dir>`: the answers of the contract's own program.
- `bench time <program> <case> <dir> [<sweeps>]`: the times of one process.
- `bench memory <program> <case> <dir>`: the peak memory before and after one first call.

A case is `<kind>/<name>`: its inputs are in `<dir>/<case>.in`, the expected answers in
`<dir>/<case>.out`. Beside the keys of `list`, a program can be `null` (it returns a ready answer),
`count` (it counts its calls), `wrong` (its answers are wrong) and, for `memory`, `empty` (no
call) or `block-<bytes>` (so many bytes, written). -/

namespace Bench

open System Fvdep.Semver.Version.V1_0_0

/-- The processor time that all threads of this process used, in microseconds: `clock` of the C
library. -/
@[extern "clock"]
opaque processorMicros : BaseIO UInt64

/-- How many calls the program `count` received. -/
initialize calls : IO.Ref Nat ←
  IO.mkRef 0

unsafe def countedImpl {β : Type} (answer : β) : β :=
  unsafeBaseIO do
    calls.modify (· + 1)
    return answer

/-- The answer as it is, and one call more in `calls`. -/
@[implemented_by countedImpl, noinline]
def counted {β : Type} (answer : β) : β := answer

/-- `n` times each input in turn. A call goes through `f`, a value that the compiler does not know:
one indirect call, the same for every program. `look` reads a part of the answer of a fixed size,
then the answer is let go. -/
@[inline]
def sweeping {α β : Type} (look : β → UInt64) (f : α → β) (inputs : Array α) (n : Nat) :
    BaseIO UInt64 := do
  let mut seen := 0
  for _ in [0:n] do
    for input in inputs do
      seen := seen + look (f input)
  return seen

/-- An operation as this program sees it. `sweeps` = `sweeping`, compiled for its types. -/
structure Kind (α β : Type) where
  programs : List (String × (α → β))
  /-- The inputs of a case, from the bytes of its file. -/
  inputs : ByteArray → Option (Array α)
  sweeps : (α → β) → Array α → Nat → BaseIO UInt64
  /-- An answer, written out: equal answers and no others give equal bytes. -/
  say : β → ByteArray
  /-- An answer that differs from this one. -/
  other : β → β
  /-- The input of a memory measurement. -/
  one : Array α → Option α

@[noinline]
def encodeSweeps (f : ByteArray → ByteArray) (inputs : Array ByteArray) (n : Nat) :
    BaseIO UInt64 := sweeping (fun text => if text.size = 0 then 1 else 2) f inputs n

@[noinline]
def decodeSweeps (f : ByteArray → Option ByteArray) (inputs : Array ByteArray) (n : Nat) :
    BaseIO UInt64 := sweeping (fun bytes => if bytes.isNone then 1 else 2) f inputs n

@[noinline]
def parseSweeps (f : List Char → Option Version) (inputs : Array (List Char)) (n : Nat) :
    BaseIO UInt64 := sweeping (fun version => if version.isNone then 1 else 2) f inputs n

@[noinline]
def compareSweeps (f : Version × Version → Ordering) (inputs : Array (Version × Version))
    (n : Nat) : BaseIO UInt64 := sweeping (fun order => if order = .lt then 1 else 2) f inputs n

@[noinline]
def escapeSweeps (f : List Char → List Char) (inputs : Array (List Char)) (n : Nat) :
    BaseIO UInt64 := sweeping (fun text => if text.isEmpty then 1 else 2) f inputs n

/-- The contract's own program among these. -/
def contract {α β : Type} (programs : List (String × (α → β))) : Option (α → β) :=
  (programs.find? fun program => program.1.endsWith "/contract").map (·.2)

def text (bytes : ByteArray) : Option (List Char) := (String.fromUTF8? bytes).map String.toList

/-- One text on each line. -/
def lines (bytes : ByteArray) : Option (Array (List Char)) :=
  (String.fromUTF8? bytes).map fun s => ((s.splitOn "\n").map String.toList).toArray

/-- Every ordered pair of the versions, each side read on its own. -/
def pairs (parse : List Char → Option Version) (texts : Array (List Char)) :
    Option (Array (Version × Version)) := do
  let left ← texts.mapM parse
  let right ← texts.mapM parse
  return left.flatMap fun a => right.map fun b => (a, b)

def encode : Kind ByteArray ByteArray where
  programs := Arms.encode
  inputs bytes := some #[bytes]
  sweeps := encodeSweeps
  say := id
  other text := text.push 0
  one inputs := inputs[0]?

def decode : Kind ByteArray (Option ByteArray) where
  programs := Arms.decode
  inputs bytes := some #[bytes]
  sweeps := decodeSweeps
  say
    | none => "refused".toUTF8
    | some bytes => "answer ".toUTF8 ++ bytes
  other
    | none => some .empty
    | some _ => none
  one inputs := inputs[0]?

def parse : Kind (List Char) (Option Version) where
  programs := Arms.parse
  inputs := lines
  sweeps := parseSweeps
  say version := (reprStr version).toUTF8
  other
    | none => some ⟨0, 0, 0, [], []⟩
    | some _ => none
  one inputs := inputs.back?

def compare : Kind (Version × Version) Ordering where
  programs := Arms.compare
  inputs bytes := do
    pairs (← contract Arms.parse) (← lines bytes)
  sweeps := compareSweeps
  say order := (reprStr order).toUTF8
  other
    | .lt => .gt
    | _ => .lt
  -- The first text with the last one: the end of the first of the n rows of n pairs.
  one inputs := inputs[(List.range inputs.size).findIdx fun n => (n + 1) * (n + 1) = inputs.size]?

def escape : Kind (List Char) (List Char) where
  programs := Arms.escape
  inputs bytes := (text bytes).map (#[·])
  sweeps := escapeSweeps
  say text := (String.ofList text).toUTF8
  other text := 'x' :: text
  one inputs := inputs[0]?

/-- `regexp.escape` from 2.0.0 on: a string as the bytes of its 16-bit code units. -/
def escapeUnits : Kind ByteArray (Option ByteArray) := { decode with programs := Arms.escapeUnits }

/-! ## One process -/

def given {α : Type} (what : String) : Option α → IO α
  | some x => return x
  | none => throw (.userError what)

/-- The answers of `f` to all the inputs, written out one after the other. -/
def answers {α β : Type} (kind : Kind α β) (f : α → β) (inputs : Array α) : ByteArray :=
  inputs.foldl (fun out input => (out ++ kind.say (f input)).push 10) .empty

/-- The program with this name. `null`, `count` and `wrong` rest on the table's last program. -/
def program {α β : Type} (kind : Kind α β) (name : String) (inputs : Array α) : IO (α → β) := do
  let last ← given "no programs" (kind.programs.getLast?.map (·.2))
  match name with
  | "null" =>
    let ready := last (← given "no input" inputs[0]?)
    return fun _ => ready
  | "count" =>
    return fun input => counted (last input)
  | "wrong" =>
    return fun input => kind.other (last input)
  | _ =>
    given s!"no program {name}" (kind.programs.lookup name)

/-- Every input once, each answer compared with the expected one. -/
def check {α β : Type} (kind : Kind α β) (f : α → β) (inputs : Array α) (expected : ByteArray) :
    IO Unit := do
  unless answers kind f inputs == expected do
    throw (.userError "a wrong answer")

/-- The elapsed and the processor nanoseconds of `n` sweeps. -/
def batch (sweeps : Nat → BaseIO UInt64) (n : Nat) : BaseIO (Nat × Nat) := do
  let used ← processorMicros
  let start ← IO.monoNanosNow
  let _ ← sweeps n
  let stop ← IO.monoNanosNow
  return (stop - start, ((← processorMicros) - used).toNat * 1000)

/-- M3: batches of 1, 2, 4, … sweeps until one takes 12 ms, then this many sweeps three times (once
where one sweep takes 50 ms), or `fixed` sweeps three times. Printed: the sweeps of a batch, then
the elapsed and the processor nanoseconds of each batch. -/
def time {α β : Type} (kind : Kind α β) (name : String) (inputs : Array α) (expected : ByteArray)
    (fixed : Option Nat) : IO Unit := do
  let f ← program kind name inputs
  unless name = "null" do
    check kind f inputs expected
  let sweeps := kind.sweeps f inputs
  let mut n := fixed.getD 1
  let mut total := 1
  let mut last := 0
  if fixed.isNone then
    last := (← batch sweeps 1).1
    total := 2
    while last < 12000000 ∧ n < 16777216 do
      n := 2 * n
      last := (← batch sweeps n).1
      total := total + n
  let mut times := #[]
  for _ in [0:if n = 1 ∧ last ≥ 50000000 then 1 else 3] do
    times := times.push (← batch sweeps n)
    total := total + n
  let numbers := n :: (times.map (·.1)).toList ++ (times.map (·.2)).toList
  IO.println (" ".intercalate (numbers.map toString))
  if name = "count" then
    IO.println s!"calls {← calls.get} of {total * inputs.size}"

/-- `madvise` of the C library: 0, or the number for a failure. -/
@[extern "madvise"]
opaque advise (address size : USize) (advice : UInt32) : BaseIO UInt32

def hex (digits : String) : Nat :=
  digits.foldl (fun n c => 16 * n + (c.toNat - if c.isDigit then 48 else 87)) 0

/-- Bring every page of the files that this process maps, its own program among them, into memory
(`MADV_POPULATE_READ` = 22). Then no code that runs for the first time adds to the memory that a
call needs, and no reader from outside does: the hosted runners read the code of each new process
some 25 ms after its start. -/
def filesInMemory : IO Unit := do
  for line in (← IO.FS.readFile "/proc/self/maps").splitOn "\n" do
    let [range, access, _, _, _, path] := (line.splitOn " ").filter (· ≠ "") | continue
    let [first, last] := (range.splitOn "-").map hex | continue
    if access.startsWith "r" && path.startsWith "/" then
      unless (← advise (.ofNat first) (.ofNat (last - first)) 22) = 0 do
        throw (.userError s!"{path} does not come into memory")

/-- The number of KiB on this line of `/proc/self/status`. -/
def kib (status line : String) : Option Nat := do
  let found ← (status.splitOn "\n").find? (·.startsWith line)
  (String.ofList (found.toList.filter Char.isDigit)).toNat?

/-- `size` bytes in one array, each one written. -/
@[noinline]
def block (size : Nat) : ByteArray :=
  Id.run do
    let mut out := ByteArray.emptyWithCapacity size
    for i in [0:size] do
      out := out.push i.toUInt8
    return out

/-- One call, between the effects before and after it. -/
@[noinline]
def perform {γ : Type} (call : Unit → γ) : BaseIO γ := return call ()

/-- M5: the resident size and its peak (KiB) after the peak is set back and before the call, then
the peak after the call, with its answer still there. One reading before all this, so that the
first of the two that count brings nothing new. -/
def rise {γ : Type} (call : Unit → γ) : IO (List Nat × γ) := do
  filesInMemory
  let _ ← IO.FS.readFile "/proc/self/status"
  IO.FS.writeFile "/proc/self/clear_refs" "5"
  let before ← IO.FS.readFile "/proc/self/status"
  let got ← perform call
  let after ← IO.FS.readFile "/proc/self/status"
  let read := [kib before "VmRSS:", kib before "VmHWM:", kib after "VmHWM:"]
  return (← given "no memory lines in /proc/self/status" (read.mapM id), got)

/-- What is read around one first call, or around one of the two that show what a reading can see.
`expected` is read after it. -/
def reading {α β : Type} (kind : Kind α β) (name : String) (inputs : Array α)
    (expected : IO ByteArray) : IO (List Nat) := do
  let input ← given "no input" (kind.one inputs)
  if name = "empty" then
    let (read, _) ← rise fun _ => ()
    return read
  if name.startsWith "block-" then
    let size ← given s!"no size in {name}" (name.drop 6).toNat?
    let (read, got) ← rise fun _ => block size
    unless got.size = size do
      throw (.userError "a block of another size")
    return read
  let f ← program kind name inputs
  let (read, got) ← rise fun _ => f input
  let simplest ← given "no contract" (contract kind.programs)
  let wanted ←
    if inputs.size = 1 then
      expected
    else
      pure ((kind.say (simplest input)).push 10)
  unless (kind.say got).push 10 == wanted do
    throw (.userError "a wrong answer")
  return read

/-- One process of a case. The inputs stay in memory to its end, so no program can write over
them. -/
def process {α β : Type} (kind : Kind α β) (mode name case : String) (dir : FilePath)
    (fixed : Option Nat) : IO Unit := do
  let bytes ← IO.FS.readBinFile (dir / (case ++ ".in"))
  let expected := IO.FS.readBinFile (dir / (case ++ ".out"))
  let inputs ← given s!"{case}: inputs of another form" (kind.inputs bytes)
  match mode with
  | "answers" =>
    let f ← given "no contract" (contract kind.programs)
    (← IO.getStdout).write (answers kind f inputs)
  | "time" =>
    time kind name inputs (← expected) fixed
  | "memory" =>
    let read ← reading kind name inputs expected
    IO.println (" ".intercalate (read.map toString))
  | _ =>
    throw (.userError s!"no mode {mode}")
  unless mode = "answers" do
    IO.println s!"inputs {inputs.size} from {bytes.size} bytes"

def main (mode name case : String) (dir : FilePath) (fixed : Option Nat) : IO Unit :=
  match (case.splitOn "/").head! with
  | "base64.encode" => process encode mode name case dir fixed
  | "base64.decode" => process decode mode name case dir fixed
  | "semver.parse" => process parse mode name case dir fixed
  | "semver.compare" => process compare mode name case dir fixed
  | "regexp.escape" => process escape mode name case dir fixed
  | "regexp.escape@2" => process escapeUnits mode name case dir fixed
  | kind => throw (.userError s!"no programs of the kind {kind}")

def names : List String :=
  [Arms.encode.map (·.1), Arms.decode.map (·.1), Arms.parse.map (·.1), Arms.compare.map (·.1),
      Arms.escape.map (·.1), Arms.escapeUnits.map (·.1)].flatten

def usage : String :=
  "bench list | answers <case> <dir> | time <program> <case> <dir> [<sweeps>] | " ++
    "memory <program> <case> <dir>"

end Bench

def main : List String → IO Unit
  | ["list"] => Bench.names.forM IO.println
  | ["answers", case, dir] => Bench.main "answers" "" case dir none
  | ["time", program, case, dir] => Bench.main "time" program case dir none
  | ["time", program, case, dir, sweeps] => Bench.main "time" program case dir sweeps.toNat?
  | ["memory", program, case, dir] => Bench.main "memory" program case dir none
  | _ => throw (.userError Bench.usage)

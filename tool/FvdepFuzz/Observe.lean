import FvdepCore.Admit.Observe

/-! Fuzz target `observe-decode` (contract U7 Part B B4a): byte 0 even = raw (bytes 1.. through
`readQuestions` + `readAnswers`: no panic, no hang; an accepted document prints back to the very
bytes, else panic); odd = generated (questions + answers built from the rest, printed, read back: a
well-formed one reads back equal, any other is refused, else panic). -/

namespace FvdepFuzz.ObserveT

open Lean FvdepCore.Admit FvdepCore.Json FvdepCore.Index.Rules

/-- Byte `i` of `b`, 0 past the end. -/
def byteOf (b : ByteArray) (i : Nat) : Nat := if h : i < b.size then b[i].toNat else 0

/-- Names across the printable forms + a few outside them (a numeric component, the anonymous name,
a component a printed name cannot carry). -/
def nameOf (n : Nat) : Name :=
  [`Fvdep.Base64.Encode.V1_0_0.encode, `Fvdep.Registry.modules, .str .anonymous "x", .num `S 3,
        .anonymous, .str .anonymous "a.b", .str .anonymous ""].getD
    (n % 7) .anonymous

def stringOf (n : Nat) : String :=
  ["", "a", "é", "\n", "fvdep/observe/1", String.ofList (List.replicate 65537 'x')].getD (n % 6) ""

def nodeOf (b : ByteArray) (i : Nat) : Node :=
  match byteOf b i % 3 with
  | 0 => .app (byteOf b (i + 1)) (byteOf b (i + 2))
  | 1 => .const (nameOf (byteOf b (i + 1))) (byteOf b (i + 2) % 3)
  | _ => .str (stringOf (byteOf b (i + 1)))

def questionsOfB (b : ByteArray) : Questions :=
  { names := (List.range (byteOf b 1 % 5)).map fun k => nameOf (byteOf b (2 + k))
    abi :=
      (List.range (byteOf b 7 % 3)).map fun k =>
        (nameOf (byteOf b (8 + k)), nameOf (byteOf b (11 + k)))
    compat :=
      (List.range (byteOf b 14 % 3)).map fun k =>
        (nameOf (byteOf b (15 + k)), nameOf (byteOf b (18 + k)))
    certificate :=
      (List.range (byteOf b 21 % 3)).map fun k =>
        (nameOf (byteOf b (22 + k)),
          (List.range (byteOf b (25 + k) % 4)).map fun j => nodeOf b (28 + 3 * j))
    records := (List.range (byteOf b 40 % 4)).map fun k => nameOf (byteOf b (41 + k)) }

def kindOf (n : Nat) : DKind :=
  [DKind.defn, .thm, .axiom, .opaque, .quot, .induct, .ctor, .recursor].getD (n % 8) .defn

def safetyOf (n : Nat) : DSafety := [DSafety.safe, .unsafe, .partial].getD (n % 3) .safe

def abiOf (n : Nat) : AbiType := [AbiType.bytes, .bytesOpt, .other, .illTyped].getD (n % 4) .other

def nameAnswerOf (b : ByteArray) (k : Nat) : NameAnswer :=
  { module := nameOf (byteOf b (51 + k))
    kind := kindOf (byteOf b (55 + k))
    safety := safetyOf (byteOf b (59 + k))
    implementedBy := byteOf b (63 + k) % 2 == 0
    isExtern := byteOf b (67 + k) % 2 == 0
    isNoncomputable := byteOf b (71 + k) % 2 == 0
    companion :=
      if byteOf b (75 + k) % 3 == 0 then some (nameOf (byteOf b (79 + k)), .defn, .partial)
      else none }

def answersOfB (b : ByteArray) : Answers :=
  { request := ["", "ab", String.ofList (List.replicate 64 'a')].getD (byteOf b 45 % 3) ""
    names :=
      (List.range (byteOf b 46 % 4)).map fun k =>
        if byteOf b (47 + k) % 4 == 0 then none else some (nameAnswerOf b k)
    abi := (List.range (byteOf b 83 % 3)).map fun k => abiOf (byteOf b (84 + k))
    compat :=
      (List.range (byteOf b 87 % 3)).map fun k =>
        [none, some true, some false].getD (byteOf b (88 + k) % 3) none
    certificate := (List.range (byteOf b 91 % 3)).map fun k => byteOf b (92 + k) % 2 == 0
    records :=
      (List.range (byteOf b 95 % 3)).map fun k =>
        if byteOf b (96 + k) % 3 == 0 then none
        else some ((List.range (byteOf b (99 + k) % 3)).map fun j => stringOf (j + byteOf b 102)) }

/-- A text reader's verdict on `b`: an accepted value prints back to `b` exactly. -/
def exact {α : Type} (read : ByteArray → Option α) (printer : α → ByteArray) (b : ByteArray) :
    Bool := match read b with
  | some v => (printer v).data == b.data
  | none => true

@[export fvdep_fuzz_observe]
def observeTarget (b : ByteArray) : UInt8 :=
  if byteOf b 0 % 2 == 0 then
    let s := b.extract 1 b.size
    let okQ := exact readQuestions (fun q => print q.toJson) s
    let okA := exact readAnswers (fun a => print a.toJson) s
    if okQ && okA then 0 else panic! "observe-decode: an accepted text misprints"
  else
    let q := questionsOfB b
    let a := answersOfB b
    let rq := readQuestions (print q.toJson)
    let ra := readAnswers (print a.toJson)
    let ok :=
      (if q.ok then rq == some q else rq == none) && if a.ok then ra == some a else ra == none
    if ok then 0 else panic! "observe-decode: a generated value did not read back"

end FvdepFuzz.ObserveT

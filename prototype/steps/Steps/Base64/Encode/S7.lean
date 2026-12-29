import Steps.Base64.Statement

namespace Steps.Base64.Encode.S7

/-- The 64 symbols four times over: 256 bytes, so every byte is a position in this table. -/
def letters : ByteArray :=
  ⟨((alphabet ++ alphabet ++ alphabet ++ alphabet).map fun c => c.toNat.toUInt8).toArray⟩

theorem letters_size : letters.size = 256 := by
  simp [letters, ByteArray.size, show alphabet.length = 64 by decide]

/-- The symbol of the last six bits of `n`. The read needs no range check. -/
def letter (n : UInt8) : UInt8 :=
  letters.uget n.toUSize (by simpa [letters_size] using n.toNat_lt)

/-- The text of the input from byte `i` on, written after `out`. The byte 61 is `=`. -/
def encodeFrom (input : ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=
  if h : i + 2 < input.size then
    let a := input[i]
    let b := input[i + 1]
    let c := input[i + 2]
    encodeFrom input (i + 3)
      ((((out.push (letter (a / 4))).push (letter (a * 16 + b / 16))).push
        (letter (b * 4 + c / 64))).push (letter c))
  else if h : i + 1 < input.size then
    let a := input[i]
    let b := input[i + 1]
    (((out.push (letter (a / 4))).push (letter (a * 16 + b / 16))).push (letter (b * 4))).push 61
  else if h : i < input.size then
    let a := input[i]
    (((out.push (letter (a / 4))).push (letter (a * 16))).push 61).push 61
  else out
termination_by input.size - i

def encodePiece (input : ByteArray) : ByteArray :=
  encodeFrom input 0 (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))

/-- The size of a piece in groups of three bytes. -/
def groups : Nat := 65536

/-- One task for each piece. Every piece but the last holds whole groups of three bytes, so the
texts of the pieces join without a seam. -/
def pieces (input : ByteArray) (start : Nat) : List (Task ByteArray) :=
  if start < input.size then
    Task.spawn (fun _ => encodePiece (input.extract start (start + 3 * groups))) ::
      pieces input (start + 3 * groups)
  else []
termination_by input.size - start
decreasing_by simp only [groups]; omega

def encode (input : ByteArray) : ByteArray :=
  (pieces input 0).foldl (fun out piece => out ++ piece.get)
    (ByteArray.emptyWithCapacity ((input.size + 2) / 3 * 4))

end Steps.Base64.Encode.S7

/-! The byte form of a program over strings of 16-bit code units. It adds to the shapes of
`Fvdep.Abi.V1_0_0` (`docs/library.md`). An implementation of shape `abi` proves
`@impl = Fvdep.Abi.V1_1_0.utf16le @spec`.

A byte array holds a string as two bytes for each code unit, the low byte first (little-endian): the
code unit 0xD83D is the bytes 3D D8. Every string has its bytes, and every even number of bytes
holds one string. A surrogate without its partner stays as it is. There is no byte order mark and
no end mark: 0xFEFF and 0 are code units like all others. -/

namespace Fvdep.Abi.V1_1_0

/-- The bytes of a string: two for each code unit, the low byte first. -/
def bytesOf (string : List UInt16) : ByteArray :=
  ⟨(string.flatMap fun (unit : UInt16) => [(unit % 256).toUInt8, (unit / 256).toUInt8]).toArray⟩

/-- The string that a list of bytes holds: each two bytes are one code unit, the low byte first. An
odd number of bytes holds no string. -/
def stringOf : List UInt8 → Option (List UInt16)
  | low :: high :: rest =>
    (stringOf rest).map fun string => (low.toUInt16 + 256 * high.toUInt16) :: string
  | [_] => none
  | [] => some []

/-- A program over strings as a program over byte arrays. It reads the input as a string and gives
the bytes of the result. It refuses an odd number of bytes. A surrogate without its partner is a
code unit like all others: a strict UTF-16LE decoder refuses or replaces it, this one does not. -/
def utf16le : (List UInt16 → List UInt16) → ByteArray → Option ByteArray := fun f b =>
  (stringOf b.data.toList).map fun string => bytesOf (f string)

end Fvdep.Abi.V1_1_0

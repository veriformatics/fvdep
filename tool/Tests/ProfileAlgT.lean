import Fvdep.Profile.V1_0_0

/-! ## U10 A1: the profile algebra's adapters at their boundaries -/

namespace ProfileAlgT

open Fvdep.Profile.V1_0_0

def ch (n : Nat) : Char := Char.ofNat n

/-- Scalar values across UTF-16's boundaries: ASCII, the last before the surrogates, the first
after, the BMP's last, the first astral + the last. -/
def boundary : List Char :=
  [ch 0, ch 65, ch 0x7F, ch 0xD7FF, ch 0xE000, ch 0xFFFF, ch 0x10000, ch 0x1F600, ch 0x10FFFF]

def cases : List (String × (Unit → Bool)) :=
  [("profile algebra: scalars ∘ utf16 = id on scalar lists across the boundaries", fun _ =>
      scalars (utf16 boundary) == boundary && scalars (utf16 []) == [] &&
        utf16 [ch 0x1F600] == [0xD83D, 0xDE00] &&
        utf16 [ch 0x10FFFF] == [0xDBFF, 0xDFFF]),
    ("profile algebra: an unpaired surrogate → U+FFFD (lone high, lone low, high + non-low, last)",
      fun _ =>
      scalars [0xD800] == [ch 0xFFFD] && scalars [0xDC00, 0x41] == [ch 0xFFFD, 'A'] &&
        scalars [0xD800, 0x41] == [ch 0xFFFD, 'A'] &&
        scalars [0xD800, 0xD800, 0xDC00] == [ch 0xFFFD, ch 0x10000] &&
        scalars [0x41, 0xDBFF] == ['A', ch 0xFFFD] &&
        scalars [0xDBFF, 0xDFFF] == [ch 0x10FFFF]),
    ("profile algebra: latin1 + ascii at the ASCII + byte edges", fun _ =>
      latin1 [0, 0x7F, 0x80, 0xFF] == [ch 0, ch 0x7F, ch 0x80, ch 0xFF] &&
        ascii [ch 0, ch 0x7F, ch 0xFF, ch 0x100, ch 0x141] == [0, 0x7F, 0xFF, 0, 0x41] &&
        ascii (latin1 [0, 0x41, 0xFF]) == [0, 0x41, 0xFF])]

end ProfileAlgT

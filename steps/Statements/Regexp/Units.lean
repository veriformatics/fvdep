import FvdepProofs.Regexp.Escape.V2_0_0
import Statements.Change

/-! The statement of `regexp.escape` over 16-bit code units needs every part. -/

namespace Statements.Regexp.Units

open Fvdep.Abi.V1_1_0
open Fvdep.Regexp.Escape.V2_0_0

/-- The empty string gives `x`. Every other string is escaped. -/
def emptyWrong : List UInt16 → List UInt16
  | [] => ascii ['x']
  | string => escape string

/-- The right number of code units, each one `x`. -/
def allX (string : List UInt16) : List UInt16 := (escape string).map fun _ => 0x78

theorem empty : changed% weaker 1 Correct emptyWrong :=
  ⟨⟨trivial, fun _ _ => rfl⟩, fun all => absurd all.1 (by decide)⟩

theorem characters : changed% weaker 2 Correct allX :=
  ⟨⟨rfl, fun _ _ => by
      rw [allX, List.length_map]; rfl⟩,
    fun all => absurd (all.2 0x61 []) (by decide)⟩

/-- Each string stays as it is. An odd number of bytes is refused. -/
def unchanged : ByteArray → Option ByteArray := utf16le id

/-- Every input is refused. -/
def allRefused (_ : ByteArray) : Option ByteArray := none

/-- An odd number of bytes is not refused. It gives the empty string. -/
def oddTaken (input : ByteArray) : Option ByteArray :=
  some ((utf16le escape input).getD ByteArray.empty)

theorem right : CorrectBytes (utf16le escape) :=
  (FvdepProofs.Regexp.Escape.V2_0_0.oneResultBytes _).mpr rfl

theorem bytes_program : changed% weaker 1 CorrectBytes unchanged :=
  ⟨⟨⟨id, trivial, fun string => by
        rw [unchanged, utf16le, FvdepProofs.Regexp.Escape.V2_0_0.stringOf_bytesOf,
          Option.map_some]⟩,
      fun input odd => by
      rw [unchanged, utf16le, (FvdepProofs.Regexp.Escape.V2_0_0.stringOf_odd _).mpr odd,
        Option.map_none]⟩,
    fun all => by
    have other :=
      congrArg (Option.map fun bytes => bytes.data.toList)
        (congrFun ((FvdepProofs.Regexp.Escape.V2_0_0.oneResultBytes _).mp all) (bytesOf [0x24]))
    exact absurd other (by decide)⟩

theorem bytes_result : changed% weaker 2 CorrectBytes allRefused :=
  ⟨⟨⟨escape, FvdepProofs.Regexp.Escape.V2_0_0.correct, fun _ => trivial⟩, fun _ _ => rfl⟩,
    fun all => by
    obtain ⟨⟨_, _, same⟩, _⟩ := all
    exact nomatch same []⟩

theorem bytes_refused : changed% weaker 3 CorrectBytes oddTaken :=
  ⟨⟨⟨escape, FvdepProofs.Regexp.Escape.V2_0_0.correct, fun string => by
        rw [oddTaken, utf16le, FvdepProofs.Regexp.Escape.V2_0_0.stringOf_bytesOf, Option.map_some,
          Option.getD_some]⟩,
      fun _ _ => trivial⟩,
    fun all => nomatch all.2 ⟨#[0]⟩ rfl⟩

end Statements.Regexp.Units

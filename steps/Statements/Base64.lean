import FvdepProofs.Base64.Encode.V1_1_0
import FvdepProofs.Base64.EncodeUrl.V1_1_0
import Statements.Change

/-! The base64 statements need every part. -/

namespace Statements.Base64

open Fvdep.Base64.Rfc4648.V1_1_0
open FvdepProofs.Base64.Rfc4648.V1_1_0

/-- The text is another one than the text of the bytes. -/
theorem other {text : List Char} {bytes : List UInt8} (h : text ≠ encodeWith standard bytes) :
    ¬IsBase64 standard text bytes := fun is => h (isBase64_iff.mp is)

/-! ## `IsBase64` -/

theorem bits : changed% weaker 1 IsBase64 standard "TR==".toList [77] :=
  ⟨⟨[19, 17], 4, 2, by decide⟩, other (by decide)⟩

theorem zeros : changed% weaker 2 IsBase64 standard "TWFuA===".toList [77, 97, 110] :=
  ⟨⟨[19, 22, 5, 46, 0], 6, 3, by decide⟩, other (by decide)⟩

theorem text : changed% weaker 3 IsBase64 standard "TQ=A".toList [77] :=
  ⟨⟨[19, 16], 4, 2, by decide⟩, other (by decide)⟩

theorem length : changed% weaker 4 IsBase64 standard "TQ".toList [77] :=
  ⟨⟨[19, 16], 4, 0, by decide⟩, other (by decide)⟩

theorem pads : changed% weaker 5 IsBase64 standard "TWFu====".toList [77, 97, 110] :=
  ⟨⟨[19, 22, 5, 46], 0, 4, by decide⟩, other (by decide)⟩

/-! ## `CorrectBytes` of the encoders: a program that gives the empty text for every input -/

def nothing (_ : ByteArray) : ByteArray := "".toUTF8

theorem not_nothing {a : Vector Char 64} (h : [] ≠ encodeWith a [77]) :
    ¬∀ input,
        ∃ text : String,
          nothing input = text.toUTF8 ∧ IsBase64 a text.toList input.data.toList := by
  intro all
  obtain ⟨text, e, is⟩ := all ⟨#[77]⟩
  have empty : text = "" := by
    have back := congrArg String.fromUTF8? e
    rw [nothing, fromUTF8_of_string, fromUTF8_of_string] at back
    exact (Option.some.inj back).symm
  subst empty
  exact h (isBase64_iff.mp is)

theorem has_text (a : Vector Char 64) (bytes : List UInt8) :
    ∃ text : String, IsBase64 a text.toList bytes :=
  ⟨String.ofList (encodeWith a bytes), by
    rw [String.toList_ofList]
    exact encodeWith_correct a bytes⟩

theorem encode_result : changed% weaker 1 Fvdep.Base64.Encode.V1_1_0.CorrectBytes nothing :=
  ⟨fun input => (has_text standard input.data.toList).imp fun _ h => ⟨trivial, h⟩,
    not_nothing (by decide)⟩

theorem encode_text : changed% weaker 2 Fvdep.Base64.Encode.V1_1_0.CorrectBytes nothing :=
  ⟨fun _ => ⟨"", rfl, trivial⟩, not_nothing (by decide)⟩

theorem encodeUrl_result : changed% weaker 1 Fvdep.Base64.EncodeUrl.V1_1_0.CorrectBytes nothing :=
  ⟨fun input => (has_text url input.data.toList).imp fun _ h => ⟨trivial, h⟩,
    not_nothing (by decide)⟩

theorem encodeUrl_text : changed% weaker 2 Fvdep.Base64.EncodeUrl.V1_1_0.CorrectBytes nothing :=
  ⟨fun _ => ⟨"", rfl, trivial⟩, not_nothing (by decide)⟩

end Statements.Base64

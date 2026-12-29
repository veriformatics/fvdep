import Fvdep.Base64.Encode.V1_1_0
import Fvdep.Base64.EncodeUrl.V1_1_0
import Steps.Base64.Encode.Tasks
import StepsProof.Base64.Places

namespace StepsProof.Base64.Encode.Tasks

open Fvdep.Base64.Rfc4648.V1_1_0 (encodeWith standard url)
open Steps.Base64.Encode.Tasks (Piece blank encodeFrom encodePiece encodeWhole lettersOf pieceOf
  write)

theorem letter_eq (a : Vector Char 64) (n : UInt8) :
    Steps.Base64.Encode.Tasks.letter (lettersOf a) n = letter a n.toNat := read_ofFn _ _ n.toNat_lt

theorem write_eq (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :
    (write out j w x y z h).data.toList =
      (((out.data.toList.set j.toNat w).set (j.toNat + 1) x).set (j.toNat + 2) y).set (j.toNat + 3)
        z := by
  simp only [write, set_eq]

theorem write_size (out : ByteArray) (j : UInt32) (w x y z : UInt8) (h : j.toNat + 3 < out.size) :
    (write out j w x y z h).size = out.size := by
  show (write out j w x y z h).data.toList.length = out.data.toList.length
  rw [write_eq, List.length_set, List.length_set, List.length_set, List.length_set]

/-- The loop writes the text of the whole groups from place `i` on over the bytes from place `j`
on. -/
theorem encodeFrom_eq {a : Vector Char 64} (ascii : Ascii a) (piece : Piece) (i j : UInt32)
    (out : ByteArray) (size : out.size = j.toNat + 4 * ((piece.val.size - i.toNat) / 3))
    (few : out.size ≤ 65536) :
    (encodeFrom (lettersOf a) piece i j out).data.toList =
      out.data.toList.take j.toNat ++
        bytesOf (encodeWith a (triples (piece.val.data.toList.drop i.toNat))) := by
  have length : piece.val.data.toList.length = piece.val.size := rfl
  fun_induction encodeFrom (lettersOf a) piece i j out with
  | case1 i j out h x y z small next
    ih =>
    have next' : (j + 4).toNat = (j.toNat + 4) % 4294967296 := rfl
    have room : j.toNat + 4 ≤ out.data.toList.length := h.2
    rw [ih
        (by
          rw [write_size]; omega)
        (by
          rw [write_size]; exact few),
      show (i + 3).toNat = i.toNat + 3 by omega, show (j + 4).toNat = j.toNat + 4 by omega,
      write_eq, take_set_four room, drop_three (i := i.toNat) (by omega), triples_next,
      bytes_three ascii]
    simp [x, y, z, letter_eq, ByteArray.getElem_eq_getElem_data]
  | case2 i j out
    h =>
    have full : out.data.toList.length ≤ j.toNat := by
      show out.size ≤ _
      omega
    rw [triples_short
        (by
          rw [List.length_drop]; omega),
      bytes_nil, List.append_nil, List.take_of_length_le full]

theorem blank_size {piece : ByteArray} {groups : Nat} (h : 3 * groups ≤ piece.size) :
    (blank piece groups).size = 4 * groups := by
  have first := copy_size (dest := ByteArray.emptyWithCapacity (4 * groups)) (size := 0) rfl h
  rw [blank]
  dsimp only
  rw [copy_size (first.trans (Nat.zero_add _)) (by omega)]
  omega

/-- The text of a piece. -/
theorem encodePiece_eq {a : Vector Char 64} (ascii : Ascii a) (piece : Piece) :
    (encodePiece (lettersOf a) piece).data.toList =
      bytesOf (encodeWith a (triples piece.val.data.toList)) := by
  have small := piece.property
  have size := blank_size (piece := piece.val) (groups := piece.val.size / 3) (by omega)
  rw [encodePiece,
    encodeFrom_eq ascii piece 0 0 _
      (by
        rw [size]
        show _ = 0 + 4 * ((piece.val.size - 0) / 3)
        omega)
      (by omega)]
  show List.take 0 _ ++ bytesOf (encodeWith a (triples (List.drop 0 _))) = _
  rw [List.take_zero, List.drop_zero, List.nil_append]

theorem encodeWhole_eq {a : Vector Char 64} (ascii : Ascii a) :
    encodeWhole (lettersOf a) = Fvdep.Abi.V1_0_0.encoder (encodeWith a) := by
  funext input
  rw [encodeWhole]
  dsimp only
  rw [tasks_append fun k => encodePiece (lettersOf a) (pieceOf input k)]
  refine encoder_pieces (lastText_eq ascii (letter_eq a) input (by omega)) (fun out k => ?_) rfl
  rw [ByteArray.data_append, Array.toList_append, encodePiece_eq ascii, pieceOf, extract_eq]

theorem encode :
    Steps.Base64.Encode.Tasks.encode =
      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_1_0.encode := encodeWhole_eq standard_ascii

theorem encodeUrl :
    Steps.Base64.Encode.Tasks.encodeUrl =
      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl := encodeWhole_eq url_ascii

end StepsProof.Base64.Encode.Tasks

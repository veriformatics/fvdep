import Fvdep.Base64.Decode.V1_1_0
import Fvdep.Base64.DecodeUrl.V1_1_0
import Steps.Base64.Decode.Tasks
import StepsProof.Base64.Whole

namespace StepsProof.Base64.Decode.Tasks

open Fvdep.Base64.Rfc4648.V1_1_0 (decodeWith standard url)
open Steps.Base64.Decode.Tasks (Piece decodeFrom decodePiece decodeWhole pieceOf valuesOf write)

/-- The table has the number of each byte. -/
theorem value_eq (a : Vector Char 64) (c : UInt8) :
    Steps.Base64.Decode.Tasks.value (valuesOf a) c = place a c := read_ofFn _ _ c.toNat_lt

theorem last_eq {a : Vector Char 64} (good : Good a) (c0 c1 c2 c3 : UInt8) (out : ByteArray) :
    (Steps.Base64.Decode.Tasks.last (valuesOf a) c0 c1 c2 c3 out).map (·.data.toList) =
      (decodeWith a [chr c0, chr c1, chr c2, chr c3]).map (out.data.toList ++ ·) := by
  rw [← lastBytes_eq good]
  simp only [Steps.Base64.Decode.Tasks.last, lastBytes, value_eq]

theorem write_eq (out : ByteArray) (j : UInt32) (a b c : UInt8) (h : j.toNat + 2 < out.size) :
    (write out j a b c h).data.toList =
      ((out.data.toList.set j.toNat a).set (j.toNat + 1) b).set (j.toNat + 2) c := by
  simp only [write, set_eq]

theorem write_size (out : ByteArray) (j : UInt32) (a b c : UInt8) (h : j.toNat + 2 < out.size) :
    (write out j a b c h).size = out.size := by
  show (write out j a b c h).data.toList.length = out.data.toList.length
  rw [write_eq, List.length_set, List.length_set, List.length_set]

/-- The loop writes the bytes of the whole groups from place `i` on over the bytes from place `j`
on. -/
theorem decodeFrom_eq (a : Vector Char 64) (piece : Piece) (i j : UInt32) (out : ByteArray)
    (size : out.size = j.toNat + 3 * ((piece.val.size - i.toNat) / 4)) (few : out.size ≤ 65536) :
    (decodeFrom (valuesOf a) piece i j out).map (·.data.toList) =
      (wholes a ((piece.val.data.toList.drop i.toNat).map chr)).map
        (out.data.toList.take j.toNat ++ ·) := by
  have length : piece.val.data.toList.length = piece.val.size := rfl
  fun_induction decodeFrom (valuesOf a) piece i j out with
  | case1 i j out h x y z w small next hs
    ih =>
    have next' : (j + 3).toNat = (j.toNat + 3) % 4294967296 := rfl
    have room : j.toNat + 3 ≤ out.data.toList.length := h.2
    rw [ih
        (by
          rw [write_size]; omega)
        (by
          rw [write_size]; exact few),
      show (i + 4).toNat = i.toNat + 4 by omega, show (j + 3).toNat = j.toNat + 3 by omega,
      write_eq, take_set_three room, wholes_next a (i := i.toNat) (by omega)]
    simp only [x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs ⊢
    simp only [Array.getElem_toList, hs, ↓reduceIte]
    cases wholes a ((piece.val.data.toList.drop (i.toNat + 4)).map chr) <;> simp [three]
  | case2 i j out h x y z w small next
    hs =>
    rw [wholes_next a (i := i.toNat) (by omega)]
    simp only [x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs
    simp only [Array.getElem_toList, hs, ↓reduceIte, Option.map_none]
  | case3 i j out
    h =>
    have full : out.data.toList.length ≤ j.toNat := by
      show out.size ≤ _
      omega
    rw [wholes_short a _
        (by
          rw [List.length_map, List.length_drop]; omega),
      Option.map_some, Option.map_some, List.append_nil, List.take_of_length_le full]

/-- The bytes of a piece. -/
theorem decodePiece_eq (a : Vector Char 64) (piece : Piece) :
    (decodePiece (valuesOf a) piece).map (·.data.toList) =
      wholes a (piece.val.data.toList.map chr) := by
  have small := piece.property
  have size : (piece.val.extract 0 (piece.val.size / 4 * 3)).size = piece.val.size / 4 * 3 := by
    rw [ByteArray.size_extract]
    omega
  rw [decodePiece,
    decodeFrom_eq a piece 0 0 _
      (by
        show _ = 0 + 3 * ((piece.val.size - 0) / 4)
        omega)
      (by omega)]
  show (wholes a ((List.drop 0 _).map chr)).map (List.take 0 _ ++ ·) = _
  rw [List.drop_zero, List.take_zero]
  simp only [List.nil_append, Option.map_id']

/-- One more piece after `out`. -/
theorem step_eq (a : Vector Char 64) (text out : ByteArray) (size k : Nat) :
    (do
            some (out ++ (← decodePiece (valuesOf a) (pieceOf text size k))) : Option ByteArray).map
        (·.data.toList) =
      (wholes a ((slice (text.data.toList.take size) (65536 * k) 65536).map chr)).map
        (out.data.toList ++ ·) := by
  rw [add_piece, decodePiece_eq, pieceOf, piece_eq]

theorem decodeWhole_eq {a : Vector Char 64} (good : Good a) (ascii : Ascii a) :
    decodeWhole (valuesOf a) = Fvdep.Abi.V1_0_0.decoder (decodeWith a) := by
  funext text
  rw [decodeWhole]
  dsimp only
  split
  · rename_i none
    exact empty_eq good ascii none
  · rename_i some
    split
    · rename_i h
      refine (tasks_eq (fun k => decodePiece (valuesOf a) (pieceOf text _ k)) _ _ _).trans ?_
      exact
        whole_eq good ascii h (all_pieces h (fun out k => step_eq a text out _ k) rfl)
          (last_eq good _ _ _ _)
    · rename_i h
      exact odd_eq good ascii some h

theorem decode :
    Steps.Base64.Decode.Tasks.decode = Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_1_0.decode :=
  decodeWhole_eq standard_good standard_ascii

theorem decodeUrl :
    Steps.Base64.Decode.Tasks.decodeUrl =
      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl :=
  decodeWhole_eq url_good url_ascii

end StepsProof.Base64.Decode.Tasks

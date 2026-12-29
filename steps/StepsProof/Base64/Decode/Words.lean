import Fvdep.Base64.Decode.V1_1_0
import Fvdep.Base64.DecodeUrl.V1_1_0
import Steps.Base64.Decode.Words
import StepsProof.Base64.Whole

namespace StepsProof.Base64.Decode.Words

open Fvdep.Base64.Rfc4648.V1_1_0 (decodeWith standard url)
open Steps.Base64.Decode.Words (Piece decodeFrom decodeWhole pieceOf valuesOf)

/-- The table has the number of each byte. -/
theorem value_eq (a : Vector Char 64) (c : UInt8) :
    Steps.Base64.Decode.Words.value (valuesOf a) c = place a c := read_ofFn _ _ c.toNat_lt

theorem last_eq {a : Vector Char 64} (good : Good a) (c0 c1 c2 c3 : UInt8) (out : ByteArray) :
    (Steps.Base64.Decode.Words.last (valuesOf a) c0 c1 c2 c3 out).map (·.data.toList) =
      (decodeWith a [chr c0, chr c1, chr c2, chr c3]).map (out.data.toList ++ ·) := by
  rw [← lastBytes_eq good]
  simp only [Steps.Base64.Decode.Words.last, lastBytes, value_eq]

/-- The loop writes the bytes of the whole groups from place `i` on after `out`. -/
theorem decodeFrom_eq (a : Vector Char 64) (piece : Piece) (i : UInt32) (out : ByteArray) :
    (decodeFrom (valuesOf a) piece i out).map (·.data.toList) =
      (wholes a ((piece.val.data.toList.drop i.toNat).map chr)).map (out.data.toList ++ ·) := by
  have length : piece.val.data.toList.length = piece.val.size := rfl
  fun_induction decodeFrom (valuesOf a) piece i out with
  | case1 i out h x y z w small next hs out1 out2 out3
    ih =>
    rw [ih, show (i + 4).toNat = i.toNat + 4 by omega, wholes_next a (i := i.toNat) (by omega)]
    simp only [out1, out2, out3, x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs ⊢
    simp only [Array.getElem_toList, hs, ↓reduceIte]
    cases wholes a ((piece.val.data.toList.drop (i.toNat + 4)).map chr) <;>
      simp [ByteArray.data_push, three]
  | case2 i out h x y z w small next
    hs =>
    rw [wholes_next a (i := i.toNat) (by omega)]
    simp only [x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs
    simp only [Array.getElem_toList, hs, ↓reduceIte, Option.map_none]
  | case3 i out h =>
    rw [wholes_short a _
        (by
          rw [List.length_map, List.length_drop]; omega),
      Option.map_some, Option.map_some, List.append_nil]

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
      refine whole_eq good ascii h (all_pieces h (fun out k => ?_) rfl) (last_eq good _ _ _ _)
      rw [decodeFrom_eq]
      show (wholes a ((List.drop 0 (pieceOf text _ k).val.data.toList).map chr)).map _ = _
      rw [List.drop_zero, pieceOf, piece_eq]
    · rename_i h
      exact odd_eq good ascii some h

theorem decode :
    Steps.Base64.Decode.Words.decode = Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_1_0.decode :=
  decodeWhole_eq standard_good standard_ascii

theorem decodeUrl :
    Steps.Base64.Decode.Words.decodeUrl =
      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl :=
  decodeWhole_eq url_good url_ascii

end StepsProof.Base64.Decode.Words

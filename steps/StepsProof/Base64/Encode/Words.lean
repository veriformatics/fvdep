import Fvdep.Base64.Encode.V1_1_0
import Fvdep.Base64.EncodeUrl.V1_1_0
import Steps.Base64.Encode.Words
import StepsProof.Base64.Places

namespace StepsProof.Base64.Encode.Words

open Fvdep.Base64.Rfc4648.V1_1_0 (encodeWith standard url)
open Steps.Base64.Encode.Words (Piece encodeFrom encodeWhole pieceOf)

theorem letter_eq (a : Vector Char 64) (n : Nat) :
    Steps.Base64.Encode.Words.letter a n = letter a n := rfl

/-- The loop writes the text of the whole groups from place `i` on after `out`. -/
theorem encodeFrom_eq {a : Vector Char 64} (ascii : Ascii a) (piece : Piece) (i : UInt32)
    (out : ByteArray) :
    (encodeFrom a piece i out).data.toList =
      out.data.toList ++ bytesOf (encodeWith a (triples (piece.val.data.toList.drop i.toNat))) := by
  have length : piece.val.data.toList.length = piece.val.size := rfl
  fun_induction encodeFrom a piece i out with
  | case1 i out h n out1 out2 out3 out4 small next
    ih =>
    rw [ih, show (i + 3).toNat = i.toNat + 3 by omega, drop_three (i := i.toNat) (by omega),
      triples_next, encodeWith_three]
    simp [bytesOf_symbol ascii, letter_eq, n, out1, out2, out3, out4, ByteArray.data_push,
      ByteArray.getElem_eq_getElem_data]
  | case2 i out h =>
    rw [triples_short
        (by
          rw [List.length_drop]; omega),
      bytes_nil, List.append_nil]

theorem encodeWhole_eq {a : Vector Char 64} (ascii : Ascii a) :
    encodeWhole a = Fvdep.Abi.V1_0_0.encoder (encodeWith a) := by
  funext input
  refine encoder_pieces (lastNumber_eq ascii input (by omega)) (fun out k => ?_) rfl
  rw [encodeFrom_eq ascii]
  show _ ++ bytesOf (encodeWith a (triples (List.drop 0 (pieceOf input k).val.data.toList))) = _
  rw [List.drop_zero, pieceOf, extract_eq]

theorem encode :
    Steps.Base64.Encode.Words.encode =
      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.Encode.V1_1_0.encode := encodeWhole_eq standard_ascii

theorem encodeUrl :
    Steps.Base64.Encode.Words.encodeUrl =
      Fvdep.Abi.V1_0_0.encoder Fvdep.Base64.EncodeUrl.V1_1_0.encodeUrl := encodeWhole_eq url_ascii

end StepsProof.Base64.Encode.Words

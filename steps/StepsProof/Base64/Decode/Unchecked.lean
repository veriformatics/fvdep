import Fvdep.Base64.Decode.V1_1_0
import Fvdep.Base64.DecodeUrl.V1_1_0
import Steps.Base64.Decode.Unchecked
import StepsProof.Base64.Numbers

namespace StepsProof.Base64.Decode.Unchecked

open Fvdep.Base64.Rfc4648.V1_1_0 (decodeWith standard url)
open Steps.Base64.Decode.Unchecked (decodeFrom valuesOf)

/-- The table has the number of each byte. -/
theorem value_eq (a : Vector Char 64) (c : UInt8) :
    Steps.Base64.Decode.Unchecked.value (valuesOf a) c = place a c := read_ofFn _ _ c.toNat_lt

theorem last_eq {a : Vector Char 64} (good : Good a) (c0 c1 c2 c3 : UInt8) (out : ByteArray) :
    (Steps.Base64.Decode.Unchecked.last (valuesOf a) c0 c1 c2 c3 out).map (·.data.toList) =
      (decodeWith a [chr c0, chr c1, chr c2, chr c3]).map (out.data.toList ++ ·) := by
  rw [← lastBytes_eq good]
  simp only [Steps.Base64.Decode.Unchecked.last, lastBytes, value_eq]

/-- The loop writes the bytes of the text from place `i` on after `out`. -/
theorem decodeFrom_eq {a : Vector Char 64} (good : Good a) (text : ByteArray) (i : Nat)
    (out : ByteArray) (hi : i ≤ text.size) :
    (decodeFrom (valuesOf a) text i out).map (·.data.toList) =
      (decodeWith a ((text.data.toList.drop i).map chr)).map (out.data.toList ++ ·) := by
  have length : text.data.toList.length = text.size := rfl
  fun_induction decodeFrom (valuesOf a) text i out with
  | case1 i out h x y z w hs out1 out2 out3
    ih =>
    rw [ih (by omega), drop_four (i := i) (by omega)]
    simp only [List.map_cons, decodeWith_four good,
      drop_more chr (i := i + 4) (h : i + 4 < text.data.toList.length), group_bytes]
    simp only [out1, out2, out3, x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs ⊢
    simp only [Array.getElem_toList, hs, ↓reduceIte, Option.bind_eq_bind, Option.bind_some]
    cases decodeWith a ((text.data.toList.drop (i + 4)).map chr) <;>
      simp [ByteArray.data_push, three]
  | case2 i out h x y z w hs =>
    rw [drop_four (i := i) (by omega)]
    simp only [List.map_cons, decodeWith_four good,
      drop_more chr (i := i + 4) (h : i + 4 < text.data.toList.length), group_bytes]
    simp only [x, y, z, w, value_eq, ByteArray.getElem_eq_getElem_data] at hs
    simp only [Array.getElem_toList, hs, ↓reduceIte, Option.bind_eq_bind, Option.bind_none,
      Option.map_none]
  | case3 i out h0
    h =>
    rw [last_eq good, drop_four (i := i) (by omega), List.drop_eq_nil_of_le (i := i + 4) (by omega)]
    rfl
  | case4 out h0
    h1 =>
    rw [List.drop_eq_nil_of_le (by omega), List.map_nil, decodeWith_nil]
    simp
  | case5 i out h0 h1
    h =>
    rw [decodeWith_short good _
        (by
          simp; omega)
        (by
          simp; omega)]
    rfl

theorem decode :
    Steps.Base64.Decode.Unchecked.decode =
      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.Decode.V1_1_0.decode :=
  decoder_of standard_good standard_ascii fun text => by
    have empty (n : Nat) : (ByteArray.emptyWithCapacity n).data.toList = [] := rfl
    rw [Steps.Base64.Decode.Unchecked.decode, Steps.Base64.Decode.Unchecked.decodeWhole,
      decodeFrom_eq standard_good text 0 _ (Nat.zero_le _), empty]
    simp

theorem decodeUrl :
    Steps.Base64.Decode.Unchecked.decodeUrl =
      Fvdep.Abi.V1_0_0.decoder Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl :=
  decoder_of url_good url_ascii fun text => by
    have empty (n : Nat) : (ByteArray.emptyWithCapacity n).data.toList = [] := rfl
    rw [Steps.Base64.Decode.Unchecked.decodeUrl, Steps.Base64.Decode.Unchecked.decodeWhole,
      decodeFrom_eq url_good text 0 _ (Nat.zero_le _), empty]
    simp

end StepsProof.Base64.Decode.Unchecked

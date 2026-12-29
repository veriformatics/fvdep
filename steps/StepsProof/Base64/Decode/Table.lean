import Fvdep.Base64.Decode.V1_1_0
import Fvdep.Base64.DecodeUrl.V1_1_0
import Steps.Base64.Decode.Table
import StepsProof.Base64.Bytes

namespace StepsProof.Base64.Decode.Table

open Fvdep.Base64.Rfc4648.V1_1_0 (decodeWith standard url)
open Steps.Base64.Decode.Table (valuesOf)

/-- Every symbol has a place in the table. Every other character has no number. -/
theorem value_eq {a : Vector Char 64} (ascii : Ascii a) (c : Char) :
    Steps.Base64.Decode.Table.value (valuesOf a) c = number a c := by
  have get (n : Nat) :
    (valuesOf a).getD n none = if n < 128 then a.toList.idxOf? (Char.ofNat n) else none := by
    rw [valuesOf, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    split <;> rfl
  rw [Steps.Base64.Decode.Table.value, get, Char.ofNat_toNat]
  split
  · rfl
  · rename_i large
    refine (List.idxOf?_eq_none_iff.mpr fun h => large ?_).symm
    obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem h
    have small := ascii ⟨n, Nat.lt_of_lt_of_eq hn (by simp)⟩
    rw [Vector.getElem_toList]
    exact UInt32.lt_iff_toNat_lt.mp small

theorem group_eq {a : Vector Char 64} (ascii : Ascii a) (c0 c1 c2 c3 : Char) (last : Bool) :
    Steps.Base64.Decode.Table.group (valuesOf a) c0 c1 c2 c3 last = group a c0 c1 c2 c3 last := by
  simp only [Steps.Base64.Decode.Table.group, group, value_eq ascii]

theorem same {a : Vector Char 64} (good : Good a) (ascii : Ascii a) :
    ∀ text, Steps.Base64.Decode.Table.decodeWith (valuesOf a) text = decodeWith a text
  | c0 :: c1 :: c2 :: c3 :: rest => by
    rw [decodeWith_four good, ← same good ascii rest, ← group_eq ascii]
    rfl
  | [] => (decodeWith_nil a).symm
  | [_] | [_, _] | [_, _, _] => (decodeWith_short good _ (by simp) (by simp)).symm

theorem decode : Steps.Base64.Decode.Table.decode = Fvdep.Base64.Decode.V1_1_0.decode :=
  funext (same standard_good standard_ascii)

theorem decodeUrl : Steps.Base64.Decode.Table.decodeUrl = Fvdep.Base64.DecodeUrl.V1_1_0.decodeUrl :=
  funext (same url_good url_ascii)

end StepsProof.Base64.Decode.Table

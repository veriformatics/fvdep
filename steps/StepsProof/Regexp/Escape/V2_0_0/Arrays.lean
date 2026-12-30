import Steps.Regexp.Escape.V2_0_0.Arrays
import StepsProof.Regexp.Units

namespace StepsProof.Regexp.Escape.V2_0_0.Arrays

open Steps.Regexp.Escape.V2_0_0.Arrays (escapeFrom)

theorem pushes (units : List UInt16) (out : ByteArray) :
    (units.foldl Steps.Regexp.Escape.V2_0_0.Arrays.push out).data.toList =
      out.data.toList ++ bytes units := pushes_eq units out

/-- The loop writes the characters from place `i` on after `out`. -/
theorem escapeFrom_eq (input : ByteArray) (i : Nat) (out : ByteArray) :
    (escapeFrom input i out).data.toList = out.data.toList ++ rest input i := by
  fun_induction escapeFrom input i out with
  | case1 i out h unit pair ih =>
    rw [ih, append_eq, extract_eq, next_pair h pair, List.append_assoc]
  | case2 i out h unit one
    ih =>
    rw [ih, pushes, next_one h (Bool.eq_false_iff.mpr one), List.append_assoc]
    rfl
  | case3 i out h => rw [rest_end h, List.append_nil]

theorem escape :
    Steps.Regexp.Escape.V2_0_0.Arrays.escape =
      Fvdep.Abi.V1_1_0.utf16le Fvdep.Regexp.Escape.V2_0_0.escape := by
  apply utf16le_of
  · intro input odd
    rw [Steps.Regexp.Escape.V2_0_0.Arrays.escape, ite_eq_left odd]
  · intro input even
    rw [Steps.Regexp.Escape.V2_0_0.Arrays.escape, ite_eq_right (by omega)]
    dsimp only
    split
    · rename_i h
      split
      · rename_i letter
        refine ⟨_, rfl, ?_⟩
        rw [escapeFrom_eq, start_letter h letter, pushes, empty_eq, List.nil_append]
        rfl
      · rename_i other
        refine ⟨_, rfl, ?_⟩
        rw [escapeFrom_eq, start_other fun _ => Bool.eq_false_iff.mpr other, empty_eq,
          List.nil_append]
    · rename_i h
      refine ⟨_, rfl, ?_⟩
      rw [start_other fun h' => absurd h' h, rest_end h, empty_eq]

end StepsProof.Regexp.Escape.V2_0_0.Arrays

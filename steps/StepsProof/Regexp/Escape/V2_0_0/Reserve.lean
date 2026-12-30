import Steps.Regexp.Escape.V2_0_0.Reserve
import StepsProof.Regexp.Units

namespace StepsProof.Regexp.Escape.V2_0_0.Reserve

open Fvdep.Abi.V1_1_0 (bytesOf)
open Fvdep.Regexp.Escape.V2_0_0 (code isLeading written)
open Steps.Regexp.Escape.V2_0_0.Reserve (codes escapeFrom texts)

theorem texts_eq {unit : UInt16} (small : unit.toNat < 128) :
    texts[unit.toNat].data.toList = bytes (written [unit]) :=
  congrArg (·.data.toList) (table_eq (fun unit => bytesOf (written [unit])) small)

theorem codes_eq {unit : UInt16} (small : unit.toNat < 128) :
    codes[unit.toNat].data.toList = bytes (code unit) :=
  congrArg (·.data.toList) (table_eq (fun unit => bytesOf (code unit)) small)

theorem pushes (units : List UInt16) (out : ByteArray) :
    (units.foldl Steps.Regexp.Escape.V2_0_0.Reserve.push out).data.toList =
      out.data.toList ++ bytes units := pushes_eq units out

/-- The loop writes the characters from place `i` on after `out`. -/
theorem escapeFrom_eq (input : ByteArray) (i : Nat) (out : ByteArray) :
    (escapeFrom input i out).data.toList = out.data.toList ++ rest input i := by
  fun_induction escapeFrom input i out with
  | case1 i out h unit small
    ih =>
    have one : (isLeading unit && trailingAt input (i + 2)) = false := by
      rw [ascii_leading small, Bool.false_and]
    rw [ih, append_eq, texts_eq small, next_one h one, List.append_assoc]
    rfl
  | case2 i out h unit large pair ih =>
    rw [ih, append_eq, extract_eq, next_pair h pair, List.append_assoc]
  | case3 i out h unit large one coded
    ih =>
    have same : written [unitAt input i h] = code (unitAt input i h) :=
      written_code (not_small large) coded
    rw [ih, pushes, next_one h (Bool.eq_false_iff.mpr one), same, List.append_assoc]
    rfl
  | case4 i out h unit large one plain
    ih =>
    have same : written [unitAt input i h] = [unitAt input i h] :=
      written_same (not_small large) (Bool.eq_false_iff.mpr plain)
    have added := pushes [unitAt input i h] out
    rw [List.foldl_cons, List.foldl_nil] at added
    rw [ih, next_one h (Bool.eq_false_iff.mpr one), same, ← List.append_assoc, ← added]
    rfl
  | case5 i out h => rw [rest_end h, List.append_nil]

theorem escape :
    Steps.Regexp.Escape.V2_0_0.Reserve.escape =
      Fvdep.Abi.V1_1_0.utf16le Fvdep.Regexp.Escape.V2_0_0.escape := by
  apply utf16le_of
  · intro input odd
    rw [Steps.Regexp.Escape.V2_0_0.Reserve.escape, ite_eq_left odd]
  · intro input even
    rw [Steps.Regexp.Escape.V2_0_0.Reserve.escape, ite_eq_right (by omega)]
    dsimp only
    split
    · rename_i h
      split
      · rename_i letter
        refine ⟨_, rfl, ?_⟩
        rw [escapeFrom_eq, start_letter h letter.1, append_eq, codes_eq letter.2, reserved_eq,
          List.nil_append]
        rfl
      · rename_i other
        refine ⟨_, rfl, ?_⟩
        rw [escapeFrom_eq,
          start_other fun _ =>
            Bool.eq_false_iff.mpr fun letter => other ⟨letter, letter_ascii letter⟩,
          reserved_eq, List.nil_append]
    · rename_i h
      refine ⟨_, rfl, ?_⟩
      rw [start_other fun h' => absurd h' h, rest_end h, reserved_eq]

end StepsProof.Regexp.Escape.V2_0_0.Reserve

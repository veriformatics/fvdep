import Steps.Regexp.Escape.V2_0_0.Runs
import StepsProof.Regexp.Units

namespace StepsProof.Regexp.Escape.V2_0_0.Runs

open Fvdep.Abi.V1_1_0 (bytesOf)
open Fvdep.Regexp.Escape.V2_0_0 (code isLeading written)
open Steps.Regexp.Escape.V2_0_0.Runs (codes copy escapeFrom stays texts)

theorem texts_eq {unit : UInt16} (small : unit.toNat < 128) :
    texts[unit.toNat].data.toList = bytes (written [unit]) :=
  congrArg (·.data.toList) (table_eq (fun unit => bytesOf (written [unit])) small)

theorem codes_eq {unit : UInt16} (small : unit.toNat < 128) :
    codes[unit.toNat].data.toList = bytes (code unit) :=
  congrArg (·.data.toList) (table_eq (fun unit => bytesOf (code unit)) small)

/-- An ASCII character with a 1 in the table stays as it is. -/
theorem stays_eq {unit : UInt16} (small : unit.toNat < 128)
    (one : stays.val[unit.toNat]'(Nat.lt_of_lt_of_eq small stays.property.symm) = 1) :
    written [unit] = [unit] := by
  have entry :
    stays.val[unit.toNat]'(Nat.lt_of_lt_of_eq small stays.property.symm) =
      if written [unit.toNat.toUInt16] = [unit.toNat.toUInt16] then 1 else 0 := by
    unfold stays
    exact read_ofFn _ _ small
  have same : unit.toNat.toUInt16 = unit := UInt16.ofNat_toNat
  rw [entry, same] at one
  split at one
  · assumption
  · cases one

/-- The bytes that stay come after `out`. -/
theorem copy_eq (input : ByteArray) (start i : Nat) (out : ByteArray) :
    (copy input start i out).data.toList = out.data.toList ++ slice input start (i - start) := by
  rw [copy]
  split
  · rw [ByteArray.copySlice_eq_append]
    have size : out.data.size = out.size := rfl
    simp [slice, ByteArray.data_extract, List.extract_eq_take_drop, size]
  · rename_i h
    rw [show i - start = 0 by omega, slice_zero, List.append_nil]

theorem pushes (units : List UInt16) (out : ByteArray) :
    (units.foldl Steps.Regexp.Escape.V2_0_0.Runs.push out).data.toList =
      out.data.toList ++ bytes units := pushes_eq units out

/-- The loop writes the bytes from place `start` to place `i`, and the characters from place `i`
on, after `out`. -/
theorem escapeFrom_eq (input : ByteArray) (start i : Nat) (out : ByteArray) (h : start ≤ i) :
    (escapeFrom input start i out).data.toList =
      out.data.toList ++ slice input start (i - start) ++ rest input i := by
  fun_induction escapeFrom input start i out with
  | case1 start i out h' unit small one
    ih =>
    have single : (isLeading unit && trailingAt input (i + 2)) = false := by
      rw [ascii_leading small, Bool.false_and]
    have same : written [unitAt input i h'] = [unitAt input i h'] := stays_eq small one
    rw [ih (by omega), next_one h' single, same, bytes_unitAt, slice_more input h]
    simp only [List.append_assoc]
  | case2 start i out h' unit small other
    ih =>
    have single : (isLeading unit && trailingAt input (i + 2)) = false := by
      rw [ascii_leading small, Bool.false_and]
    rw [ih (Nat.le_refl _), next_one h' single, append_eq, copy_eq, texts_eq small, Nat.sub_self,
      slice_zero]
    simp only [List.append_assoc, List.nil_append]
    rfl
  | case3 start i out h' unit large pair
    ih =>
    rw [ih (by omega), next_pair h' pair, slice_more input h]
    simp only [List.append_assoc]
  | case4 start i out h' unit large one coded
    ih =>
    have same : written [unitAt input i h'] = code (unitAt input i h') :=
      written_code (not_small large) coded
    rw [ih (Nat.le_refl _), pushes, next_one h' (Bool.eq_false_iff.mpr one), same, copy_eq,
      Nat.sub_self, slice_zero, List.append_nil, List.append_assoc _ _ (rest input (i + 2))]
    rfl
  | case5 start i out h' unit large one plain
    ih =>
    have same : written [unitAt input i h'] = [unitAt input i h'] :=
      written_same (not_small large) (Bool.eq_false_iff.mpr plain)
    rw [ih (by omega), next_one h' (Bool.eq_false_iff.mpr one), same, bytes_unitAt,
      slice_more input h]
    simp only [List.append_assoc]
  | case6 start i out h' => rw [copy_eq, rest_end h', List.append_nil]

theorem escape :
    Steps.Regexp.Escape.V2_0_0.Runs.escape =
      Fvdep.Abi.V1_1_0.utf16le Fvdep.Regexp.Escape.V2_0_0.escape := by
  apply utf16le_of
  · intro input odd
    rw [Steps.Regexp.Escape.V2_0_0.Runs.escape, ite_eq_left odd]
  · intro input even
    rw [Steps.Regexp.Escape.V2_0_0.Runs.escape, ite_eq_right (by omega)]
    dsimp only
    split
    · rename_i h
      split
      · rename_i letter
        refine ⟨_, rfl, ?_⟩
        rw [escapeFrom_eq _ _ _ _ (Nat.le_refl _), Nat.sub_self, slice_zero, List.append_nil,
          start_letter h letter.1, append_eq, codes_eq letter.2, reserved_eq, List.nil_append]
        rfl
      · rename_i other
        refine ⟨_, rfl, ?_⟩
        rw [escapeFrom_eq _ _ _ _ (Nat.le_refl _), Nat.sub_self, slice_zero, List.append_nil,
          start_other fun _ =>
            Bool.eq_false_iff.mpr fun letter => other ⟨letter, letter_ascii letter⟩,
          reserved_eq, List.nil_append]
    · rename_i h
      refine ⟨_, rfl, ?_⟩
      rw [start_other fun h' => absurd h' h, rest_end h, reserved_eq]

end StepsProof.Regexp.Escape.V2_0_0.Runs

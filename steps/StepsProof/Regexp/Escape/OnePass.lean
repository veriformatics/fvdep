import Fvdep.Regexp.Escape.V1_1_0
import Steps.Regexp.Escape.OnePass

namespace StepsProof.Regexp.Escape.OnePass

open Fvdep.Regexp.Escape.V1_1_0 (written)
open Steps.Regexp.Escape.OnePass (loop table writtenFast)

theorem writtenFast_eq : writtenFast = written := by
  funext c
  rw [writtenFast]
  split
  · rw [table, Vector.getElem_ofFn, Char.ofNat_toNat]
  · rfl

/-- The loop writes the text of all characters after the result so far. -/
theorem loop_eq (text : List Char) :
    ∀ done : List Char, loop done text = done.reverse ++ text.flatMap written := by
  induction text with
  | nil =>
    intro done
    rw [loop, List.flatMap_nil, List.append_nil]
  | cons c text ih =>
    intro done
    rw [loop, ih, List.reverseAux_eq, List.reverse_append, List.reverse_reverse, writtenFast_eq,
      List.flatMap_cons, List.append_assoc]

theorem escape : Steps.Regexp.Escape.OnePass.escape = Fvdep.Regexp.Escape.V1_1_0.escape := by
  funext text
  cases text with
  | nil => rfl
  | cons first rest =>
    rw [Steps.Regexp.Escape.OnePass.escape, loop_eq, List.reverse_reverse,
      Fvdep.Regexp.Escape.V1_1_0.escape]

end StepsProof.Regexp.Escape.OnePass

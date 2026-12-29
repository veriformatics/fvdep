import Fvdep.Regexp.Escape.V1_1_0
import Steps.Regexp.Escape.Table

namespace StepsProof.Regexp.Escape.Table

open Fvdep.Regexp.Escape.V1_1_0 (written)
open Steps.Regexp.Escape.Table (table writtenFast)

theorem writtenFast_eq : writtenFast = written := by
  funext c
  rw [writtenFast]
  split
  · rw [table, Vector.getElem_ofFn, Char.ofNat_toNat]
  · rfl

theorem escape : Steps.Regexp.Escape.Table.escape = Fvdep.Regexp.Escape.V1_1_0.escape := by
  funext text
  cases text with
  | nil => rfl
  | cons first rest =>
    rw [Steps.Regexp.Escape.Table.escape, writtenFast_eq, Fvdep.Regexp.Escape.V1_1_0.escape]

end StepsProof.Regexp.Escape.Table

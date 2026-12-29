import FvdepProofs.Regexp.Escape.V1_1_0
import Statements.Change

/-! The statement of `regexp.escape` needs both parts. -/

namespace Statements.Regexp

open Fvdep.Regexp.Escape.V1_1_0

/-- The empty text gives `x`. Every other text is escaped. -/
def emptyWrong : List Char → List Char
  | [] => ['x']
  | text => escape text

/-- The right number of characters, each one `x`. -/
def allX (text : List Char) : List Char := (escape text).map fun _ => 'x'

theorem empty : changed% weaker 1 Correct emptyWrong :=
  ⟨⟨trivial, fun _ _ => rfl⟩, fun all => absurd all.1 (by decide)⟩

theorem characters : changed% weaker 2 Correct allX :=
  ⟨⟨rfl, fun _ _ => by
      rw [allX, List.length_map]; rfl⟩,
    fun all => absurd (all.2 'a' []) (by decide)⟩

end Statements.Regexp

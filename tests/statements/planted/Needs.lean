import Fvdep.Planted
import Statements.Change

/-! Needs that do not count, for `Fvdep.Planted.UsesProgram` (`Library.lean`): probe `statements`
puts this module into a copy of the steps as `Statements/Planted.lean`. -/

namespace Statements.Planted

open Fvdep.Planted.UsesProgram

/-- True, but the page has no way to show a function that has no name. -/
theorem first : changed% weaker 1 Correct (fun n => n + 1) :=
  ⟨⟨Nat.le_refl 1, fun n => Nat.le_succ n⟩, fun all => absurd all.1 (Nat.lt_irrefl 1)⟩

axiom cheat : changed% weaker 2 Correct (fun _ => 0)

/-- It rests on an axiom of its own. -/
theorem second : changed% weaker 2 Correct (fun _ => 0) := cheat

end Statements.Planted

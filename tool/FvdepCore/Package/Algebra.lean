import Fvdep.Profile.V1_0_0

/-! U10 A + P0 (contract `docs/contracts/U10-profiles.md`): the profile algebra fvdep supports —
`Fvdep/Profile/V1_0_0.lean`'s exact bytes, embedded (the import makes Lake's trace cover the file:
Lake 4.35 traces no `include_str` file), + the constants P0 pins + A2's statements name. -/

namespace FvdepCore.Package.Algebra

open Lean

/-- The algebra's module. -/
def algebraModule : Name := `Fvdep.Profile.V1_0_0

/-- The algebra's source path (C4's canonical path of `algebraModule`). -/
def algebraPath : String := "Fvdep/Profile/V1_0_0.lean"

/-- `Fvdep/Profile/V1_0_0.lean` as fvdep supports it (P0 compares the library's file with these
bytes). -/
def algebraText : String := include_str ".." / ".." / ".." / "Fvdep" / "Profile" / "V1_0_0.lean"

/-- P0: the constants the algebra declares, in P0's order. -/
def algebraConsts : List Name :=
  [``Fvdep.Profile.V1_0_0.Deviation, ``Fvdep.Profile.V1_0_0.Deviation.mk,
    ``Fvdep.Profile.V1_0_0.pick, ``Fvdep.Profile.V1_0_0.expected, ``Fvdep.Profile.V1_0_0.Exact,
    ``Fvdep.Profile.V1_0_0.Witness, ``Fvdep.Profile.V1_0_0.uncurry2, ``Fvdep.Profile.V1_0_0.latin1,
    ``Fvdep.Profile.V1_0_0.ascii, ``Fvdep.Profile.V1_0_0.scalars, ``Fvdep.Profile.V1_0_0.utf16]

/-- A2's `Deviation`. -/
def deviationName : Name := ``Fvdep.Profile.V1_0_0.Deviation

/-- A2's `Deviation.mk`. -/
def deviationMkName : Name := ``Fvdep.Profile.V1_0_0.Deviation.mk

/-- A2's `Exact`. -/
def exactName : Name := ``Fvdep.Profile.V1_0_0.Exact

/-- A2's `Witness`. -/
def witnessName : Name := ``Fvdep.Profile.V1_0_0.Witness

/-- A2's `uncurry2`. -/
def uncurry2Name : Name := ``Fvdep.Profile.V1_0_0.uncurry2

end FvdepCore.Package.Algebra

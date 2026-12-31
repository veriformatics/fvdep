import FvdepCore.Sandbox

/-! ## U5 T3: the step limits' relation (A1) -/

namespace Sandbox

open FvdepCore.Sandbox

def cases : List (String × (Unit → Bool)) :=
  [("sandbox: the default limits hold T3's relation (the per-file cap = workBytes / 8)", fun _ =>
      ({} : Limits).check.isNone && ({} : Limits).fileCap == 134217728),
    ("sandbox: a per-file cap above workBytes / 8 is refused, at it accepted", fun _ =>
      ({ workBytes := 800000, fileBytes := some 100001 } : Limits).check.isSome &&
        ({ workBytes := 800000, fileBytes := some 100000 } : Limits).check.isNone),
    ("sandbox: workBytes below 8 leaves a per-file cap of 0, refused", fun _ =>
      ({ workBytes := 7 } : Limits).check.isSome && ({ workBytes := 8 } : Limits).check.isNone),
    ("sandbox: a tmpfs size above bwrap's cap (2^63 − 1) is refused, at it accepted", fun _ =>
      let cap := 9223372036854775807
      ({ workBytes := cap + 1 } : Limits).check.isSome &&
        ({ tmpBytes := cap + 1 } : Limits).check.isSome &&
        ({ workBytes := cap, tmpBytes := cap } : Limits).check.isNone)]

end Sandbox

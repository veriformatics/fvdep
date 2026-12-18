import FvdepAudit.Grow.State.Spec
import FvdepCore.Grow.Move

/-! B1–B5 (contract `docs/contracts/U13-growth.md` B), written apart from `FvdepCore.Grow.Budget`:
used(d) as a filtered sum, B2's reservation + stops, the B5 statements over a committed state
change (`step`). -/

namespace FvdepAudit.Grow.Budget.Spec

open FvdepCore.Grow

/-- B1: used(d) — over the attempts started on day `d` (⌊started / 86,400⌋), `end.charged` when
ended, else `reserved`. -/
def usedS (d : Nat) (as : List Attempt) : Nat :=
  ((as.filter fun a => a.started / 86400 = d).map fun a =>
      (a.ended.map (·.charged)).getD a.reserved).sum

/-- B2: `reserved` = min(`attempt_minutes`, ⌊(the window's end − now) / 60⌋); the window ends by
the UTC day's end, or 9999-12-31T23:59:59Z (S4's last `<t>`), whichever is earlier. -/
def reservedS (c : Config) (now : Nat) : Nat :=
  min c.attempt ((min (86400 * (now / 86400 + 1)) 253402300799 - now) / 60)

/-- B2 at `now`: 0 minutes = the day ends in under a minute; used(today) + `reserved` above
`daily_minutes` = the budget stop (used, daily); else the reservation. -/
def budgetS (c : Config) (as : List Attempt) (now : Nat) : Except BudgetStop Nat :=
  if reservedS c now = 0 then .error .dayEnds
  else
    if usedS (now / 86400) as + reservedS c now ≤ c.daily then .ok (reservedS c now)
    else .error (.budget (usedS (now / 86400) as) c.daily)

/-- E1: `min (b · 2^(k − 1)) m`. -/
def backoffS (c : Config) (k : Nat) : Nat := min (c.backoff * 2 ^ (k - 1)) c.backoffMax

end FvdepAudit.Grow.Budget.Spec

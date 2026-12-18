import FvdepCore.Grow.Config
import FvdepCore.Grow.State

/-! The budget + the managed cutoff (contract `docs/contracts/U13-growth.md` B1–B4, E1's backoff):
pure functions of the attempts, the configuration + one clock reading. A restart reads the same
budget: nothing but the attempts records it (B5). -/

namespace FvdepCore.Grow

/-- B1: the UTC day of a time (a day = 86,400 s, no leap second). -/
def day (t : Nat) : Nat := t / 86400

/-- B2: the end of day `d`'s window — the next midnight, or S4's last time on the last day it
represents (a lease stays a `<t>`). -/
def dayEnd (d : Nat) : Nat := min (86400 * (d + 1)) Text.maxTime

/-- B1: what an attempt costs its day — its charge once ended, else its reservation (an expired
open attempt reads as `superseded`, which charges its reservation: the same cost). -/
def Attempt.cost (a : Attempt) : Nat :=
  match a.ended with
  | some e => e.charged
  | none => a.reserved

/-- B1: the costs of the attempts started on day `d`, added to `acc` (a loop). -/
def usedGo (d : Nat) (acc : Nat) : List Attempt → Nat
  | [] => acc
  | a :: as => usedGo d (if day a.started = d then acc + a.cost else acc) as

/-- B1: used(d). -/
def usedOn (d : Nat) (as : List Attempt) : Nat := usedGo d 0 as

/-- B2: a start's reservation at `now` — `attempt_minutes`, cut to the whole minutes left in the
window. -/
def reservation (c : Config) (now : Nat) : Nat := min c.attempt ((dayEnd (day now) - now) / 60)

/-- B2's stops: the window ends in under a minute; the day's budget cannot hold the reservation
(used minutes, `daily_minutes`). -/
inductive BudgetStop where
  | dayEnds
  | budget (used daily : Nat)
  deriving DecidableEq

/-- B2: `start`'s reservation at `now` over the attempts, or why none fits. -/
def budgetCheck (c : Config) (as : List Attempt) (now : Nat) : Except BudgetStop Nat :=
  let r := reservation c now
  if r = 0 then .error .dayEnds
  else
    let u := usedOn (day now) as
    if c.daily < u + r then .error (.budget u c.daily) else .ok r

/-- B4: an end at `now` charges the minutes since the start, rounded up. -/
def charge (a : Attempt) (now : Nat) : Nat := (now - a.started + 59) / 60

/-- E1: `min (x · 2^j) m`, doubling no further once the cap is reached. -/
def capDouble (m : Nat) : Nat → Nat → Nat
  | x, 0 => min x m
  | x, j + 1 => if m ≤ x then m else capDouble m (2 * x) j

/-- E1: the backoff after `k ≥ 1` refused or drafted ends, in hours:
`min (backoff_hours · 2^(k − 1)) backoff_max_hours`. -/
def backoffHours (c : Config) (k : Nat) : Nat := capDouble c.backoffMax c.backoff (k - 1)

end FvdepCore.Grow

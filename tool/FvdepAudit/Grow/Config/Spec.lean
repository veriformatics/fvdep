import FvdepCore.Grow.Config

/-! U13 S5 `config.toml` written apart from `FvdepCore.Grow.Config` (contract
`docs/contracts/U13-growth.md` S5): a member's acceptance, the settings a tree denotes. Shared with
the code (data): `Config`, M's tree type + the key table `keyRule` (S5's bounds + defaults). -/

namespace FvdepAudit.Grow.Config.Spec

open FvdepCore.Grow
open FvdepCore.Scan.Toml (Value)

/-- S5: a member — `schema`, or a known key whose value is an integer inside its bounds. -/
def MemberOkS (kv : String × Value) : Prop :=
  kv.1 = "schema" ∨
    ∃ (r : KeyRule) (n : Nat), keyRule kv.1 = some r ∧ kv.2 = .int n ∧ r.lo ≤ n ∧ n ≤ r.hi

/-- A key's setting: its integer when the tree holds one, else its default. -/
def settingS (kvs : List (String × Value)) (k : String) (d : Nat) : Nat :=
  match kvs.lookup k with
  | some (.int n) => n.toNat
  | _ => d

/-- S5: the settings the members denote (each absent key at its default). -/
def settingsS (kvs : List (String × Value)) : Config :=
  ⟨settingS kvs "daily_minutes" 480, settingS kvs "attempt_minutes" 240,
    settingS kvs "backoff_hours" 24, settingS kvs "backoff_max_hours" 768,
    settingS kvs "min_free_mib" 1024, settingS kvs "ranking_size" 200,
    settingS kvs "resolve_limit" 50⟩

/-- S5: a tree denoting settings — a table whose `schema` is 1, every member accepted, the
settings it denotes with `attempt_minutes ≤ daily_minutes` + `backoff_hours ≤ backoff_max_hours`. -/
def ConfigS (t : Value) (c : Config) : Prop :=
  ∃ kvs,
    t = .tbl kvs ∧
      kvs.lookup "schema" = some (.int 1) ∧
      (∀ kv ∈ kvs, MemberOkS kv) ∧
      c = settingsS kvs ∧ c.attempt ≤ c.daily ∧ c.backoff ≤ c.backoffMax

end FvdepAudit.Grow.Config.Spec

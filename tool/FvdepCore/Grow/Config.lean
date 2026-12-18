import FvdepCore.Project
import FvdepCore.Scan.Toml

/-! The operator's settings `config.toml` (contract `docs/contracts/U13-growth.md` S5): U12 M's
tree → the typed settings (`schema = 1` first, then each key in document order: a known key, an
integer, inside its bounds; then the two cross-key bounds), every absent key at its default; the
file's read (absent = every default). No encoder: the operator writes the file. -/

namespace FvdepCore.Grow

/-- S5: the settings, every default applied. -/
structure Config where
  daily : Nat
  attempt : Nat
  backoff : Nat
  backoffMax : Nat
  minFree : Nat
  rankingSize : Nat
  resolveLimit : Nat
  deriving DecidableEq

/-- S5: a key's bounds + default. -/
structure KeyRule where
  lo : Nat
  hi : Nat
  dflt : Nat

/-- S5: the keys after `schema`, their bounds + defaults. -/
def keyRule : String → Option KeyRule
  | "daily_minutes" => some ⟨1, 1440, 480⟩
  | "attempt_minutes" => some ⟨1, 1440, 240⟩
  | "backoff_hours" => some ⟨1, 8760, 24⟩
  | "backoff_max_hours" => some ⟨1, 87600, 768⟩
  | "min_free_mib" => some ⟨0, 1048576, 1024⟩
  | "ranking_size" => some ⟨1, 10000, 200⟩
  | "resolve_limit" => some ⟨1, 1000, 50⟩
  | _ => none

/-- S5: the config file's cap. -/
def configCap : Nat := 65536

/-- A member's cause, or none when it is `schema` or a known key's integer inside its bounds. -/
def memberCause (kv : String × Scan.Toml.Value) : Option String :=
  if kv.1 == "schema" then none
  else
    match keyRule kv.1, kv.2 with
    | none, _ => some s!"{kv.1}: unknown key"
    | some r, .int n =>
      if (r.lo : Int) ≤ n ∧ n ≤ (r.hi : Int) then none
      else some s!"{kv.1}: {n} is outside {r.lo}–{r.hi}"
    | some _, _ => some s!"{kv.1}: not an integer"

/-- A key's value (its integer when present, else its default). -/
def valueOf (kvs : List (String × Scan.Toml.Value)) (k : String) (d : Nat) : Nat :=
  match kvs.lookup k with
  | some (.int n) => n.toNat
  | _ => d

/-- S5: the settings the members denote. -/
def settingsOf (kvs : List (String × Scan.Toml.Value)) : Config :=
  { daily := valueOf kvs "daily_minutes" 480
    attempt := valueOf kvs "attempt_minutes" 240
    backoff := valueOf kvs "backoff_hours" 24
    backoffMax := valueOf kvs "backoff_max_hours" 768
    minFree := valueOf kvs "min_free_mib" 1024
    rankingSize := valueOf kvs "ranking_size" 200
    resolveLimit := valueOf kvs "resolve_limit" 50 }

/-- S5: the settings an absent file denotes. -/
def Config.defaults : Config := settingsOf []

/-- S5: M's tree → the settings, else `<key>: <cause>`. -/
def configOf (t : Scan.Toml.Value) : Except String Config :=
  match t with
  | .tbl kvs =>
    match kvs.lookup "schema" with
    | none => .error "schema: missing"
    | some (.int 1) =>
      match kvs.findSome? memberCause with
      | some cause => .error cause
      | none =>
        let c := settingsOf kvs
        if c.daily < c.attempt then
          .error s!"attempt_minutes: {c.attempt} exceeds daily_minutes {c.daily}"
        else
          if c.backoffMax < c.backoff then
            .error s!"backoff_hours: {c.backoff} exceeds backoff_max_hours {c.backoffMax}"
          else .ok c
    | some _ => .error "schema: must be 1"
  | _ => .error "schema: missing"

/-- S5: the read's outcome — the settings, an `io` fault or a `config` refusal (their details). -/
inductive ConfigRead where
  | ok (c : Config)
  | io (detail : String)
  | refused (detail : String)
  deriving DecidableEq

/-- S5: `config.toml`'s observation (U5 S1's read, ≤ `configCap` bytes) at `path`: absent = every
default; a link, a special file, over the cap or a fault = `io`; M's refusal = `<path>: line <l>
column <c>: <cause>`; the tree's refusal = `<path>: <key>: <cause>`. -/
def readConfig (path : String) : FvdepCore.Project.FileObs → ConfigRead
  | .absent => .ok Config.defaults
  | .nonregular k =>
    .io (if k == .link then s!"{path} is a link" else s!"{path} is not a regular file")
  | .tooLarge => .io s!"{path} is over 64 KiB"
  | .fault why => .io s!"{path} could not be read: {why}"
  | .bytes b =>
    match Scan.Toml.read b with
    | .error r => .refused s!"{path}: {r.text}"
    | .ok t =>
      match configOf t with
      | .ok c => .ok c
      | .error cause => .refused s!"{path}: {cause}"

end FvdepCore.Grow

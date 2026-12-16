import FvdepCore.Scan.Layout

/-! The member forms a lock file's tables take (`docs/contracts/U12-scan.md` C1–C2, U1–U5, P1–P3,
V1–V2), written apart from the shipped checks (`FvdepCore.Scan.Layout`): a table's members (TOML
tables + J objects alike), each a read member of a stated form or an ignored name; a TOML record's
fields = its members' values; shipped rules that decide a spec's (`Corr`). -/

namespace FvdepAudit.Scan.Layout.Spec

open FvdepCore.Scan.Layout (Rules)
open FvdepCore.Scan.Toml (Value)

/-- A table's member rules over values `V`: each read member's form by name + the ignored names
(any value). -/
structure RulesS (V : Type) where
  read : List (String × (V → Prop))
  ignored : List String

/-- Every member of a table holds its rule: a read member its form, else an ignored name (any
other name = an unknown member). -/
def PassS {V : Type} (r : RulesS V) (kvs : List (String × V)) : Prop :=
  ∀ kv ∈ kvs,
    match r.read.lookup kv.1 with
    | some P => P kv.2
    | none => kv.1 ∈ r.ignored

/-- A string. -/
def IsStr (v : Value) : Prop := ∃ s, v = .str s

/-- An array. -/
def IsArr (v : Value) : Prop := ∃ xs, v = .arr xs

/-- An array of strings. -/
def IsStrs (v : Value) : Prop := ∃ xs, v = .arr xs ∧ ∀ x ∈ xs, IsStr x

/-- Member `k` = the string `s`. -/
def StrAt (kvs : List (String × Value)) (k s : String) : Prop := kvs.lookup k = some (.str s)

/-- Member `k` absent (`none`) or the string `s` (`some s`). -/
def OptStrAt (kvs : List (String × Value)) (k : String) : Option String → Prop
  | none => kvs.lookup k = none
  | some s => kvs.lookup k = some (.str s)

/-- Member `k` absent (`[]`) or the array of the strings `ss`. -/
def StrsAt (kvs : List (String × Value)) (k : String) (ss : List String) : Prop :=
  (kvs.lookup k = none ∧ ss = []) ∨ kvs.lookup k = some (.arr (ss.map .str))

/-- A J string. -/
def IsJStr (v : FvdepCore.Json.Value) : Prop := ∃ s, v = .str s

/-- A J boolean. -/
def IsJBool (v : FvdepCore.Json.Value) : Prop := ∃ b, v = .bool b

/-- A J array. -/
def IsJArr (v : FvdepCore.Json.Value) : Prop := ∃ xs, v = .arr xs

/-- A J string or `null`. -/
def IsJStrOrNull (v : FvdepCore.Json.Value) : Prop := v = .null ∨ IsJStr v

/-- The shipped read rules decide the spec's: the same names in order, each check ok ⇔ its form. -/
def CorrRead {V : Type} :
    List (String × (V → Except String Unit)) → List (String × (V → Prop)) → Prop
  | [], [] => True
  | a :: r, b :: rs => a.1 = b.1 ∧ (∀ v, a.2 v = .ok () ↔ b.2 v) ∧ CorrRead r rs
  | _, _ => False

/-- Corresponding rules: the read rules correspond + the same ignored names. -/
def Corr {V : Type} (r : Rules V) (rs : RulesS V) : Prop :=
  CorrRead r.read rs.read ∧ r.ignored = rs.ignored

end FvdepAudit.Scan.Layout.Spec

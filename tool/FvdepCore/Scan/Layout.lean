import FvdepCore.Scan.Toml
import Std.Data.HashMap

/-! Layout + graph helpers shared by the lock-file readers (`docs/contracts/U12-scan.md` A6, B3, L4,
O4): a table's members checked in document order against its rules, a refusal's cause
`<path>: <reason>` (the caller prefixes each enclosing path component), B3's bounds + the "exactly
one" candidate maps the edge relations read. -/

namespace FvdepCore.Scan.Layout

open Toml (Value)

/-- B3: identities per file. -/
def maxIds : Nat := 262144

/-- B3: recorded edge occurrences per file. -/
def maxEdges : Nat := 1048576

/-- B3: uv walk states per file. -/
def maxStates : Nat := 1048576

/-- Every element passes `f`, in order (the first refusal). -/
def allOk {α : Type} (f : α → Except String Unit) : List α → Except String Unit
  | [] => .ok ()
  | x :: xs =>
    match f x with
    | .ok () => allOk f xs
    | .error e => .error e

/-- `f` over the elements in order, a refusal prefixed with `/<index>` (indices from `i`). -/
def mapAt {α β : Type} (f : α → Except String β) : Nat → List α → Except String (List β)
  | _, [] => .ok []
  | i, x :: xs =>
    match f x with
    | .error e => .error ("/" ++ toString i ++ e)
    | .ok y =>
      match mapAt f (i + 1) xs with
      | .ok ys => .ok (y :: ys)
      | .error e => .error e

/-- `f` over the elements in order (each refusal as `f` reports it). -/
def mapAll {α β : Type} (f : α → Except String β) : List α → Except String (List β)
  | [] => .ok []
  | x :: xs =>
    match f x with
    | .error e => .error e
    | .ok y =>
      match mapAll f xs with
      | .ok ys => .ok (y :: ys)
      | .error e => .error e

/-- Exactly one element, else the refusal for none (`e0`) or for several (`e2`). -/
def single {α : Type} (l : List α) (e0 e2 : String) : Except String Unit :=
  match l with
  | [_] => .ok ()
  | [] => .error e0
  | _ => .error e2

/-- `c` holds, else the refusal `e`. -/
def check (c : Bool) (e : String) : Except String Unit := if c then .ok () else .error e

/-- A refusal under member `k`. -/
def under {α : Type} (k : String) (r : Except String α) : Except String α :=
  r.mapError fun e => "/" ++ k ++ e

/-- The result dropped. -/
def unit {α : Type} (r : Except String α) : Except String Unit := r.map fun _ => ()

/-- A string value. -/
def str : Value → Except String String
  | .str s => .ok s
  | _ => .error ": not a string"

/-- A table value. -/
def tbl : Value → Except String (List (String × Value))
  | .tbl kvs => .ok kvs
  | _ => .error ": not a table"

/-- An array value. -/
def arr : Value → Except String (List Value)
  | .arr xs => .ok xs
  | _ => .error ": not an array"

/-- An array of strings. -/
def strsChk (v : Value) : Except String Unit := do
  let xs ← arr v
  unit (mapAt str 0 xs)

/-- A table's member rules: each read member's check by name + the ignored names (any value). -/
structure Rules where
  read : List (String × (Value → Except String Unit))
  ignored : List String

/-- One member against the rules: a read member's check, an ignored name, else unknown. -/
def member (r : Rules) (kv : String × Value) : Except String Unit :=
  match r.read.lookup kv.1 with
  | some f => under kv.1 (f kv.2)
  | none =>
    if r.ignored.contains kv.1 then .ok () else .error ("/" ++ kv.1 ++ ": an unknown member")

/-- Every member of a table against the rules, in document order. -/
def pass (r : Rules) (kvs : List (String × Value)) : Except String Unit := allOk (member r) kvs

/-- A required member `k` is present. -/
def need (kvs : List (String × Value)) (k : String) : Except String Unit :=
  if (kvs.lookup k).isSome then .ok () else .error ("/" ++ k ++ ": missing")

/-- Member `k`'s string (`""` when absent or another kind: the checks rule both out first). -/
def getStr (kvs : List (String × Value)) (k : String) : String :=
  match kvs.lookup k with
  | some (.str s) => s
  | _ => ""

/-- Member `k`'s string, `none` when absent. -/
def getStr? (kvs : List (String × Value)) (k : String) : Option String :=
  match kvs.lookup k with
  | some (.str s) => some s
  | _ => none

/-- Member `k`'s array (`[]` when absent). -/
def getArr (kvs : List (String × Value)) (k : String) : List Value :=
  match kvs.lookup k with
  | some (.arr xs) => xs
  | _ => []

/-- The strings of an array (each element checked a string first). -/
def strs : List Value → List String
  | [] => []
  | .str s :: xs => s :: strs xs
  | _ :: xs => strs xs

/-- A key's candidates: exactly one index, or more than one. -/
inductive Hits where
  | one (j : Nat)
  | many
  deriving Repr, DecidableEq, Inhabited

/-- One more index under a key. -/
def Hits.add (j : Nat) : Option Hits → Hits
  | none => .one j
  | some _ => .many

/-- Each key's candidates among `(key, index)` pairs. -/
def cands {K : Type} [BEq K] [Hashable K] (kjs : List (K × Nat)) : Std.HashMap K Hits :=
  kjs.foldl (fun m kj => m.insert kj.1 (Hits.add kj.2 m[kj.1]?)) {}

/-- `(key, index)` for each element with a key, indices from `i`. -/
def keyed {α K : Type} (key : α → Option K) : Nat → List α → List (K × Nat)
  | _, [] => []
  | i, x :: xs =>
    match key x with
    | some k => (k, i) :: keyed key (i + 1) xs
    | none => keyed key (i + 1) xs

end FvdepCore.Scan.Layout

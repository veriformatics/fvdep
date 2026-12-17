import FvdepCore.Scan.Npm

/-! F2's P5 walk + per-entry edges as U12-Fc shipped them (string keys, list lookups): the reference
the shipped index (`FvdepCore.Scan.Npm.answers`, `edges`, `edgesAll`) is proven equal to
(`Bridge.lean`); the walk's + edges' relations to the spec are proven over these (`Walk.lean`,
`Graph.lean`). -/

namespace FvdepAudit.Scan.Npm.Proof

open FvdepCore.Scan.Npm

/-- A location's key. -/
def keyOf (l : List (List Char)) : String := String.ofList (['/'].intercalate l)

/-- P5: the components before a location's last `node_modules`. -/
def beforeLast (l : List (List Char)) : List (List Char) :=
  ((l.reverse.dropWhile (· != nm)).drop 1).reverse

/-- P5: a local location's nearest proper prefix that is a key, else the root. -/
def nearest (present : String → Bool) (l : List (List Char)) : List (List Char) :=
  match (List.range (l.length - 1)).reverse.find? fun k => present (keyOf (l.take (k + 1))) with
  | some k => l.take (k + 1)
  | none => []

/-- P5: the parent location (by path syntax: an install location minus its last hop, whether or not
that prefix is a key; a local location's nearest proper prefix key, else the root). -/
def parent (present : String → Bool) (l : List (List Char)) : List (List Char) :=
  if l.contains nm then beforeLast l else nearest present l

/-- P5 (Arborist's `resolve`): from location `l`, the first present key among `l/node_modules/n`,
then the same from `parent l`, up to `node_modules/n`; `fuel` = the location's length + 1 (each
parent is shorter). -/
def resolveGo (present : String → Bool) (n : String) : Nat → List (List Char) → Option String
  | 0, _ => none
  | fuel + 1, l =>
    let k := keyOf (l ++ nm :: n.toList.splitOn '/')
    if present k then some k
    else if l.isEmpty then none else resolveGo present n fuel (parent present l)

/-- P5 + L6: one group's declared names, in order → their targets + a root's new misses (`seen` =
the root's earlier misses: one name with two specs refused). -/
def group (tgt : String → Option String) (key : String) (miss : Miss)
    (seen : List (String × String)) :
    List (String × String) → Except String (List String × List (String × String))
  | [] => .ok ([], [])
  | d :: ds =>
    match tgt d.1 with
    | some t => (group tgt key miss seen ds).map fun r => (t :: r.1, r.2)
    | none =>
      match miss with
      | .skip => group tgt key miss seen ds
      | .refuse => .error ("unresolved dependency " ++ d.1 ++ " of " ++ owner key)
      | .root =>
        if !registrySpec d.2 then
          .error
            ("unresolved dependency " ++ d.1 ++ " of " ++ owner key ++ ": a non-registry spec " ++
              d.2)
        else
          match seen.lookup d.1 with
          | some s =>
            if s == d.2 then group tgt key miss seen ds
            else .error (d.1 ++ ": two root groups with different specs and no install")
          | none => (group tgt key miss ((d.1, d.2) :: seen) ds).map fun r => (r.1, d :: r.2)

/-- P5 + L6: an entry's edges (dependencies minus the names it lists as optional, then
optionalDependencies, peerDependencies, a root's devDependencies) → its targets + its misses. -/
def edgesOf (tgt : List (List Char) → String → Option String) (e : Entry) :
    Except String (List String × List (String × String)) := do
  let t := tgt (locOf e.key)
  let prod := e.deps.filter fun d => !(e.opt.map (·.1)).contains d.1
  let main := if isRoot e then Miss.root else Miss.refuse
  let a ← group t e.key main [] prod
  let b ← group t e.key .skip [] e.opt
  let c ← group t e.key .skip [] e.peer
  let d ←
    if isRoot e then
      group t e.key .root a.2 e.dev
    else
      .ok ([], [])
  pure (a.1 ++ b.1 ++ c.1 ++ d.1, a.2 ++ d.2)

/-- P5: entry location `l`'s declared name `n` → its target key (a link's in its place). -/
def tgtOf (kinds : Std.HashMap String Kind) (links : Std.HashMap String String)
    (l : List (List Char)) (n : String) : Option String :=
  (resolveGo kinds.contains n (l.length + 1) l).map fun k => links[k]?.getD k

end FvdepAudit.Scan.Npm.Proof

import FvdepCore.Scan.Model

/-! The lock graph's scope (`docs/contracts/U12-scan.md` L3–L5 + L7 over F1–F4's recorded graphs):
roots = the `localTree` identities (each reader marks its format's project records so), reach = a
worklist walk from them (each identity marked once: ≤ identities + 1 rounds), direct = a non-root
target of a root's edge. Proven exact against `FvdepAudit.Scan.Model.Spec.OccS`. -/

namespace FvdepCore.Scan

namespace Lock

/-- L3: `i` names a root (a `localTree` identity). -/
def isRoot (g : Lock) (i : Nat) : Bool :=
  match g.ids[i]? with
  | some x => x.cls == .localTree
  | none => false

/-- The edge targets of identity `i` (none outside the graph). -/
def deps (g : Lock) (i : Nat) :
    List Nat := match g.ids[i]? with
  | some x => x.deps
  | none => []

/-- L3's roots in index order. -/
def roots (g : Lock) : List Nat := (List.range g.ids.size).filter g.isRoot

/-- Marks each unmarked in-range target of `bs` + pushes it onto `work`. -/
def mark (seen : Array Bool) (work : List Nat) : List Nat → Array Bool × List Nat
  | [] => (seen, work)
  | b :: bs =>
    if h : b < seen.size then
      if seen[b] then mark seen work bs else mark (seen.set b true) (b :: work) bs
    else mark seen work bs

/-- The worklist walk: pops an identity, marks + pushes its unmarked targets; `fuel` = rounds
(each identity is pushed once at most, so `ids.size + 1` rounds empty the list). -/
def walk (g : Lock) : Nat → Array Bool → List Nat → Array Bool
  | 0, seen, _ => seen
  | _ + 1, seen, [] => seen
  | n + 1, seen, a :: work =>
    match mark seen work (g.deps a) with
    | (s, w) => walk g n s w

/-- L5's reach, roots included: `reach[i]` ⇔ `i` is reachable from a root by edges. -/
def reach (g : Lock) : Array Bool :=
  walk g (g.ids.size + 1) ((List.range g.ids.size).map g.isRoot).toArray g.roots

/-- Marks each non-root in-range target of root `r`'s edges. -/
def directFrom (g : Lock) (d : Array Bool) (bs : List Nat) : Array Bool :=
  bs.foldl (fun d b => if g.isRoot b then d else d.setIfInBounds b true) d

/-- L5's direct: `directs[i]` ⇔ `i` = a non-root target of a root's edge. -/
def directs (g : Lock) : Array Bool :=
  g.roots.foldl (fun d r => g.directFrom d (g.deps r)) (Array.replicate g.ids.size false)

/-- L7: each reached non-local identity's occurrence (index order); its scope = L5's direct. -/
def occurrences (g : Lock) : List Occurrence :=
  let r := g.reach
  let d := g.directs
  (List.range g.ids.size).filterMap fun i =>
    match g.ids[i]? with
    | some x =>
      if x.cls != .localTree && r[i]?.getD false then
        some (.resolved g.eco x.package x.version x.cls x.obs (d[i]?.getD false))
      else none
    | none => none

end Lock

end FvdepCore.Scan

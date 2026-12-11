import FvdepCore.Index.Doc

/-! `index.json`'s history gate (contracts `docs/contracts/U4-library.md` C7 + C9 `history`,
`docs/contracts/U10-profiles.md` I5, `docs/contracts/U11-updates.md` B5: across schemas 1 + 2,
profile rows keyed by (area, id, version), a removal of either class judged by C7's first-removal
witness rule): the working tree's index against HEAD's + each of HEAD's parents' committed ones,
pure over the decoded baselines (the driver `fvdep-dev index history` reads them through git; U7's
`admit --base` reuses the check). C8 `HistoryExact` states it against the checks written apart. -/

namespace FvdepCore.Index.History

open FvdepCore.Ids FvdepCore.Index

/-- A baseline: a commit's full SHA + its committed `index.json` (`none` = absent: nothing to check;
an error = it does not decode, with the reason). -/
structure Baseline where
  commit : String
  index : Option (Except String IndexFile)

/-- C9's `history` violations: one stdout line each. -/
inductive Line where
  | noticesDiverge (head : String)
  | removedDiverge (head : String)
  | changedDigest (c : String) (id : ModuleId) (v : EntryVersion)
  | vanished (c : String) (id : ModuleId) (v : EntryVersion)
  | sameToolchain (c : String) (id : ModuleId) (v : EntryVersion)
  | lastCommit (c : String) (id : ModuleId) (v : EntryVersion) (got expected : String)
  | recordToolchain (c : String) (id : ModuleId) (v : EntryVersion) (got expected : String)
  | removedNotExtended (c : String)
  | noticesNotExtended (c : String)
  | undecodable (c : String) (reason : String)
  | workingUndecodable (reason : String)
  | profileChanged (c : String) (area : Area) (id : String) (v : EntryVersion)
  | profileVanished (c : String) (area : Area) (id : String) (v : EntryVersion)
  | profileSameToolchain (c : String) (area : Area) (id : String) (v : EntryVersion)
  |
  profileLastCommit (c : String) (area : Area) (id : String) (v : EntryVersion)
    (got expected : String)
  |
  profileToolchain (c : String) (area : Area) (id : String) (v : EntryVersion)
    (got expected : String)
  | noWitness (c : String) (id : EntryId) (v : EntryVersion)
  deriving DecidableEq, Repr

def subject (id : ModuleId) (v : EntryVersion) : String := s!"{id}@{v}"

/-- U11 B5: a removal's subject — an operation's `<id>@<version>`, a profile's
`profile <id>@<version>`. -/
def entrySubject : EntryId → EntryVersion → String
  | .operation m, v => subject m v
  | .profile p, v => s!"profile {p}@{v}"

def Line.render : Line → String
  | .noticesDiverge h => s!"history: {h}: the parents' notices diverge: rebase to linearize"
  | .removedDiverge h => s!"history: {h}: the parents' removed records diverge: rebase to linearize"
  | .changedDigest c i v => s!"history: {c}: {subject i v} changed its digest"
  | .vanished c i v => s!"history: {c}: {subject i v} vanished"
  | .sameToolchain c i v => s!"history: {c}: {subject i v} was removed without a toolchain change"
  | .lastCommit c i v g e =>
    s!"history: {c}: {subject i v}: the removal names lastCommit {g}, expected {e}"
  | .recordToolchain c i v g e =>
    s!"history: {c}: {subject i v}: the removal names toolchain {g}, expected {e}"
  | .removedNotExtended c => s!"history: {c}: the removed records do not extend this commit's"
  | .noticesNotExtended c => s!"history: {c}: the notices do not extend this commit's"
  | .undecodable c r => s!"history: {c}: index.json does not decode: {r}"
  | .workingUndecodable r => s!"history: working tree: index.json does not decode: {r}"
  | .profileChanged c a i v => s!"history: {c}: {a.text} profile {i}@{v} changed its digest"
  | .profileVanished c a i v => s!"history: {c}: {a.text} profile {i}@{v} vanished"
  | .profileSameToolchain c a i v =>
    s!"history: {c}: {a.text} profile {i}@{v} was removed without a toolchain change"
  | .profileLastCommit c a i v g e =>
    s!"history: {c}: {a.text} profile {i}@{v}: the removal names lastCommit {g}, expected {e}"
  | .profileToolchain c a i v g e =>
    s!"history: {c}: {a.text} profile {i}@{v}: the removal names toolchain {g}, expected {e}"
  | .noWitness c i v => s!"history: {c}: {entrySubject i v}: the removal names no listed entry"

/-- The working tree's index when `index.json` is absent. -/
def emptyIndex : IndexFile := ⟨"", [], [], [], none⟩

/-- A baseline's decoded index. -/
def Baseline.decoded (b : Baseline) : Option IndexFile :=
  match b.index with
  | some (.ok i) => some i
  | _ => none

/-- `i` lists `(id, v)` as an operation. -/
def listsOp (i : IndexFile) (id : ModuleId) (v : EntryVersion) : Bool :=
  i.operations.any fun x => x.id == id && x.version == v

/-- `i` lists a profile row of `(area, id, v)`. -/
def listsRow (i : IndexFile) (a : Area) (id : String) (v : EntryVersion) : Bool :=
  (i.profiles.getD []).any fun x => x.area == a && x.id == id && x.version == v

/-- `i` holds a removed record of `(id, v)`. -/
def holdsRemoved (i : IndexFile) (id : EntryId) (v : EntryVersion) : Bool :=
  i.removed.any fun r => r.id == id && r.version == v

/-- C7's first removal with record `r` of an entry `lists` finds in a baseline's index, judged under
baseline `b` (index `ib`): HEAD lists it → under HEAD, the witness = HEAD; else a parent already
holds a record of it → none (the prefix rule owns it); else the parents listing it: any one is a
witness, none → one line under the first (`last` = the lastCommit line, `tc` = the toolchain
line, each given the record's value + the expected one). -/
def witness (head : Baseline) (parents : List Baseline) (b : Baseline) (ib : IndexFile)
    (lists : IndexFile → Bool) (r : Removed) (last tc : String → String → Line) : Option Line :=
  let holding := parents.filter fun p => (p.decoded.map lists) == some true
  let toolchainLine (t : String) : Option Line :=
    if r.toolchain = t then none else some (tc r.toolchain t)
  if (head.decoded.map lists) == some true then
    if b.commit = head.commit then
      if toString r.lastCommit = head.commit then toolchainLine ib.toolchain
      else some (last (toString r.lastCommit) head.commit)
    else none
  else
    if parents.any fun p => (p.decoded.map fun i => holdsRemoved i r.id r.version) == some true then
      none
    else
      match holding.find? fun p => p.commit == (toString r.lastCommit) with
      | some p => if p.commit = b.commit then toolchainLine ib.toolchain else none
      | none =>
        match holding.head? with
        | some p =>
          if p.commit = b.commit then some (last (toString r.lastCommit) p.commit) else none
        | none => none

/-- One baseline operation's line (≤ 1, C9's order): changed digest → vanished → removed without a
toolchain change → the first removal's witness. -/
def opLine (w : IndexFile) (head : Baseline) (parents : List Baseline) (b : Baseline)
    (ib : IndexFile) (o : Operation) : Option Line :=
  match w.operations.find? (fun x => x.id == o.id && x.version == o.version),
    w.removed.find? fun x => x.id == .operation o.id && x.version == o.version with
  | some x, _ => if x.digest = o.digest then none else some (.changedDigest b.commit o.id o.version)
  | none, some r =>
    if r.digest ≠ o.digest then some (.changedDigest b.commit o.id o.version)
    else
      if w.toolchain = ib.toolchain then some (.sameToolchain b.commit o.id o.version)
      else
        witness head parents b ib (fun i => listsOp i o.id o.version) r
          (.lastCommit b.commit o.id o.version) (.recordToolchain b.commit o.id o.version)
  | none, none => some (.vanished b.commit o.id o.version)

/-- I5 + U11 B5: one baseline profile row's line (≤ 1, C9's order): the working tree's row of its
(area, id, version) with another digest → changed; else its removed record (kind `profile`): another
digest → changed, the same toolchain → removed without a toolchain change, else the first removal's
witness; neither → vanished. -/
def profileLine (w : IndexFile) (head : Baseline) (parents : List Baseline) (b : Baseline)
    (ib : IndexFile) (p : ProfileRow) : Option Line :=
  match
    (w.profiles.getD []).find?
      (fun x => x.area == p.area && x.id == p.id && x.version == p.version),
    w.removed.find? fun x => x.id == .profile p.id && x.version == p.version with
  | some x, _ =>
    if x.digest = p.digest then none else some (.profileChanged b.commit p.area p.id p.version)
  | none, some r =>
    if r.digest ≠ p.digest then some (.profileChanged b.commit p.area p.id p.version)
    else
      if w.toolchain = ib.toolchain then some (.profileSameToolchain b.commit p.area p.id p.version)
      else
        witness head parents b ib (fun i => listsRow i p.area p.id p.version) r
          (.profileLastCommit b.commit p.area p.id p.version)
          (.profileToolchain b.commit p.area p.id p.version)
  | none, none => some (.profileVanished b.commit p.area p.id p.version)

/-- One baseline's lines: undecodable → that line alone; absent → none; else its operations (index
order), its profile rows (index order; schema 1 holds none), then its removed records' + notices'
extension. -/
def baselineLines (w : IndexFile) (head : Baseline) (parents : List Baseline) (b : Baseline) :
    List Line :=
  match b.index with
  | none => []
  | some (.error reason) => [.undecodable b.commit reason]
  | some (.ok ib) =>
    ib.operations.filterMap (opLine w head parents b ib) ++
      (ib.profiles.getD []).filterMap (profileLine w head parents b ib) ++
      (if ib.removed.isPrefixOf w.removed then [] else [.removedNotExtended b.commit]) ++
      if ib.notices.isPrefixOf w.notices then [] else [.noticesNotExtended b.commit]

/-- U11 B5: the working tree's removed records no decoded baseline lists (by a row of its class) or
holds — no witness at all —, each one line under HEAD's first parent (HEAD when it has none); none
when no baseline decodes (C7's first index). -/
def noWitnessLines (w : IndexFile) (head : Baseline) (parents : List Baseline) : List Line :=
  let logs := (head :: parents).filterMap Baseline.decoded
  if logs.isEmpty then []
  else
    let c := (parents.head?.map (·.commit)).getD head.commit
    (w.removed.filter fun r =>
          !logs.any fun i => listedIn i r.id r.version || holdsRemoved i r.id r.version).map
      fun r => .noWitness c r.id r.version

/-- Two logs where neither extends the other. -/
def diverge {α : Type} [BEq α] (xs : List (List α)) : Bool :=
  xs.any fun a => xs.any fun b => !(a.isPrefixOf b || b.isPrefixOf a)

/-- C7 + C9: the violations, in C9's order: the parents' divergence, then HEAD's lines, then each
parent's, then the removals without a witness (U11 B5; `work` = the working tree's index: `none`
absent ⇒ empty, an error = undecodable). -/
def history (work : Except String (Option IndexFile)) (head : Baseline) (parents : List Baseline) :
    List Line :=
  match work with
  | .error reason => [.workingUndecodable reason]
  | .ok wo =>
    let w := wo.getD emptyIndex
    let logs := parents.filterMap Baseline.decoded
    (if diverge (logs.map (·.notices)) then [Line.noticesDiverge head.commit] else []) ++
      (if diverge (logs.map (·.removed)) then [Line.removedDiverge head.commit] else []) ++
      (head :: parents).flatMap (baselineLines w head parents) ++
      noWitnessLines w head parents

end FvdepCore.Index.History

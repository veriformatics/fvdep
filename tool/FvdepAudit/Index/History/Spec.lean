import FvdepCore.Index.History

/-! `index.json`'s history gate written apart (contracts `docs/contracts/U4-library.md` C7 + C9
`history`, `docs/contracts/U10-profiles.md` I5, `docs/contracts/U11-updates.md` B5), in C9's
procedure: the parents' divergence first, then HEAD's lines, then each parent's, then the removals
without a witness; per baseline its operations in index order (≤ 1 line each: changed digest →
vanished → removed without a toolchain change → the first removal's witness), its profile rows in
index order (≤ 1 line each, keyed by (area, id, version), the same order with a removed record of
kind `profile`), then its removed records' + notices' extension. Conditions are stated as
propositions (first match, membership, list prefix); the witness rule over every baseline: HEAD
lists the entry → judged under HEAD; a parent already holds a record of it → none; else any parent
listing it is a witness, none → one line under the first. A removed record of the working tree that
no decoded baseline lists (by a row of its class) or holds = one line under HEAD's first parent
(HEAD when it has none); none when no baseline decodes.
Shared with the shipped code: `Baseline`, `Line` (C9's vocabulary); an absent working index = the
empty index written apart (`⟨"", [], [], [], none⟩`: no toolchain, operation, notice, removed record
or profile list). -/

namespace FvdepAudit.Index.History.Spec

open FvdepCore.Ids FvdepCore.Index FvdepCore.Index.History

/-- `x` = the first element of `xs` satisfying `P`. -/
def FirstIn {α : Type} (xs : List α) (P : α → Prop) (x : α) : Prop :=
  ∃ pre post, xs = pre ++ x :: post ∧ P x ∧ ∀ y ∈ pre, ¬P y

/-- Baseline `b`'s committed index lists `(id, v)` as an operation. -/
def ListsOp (b : Baseline) (id : ModuleId) (v : EntryVersion) : Prop :=
  ∃ i, b.index = some (.ok i) ∧ ∃ x ∈ i.operations, x.id = id ∧ x.version = v

/-- Baseline `b`'s committed index lists a profile row of `(area, id, v)`. -/
def ListsRow (b : Baseline) (a : Area) (id : String) (v : EntryVersion) : Prop :=
  ∃ i, b.index = some (.ok i) ∧ ∃ x ∈ i.profiles.getD [], x.area = a ∧ x.id = id ∧ x.version = v

/-- Baseline `b`'s committed index lists `(id, v)` by a row of its class: an operation, or a profile
row of either area. -/
def ListsEntry (b : Baseline) (id : EntryId) (v : EntryVersion) : Prop :=
  ∃ i,
    b.index = some (.ok i) ∧
      match id with
      | .operation m => ∃ x ∈ i.operations, x.id = m ∧ x.version = v
      | .profile p => ∃ x ∈ i.profiles.getD [], x.id = p ∧ x.version = v

/-- Baseline `b`'s committed index holds a removed record of `(id, v)`. -/
def HoldsRemoved (b : Baseline) (id : EntryId) (v : EntryVersion) : Prop :=
  ∃ i, b.index = some (.ok i) ∧ ∃ r ∈ i.removed, r.id = id ∧ r.version = v

open Classical in
/-- C7's first removal (record `r`) of an entry the baselines `L` holds list, judged under baseline
`b` (index `ib`); `last` + `tc` = its lines naming a lastCommit + a toolchain (the record's value,
then the expected one). -/
noncomputable def WitnessSpec (head : Baseline) (parents : List Baseline) (b : Baseline)
    (ib : IndexFile) (L : Baseline → Prop) (r : Removed) (last tc : String → String → Line) :
    Option Line :=
  let holding := parents.filter fun p => decide (L p)
  let toolchainLine (t : String) : Option Line :=
    if r.toolchain = t then none else some (tc r.toolchain t)
  if L head then
    if b.commit = head.commit then
      if toString r.lastCommit = head.commit then toolchainLine ib.toolchain
      else some (last (toString r.lastCommit) head.commit)
    else none
  else
    if ∃ p ∈ parents, HoldsRemoved p r.id r.version then none
    else
      if ∃ p, FirstIn holding (fun p => p.commit = toString r.lastCommit) p then
        if
            ∃ p,
              FirstIn holding (fun p => p.commit = toString r.lastCommit) p ∧
                p.commit = b.commit then
          toolchainLine ib.toolchain
        else none
      else
        if ∃ p, holding.head? = some p ∧ p.commit = b.commit then
          some (last (toString r.lastCommit) b.commit)
        else none

open Classical in
/-- One baseline operation's line (C9's check order). -/
noncomputable def OpLineSpec (w : IndexFile) (head : Baseline) (parents : List Baseline)
    (b : Baseline) (ib : IndexFile) (o : Operation) : Option Line :=
  if ∃ x, FirstIn w.operations (fun x => x.id = o.id ∧ x.version = o.version) x then
    if
        ∃ x,
          FirstIn w.operations (fun x => x.id = o.id ∧ x.version = o.version) x ∧
            x.digest = o.digest then
      none
    else some (.changedDigest b.commit o.id o.version)
  else
    if ∃ r, FirstIn w.removed (fun r => r.id = .operation o.id ∧ r.version = o.version) r then
      if
          ∃ r,
            FirstIn w.removed (fun r => r.id = .operation o.id ∧ r.version = o.version) r ∧
              r.digest ≠ o.digest then
        some (.changedDigest b.commit o.id o.version)
      else
        if w.toolchain = ib.toolchain then some (.sameToolchain b.commit o.id o.version)
        else
          if h :
              ∃ r,
                FirstIn w.removed (fun r => r.id = .operation o.id ∧ r.version = o.version) r then
            WitnessSpec head parents b ib (fun q => ListsOp q o.id o.version) (Classical.choose h)
              (.lastCommit b.commit o.id o.version) (.recordToolchain b.commit o.id o.version)
          else none
    else some (.vanished b.commit o.id o.version)

open Classical in
/-- U10 I5 + U11 B5: one baseline profile row's line: the working tree's first row of its (area,
id, version) with another digest → changed; else its first removed record (kind `profile`): another
digest → changed, the same toolchain → removed without a toolchain change, else the first removal's
witness; neither → vanished. -/
noncomputable def ProfileLineSpec (w : IndexFile) (head : Baseline) (parents : List Baseline)
    (b : Baseline) (ib : IndexFile) (p : ProfileRow) : Option Line :=
  if
      ∃ x,
        FirstIn (w.profiles.getD [])
          (fun x => x.area = p.area ∧ x.id = p.id ∧ x.version = p.version) x then
    if
        ∃ x,
          FirstIn (w.profiles.getD [])
              (fun x => x.area = p.area ∧ x.id = p.id ∧ x.version = p.version) x ∧
            x.digest = p.digest then
      none
    else some (.profileChanged b.commit p.area p.id p.version)
  else
    if ∃ r, FirstIn w.removed (fun r => r.id = .profile p.id ∧ r.version = p.version) r then
      if
          ∃ r,
            FirstIn w.removed (fun r => r.id = .profile p.id ∧ r.version = p.version) r ∧
              r.digest ≠ p.digest then
        some (.profileChanged b.commit p.area p.id p.version)
      else
        if w.toolchain = ib.toolchain then
          some (.profileSameToolchain b.commit p.area p.id p.version)
        else
          if h :
              ∃ r, FirstIn w.removed (fun r => r.id = .profile p.id ∧ r.version = p.version) r then
            WitnessSpec head parents b ib (fun q => ListsRow q p.area p.id p.version)
              (Classical.choose h) (.profileLastCommit b.commit p.area p.id p.version)
              (.profileToolchain b.commit p.area p.id p.version)
          else none
    else some (.profileVanished b.commit p.area p.id p.version)

open Classical in
/-- One baseline's lines. -/
noncomputable def BaselineSpec (w : IndexFile) (head : Baseline) (parents : List Baseline)
    (b : Baseline) : List Line :=
  match b.index with
  | none => []
  | some (.error reason) => [.undecodable b.commit reason]
  | some (.ok ib) =>
    ib.operations.filterMap (OpLineSpec w head parents b ib) ++
      (ib.profiles.getD []).filterMap (ProfileLineSpec w head parents b ib) ++
      (if ib.removed <+: w.removed then [] else [.removedNotExtended b.commit]) ++
      if ib.notices <+: w.notices then [] else [.noticesNotExtended b.commit]

open Classical in
/-- U11 B5: when some baseline decodes, each removed record of the working tree (in order) that no
baseline lists (by a row of its class) or holds = one line under HEAD's first parent (HEAD when it
has none); else none. -/
noncomputable def NoWitnessSpec (w : IndexFile) (head : Baseline) (parents : List Baseline) :
    List Line :=
  if ∃ b ∈ head :: parents, ∃ i, b.index = some (.ok i) then
    (w.removed.filter fun r =>
          decide
            (∀ b ∈ head :: parents,
              ¬ListsEntry b r.id r.version ∧ ¬HoldsRemoved b r.id r.version)).map
      fun r =>
      .noWitness
        (match parents with
        | p :: _ => p.commit
        | [] => head.commit)
        r.id r.version
  else []

/-- Two logs among `xs` where neither extends the other. -/
def Diverge {α : Type} (xs : List (List α)) : Prop := ∃ a ∈ xs, ∃ b ∈ xs, ¬(a <+: b ∨ b <+: a)

open Classical in
/-- C7 + C9: the violations in C9's order. -/
noncomputable def HistorySpec (work : Except String (Option IndexFile)) (head : Baseline)
    (parents : List Baseline) : List Line :=
  match work with
  | .error reason => [.workingUndecodable reason]
  | .ok wo =>
    let w := wo.getD ⟨"", [], [], [], none⟩
    let logs :=
      parents.filterMap fun p =>
        match p.index with
        | some (.ok i) => some i
        | _ => none
    (if Diverge (logs.map (·.notices)) then [Line.noticesDiverge head.commit] else []) ++
      (if Diverge (logs.map (·.removed)) then [Line.removedDiverge head.commit] else []) ++
      (head :: parents).flatMap (BaselineSpec w head parents) ++
      NoWitnessSpec w head parents

end FvdepAudit.Index.History.Spec

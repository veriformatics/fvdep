import FvdepCore.Index.Doc
import FvdepCore.Package.Grammar
import FvdepCore.Scan.Model

/-! K's classification (contract `docs/contracts/U12-scan.md` K1–K7): each occurrence against the
candidates — the selected snapshot's current profile rows (`Workflow.Report.currentRows true`, which
the plan computes once) minus E2's retracted + K1's ineligible rows. -/

namespace FvdepCore.Scan

open FvdepCore.Index FvdepCore.Package.Grammar

/-! ## K3 + K4: facts -/

/-- K3: one fact of a candidate. -/
inductive Fact where
  | holds
  | differs
  | notObserved
  deriving DecidableEq, Repr

/-- The digest of a profile artifact `<alg>:<digest>` whose algorithm is `alg`. -/
def digestOf (alg : List Char) (a : String) : Option String :=
  match brk ':' a.toList with
  | (x, some d) => if x == alg then some (String.ofList d) else none
  | (_, none) => none

/-- K4's three outcomes over the locked digests `ds` (at least one): all = `d` holds, none = `d`
differs, some = `d` not observed. -/
def tri (d : String) (ds : List String) : Fact :=
  if ds.all (· == d) then .holds else if ds.contains d then .notObserved else .differs

/-- K4: the profile's `artifact` against the lock's artifact facts — npm: the SRI sha512 digests of
a comparable representation; crates: the `.crate`'s sha256; pypi: every locked archive's sha256
(one without a sha256 hash, or none locked = not observed); another algorithm = not observed. -/
def artifactFact (a : String) : Facts → Fact
  | .sri comparable toks =>
    match digestOf sha512Chars a with
    | some d =>
      let ds := toks.filterMap fun t => if t.1 == "sha512" then some t.2 else none
      if !comparable || ds.isEmpty then .notObserved else tri d ds
    | none => .notObserved
  | .checksum c =>
    match digestOf sha256Chars a, c with
    | some d, some x => if x == d then .holds else .differs
    | _, _ => .notObserved
  | .archives hs =>
    match digestOf sha256Chars a, hs.mapM id with
    | some d, some xs => if xs.isEmpty then .notObserved else tri d xs
    | _, _ => .notObserved
  | .unrecorded => .notObserved

/-- K3: a recorded runtime holds iff it is the profile's (no v1 format records one). -/
def runtimeFact (r : String) : Option String → Fact
  | some t => if t == r then .holds else .differs
  | none => .notObserved

/-- K3: a profile option holds iff a recorded option set lists it (no v1 format records one). -/
def optionFact (os : Option (List String)) (o : String) : Fact :=
  match os with
  | some xs => if xs.contains o then .holds else .differs
  | none => .notObserved

/-- K3: the artifact's assumption text (F4's names the locked archives). -/
def artifactText (r : ProfileRow) : Facts → String
  | .archives _ => "artifact " ++ r.artifact ++ " (one of the locked archives)"
  | _ => "artifact " ++ r.artifact

/-- K3: a row's facts in order — artifact, runtime, each option (index order) — each with its
not-observed assumption text. -/
def facts (r : ProfileRow) (obs : Obs) : List (Fact × String) :=
  (artifactFact r.artifact obs.artifact, artifactText r obs.artifact) ::
    (runtimeFact r.runtime obs.runtime, "runtime " ++ r.runtime) ::
    r.options.map fun o => (optionFact obs.options o, "option " ++ o)

/-! ## K1: candidates -/

/-- K1: a candidate = a current, unretracted, eligible row + its id's P2 parts. -/
structure Cand where
  row : ProfileRow
  eco : String
  pkg : String
  ver : String
  deriving DecidableEq, Repr

/-- P2: a profile id's (ecosystem, package, package version) — `<eco>:<pkg>@<pkgver>[#<variant>]`,
the `@` before `<pkgver>` = the first after `<pkg>`'s first character. -/
def idParts (id : String) : Option (String × String × String) :=
  match brk ':' id.toList with
  | (eco, some (c :: cs)) =>
    match brk '@' cs with
    | (p, some r) => some (String.ofList eco, String.ofList (c :: p), String.ofList (brk '#' r).1)
    | (_, none) => none
  | _ => none

/-- K1: a notice of the row's id + version or of a listed operation's contract. -/
def retracted (ns : List Notice) (r : ProfileRow) : Bool :=
  ns.any fun n =>
    (n.id == .profile r.id && n.version == r.version) ||
      r.operations.any fun op => n.id == .operation op.contract.1 && n.version == op.contract.2

/-- K1 (consultant G5): a published row counts with every listed operation's exact + deviation
witness statuses proven. -/
def eligible (r : ProfileRow) : Bool :=
  r.area == .preview ||
    r.operations.all fun op =>
      op.exact.status == .proven && op.deviations.all fun d => d.witness.status == .proven

/-- K1 over the current rows `cur` + E2's notices `ns`. -/
def cands (cur : List ProfileRow) (ns : List Notice) : List Cand :=
  cur.filterMap fun r =>
    if retracted ns r || !eligible r then none
    else (idParts r.id).map fun p => ⟨r, p.1, p.2.1, p.2.2⟩

/-! ## K5–K7: the verdict -/

/-- K5–K7's coverage. -/
inductive Coverage where
  | covered
  | conditional
  | preview
  | notCovered
  | unresolved
  deriving DecidableEq, Repr, Hashable

/-- An occurrence's verdict: `operations` = (proven, total) for covered + conditional. -/
structure Verdict where
  coverage : Coverage
  operations : Option (Nat × Nat) := none
  assumes : List String := []
  suggestions : List String := []
  deriving DecidableEq, Repr, Hashable

/-- K5: a class's rank — covered 0, conditional 1, preview 2. -/
def rank (r : ProfileRow) (fs : List (Fact × String)) : Nat :=
  if r.area == .preview then 2 else if fs.all fun f => f.1 == .holds then 0 else 1

/-- K5: `a` before `b` = a better class, else the same one + a lesser id. -/
def before (a b : Nat × Cand) : Bool := a.1 < b.1 || a.1 == b.1 && decide (a.2.row.id < b.2.row.id)

/-- K5: the first candidate no other is before. -/
def pick : List (Nat × Cand) → Option (Nat × Cand)
  | [] => none
  | x :: xs =>
    match pick xs with
    | some y => if before y x then some y else some x
    | none => some x

/-- Strictly ascending texts, each once. -/
def ascending (xs : List String) : List String :=
  (xs.mergeSort fun a b => decide (a ≤ b)).foldr
    (fun x acc =>
      match acc with
      | y :: _ => if x == y then acc else x :: acc
      | [] => [x])
    []

/-- K6: the published candidates of `eco` + `pkg` at another package version, `<id>@<entry version>`
each once, byte order. -/
def suggest (cs : List Cand) (eco : Eco) (pkg ver : String) : List String :=
  ascending
    ((cs.filter fun c =>
          c.row.area == .published && c.eco == eco.text && c.pkg == pkg && c.ver != ver).map
      fun c => c.row.id ++ "@" ++ toString c.row.version)

/-- K5: the winner's verdict (`k` = its rank). -/
def verdict (c : Cand) (k : Nat) (obs : Obs) (pkg ver : String) : Verdict :=
  let n := c.row.operations.length
  let texts :=
    ((facts c.row obs).filter fun f => f.1 == .notObserved).map (·.2) ++
      if obs.alternative then ["environment selects " ++ pkg ++ " " ++ ver] else []
  match k with
  | 0 => { coverage := .covered, operations := some (n, n + c.row.uncovered.length) }
  | 1 =>
    { coverage := .conditional
      operations := some (n, n + c.row.uncovered.length)
      assumes := texts }
  | _ => { coverage := .preview, assumes := texts }

/-- K2 + K5–K7: an occurrence's verdict over the candidates `cs`. -/
def classify (cs : List Cand) : Occurrence → Verdict
  | .unresolved .. => { coverage := .unresolved }
  | .resolved _ _ none _ _ _ => { coverage := .notCovered }
  | .resolved eco pkg (some ver) cls obs _ =>
    if cls != .registry || eco == .lake then { coverage := .notCovered }
    else
      let ok :=
        (cs.filter fun c => c.eco == eco.text && c.pkg == pkg && c.ver == ver).filterMap fun c =>
          if (facts c.row obs).any fun f => f.1 == .differs then none
          else some (rank c.row (facts c.row obs), c)
      match pick ok with
      | some (k, c) => verdict c k obs pkg ver
      | none => { coverage := .notCovered, suggestions := suggest cs eco pkg ver }

end FvdepCore.Scan

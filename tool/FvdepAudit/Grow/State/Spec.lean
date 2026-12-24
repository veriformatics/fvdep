import FvdepAudit.Doc.Spec
import FvdepCore.Grow.State

/-! U13 S4 `state.json` schema 1 written apart from the shipped schema data (contract
`docs/contracts/U13-growth.md` S4): its layouts, `StateNodeWF` (each node's syntax: what the D5 walk
judges), `StateWF` (S4's relations stated positively), the ordered relational refusals (S4 (1)–(4);
attempt-major, clause-minor within (3)), every field's general JSON type, the canonical bytes.
Shared with the code (data): the structures (`FvdepCore.Grow.State`), the whole-member layouts +
node rules `recLayout`, `endLayout`, `inputLayout` (`FvdepAudit.Doc.Spec`), Q1's `Target` +
`Target.text`. -/

namespace FvdepAudit.Grow.State.Spec

noncomputable section

open Classical
open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc FvdepCore.Grow FvdepAudit.Doc.Spec
  FvdepAudit.Grow.Text.Spec

/-! ## Layouts (S4: members in key order) -/

/-- An option's value, or null. -/
def optV {α : Type} (f : α → Value) (o : Option α) : Value := (o.map f).getD .null

def kindTextS : StopKind → String
  | .growth => "growth"
  | .infrastructure => "infrastructure"

def sourceTextS : Source → String
  | .queue => "queue"
  | .ranking => "ranking"

def stopLayout (s : Stop) : Value :=
  .obj
    [("at", .int s.time), ("detail", .str s.detail), ("kind", .str (kindTextS s.kind)),
      ("tip", .str (toString s.tip))]

def attemptLayout (a : Attempt) : Value :=
  .obj
    [("base", .str (toString a.base)), ("end", optV endLayout a.ended),
      ("files", .arr (a.files.map recLayout)), ("inputs", .arr (a.inputs.map inputLayout)),
      ("lease", .int a.lease), ("n", .int a.n), ("queued", optV (fun (q : Nat) => .int q) a.queued),
      ("ranking", optV .str a.ranking), ("reserved", .int a.reserved),
      ("source", .str (sourceTextS a.source)), ("started", .int a.started),
      ("stops", .arr (a.stops.map stopLayout)), ("target", .str a.target)]

def qentryLayout (q : QEntry) : Value :=
  .obj [("added", .int q.added), ("id", .int q.id), ("target", .str q.target)]

def stateLayout (s : State) : Value :=
  .obj
    [("attempts", .arr (s.attempts.map attemptLayout)), ("next", .int s.next),
      ("qnext", .int s.qnext), ("queue", .arr (s.queue.map qentryLayout)),
      ("ranking", optV .str s.ranking), ("schema", .int 1)]

/-! ## Each node (what the D5 walk judges) -/

/-- S4 `<t>`: POSIX seconds through 9999-12-31T23:59:59Z. -/
def TimeOk (t : Nat) : Prop := t ≤ 253402300799

/-- S4 `<id>`: 1–2^31 − 1. -/
def IdOk (n : Nat) : Prop := 1 ≤ n ∧ n ≤ 2147483647

def StopNodeWF (s : Stop) : Prop := TimeOk s.time ∧ TextFits 1024 s.detail

def AttemptNodeWF (a : Attempt) : Prop :=
  (∀ e, a.ended = some e → EndNodeWF e) ∧
    (∀ r ∈ a.files, RecNodeWF r) ∧
    (∀ i ∈ a.inputs, InputNodeWF i) ∧
    TimeOk a.lease ∧
    IdOk a.n ∧
    (∀ q, a.queued = some q → IdOk q) ∧
    (∀ r, a.ranking = some r → DigestText r) ∧
    a.reserved ≤ 1440 ∧ TimeOk a.started ∧ (∀ s ∈ a.stops, StopNodeWF s) ∧ PidText a.target

def QEntryNodeWF (q : QEntry) : Prop := TimeOk q.added ∧ IdOk q.id ∧ TargetText q.target

/-- S4's layout: every node well formed; `next` + `qnext` in 1–2^31. -/
def StateNodeWF (s : State) : Prop :=
  (∀ a ∈ s.attempts, AttemptNodeWF a) ∧
    1 ≤ s.next ∧
    s.next ≤ 2147483648 ∧
    1 ≤ s.qnext ∧
    s.qnext ≤ 2147483648 ∧ (∀ q ∈ s.queue, QEntryNodeWF q) ∧ ∀ r, s.ranking = some r → DigestText r

/-! ## S4's relations, stated positively -/

/-- Strictly ascending. -/
def Ascending : List Nat → Prop
  | a :: b :: rest => a < b ∧ Ascending (b :: rest)
  | _ => True

def inputNameS : Input → String
  | .stored _ _ n _ _ => n
  | .absent _ _ n _ => n

/-- R1: an end recording one admission run. -/
def JudgedS (r : Result) : Prop := r = .admitted ∨ r = .drafted ∨ r = .refused

/-- R1: an end with a reason. -/
def ReasonedS (r : Result) : Prop := r = .refused ∨ r = .declined ∨ r = .abandoned

/-- S4 (3) on an end, its time + charge: `started ≤ end.at < lease`, except `superseded`: `end.at =
lease` + `end.charged = reserved`; `end.charged ≤ reserved`. -/
def EndTimesS (a : Attempt) (e : End) : Prop :=
  ((e.result = .superseded → e.time = a.lease) ∧
      (e.result ≠ .superseded → a.started ≤ e.time ∧ e.time < a.lease)) ∧
    (e.result = .superseded → e.charged = a.reserved) ∧ e.charged ≤ a.reserved

/-- S4 (3) on an end, its fields: `end.tip` + `end.admission` set iff an admission ran;
`end.reason` set iff the result has one. -/
def EndFieldsS (e : End) : Prop :=
  (e.tip ≠ none ↔ JudgedS e.result) ∧
    (e.admission ≠ none ↔ JudgedS e.result) ∧ (e.reason ≠ none ↔ ReasonedS e.result)

/-- S4 (3), in S4's clause order: `lease = started + reserved · 60`; the end's time + charge;
`queued` set iff the source is the queue, `ranking` iff the ranking; the end's fields; ≤ 16
inputs, ≤ 64 files, ≤ 64 stops; names unique within `inputs` + within `files`. -/
def AttemptRelS (a : Attempt) : Prop :=
  a.lease = a.started + a.reserved * 60 ∧
    (∀ e, a.ended = some e → EndTimesS a e) ∧
    (a.queued ≠ none ↔ a.source = .queue) ∧
    (a.ranking ≠ none ↔ a.source = .ranking) ∧
    (∀ e, a.ended = some e → EndFieldsS e) ∧
    a.inputs.length ≤ 16 ∧
    a.files.length ≤ 64 ∧
    a.stops.length ≤ 64 ∧ (a.inputs.map inputNameS).Nodup ∧ (a.files.map (·.name)).Nodup

/-- S4 (4): a queue entry's target names the open attempt's package + variant (+ its version when
the entry is pinned). -/
def QueueMatchS (entry pid : String) : Prop :=
  ∃ t u,
    TargetWF t ∧
      entry = t.text ∧
      TargetWF u ∧
      pid = u.text ∧
      t.eco = u.eco ∧ t.pkg = u.pkg ∧ t.variant = u.variant ∧ ∀ v, t.ver = some v → u.ver = some v

/-- S4 `state.json` well formed: the layout's nodes + relations (1)–(4). -/
def StateWF (s : State) : Prop :=
  StateNodeWF s ∧
    Ascending (s.attempts.map (·.n)) ∧
    (∀ a ∈ s.attempts, a.n < s.next) ∧
    (s.attempts.filter fun a => a.ended = none).length ≤ 1 ∧
    (∀ a ∈ s.attempts, AttemptRelS a) ∧
    Ascending (s.queue.map (·.id)) ∧
    (∀ q ∈ s.queue, q.id < s.qnext) ∧
    (s.queue.map (·.target)).Nodup ∧
    (∀ a ∈ s.attempts, ∀ q, a.queued = some q → q < s.qnext) ∧
    ∀ a ∈ s.attempts,
      a.ended = none →
        ∀ q, a.queued = some q → ∀ e ∈ s.queue, e.id = q → QueueMatchS e.target a.target

/-! ## The relational refusals, in order (each list = every violation; the first is reported) -/

def clauseS (P : Prop) (e : DocError) : List DocError := if P then [] else [e]

def dupsS {α : Type} (key : α → String) (err : Nat → α → DocError) (earlier : List String) :
    Nat → List α → List DocError
  | _, [] => []
  | i, x :: xs =>
    clauseS (key x ∉ earlier) (err i x) ++ dupsS key err (earlier ++ [key x]) (i + 1) xs

def ascentsS (at' : Nat → List PathSeg) (bound : Nat) : Nat → Option Nat → List Nat → List DocError
  | _, _, [] => []
  | i, prev, n :: ns =>
    clauseS ((∀ p, prev = some p → p < n) ∧ n < bound) ⟨at' i, .badValue, some (.int n)⟩ ++
      ascentsS at' bound (i + 1) (some n) ns

def opensS : Nat → Prop → List Attempt → List DocError
  | _, _, [] => []
  | i, seen, a :: as =>
    clauseS (¬(seen ∧ a.ended = none))
        ⟨[.key "attempts", .index i, .key "end"], .badValue, some .null⟩ ++
      opensS (i + 1) (seen ∨ a.ended = none) as

def endTimesS (p : List PathSeg) (a : Attempt) (e : End) : List DocError :=
  clauseS
      ((e.result = .superseded → e.time = a.lease) ∧
        (e.result ≠ .superseded → a.started ≤ e.time ∧ e.time < a.lease))
      ⟨p ++ [.key "end", .key "at"], .badValue, some (.int e.time)⟩ ++
    clauseS (e.result = .superseded → e.charged = a.reserved)
      ⟨p ++ [.key "end", .key "charged"], .badValue, some (.int e.charged)⟩ ++
    clauseS (e.charged ≤ a.reserved)
      ⟨p ++ [.key "end", .key "charged"], .badValue, some (.int e.charged)⟩

def endFieldsS (p : List PathSeg) (e : End) : List DocError :=
  clauseS (e.tip ≠ none ↔ JudgedS e.result)
      ⟨p ++ [.key "end", .key "tip"], .badValue, some (optV (fun c => .str (toString c)) e.tip)⟩ ++
    clauseS (e.admission ≠ none ↔ JudgedS e.result)
      ⟨p ++ [.key "end", .key "admission"], .badValue, some (optV recLayout e.admission)⟩ ++
    clauseS (e.reason ≠ none ↔ ReasonedS e.result)
      ⟨p ++ [.key "end", .key "reason"], .badValue, some (optV .str e.reason)⟩

def attemptClausesS (i : Nat) (a : Attempt) : List DocError :=
  clauseS (a.lease = a.started + a.reserved * 60)
      ⟨[.key "attempts", .index i, .key "lease"], .badValue, some (.int a.lease)⟩ ++
    ((a.ended.map (endTimesS [.key "attempts", .index i] a)).getD []) ++
    clauseS (a.queued ≠ none ↔ a.source = .queue)
      ⟨[.key "attempts", .index i, .key "queued"], .badValue,
        some (optV (fun (q : Nat) => .int q) a.queued)⟩ ++
    clauseS (a.ranking ≠ none ↔ a.source = .ranking)
      ⟨[.key "attempts", .index i, .key "ranking"], .badValue, some (optV .str a.ranking)⟩ ++
    ((a.ended.map (endFieldsS [.key "attempts", .index i])).getD []) ++
    clauseS (a.inputs.length ≤ 16)
      ⟨[.key "attempts", .index i, .key "inputs"], .badValue, some (.int a.inputs.length)⟩ ++
    clauseS (a.files.length ≤ 64)
      ⟨[.key "attempts", .index i, .key "files"], .badValue, some (.int a.files.length)⟩ ++
    clauseS (a.stops.length ≤ 64)
      ⟨[.key "attempts", .index i, .key "stops"], .badValue, some (.int a.stops.length)⟩ ++
    dupsS inputNameS
      (fun k x =>
        ⟨[.key "attempts", .index i, .key "inputs", .index k, .key "name"], .badValue,
          some (.str (inputNameS x))⟩)
      [] 0 a.inputs ++
    dupsS (·.name)
      (fun k x =>
        ⟨[.key "attempts", .index i, .key "files", .index k, .key "name"], .badValue,
          some (.str x.name)⟩)
      [] 0 a.files

def attemptsClausesS : Nat → List Attempt → List DocError
  | _, [] => []
  | i, a :: as => attemptClausesS i a ++ attemptsClausesS (i + 1) as

def mismatchesS (pid : String) (q : Nat) : Nat → List QEntry → List DocError
  | _, [] => []
  | j, x :: xs =>
    clauseS (x.id = q → QueueMatchS x.target pid)
        ⟨[.key "queue", .index j, .key "target"], .badValue, some (.str x.target)⟩ ++
      mismatchesS pid q (j + 1) xs

def queuedBelowS (qnext : Nat) : Nat → List Attempt → List DocError
  | _, [] => []
  | i, a :: as =>
    clauseS (∀ q, a.queued = some q → q < qnext)
        ⟨[.key "attempts", .index i, .key "queued"], .badValue,
          some (optV (fun (q : Nat) => .int q) a.queued)⟩ ++
      queuedBelowS qnext (i + 1) as

def openEntriesS (queue : List QEntry) : List Attempt → List DocError
  | [] => []
  | a :: as =>
    (if a.ended = none then ((a.queued.map fun q => mismatchesS a.target q 0 queue).getD [])
      else []) ++
      openEntriesS queue as

/-- S4's relational refusals in order: (1) attempt numbers, (2) open attempts, (3) each attempt's
clauses, (4) queue ids, targets, `queued`, the open attempt's entries. -/
def stateViolationsS (s : State) : List DocError :=
  ascentsS (fun i => [.key "attempts", .index i, .key "n"]) s.next 0 none (s.attempts.map (·.n)) ++
    opensS 0 False s.attempts ++
    attemptsClausesS 0 s.attempts ++
    ascentsS (fun i => [.key "queue", .index i, .key "id"]) s.qnext 0 none (s.queue.map (·.id)) ++
    dupsS (·.target)
      (fun k x => ⟨[.key "queue", .index k, .key "target"], .badValue, some (.str x.target)⟩) [] 0
      s.queue ++
    queuedBelowS s.qnext 0 s.attempts ++
    openEntriesS s.queue s.attempts

/-! ## General types: the kinds each field's `wrong_type` is judged against -/

def recKinds (p : List String) : List (List String × List JKind) :=
  [(p, [.obj]), (p ++ ["bytes"], [.int]), (p ++ ["name"], [.str]), (p ++ ["sha256"], [.str])]

def stopKinds (p : List String) : List (List String × List JKind) :=
  [(p, [.obj]), (p ++ ["at"], [.int]), (p ++ ["detail"], [.str]), (p ++ ["kind"], [.str]),
    (p ++ ["tip"], [.str])]

def attemptKinds (p : List String) : List (List String × List JKind) :=
  [(p, [.obj]), (p ++ ["base"], [.str]), (p ++ ["end"], [.null, .obj]), (p ++ ["files"], [.arr])] ++
    recKinds (p ++ ["files", "0"]) ++
    recKinds (p ++ ["files", "*"]) ++
    [(p ++ ["inputs"], [.arr]), (p ++ ["inputs", "0"], [.obj]), (p ++ ["inputs", "*"], [.obj]),
      (p ++ ["lease"], [.int]), (p ++ ["n"], [.int]), (p ++ ["queued"], [.null, .int]),
      (p ++ ["ranking"], [.null, .str]), (p ++ ["reserved"], [.int]), (p ++ ["source"], [.str]),
      (p ++ ["started"], [.int]), (p ++ ["stops"], [.arr])] ++
    stopKinds (p ++ ["stops", "0"]) ++
    stopKinds (p ++ ["stops", "*"]) ++
    [(p ++ ["target"], [.str])]

def qentryKinds (p : List String) : List (List String × List JKind) :=
  [(p, [.obj]), (p ++ ["added"], [.int]), (p ++ ["id"], [.int]), (p ++ ["target"], [.str])]

/-- S4: the root, its discriminator `schema` (an integer), then its members in key order. -/
def stateKinds : List (List String × List JKind) :=
  [([], [.obj]), (["schema"], [.int]), (["attempts"], [.arr])] ++ attemptKinds ["attempts", "0"] ++
    attemptKinds ["attempts", "*"] ++
    [(["next"], [.int]), (["qnext"], [.int]), (["queue"], [.arr])] ++
    qentryKinds ["queue", "0"] ++
    qentryKinds ["queue", "*"] ++
    [(["ranking"], [.null, .str])]

/-- S4: the canonical bytes (J4 text + LF). -/
def stateBytes (s : State) : ByteArray := (print (stateLayout s)).push 0x0A

end

end FvdepAudit.Grow.State.Spec

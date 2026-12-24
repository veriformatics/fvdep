import FvdepCore.Doc
import FvdepCore.Index.Doc
import FvdepCore.Project
import Std.Data.HashSet

/-! The growth state `state.json` (contract `docs/contracts/U13-growth.md` S4 + S7): its D5 schema
data (`stateTy`: `end` + each input judged whole, D5 having no nullable object or untagged union),
the JSON, total extraction, the relations (S4 (1)–(4) in order, each at its first offending element:
attempt-major, clause-minor within (3)), `encodeState` + `decodeState`, the typed read. The state
directory's effects = `FvdepIO.Grow` (residue `growth-io`). -/

namespace FvdepCore.Grow

open FvdepCore.Json FvdepCore.Ids FvdepCore.Doc
open FvdepCore.Index (IndexError dropFinalLF arrAt)

/-! ## Typed values (S4: times = POSIX seconds, reservations + charges = minutes) -/

/-- S4 `<rec>`: a retained file's size, name + SHA-256 (hex). -/
structure Rec where
  bytes : Nat
  name : String
  sha256 : String
  deriving DecidableEq

/-- S4 `<input>`: a stored input (its time — the clock reading of the commit that recorded it —,
size, name, SHA-256 + URL), or an absent one (why, when, its name + the URL tried, if any). -/
inductive Input where
  | stored (time bytes : Nat) (name sha256 url : String)
  | absent (why : String) (time : Nat) (name : String) (url : Option String)
  deriving DecidableEq

/-- R1's results. -/
inductive Result where
  | admitted
  | drafted
  | refused
  | declined
  | abandoned
  | superseded
  deriving DecidableEq

/-- R1's spelling. -/
def Result.text : Result → String
  | .admitted => "admitted"
  | .drafted => "drafted"
  | .refused => "refused"
  | .declined => "declined"
  | .abandoned => "abandoned"
  | .superseded => "superseded"

/-- A result from its spelling. -/
def Result.ofText : String → Option Result
  | "admitted" => some .admitted
  | "drafted" => some .drafted
  | "refused" => some .refused
  | "declined" => some .declined
  | "abandoned" => some .abandoned
  | "superseded" => some .superseded
  | _ => none

/-- S4 `<end>`: the admission table's record (one admission run), the end's time, the minutes
charged, the reason, the result, the judged tip. -/
structure End where
  admission : Option Rec
  time : Nat
  charged : Nat
  reason : Option String
  result : Result
  tip : Option Commit
  deriving DecidableEq

/-- S4 `<stop>`'s kind. -/
inductive StopKind where
  | growth
  | infrastructure
  deriving DecidableEq

def StopKind.text : StopKind → String
  | .growth => "growth"
  | .infrastructure => "infrastructure"

/-- S4 `<stop>`: a stop of `admit` (the attempt stays open): when, its line, its kind, the tip. -/
structure Stop where
  time : Nat
  detail : String
  kind : StopKind
  tip : Commit
  deriving DecidableEq

/-- S4: an attempt's candidate source. -/
inductive Source where
  | queue
  | ranking
  deriving DecidableEq

def Source.text : Source → String
  | .queue => "queue"
  | .ranking => "ranking"

/-- S4 `<attempt>` (`ended` = the JSON member `end`). -/
structure Attempt where
  base : Commit
  ended : Option End
  files : List Rec
  inputs : List Input
  lease : Nat
  n : Nat
  queued : Option Nat
  ranking : Option String
  reserved : Nat
  source : Source
  started : Nat
  stops : List Stop
  target : String
  deriving DecidableEq

/-- S4 queue entry: when added, its occurrence id, the target text. -/
structure QEntry where
  added : Nat
  id : Nat
  target : String
  deriving DecidableEq

/-- S4 `state.json`. -/
structure State where
  attempts : List Attempt
  next : Nat
  qnext : Nat
  queue : List QEntry
  ranking : Option String
  deriving DecidableEq

/-- S4: the state of an absent `state.json`. -/
def State.empty : State := ⟨[], 1, 1, [], none⟩

/-- S6 entry: a package's downloads over the window. -/
structure Entry where
  downloads : Nat
  pkg : String
  deriving DecidableEq

/-- S6 `rankings/<sha256>.json` (the period's dates as texts). -/
structure Snapshot where
  entries : List Entry
  fetched : Nat
  periodEnd : String
  periodStart : String
  source : String
  deriving DecidableEq

/-- S4: the state file's cap, its final LF included (16 MiB). -/
def stateCap : Nat := 16777216

/-- S4 `<id>`'s bound, 2^31 − 1. -/
def maxId : Nat := 2147483647

/-- S4 `next` + `qnext`'s bound, 2^31. -/
def maxNext : Nat := 2147483648

/-! ## Schema data (S4's layout) -/

/-- S4 `<rec>`. -/
def recTy : Ty :=
  .obj none
    [("bytes", .scalar [.int] (.range 0 Json.maxInt)), ("name", .scalar [.str] .growName),
      ("sha256", .scalar [.str] .digest)]

/-- S4 `<stop>`. -/
def stopTy : Ty :=
  .obj none
    [("at", .scalar [.int] (.range 0 Text.maxTime)), ("detail", .scalar [.str] .label),
      ("kind", .scalar [.str] (.oneOf ["growth", "infrastructure"])),
      ("tip", .scalar [.str] .commit)]

/-- S4 `<input>`: either form, judged whole. -/
def inputTy : Ty := .scalar [.obj] .growInput

/-- S4 attempt (`end` judged whole: null or its object). -/
def attemptTy : Ty :=
  .obj none
    [("base", .scalar [.str] .commit), ("end", .scalar [.null, .obj] .growEnd),
      ("files", .arr [.arr] recTy recTy .any), ("inputs", .arr [.arr] inputTy inputTy .any),
      ("lease", .scalar [.int] (.range 0 Text.maxTime)), ("n", .scalar [.int] (.range 1 maxId)),
      ("queued", .scalar [.null, .int] (.rangeOrNull 1 maxId)),
      ("ranking", .scalar [.null, .str] .digestOrNull),
      ("reserved", .scalar [.int] (.range 0 1440)),
      ("source", .scalar [.str] (.oneOf ["queue", "ranking"])),
      ("started", .scalar [.int] (.range 0 Text.maxTime)),
      ("stops", .arr [.arr] stopTy stopTy .any), ("target", .scalar [.str] .growPid)]

/-- S4 queue entry. -/
def qentryTy : Ty :=
  .obj none
    [("added", .scalar [.int] (.range 0 Text.maxTime)), ("id", .scalar [.int] (.range 1 maxId)),
      ("target", .scalar [.str] .growTarget)]

/-- S4 root; `schema` = 1 is its discriminator. -/
def stateTy : Ty :=
  .obj (some (.int "schema" 1))
    [("attempts", .arr [.arr] attemptTy attemptTy .any),
      ("next", .scalar [.int] (.range 1 maxNext)), ("qnext", .scalar [.int] (.range 1 maxNext)),
      ("queue", .arr [.arr] qentryTy qentryTy .any),
      ("ranking", .scalar [.null, .str] .digestOrNull)]

/-! ## JSON -/

/-- An option as JSON: its value, or null. -/
def optJson {α : Type} (f : α → Value) : Option α → Value
  | some a => f a
  | none => .null

def Rec.toJson (r : Rec) : Value :=
  .obj [("bytes", .int r.bytes), ("name", .str r.name), ("sha256", .str r.sha256)]

def End.toJson (e : End) : Value :=
  .obj
    [("admission", optJson Rec.toJson e.admission), ("at", .int e.time),
      ("charged", .int e.charged), ("reason", optJson .str e.reason),
      ("result", .str e.result.text), ("tip", optJson (fun c => .str (toString c)) e.tip)]

def Input.toJson : Input → Value
  | .stored t b n d u =>
    .obj [("at", .int t), ("bytes", .int b), ("name", .str n), ("sha256", .str d), ("url", .str u)]
  | .absent a t n u =>
    .obj [("absent", .str a), ("at", .int t), ("name", .str n), ("url", optJson .str u)]

def Stop.toJson (s : Stop) : Value :=
  .obj
    [("at", .int s.time), ("detail", .str s.detail), ("kind", .str s.kind.text),
      ("tip", .str (toString s.tip))]

def Attempt.toJson (a : Attempt) : Value :=
  .obj
    [("base", .str (toString a.base)), ("end", optJson End.toJson a.ended),
      ("files", .arr (a.files.map Rec.toJson)), ("inputs", .arr (a.inputs.map Input.toJson)),
      ("lease", .int a.lease), ("n", .int a.n),
      ("queued", optJson (fun (i : Nat) => .int i) a.queued), ("ranking", optJson .str a.ranking),
      ("reserved", .int a.reserved), ("source", .str a.source.text), ("started", .int a.started),
      ("stops", .arr (a.stops.map Stop.toJson)), ("target", .str a.target)]

def QEntry.toJson (q : QEntry) : Value :=
  .obj [("added", .int q.added), ("id", .int q.id), ("target", .str q.target)]

def State.toJson (s : State) : Value :=
  .obj
    [("attempts", .arr (s.attempts.map Attempt.toJson)), ("next", .int s.next),
      ("qnext", .int s.qnext), ("queue", .arr (s.queue.map QEntry.toJson)),
      ("ranking", optJson .str s.ranking), ("schema", .int 1)]

/-! ## Extraction (total: a value the walk accepts never reaches a fallback) -/

/-- A member's natural number (0 when it is no integer). -/
def natAt (o : Option Value) :
    Nat := match o with
  | some (.int n) => n.toNat
  | _ => 0

def recOfValue (v : Value) : Rec :=
  let ms := membersOf (some v)
  ⟨natAt (member? ms "bytes"), textOf (member? ms "name"), textOf (member? ms "sha256")⟩

def endOfValue (v : Value) : End :=
  let ms := membersOf (some v)
  { admission :=
      match member? ms "admission" with
      | some (.obj m) => some (recOfValue (.obj m))
      | _ => none
    time := natAt (member? ms "at")
    charged := natAt (member? ms "charged")
    reason := textOpt (member? ms "reason")
    result := (Result.ofText (textOf (member? ms "result"))).getD .admitted
    tip := (textOpt (member? ms "tip")).bind Commit.parse }

def inputOfValue (v : Value) : Input :=
  let ms := membersOf (some v)
  match member? ms "absent" with
  | some (.str a) =>
    .absent a (natAt (member? ms "at")) (textOf (member? ms "name")) (textOpt (member? ms "url"))
  | _ =>
    .stored (natAt (member? ms "at")) (natAt (member? ms "bytes")) (textOf (member? ms "name"))
      (textOf (member? ms "sha256")) (textOf (member? ms "url"))

def stopOfValue (v : Value) : Stop :=
  let ms := membersOf (some v)
  { time := natAt (member? ms "at")
    detail := textOf (member? ms "detail")
    kind := if textOf (member? ms "kind") == "growth" then .growth else .infrastructure
    tip := (Commit.parse (textOf (member? ms "tip"))).getD defaultCommit }

def attemptOfValue (v : Value) : Attempt :=
  let ms := membersOf (some v)
  { base := (Commit.parse (textOf (member? ms "base"))).getD defaultCommit
    ended :=
      match member? ms "end" with
      | some (.obj m) => some (endOfValue (.obj m))
      | _ => none
    files := (arrAt (member? ms "files")).map recOfValue
    inputs := (arrAt (member? ms "inputs")).map inputOfValue
    lease := natAt (member? ms "lease")
    n := natAt (member? ms "n")
    queued :=
      match member? ms "queued" with
      | some (.int i) => some i.toNat
      | _ => none
    ranking := textOpt (member? ms "ranking")
    reserved := natAt (member? ms "reserved")
    source := if textOf (member? ms "source") == "queue" then .queue else .ranking
    started := natAt (member? ms "started")
    stops := (arrAt (member? ms "stops")).map stopOfValue
    target := textOf (member? ms "target") }

def qentryOfValue (v : Value) : QEntry :=
  let ms := membersOf (some v)
  ⟨natAt (member? ms "added"), natAt (member? ms "id"), textOf (member? ms "target")⟩

def stateOfValue (v : Value) : State :=
  let ms := membersOf (some v)
  { attempts := (arrAt (member? ms "attempts")).map attemptOfValue
    next := natAt (member? ms "next")
    qnext := natAt (member? ms "qnext")
    queue := (arrAt (member? ms "queue")).map qentryOfValue
    ranking := textOpt (member? ms "ranking") }

/-! ## Relations (S4 (1)–(4) in order; attempt-major, clause-minor within (3)) -/

/-- One clause: no violation when it holds, else `e`. -/
def clause (ok : Bool) (e : DocError) : List DocError := if ok then [] else [e]

/-- Each element (index `i` onward) whose key an earlier one has (`seen` = the earlier keys). -/
def dups {α : Type} (key : α → String) (err : Nat → α → DocError) (seen : Std.HashSet String) :
    Nat → List α → List DocError
  | _, [] => []
  | i, x :: xs =>
    clause (!seen.contains (key x)) (err i x) ++ dups key err (seen.insert (key x)) (i + 1) xs

/-- Each number (index `i` onward) not above its predecessor or not below `bound`, at `at i`. -/
def ascents (at' : Nat → List PathSeg) (bound : Nat) : Nat → Option Nat → List Nat → List DocError
  | _, _, [] => []
  | i, prev, n :: ns =>
    clause (prev.all (· < n) && n < bound) ⟨at' i, .badValue, some (.int n)⟩ ++
      ascents at' bound (i + 1) (some n) ns

/-- (2): each open attempt after the first (`seen` = an earlier one is open). -/
def opens : Nat → Bool → List Attempt → List DocError
  | _, _, [] => []
  | i, seen, a :: as =>
    clause (!(seen && a.ended.isNone))
        ⟨[.key "attempts", .index i, .key "end"], .badValue, some .null⟩ ++
      opens (i + 1) (seen || a.ended.isNone) as

/-- An input's name. -/
def Input.name : Input → String
  | .stored _ _ n _ _ => n
  | .absent _ _ n _ => n

/-- R1: a result ending one admission run (its end names a tip + the admission's record). -/
def Result.judged : Result → Bool
  | .admitted | .drafted | .refused => true
  | _ => false

/-- R1: a result with a reason. -/
def Result.reasoned : Result → Bool
  | .refused | .declined | .abandoned => true
  | _ => false

/-- (3) clauses before `queued` on an end: its time (`started ≤ at < lease`; a superseded end at
`lease`), a superseded end's charge (= its reservation), every end's charge (≤ the reservation). -/
def endTimes (p : List PathSeg) (a : Attempt) (e : End) : List DocError :=
  clause
      (if e.result == .superseded then e.time == a.lease
      else a.started ≤ e.time && e.time < a.lease)
      ⟨p ++ [.key "end", .key "at"], .badValue, some (.int e.time)⟩ ++
    clause (e.result != .superseded || e.charged == a.reserved)
      ⟨p ++ [.key "end", .key "charged"], .badValue, some (.int e.charged)⟩ ++
    clause (e.charged ≤ a.reserved)
      ⟨p ++ [.key "end", .key "charged"], .badValue, some (.int e.charged)⟩

/-- (3) clauses after `ranking` on an end: the tip + the admission set iff an admission ran, the
reason set iff the result has one. -/
def endFields (p : List PathSeg) (e : End) : List DocError :=
  clause (e.tip.isSome == e.result.judged)
      ⟨p ++ [.key "end", .key "tip"], .badValue,
        some (optJson (fun c => .str (toString c)) e.tip)⟩ ++
    clause (e.admission.isSome == e.result.judged)
      ⟨p ++ [.key "end", .key "admission"], .badValue, some (optJson Rec.toJson e.admission)⟩ ++
    clause (e.reason.isSome == e.result.reasoned)
      ⟨p ++ [.key "end", .key "reason"], .badValue, some (optJson .str e.reason)⟩

/-- (3): attempt `i`'s clauses in S4's order. -/
def attemptClauses (i : Nat) (a : Attempt) : List DocError :=
  let p := [PathSeg.key "attempts", .index i]
  clause (a.lease == a.started + a.reserved * 60)
      ⟨p ++ [.key "lease"], .badValue, some (.int a.lease)⟩ ++
    (match a.ended with
    | some e => endTimes p a e
    | none => []) ++
    clause (a.queued.isSome == (a.source == .queue))
      ⟨p ++ [.key "queued"], .badValue, some (optJson (fun (q : Nat) => .int q) a.queued)⟩ ++
    clause (a.ranking.isSome == (a.source == .ranking))
      ⟨p ++ [.key "ranking"], .badValue, some (optJson .str a.ranking)⟩ ++
    (match a.ended with
    | some e => endFields p e
    | none => []) ++
    clause (a.inputs.length ≤ 16) ⟨p ++ [.key "inputs"], .badValue, some (.int a.inputs.length)⟩ ++
    clause (a.files.length ≤ 64) ⟨p ++ [.key "files"], .badValue, some (.int a.files.length)⟩ ++
    clause (a.stops.length ≤ 64) ⟨p ++ [.key "stops"], .badValue, some (.int a.stops.length)⟩ ++
    dups Input.name
      (fun k x => ⟨p ++ [.key "inputs", .index k, .key "name"], .badValue, some (.str x.name)⟩) {} 0
      a.inputs ++
    dups Rec.name
      (fun k x => ⟨p ++ [.key "files", .index k, .key "name"], .badValue, some (.str x.name)⟩) {} 0
      a.files

/-- (3) over every attempt (index `i` onward). -/
def attemptsClauses : Nat → List Attempt → List DocError
  | _, [] => []
  | i, a :: as => attemptClauses i a ++ attemptsClauses (i + 1) as

/-- (4): a queue entry's target names the open attempt's package + variant (+ its version when the
entry is pinned). -/
def entryMatches (entry pid : String) : Bool :=
  match Text.Target.parse entry, Text.Target.parse pid with
  | some t, some u =>
    t.eco == u.eco && t.pkg == u.pkg && t.variant == u.variant &&
      t.ver.all (fun v => u.ver == some v)
  | _, _ => false

/-- (4): each queue entry (index `j` onward) of id `q` whose target misses `pid`. -/
def mismatches (pid : String) (q : Nat) : Nat → List QEntry → List DocError
  | _, [] => []
  | j, x :: xs =>
    clause (x.id != q || entryMatches x.target pid)
        ⟨[.key "queue", .index j, .key "target"], .badValue, some (.str x.target)⟩ ++
      mismatches pid q (j + 1) xs

/-- (4): each attempt's `queued` below `qnext` (index `i` onward). -/
def queuedBelow (qnext : Nat) : Nat → List Attempt → List DocError
  | _, [] => []
  | i, a :: as =>
    clause (a.queued.all (· < qnext))
        ⟨[.key "attempts", .index i, .key "queued"], .badValue,
          some (optJson (fun (q : Nat) => .int q) a.queued)⟩ ++
      queuedBelow qnext (i + 1) as

/-- (4): each open attempt's queue entries. -/
def openEntries (queue : List QEntry) : List Attempt → List DocError
  | [] => []
  | a :: as =>
    (match a.ended, a.queued with
      | none, some q => mismatches a.target q 0 queue
      | _, _ => []) ++
      openEntries queue as

/-- S4's relations, every violation in order: (1) attempt numbers, (2) open attempts, (3) each
attempt's clauses, (4) queue ids, targets, `queued`, the open attempt's entry. -/
def stateViolations (s : State) : List DocError :=
  ascents (fun i => [.key "attempts", .index i, .key "n"]) s.next 0 none (s.attempts.map (·.n)) ++
    opens 0 false s.attempts ++
    attemptsClauses 0 s.attempts ++
    ascents (fun i => [.key "queue", .index i, .key "id"]) s.qnext 0 none (s.queue.map (·.id)) ++
    dups QEntry.target
      (fun k x => ⟨[.key "queue", .index k, .key "target"], .badValue, some (.str x.target)⟩) {} 0
      s.queue ++
    queuedBelow s.qnext 0 s.attempts ++
    openEntries s.queue s.attempts

/-- S4: the first relational violation. -/
def stateRel (s : State) : Option DocError := (stateViolations s).head?

/-! ## Decoding + encoding -/

/-- S4: the state a value denotes, else the walk's first violation, else the first relational
one. -/
def State.ofJson (v : Value) : Except DocError State :=
  match walk "" stateTy [] v with
  | some e => .error e
  | none =>
    match stateRel (stateOfValue v) with
    | some e => .error e
    | none => .ok (stateOfValue v)

/-- S4: the canonical bytes (J4 text + LF) of a well-formed state; anything else is refused with
its first violation. -/
def encodeState (s : State) : Except DocError ByteArray :=
  match walk "" stateTy [] s.toJson with
  | some e => .error e
  | none =>
    match stateRel s with
    | some e => .error e
    | none => .ok ((print s.toJson).push 0x0A)

/-- S4: the state the bytes denote (one final LF dropped, the rest J's text), else the first
refusal. -/
def decodeState (b : ByteArray) : Except IndexError State :=
  match decode (dropFinalLF b) with
  | .error j => .error (.text j)
  | .ok v =>
    match State.ofJson v with
    | .ok s => .ok s
    | .error d => .error (.doc d)

/-! ## The typed read -/

/-- S4: `state.json` as read: absent (the empty state), damaged (its reason), valid. -/
inductive StateRead where
  | absent
  | damaged (reason : String)
  | valid (s : State)
  deriving DecidableEq

/-- S4: `state.json`'s observation (U5 S1's read: never through a link, a FIFO never blocks; at most
`stateCap` bytes): absent (`ENOENT` alone); a link, a special file, over the cap, a fault, bytes
outside schema 1 or its relations, or bytes other than their decoding's canonical text = damaged. -/
def readState : FvdepCore.Project.FileObs → StateRead
  | .absent => .absent
  | .nonregular k =>
    .damaged (if k == .link then "state.json is a link" else "state.json is not a regular file")
  | .tooLarge => .damaged "state.json is over 16 MiB"
  | .fault why => .damaged s!"state.json could not be read: {why}"
  | .bytes b =>
    match decodeState b with
    | .error e => .damaged s!"state.json is outside schema 1: {e.render}"
    | .ok s =>
      if ((print s.toJson).push 0x0A).data == b.data then .valid s
      else .damaged "state.json is not in canonical form"

end FvdepCore.Grow

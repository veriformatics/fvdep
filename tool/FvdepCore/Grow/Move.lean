import FvdepCore.Grow.Budget

/-! The attempts' transitions (contract `docs/contracts/U13-growth.md` A1–A9, Q2, Q3, Q5, K3, S7):
the virtual reading of an expired attempt (A1), the fence (A4), each committing command's state
change behind its commit checks (`step`: A2's checks in the contract's order, then the change).
The payloads' S4 forms (names, texts, records) are the plans' to build; the clock reading = B6's. -/

namespace FvdepCore.Grow

open FvdepCore.Ids

/-- A1: an expired open attempt's end — `superseded` at its lease, charging its reservation. -/
def superEnd (a : Attempt) : End := ⟨none, a.lease, a.reserved, none, .superseded, none⟩

/-- A1: every open attempt whose lease has passed at `now`, read as `superseded` (the next
committing `start` writes it). -/
def settle (now : Nat) (as : List Attempt) : List Attempt :=
  as.map fun a =>
    if a.ended.isNone && a.lease ≤ now then { a with ended := some (superEnd a) } else a

/-- E5 + A3: the open attempt live at `now` (S4 (2): at most one attempt is open). -/
def liveAt (now : Nat) (as : List Attempt) : Option Attempt :=
  as.find? fun a => a.ended.isNone && now < a.lease

/-- An input's time. -/
def Input.time : Input → Nat
  | .stored t _ _ _ _ => t
  | .absent _ t _ _ => t

/-- B6: an attempt's latest time — its start, its end, its stops + inputs. -/
def Attempt.latest (a : Attempt) : Nat :=
  let e :=
    match a.ended with
    | some e => e.time
    | none => 0
  (a.stops.map (·.time) ++ a.inputs.map Input.time).foldl max (max a.started e)

/-- B6: the state's latest time (every `added`, `started`, `end.at` + `at`). -/
def latest (st : State) : Nat :=
  (st.queue.map (·.added) ++ st.attempts.map Attempt.latest).foldl max 0

/-- A4's refusals: no attempt of that number; open past its lease; ended `superseded`; ended
otherwise (its result). -/
inductive FenceStop where
  | unknown
  | expired (lease : Nat)
  | superseded
  | ended (r : Result)
  deriving DecidableEq

/-- A4 (+ A8's exception, `attach`): attempt `n` when open + live at `now` — or, for `attach`,
ended other than `superseded`. -/
def fence (attach : Bool) (as : List Attempt) (n now : Nat) : Except FenceStop Attempt :=
  match as.find? (·.n == n) with
  | none => .error .unknown
  | some a =>
    match a.ended with
    | none => if now < a.lease then .ok a else .error (.expired a.lease)
    | some e =>
      if e.result == .superseded then .error .superseded
      else if attach then .ok a else .error (.ended e.result)

/-- R1's ends of `admit` (A5) + `finish` (A6), each holding exactly the fields S4 (3) gives it. -/
inductive Closing where
  | admitted (tip : Commit) (admission : Rec)
  | drafted (tip : Commit) (admission : Rec)
  | refused (tip : Commit) (admission : Rec) (reason : String)
  | declined (reason : String)
  | abandoned (reason : String)
  deriving DecidableEq

/-- The end a closing writes at `time`, charging `charged`. -/
def Closing.toEnd (c : Closing) (time charged : Nat) : End :=
  match c with
  | .admitted t r => ⟨some r, time, charged, none, .admitted, some t⟩
  | .drafted t r => ⟨some r, time, charged, none, .drafted, some t⟩
  | .refused t r why => ⟨some r, time, charged, some why, .refused, some t⟩
  | .declined why => ⟨none, time, charged, some why, .declined, none⟩
  | .abandoned why => ⟨none, time, charged, some why, .abandoned, none⟩

/-- Q5: an attempt from the queue ending `admitted` or `declined` removes its entry. -/
def Closing.dequeues : Closing → Bool
  | .admitted .. | .declined .. => true
  | _ => false

/-- A3: where a pick came from — a queue entry (its occurrence id) or the current snapshot. -/
inductive PickSrc where
  | queued (id : Nat)
  | ranked
  deriving DecidableEq

/-- A3: the candidate `start` opens: its key (a profile id) + its source. -/
structure Pick where
  key : String
  src : PickSrc
  deriving DecidableEq

/-- A state change at a commit: `queue add` (Q2), `queue remove` (Q3), `rank` (K3), `start` (A3),
`input` (A7), an `admit` stop (A5), an `admit` or `finish` end (A5, A6), `attach` (A8). -/
inductive Move where
  | enqueue (target : String)
  | dequeue (target : String)
  | rank (digest : String)
  | start (pick : Pick) (base : Commit) (inputs : List Input)
  | input (n : Nat) (i : Input)
  | stop (n : Nat) (kind : StopKind) (detail : String) (tip : Commit)
  | close (n : Nat) (c : Closing) (files : List Rec)
  | attach (n : Nat) (files : List Rec)

/-- A commit check's refusal: the target already queued (Q2: no write), not queued (Q3), the queue
ids (Q2) or attempt numbers (A3) exhausted, a live open attempt (A3), B2 at the commit's clock (A3),
the fence (A4), a full slot list (A7's 16 inputs, S7's 64 stops + 64 files), a pick the state does
not back (A3's premises), a file name already recorded (R3 stages new names alone). -/
inductive Refusal where
  | queued
  | notQueued
  | queueIds
  | attemptIds
  | live (a : Attempt)
  | budget (s : BudgetStop)
  | fenced (n : Nat) (s : FenceStop)
  | inputs (n : Nat)
  | stops (n : Nat)
  | files (n : Nat)
  | pick
  | names (n : Nat)
  deriving DecidableEq

/-- One commit check. -/
def need (b : Bool) (r : Refusal) : Except Refusal Unit := if b then .ok () else .error r

/-- A3: no open attempt live at `now`. -/
def noLive (now : Nat) (as : List Attempt) : Except Refusal Unit :=
  match liveAt now as with
  | some a => .error (.live a)
  | none => .ok ()

/-- A3's premises: the key a profile id; a queue pick's entry present + naming the key's package +
variant (+ version when pinned: S4 (4)); a snapshot pick's snapshot current. -/
def pickOk (st : State) (p : Pick) : Bool :=
  Text.isPid p.key &&
    match p.src with
    | .queued q => st.queue.any fun e => e.id == q && entryMatches e.target p.key
    | .ranked => st.ranking.isSome

/-- R3: names new to `old` + distinct among themselves. -/
def freshNames (old : List String) : List String → Bool
  | [] => true
  | x :: xs => !old.contains x && freshNames (x :: old) xs

/-- Attempt `n` changed by `f`. -/
def update (n : Nat) (f : Attempt → Attempt) (as : List Attempt) : List Attempt :=
  as.map fun a => if a.n == n then f a else a

/-- A3: the attempt `start` opens. -/
def opened (st : State) (now r : Nat) (p : Pick) (base : Commit) (ins : List Input) : Attempt :=
  { base
    ended := none
    files := []
    inputs := ins
    lease := now + r * 60
    n := st.next
    queued :=
      match p.src with
      | .queued q => some q
      | .ranked => none
    ranking :=
      match p.src with
      | .queued _ => none
      | .ranked => st.ranking
    reserved := r
    source :=
      match p.src with
      | .queued _ => .queue
      | .ranked => .ranking
    started := now
    stops := []
    target := p.key }

/-- Q5: the queue without the entry an ended attempt captured (when it ends `admitted` or
`declined`). -/
def dequeued (c : Closing) (a : Attempt) (q : List QEntry) : List QEntry :=
  match c.dequeues, a.queued with
  | true, some id => q.filter (·.id != id)
  | _, _ => q

/-- A2's commit step at `now` (B6's reading, the decision's re-read state): each command's checks
in the contract's order, then its state change. -/
def step (c : Config) (st : State) (now : Nat) : Move → Except Refusal State
  | .enqueue t => do
    need (!st.queue.any (·.target == t)) .queued
    need (st.qnext < maxNext) .queueIds
    pure
        { st with
          queue := st.queue ++ [⟨now, st.qnext, t⟩], qnext := st.qnext + 1 }
  | .dequeue t => do
    need (st.queue.any (·.target == t)) .notQueued
    pure { st with queue := st.queue.filter (·.target != t) }
  | .rank d => pure { st with ranking := some d }
  | .start p base ins => do
    need (st.next < maxNext) .attemptIds
    noLive now st.attempts
    let r ← (budgetCheck c st.attempts now).mapError .budget
    need (pickOk st p) .pick
    pure
        { st with
          attempts := settle now st.attempts ++ [opened st now r p base ins]
          next := st.next + 1 }
  | .input n i => do
    let a ← (fence false st.attempts n now).mapError (.fenced n)
    need (a.inputs.length < 16) (.inputs n)
    need (freshNames (a.inputs.map Input.name) [i.name]) (.names n)
    pure
        { st with attempts := update n (fun a => { a with inputs := a.inputs ++ [i] }) st.attempts }
  | .stop n k d tip => do
    let a ← (fence false st.attempts n now).mapError (.fenced n)
    need (a.stops.length < 64) (.stops n)
    pure
        { st with
          attempts :=
            update n (fun a => { a with stops := a.stops ++ [⟨now, d, k, tip⟩] }) st.attempts }
  | .close n cl fs => do
    let a ← (fence false st.attempts n now).mapError (.fenced n)
    need (a.files.length + fs.length ≤ 64) (.files n)
    need (freshNames (a.files.map (·.name)) (fs.map (·.name))) (.names n)
    pure
        { st with
          attempts :=
            update n
              (fun a =>
                { a with
                  ended := some (cl.toEnd now (charge a now)), files := a.files ++ fs })
              st.attempts
          queue := dequeued cl a st.queue }
  | .attach n fs => do
    let a ← (fence true st.attempts n now).mapError (.fenced n)
    need (a.files.length + fs.length ≤ 64) (.files n)
    need (freshNames (a.files.map (·.name)) (fs.map (·.name))) (.names n)
    pure { st with attempts := update n (fun a => { a with files := a.files ++ fs }) st.attempts }

end FvdepCore.Grow

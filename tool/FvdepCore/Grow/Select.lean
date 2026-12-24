import FvdepCore.Grow.Move
import FvdepCore.Index.Doc

/-! Eligibility + selection (contract `docs/contracts/U13-growth.md` E1–E5): the candidates (the
queue, then the current snapshot), a key's history (E1), the skip reasons in E4's order, the walk
over the registry's typed answers (E2: one request per package + version per command, the resolve
limit before a new request, a memoized candidate still judged). `select` = a resumable value: its
local checks decide before the base read (`base`), each new request = one `ask`; a plan runs it
with its effects, `Sel.trace` with given answers. A command's later walk (A3's redo) starts from its
earlier walks' answers (`select`'s `memo`): their requests are not made again + count against the
same limit. -/

namespace FvdepCore.Grow

open FvdepCore.Ids FvdepCore.Index

/-- E2 + I5: a registry request — a package at a pinned version, or its `latest` (`none`). -/
structure Req where
  eco : Text.Eco
  pkg : String
  ver : Option String
  deriving DecidableEq

/-- I2 + I5's typed answer: HTTP 404 (`unavailable`), a deterministic refusal of the document
(`unsupported`), a document naming version `ver` + what `start` stages from it, or a transport
fault (exit 2 `fetch`). -/
inductive Answer (α : Type) where
  | unavailable
  | unsupported (cause : String)
  | found (ver : String) (x : α)
  | fault (cause : String)

/-- E2: a candidate — a queue entry with its target, or a snapshot entry's package. -/
inductive Cand where
  | queued (e : QEntry) (t : Text.Target)
  | ranked (pkg : String)
  deriving DecidableEq

/-- A candidate's target (a snapshot entry: the npm package alone). -/
def Cand.target : Cand → Text.Target
  | .queued _ t => t
  | .ranked p => ⟨.npm, p, none, none⟩

/-- E2: a candidate's request (I5: a pinned queue entry's version, else `latest`). -/
def Cand.req (c : Cand) : Req := ⟨c.target.eco, c.target.pkg, c.target.ver⟩

/-- A3: where a candidate came from (a queue entry's occurrence id, or the snapshot). -/
def Cand.src : Cand → PickSrc
  | .queued e _ => .queued e.id
  | .ranked _ => .ranked

/-- A3: the pick `start` commits for a candidate picked with `key`. -/
def Cand.pick (c : Cand) (key : String) : Pick := ⟨key, c.src⟩

/-- E2: the current snapshot's candidates — its packages in snapshot order, while `ranking`
names it (`snap` = the snapshot `ranking` names, read by the plan). -/
def snapCands (st : State) (snap : Option Snapshot) : List Cand :=
  match st.ranking, snap with
  | some _, some s => s.entries.map fun x => .ranked x.pkg
  | _, _ => []

/-- E2: the candidates in order — the queue's entries, then the current snapshot's. -/
def candsOf (st : State) (snap : Option Snapshot) : List Cand :=
  st.queue.filterMap (fun e => (Text.Target.parse e.target).map (.queued e)) ++ snapCands st snap

/-- E4's skip reasons. -/
inductive Skip where
  | unavailable
  | unsupported (cause : String)
  | admitted (m : Nat)
  | declined (m : Nat)
  | backoff (ends : Nat)
  | listed (key : String)
  deriving DecidableEq

/-- E1: a key's history — its latest `admitted` + `declined` attempt, the `refused` + `drafted`
ends since its last `admitted` (their count + their latest end time). -/
structure History where
  admitted : Option Nat
  declined : Option Nat
  k : Nat
  t : Nat
  deriving DecidableEq

/-- E1: the history after one more of the key's attempts (`abandoned` + `superseded` count in
nothing; an open attempt neither). -/
def History.add (h : History) (a : Attempt) : History :=
  match a.ended with
  | none => h
  | some e =>
    match e.result with
    | .admitted =>
      { h with
        admitted := some a.n, k := 0, t := 0 }
    | .declined => { h with declined := some a.n }
    | .refused | .drafted =>
      { h with
        k := h.k + 1, t := max h.t e.time }
    | .abandoned | .superseded => h

/-- E1: `key`'s history over the attempts in `n` order. -/
def historyOf (key : String) (as : List Attempt) : History :=
  (as.filter (·.target == key)).foldl History.add ⟨none, none, 0, 0⟩

/-- E1: the end of the key's backoff (none without a `refused` or `drafted` end since its last
`admitted`). -/
def History.ends (c : Config) (h : History) : Option Nat :=
  if h.k = 0 then none else some (h.t + backoffHours c h.k * 3600)

/-- E3: the base library lists `key` — a published-area profile row's id or a removed profile
record's id. -/
def listed (b : IndexFile) (key : String) : Bool :=
  (b.profiles.getD []).any (fun r => r.area == .published && r.id == key) ||
    b.removed.any fun r => r.id == .profile key

/-- E4's verdict on a candidate: a skip, or the pick (its key + the answer's payload). -/
inductive Verdict (α : Type) where
  | skip (s : Skip)
  | pick (key : String) (x : α)

/-- E4 past E2's answer: a found version's key (the candidate's target at that version: a pinned
one must match it; the key = a profile id spelling exactly those parts), then the key's history
(`declined` on the snapshot path alone), its backoff at `now`, the base's listing. -/
def judgeFound {α : Type} (c : Config) (st : State) (b : IndexFile) (now : Nat) (cand : Cand)
    (v : String) (x : α) : Verdict α :=
  let t := cand.target
  let u : Text.Target := { t with ver := some v }
  let key := u.text
  let h := historyOf key st.attempts
  let declined :=
    match cand with
    | .queued .. => none
    | .ranked _ => h.declined
  match t.ver.all (· == v), Text.Target.parse key == some u, h.admitted, declined, h.ends c with
  | false, _, _, _, _ => .skip (.unsupported s!"the registry names version {v}")
  | true, false, _, _, _ => .skip (.unsupported s!"{key} is not a valid profile id")
  | true, true, some m, _, _ => .skip (.admitted m)
  | true, true, none, some m, _ => .skip (.declined m)
  | true, true, none, none, some e =>
    if now < e then .skip (.backoff e)
    else if listed b key then .skip (.listed key) else .pick key x
  | true, true, none, none, none => if listed b key then .skip (.listed key) else .pick key x

/-- E4: a candidate's verdict on its (non-fault) answer. -/
def judge {α : Type} (c : Config) (st : State) (b : IndexFile) (now : Nat) (cand : Cand) :
    Answer α → Verdict α
  | .unavailable => .skip .unavailable
  | .unsupported e => .skip (.unsupported e)
  | .found v x => judgeFound c st b now cand v x
  | .fault e => .skip (.unsupported e)

/-- E5's results: a live open attempt; B2's stop; no queue entry + no snapshot; the resolve limit
(`k`, candidates walked); a transport fault; no eligible candidate (queue + snapshot counts); the
pick (its candidate, key, reservation + payload). -/
inductive Res (α : Type) where
  | live (a : Attempt)
  | budget (s : BudgetStop)
  | empty
  | limit (k walked : Nat)
  | fault (r : Req) (cause : String)
  | none (queued ranked : Nat)
  | pick (c : Cand) (key : String) (reserved : Nat) (x : α)

/-- E5's outcome: the skipped candidates in walk order + the result. -/
structure Out (α : Type) where
  skips : List (Cand × Skip)
  res : Res α

/-- A selection in progress: decided, waiting on the base index (G2), or on a registry answer. -/
inductive Sel (α : Type) where
  | done (o : Out α)
  | base (k : IndexFile → Sel α)
  | ask (r : Req) (k : Answer α → Sel α)

/-- E2 + E4: a candidate's step on its answer — a fault ends the walk, a skip goes on by `next`, a
pick ends it with the reservation `r` (`skips` = the earlier skips, newest first). -/
def visit {α : Type} (c : Config) (st : State) (b : IndexFile) (now r : Nat) (cand : Cand)
    (skips : List (Cand × Skip)) (next : Skip → Sel α) (a : Answer α) : Sel α :=
  match a with
  | .fault e => .done ⟨skips.reverse, .fault cand.req e⟩
  | a =>
    match judge c st b now cand a with
    | .skip s => next s
    | .pick key x => .done ⟨skips.reverse, .pick cand key r x⟩

/-- E2's walk from candidate `cs` on: `memo` = the command's answers so far (newest first; its
length = the requests the command made), `walked` = the candidates judged, `skips` = their skips
(newest first). A new request once the command made `resolve_limit` = the limit (a re-read setting
may lie below the requests already made). -/
def walk {α : Type} (c : Config) (st : State) (b : IndexFile) (now r q n : Nat) :
    List Cand → List (Req × Answer α) → Nat → List (Cand × Skip) → Sel α
  | [], _, _, skips => .done ⟨skips.reverse, .none q n⟩
  | cand :: cs, memo, walked, skips =>
    let next (memo : List (Req × Answer α)) (s : Skip) : Sel α :=
      walk c st b now r q n cs memo (walked + 1) ((cand, s) :: skips)
    match memo.lookup cand.req with
    | some a => visit c st b now r cand skips (next memo) a
    | none =>
      if c.resolveLimit ≤ memo.length then .done ⟨skips.reverse, .limit c.resolveLimit walked⟩
      else .ask cand.req fun a => visit c st b now r cand skips (next ((cand.req, a) :: memo)) a

/-- E5 at `now`: a live open attempt, then B2, then E2's empty check — each before the base read
— then the walk over the candidates (`snap` = the current snapshot, read by the plan) from the
command's earlier answers `memo` (newest first: none for `next` + `start`'s first walk, that walk's
for A3's redo). -/
def select {α : Type} (c : Config) (st : State) (snap : Option Snapshot) (now : Nat)
    (memo : List (Req × Answer α)) : Sel α :=
  match liveAt now st.attempts with
  | some a => .done ⟨[], .live a⟩
  | none =>
    match budgetCheck c st.attempts now with
    | .error s => .done ⟨[], .budget s⟩
    | .ok r =>
      if st.queue.isEmpty && st.ranking.isNone then .done ⟨[], .empty⟩
      else
        .base fun b =>
          walk c st b now r st.queue.length (snapCands st snap).length (candsOf st snap) memo 0 []

/-- A selection run with the base `b` + the answers `ans`: the requests asked in order + the
outcome. -/
def Sel.trace {α : Type} (b : IndexFile) (ans : Req → Answer α) : Sel α → List Req × Out α
  | .done o => ([], o)
  | .base k => (k b).trace b ans
  | .ask r k =>
    let t := (k (ans r)).trace b ans
    (r :: t.1, t.2)

end FvdepCore.Grow

import FvdepAudit.Grow.Move.Spec
import FvdepCore.Grow.Select

/-! E1–E5 (contract `docs/contracts/U13-growth.md` E), written apart from `FvdepCore.Grow.Select`:
the candidates (E2), a key's history over the settled state's ends (E1: the latest `admitted` +
`declined`, the `refused` + `drafted` ends after the last `admitted`), the listing (E3), the
skip reasons in E4's order, the walk as a relation over the answers (`WalkS`: one request per new
package + version, the resolve limit before a new request), the selection's local checks over the
settled state (`SelectS`: its walk starts from the command's earlier answers, `answerS`). Shared
with the code (data): the structures (`Cand`, `Req`, `Answer`, `Skip`, `Verdict`, `Res`, `Out`,
`Sel`), `Cand.target`, `Cand.req` + `Cand.pick` (each pinned to its spec below by `candExact`),
`Target.text` (Q1's spelling: U13-S's `targetParseExact`). -/

namespace FvdepAudit.Grow.Select.Spec

noncomputable section

open Classical
open FvdepCore.Ids FvdepCore.Grow FvdepCore.Index FvdepAudit.Grow.Text.Spec
  FvdepAudit.Grow.State.Spec FvdepAudit.Grow.Budget.Spec FvdepAudit.Grow.Move.Spec

/-! ## E2 candidates -/

/-- Q1: the parts a target text spells (none for a text that spells no target). -/
def targetS (s : String) : Option Text.Target :=
  if h : ∃ t, TargetWF t ∧ s = t.text then some (Classical.choose h) else none

/-- E2: a candidate's target — a queue entry's parts, or a snapshot package alone (no version, no
variant). -/
def candTargetS : Cand → Text.Target
  | .queued _ t => t
  | .ranked p =>
    { eco := .npm
      pkg := p
      ver := none
      variant := none }

/-- I5 + E2: a candidate's registry request — its package, at the version a pinned target names,
else `latest` (`none`). -/
def candReqS : Cand → Req
  | .queued _ t =>
    { eco := t.eco
      pkg := t.pkg
      ver := t.ver }
  | .ranked p =>
    { eco := .npm
      pkg := p
      ver := none }

/-- A3: the pick `start` commits for a candidate picked with `key` — the queue entry's occurrence
id, or the snapshot. -/
def candPickS (c : Cand) (key : String) : Pick :=
  match c with
  | .queued e _ =>
    { key := key
      src := .queued e.id }
  | .ranked _ =>
    { key := key
      src := .ranked }

/-- E2: the snapshot's candidates — its packages in snapshot order, while `ranking` names it. -/
def snapCandsS (st : State) (snap : Option Snapshot) : List Cand :=
  match st.ranking with
  | some _ => (snap.map fun s => s.entries.map fun x => Cand.ranked x.pkg).getD []
  | none => []

/-- E2: the candidates in order — the queue's entries (each with its target's parts), then the
snapshot's. -/
def candsS (st : State) (snap : Option Snapshot) : List Cand :=
  st.queue.filterMap (fun e => (targetS e.target).map (Cand.queued e)) ++ snapCandsS st snap

/-! ## E1 history, E3 listing, E4 reasons -/

/-- E1: the ended attempts of `key` in `n` order (S4 (1)), each number with its end. -/
def endsS (key : String) (as : List Attempt) : List (Nat × End) :=
  (as.filter fun a => a.target = key).filterMap fun a => a.ended.map fun e => (a.n, e)

/-- E1: the latest attempt number among the ends of result `r`. -/
def lastWithS (r : Result) (es : List (Nat × End)) : Option Nat :=
  ((es.filter fun p => p.2.result = r).map (·.1)).getLast?

/-- E1: the ends after the last `admitted` (all when none). -/
def sinceAdmittedS (es : List (Nat × End)) : List (Nat × End) :=
  (es.reverse.takeWhile fun p => p.2.result ≠ .admitted).reverse

/-- E1: the ends the backoff counts — `refused` + `drafted` after the last `admitted`. -/
def countedS (es : List (Nat × End)) : List End :=
  ((sinceAdmittedS es).map (·.2)).filter fun e => e.result = .refused ∨ e.result = .drafted

/-- E1: the backoff's end — t + min(`backoff_hours` · 2^(k−1), `backoff_max_hours`) · 3,600 with
k = the counted ends, t = the latest counted end's `at`; none when k = 0. -/
def backoffEndS (c : Config) (es : List (Nat × End)) : Option Nat :=
  if (countedS es).length = 0 then none
  else some (((countedS es).map (·.time)).foldr max 0 + backoffS c (countedS es).length * 3600)

/-- E3: the base lists `key` — a published-area profile row's id or a removed profile record's
id. -/
def ListedS (b : IndexFile) (key : String) : Prop :=
  (∃ r ∈ b.profiles.getD [], r.area = .published ∧ r.id = key) ∨
    ∃ r ∈ b.removed, r.id = .profile key

/-- E4 past E2's answer, the first that holds over the settled state at `now`: a pinned version
other than the found one, the target at the found version spelling no profile id of exactly those
parts (E2's refusals: `unsupported`), the key's latest `admitted`, its latest `declined` (the
snapshot path alone), its backoff, the base's listing; none = the pick (key + payload). -/
def judgeFoundS {α : Type} (c : Config) (st : State) (b : IndexFile) (now : Nat) (cand : Cand)
    (v : String) (x : α) : Verdict α :=
  let t := cand.target
  let u : Text.Target := { t with ver := some v }
  let es := endsS u.text (st.attempts.map (settledS now))
  let rest : Verdict α := if ListedS b u.text then .skip (.listed u.text) else .pick u.text x
  if ∃ w, t.ver = some w ∧ w ≠ v then .skip (.unsupported s!"the registry names version {v}")
  else
    if ¬TargetWF u then .skip (.unsupported s!"{u.text} is not a valid profile id")
    else
      match lastWithS .admitted es with
      | some m => .skip (.admitted m)
      | none =>
        match cand, lastWithS .declined es with
        | .ranked _, some m => .skip (.declined m)
        | _, _ =>
          match backoffEndS c es with
          | some e => if now < e then .skip (.backoff e) else rest
          | none => rest

/-- E2 + E4: a candidate's verdict on its answer — 404 = `unavailable`, a deterministic refusal =
`unsupported`, a found version = `judgeFoundS` (a fault is never judged: the walk stops). -/
def judgeS {α : Type} (c : Config) (st : State) (b : IndexFile) (now : Nat) (cand : Cand) :
    Answer α → Verdict α
  | .unavailable => .skip .unavailable
  | .unsupported e => .skip (.unsupported e)
  | .found v x => judgeFoundS c st b now cand v x
  | .fault e => .skip (.unsupported e)

/-! ## E2's walk + E5's selection -/

/-- E2: the requests a judged candidate adds — its request when new. -/
def newS (r : Req) (seen : List Req) : List Req := if r ∈ seen then [] else [r]

/-- E2's walk over `cs` under the answers `ans`: `seen` = the requests the command made (in
order), `walked` + `skips` = the candidates judged so far + their skips (in order); the walk's new
requests + outcome. A candidate whose request is new while `seen` holds `resolve_limit` requests
or more = the limit (the candidates walked); else its answer: a fault ends the walk, a skip moves
on, a pick ends it with the reservation `r`; no candidate left = none eligible (`q` queued, `k`
ranked). -/
inductive WalkS {α : Type} (c : Config) (st : State) (b : IndexFile) (now r q k : Nat)
    (ans : Req → Answer α) :
    List Cand → List Req → Nat → List (Cand × Skip) → List Req → Out α → Prop
  |
  done (seen : List Req) (walked : Nat) (skips : List (Cand × Skip)) :
    WalkS c st b now r q k ans [] seen walked skips [] ⟨skips, .none q k⟩
  |
  limit (cand : Cand) (cs : List Cand) (seen : List Req) (walked : Nat)
    (skips : List (Cand × Skip)) :
    cand.req ∉ seen →
      c.resolveLimit ≤ seen.length →
      WalkS c st b now r q k ans (cand :: cs) seen walked skips []
        ⟨skips, .limit c.resolveLimit walked⟩
  |
  fault (cand : Cand) (cs : List Cand) (seen : List Req) (walked : Nat) (skips : List (Cand × Skip))
    (e : String) :
    (cand.req ∈ seen ∨ seen.length < c.resolveLimit) →
      ans cand.req = .fault e →
      WalkS c st b now r q k ans (cand :: cs) seen walked skips (newS cand.req seen)
        ⟨skips, .fault cand.req e⟩
  |
  skip (cand : Cand) (cs : List Cand) (seen : List Req) (walked : Nat) (skips : List (Cand × Skip))
    (s : Skip) (asks : List Req) (o : Out α) :
    (cand.req ∈ seen ∨ seen.length < c.resolveLimit) →
      (∀ e, ans cand.req ≠ .fault e) →
      judgeS c st b now cand (ans cand.req) = .skip s →
      WalkS c st b now r q k ans cs (seen ++ newS cand.req seen) (walked + 1) (skips ++ [(cand, s)])
        asks o →
      WalkS c st b now r q k ans (cand :: cs) seen walked skips (newS cand.req seen ++ asks) o
  |
  pick (cand : Cand) (cs : List Cand) (seen : List Req) (walked : Nat) (skips : List (Cand × Skip))
    (key : String) (x : α) :
    (cand.req ∈ seen ∨ seen.length < c.resolveLimit) →
      (∀ e, ans cand.req ≠ .fault e) →
      judgeS c st b now cand (ans cand.req) = .pick key x →
      WalkS c st b now r q k ans (cand :: cs) seen walked skips (newS cand.req seen)
        ⟨skips, .pick cand key r x⟩

/-- E2 across a command's walks: a request's answer — the first of the command's earlier answers
`seed` naming it (A3's redo reuses its first walk's), else `ans`'s. -/
def answerS {α : Type} (seed : List (Req × Answer α)) (ans : Req → Answer α) (q : Req) :
    Answer α := match seed.find? fun p => decide (p.1 = q) with
  | some p => p.2
  | none => ans q

/-- E5: the live attempt over the settled state — its first open attempt (S4 (2): at most one). -/
def liveS (now : Nat) (st : State) : Option Attempt :=
  ((st.attempts.map (settledS now)).filter fun a => a.ended = none).head?

/-- E5 at `now` over the settled state, from the command's earlier answers `seed`, with the base
`b` + the answers `ans`: the new requests + the outcome. A live attempt, then B2, then E2's empty
check decide before any base read or request; else the walk over `candsS` from the seed's requests
under `answerS` (`q` = the queue's entries, `k` = the snapshot's). -/
inductive SelectS {α : Type} (c : Config) (st : State) (snap : Option Snapshot) (now : Nat)
    (seed : List (Req × Answer α)) (b : IndexFile) (ans : Req → Answer α) : List Req → Out α → Prop
  | live (a : Attempt) : liveS now st = some a → SelectS c st snap now seed b ans [] ⟨[], .live a⟩
  |
  budget (s : BudgetStop) :
    liveS now st = none →
      budgetS c (st.attempts.map (settledS now)) now = .error s →
      SelectS c st snap now seed b ans [] ⟨[], .budget s⟩
  |
  empty (r : Nat) :
    liveS now st = none →
      budgetS c (st.attempts.map (settledS now)) now = .ok r →
      st.queue = [] → st.ranking = none → SelectS c st snap now seed b ans [] ⟨[], .empty⟩
  |
  walk (r : Nat) (asks : List Req) (o : Out α) :
    liveS now st = none →
      budgetS c (st.attempts.map (settledS now)) now = .ok r →
      (st.queue ≠ [] ∨ st.ranking ≠ none) →
      WalkS c st b now r st.queue.length (snapCandsS st snap).length (answerS seed ans)
        (candsS st snap) (seed.map Prod.fst) 0 [] asks o →
      SelectS c st snap now seed b ans asks o

/-- E5: a selection that reads no base — decided, or a request whose every answer leads to one. -/
inductive BaseFree {α : Type} : Sel α → Prop
  | done (o : Out α) : BaseFree (.done o)
  | ask (r : Req) (k : Answer α → Sel α) : (∀ a, BaseFree (k a)) → BaseFree (.ask r k)

/-- E5's local outcomes, decided before the base read: a live attempt, B2's stop, E2's empty
check (no skip). -/
def LocalS {α : Type} (o : Out α) : Prop :=
  o.skips = [] ∧ ((∃ a, o.res = .live a) ∨ (∃ s, o.res = .budget s) ∨ o.res = .empty)

end

end FvdepAudit.Grow.Select.Spec

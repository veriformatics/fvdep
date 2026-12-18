import FvdepAudit.Grow.Budget.Spec

/-! A1–A9 + Q2, Q3, Q5, K3, S7 (contract `docs/contracts/U13-growth.md`), written apart from
`FvdepCore.Grow.Move`: the virtual reading (A1), the fence's outcomes (A4 + A8), each commit step's
checks in the contract's order + its state (`stepS`), the payloads' S4 forms (the plans build them)
+ B6's clock premise. Shared with the code: `fence` (its own claim, `fenceDecision`), the
structures (`FvdepCore.Grow.Move`). -/

namespace FvdepAudit.Grow.Move.Spec

noncomputable section

open Classical
open FvdepCore.Ids FvdepCore.Grow FvdepAudit.Doc.Spec FvdepAudit.Grow.Text.Spec
  FvdepAudit.Grow.State.Spec FvdepAudit.Grow.Budget.Spec

/-- A1: an expired open attempt's end — `superseded` at its lease, its reservation charged. -/
def superS (a : Attempt) : End :=
  { admission := none
    time := a.lease
    charged := a.reserved
    reason := none
    result := .superseded
    tip := none }

/-- A1: an attempt as every decision at `now` reads it: open past its lease = `superseded`. -/
def settledS (now : Nat) (a : Attempt) : Attempt :=
  if a.ended = none ∧ a.lease ≤ now then { a with ended := some (superS a) } else a

/-- A4: `a` = the first attempt numbered `n` (S4 (1): numbers are unique). -/
def FirstN (as : List Attempt) (n : Nat) (a : Attempt) : Prop :=
  ∃ pre post, as = pre ++ a :: post ∧ a.n = n ∧ ∀ b ∈ pre, b.n ≠ n

/-- A4 + A8: the fence's outcomes for attempt `n` at `now`: unknown; open + live (passes); open
past its lease; ended `superseded`; ended otherwise (`attach` passes, the rest refuse). -/
inductive FenceS (attach : Bool) (as : List Attempt) (n now : Nat) : Except FenceStop Attempt → Prop
  | unknown : (∀ a ∈ as, a.n ≠ n) → FenceS attach as n now (.error .unknown)
  |
  live {a : Attempt} :
    FirstN as n a → a.ended = none → now < a.lease → FenceS attach as n now (.ok a)
  |
  expired {a : Attempt} :
    FirstN as n a →
      a.ended = none → a.lease ≤ now → FenceS attach as n now (.error (.expired a.lease))
  |
  superseded {a : Attempt} {e : End} :
    FirstN as n a →
      a.ended = some e → e.result = .superseded → FenceS attach as n now (.error .superseded)
  |
  ended {a : Attempt} {e : End} :
    FirstN as n a →
      a.ended = some e →
      e.result ≠ .superseded → attach = false → FenceS attach as n now (.error (.ended e.result))
  |
  attached {a : Attempt} {e : End} :
    FirstN as n a →
      a.ended = some e → e.result ≠ .superseded → attach = true → FenceS attach as n now (.ok a)

/-- A3's premises: the key a profile id; a queue pick's entry present + naming the key's package +
variant (+ version when pinned); a snapshot pick's snapshot current. -/
def PickS (st : State) (p : Pick) : Prop :=
  PidText p.key ∧
    match p.src with
    | .queued q => ∃ e ∈ st.queue, e.id = q ∧ QueueMatchS e.target p.key
    | .ranked => st.ranking ≠ none

/-- A3: the attempt `start` opens at `now` with reservation `r` — number `next`, lease = start +
reservation · 60, its source's capture (`queued` or the current snapshot), no end, files or
stops. -/
def openedS (st : State) (now r : Nat) (p : Pick) (base : Commit) (ins : List Input) : Attempt :=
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

/-- Attempt `n`'s entry changed by `f`, the rest kept. -/
def atS (n : Nat) (f : Attempt → Attempt) (as : List Attempt) : List Attempt :=
  as.map fun b => if b.n = n then f b else b

/-- R3: `names` new to `old` + distinct among themselves. -/
def FreshS (old names : List String) : Prop := (∀ x ∈ names, x ∉ old) ∧ names.Nodup

/-- R1 + S4 (3): the end a closing writes at `time`, charging `charged`: its result with exactly
its fields (a tip + an admission record: `admitted`, `drafted`, `refused`; a reason: `refused`,
`declined`, `abandoned`). -/
def endS (c : Closing) (time charged : Nat) : End :=
  match c with
  | .admitted t r =>
    { admission := some r
      time := time
      charged := charged
      reason := none
      result := .admitted
      tip := some t }
  | .drafted t r =>
    { admission := some r
      time := time
      charged := charged
      reason := none
      result := .drafted
      tip := some t }
  | .refused t r why =>
    { admission := some r
      time := time
      charged := charged
      reason := some why
      result := .refused
      tip := some t }
  | .declined why =>
    { admission := none
      time := time
      charged := charged
      reason := some why
      result := .declined
      tip := none }
  | .abandoned why =>
    { admission := none
      time := time
      charged := charged
      reason := some why
      result := .abandoned
      tip := none }

/-- Q5: the closings that remove the queue entry their attempt captured: `admitted` + `declined`. -/
def DequeuesS : Closing → Prop
  | .admitted .. | .declined .. => True
  | _ => False

/-- Q5: the queue an end leaves — without the entry an attempt from the queue captured, when it
ends `admitted` or `declined`. -/
def afterEndS (c : Closing) (a : Attempt) (q : List QEntry) : List QEntry :=
  match a.queued with
  | some id => if DequeuesS c then q.filter fun e => e.id ≠ id else q
  | none => q

/-- B4: an end at `now` charges ⌈(now − started) / 60⌉ minutes. -/
def chargeS (a : Attempt) (now : Nat) : Nat := (now - a.started + 59) / 60

/-- A2's commit step at `now`, written apart: each command's checks in the contract's order (the
first that fails = its refusal), then its state change — Q2 (already queued: no write; the queue
ids), Q3, K3, A3 (the attempt numbers, no live open attempt, B2 at the commit's clock, the pick's
premises; every expired open attempt recorded `superseded`), A7 (A4, 16 inputs, a new name), A5's
stop (A4, S7's 64 stops), A5 + A6's end (A4, S7's 64 files, new names; B4's charge; Q5), A8 (A4's
`attach` exception, 64 files, new names). -/
def stepS (c : Config) (st : State) (now : Nat) : Move → Except Refusal State
  | .enqueue t =>
    if ∃ e ∈ st.queue, e.target = t then .error .queued
    else
      if 2147483648 ≤ st.qnext then .error .queueIds
      else
        .ok
          { st with
            queue := st.queue ++ [{ added := now, id := st.qnext, target := t }]
            qnext := st.qnext + 1 }
  | .dequeue t =>
    if ∃ e ∈ st.queue, e.target = t then
      .ok { st with queue := st.queue.filter fun e => e.target ≠ t }
    else .error .notQueued
  | .rank d => .ok { st with ranking := some d }
  | .start p base ins =>
    if 2147483648 ≤ st.next then .error .attemptIds
    else
      match (st.attempts.filter fun a => a.ended = none ∧ now < a.lease).head? with
      | some a => .error (.live a)
      | none =>
        match budgetS c st.attempts now with
        | .error s => .error (.budget s)
        | .ok r =>
          if PickS st p then
            .ok
              { st with
                attempts := st.attempts.map (settledS now) ++ [openedS st now r p base ins]
                next := st.next + 1 }
          else .error .pick
  | .input n i =>
    match fence false st.attempts n now with
    | .error s => .error (.fenced n s)
    | .ok a =>
      if 16 ≤ a.inputs.length then .error (.inputs n)
      else
        if inputNameS i ∈ a.inputs.map inputNameS then .error (.names n)
        else
          .ok
            { st with
              attempts := atS n (fun b => { b with inputs := b.inputs ++ [i] }) st.attempts }
  | .stop n k d tip =>
    match fence false st.attempts n now with
    | .error s => .error (.fenced n s)
    | .ok a =>
      if 64 ≤ a.stops.length then .error (.stops n)
      else
        .ok
          { st with
            attempts :=
              atS n
                (fun b =>
                  { b with
                    stops := b.stops ++ [{ time := now, detail := d, kind := k, tip := tip }] })
                st.attempts }
  | .close n cl fs =>
    match fence false st.attempts n now with
    | .error s => .error (.fenced n s)
    | .ok a =>
      if 64 < a.files.length + fs.length then .error (.files n)
      else
        if ¬FreshS (a.files.map (·.name)) (fs.map (·.name)) then .error (.names n)
        else
          .ok
            { st with
              attempts :=
                atS n
                  (fun b =>
                    { b with
                      ended := some (endS cl now (chargeS b now))
                      files := b.files ++ fs })
                  st.attempts
              queue := afterEndS cl a st.queue }
  | .attach n fs =>
    match fence true st.attempts n now with
    | .error s => .error (.fenced n s)
    | .ok a =>
      if 64 < a.files.length + fs.length then .error (.files n)
      else
        if ¬FreshS (a.files.map (·.name)) (fs.map (·.name)) then .error (.names n)
        else
          .ok { st with attempts := atS n (fun b => { b with files := b.files ++ fs }) st.attempts }

/-- A5 + A6: a closing's payload in S4's forms — its admission record + its reason. -/
def ClosingForms : Closing → Prop
  | .admitted _ r | .drafted _ r => RecNodeWF r
  | .refused _ r why => RecNodeWF r ∧ TextFits 1024 why
  | .declined why | .abandoned why => TextFits 1024 why

/-- The payload of a move in S4's forms (the plans build each: Q1's target, a snapshot digest, the
staged inputs, a stop's detail (the line, cut), an end's fields, the retained files). -/
def MoveForms : Move → Prop
  | .enqueue t => TargetText t
  | .dequeue _ => True
  | .rank d => DigestText d
  | .start _ _ ins => (∀ i ∈ ins, InputNodeWF i) ∧ ins.length ≤ 16 ∧ (ins.map inputNameS).Nodup
  | .input _ i => InputNodeWF i
  | .stop _ _ d _ => TextFits 1024 d
  | .close _ cl fs => ClosingForms cl ∧ ∀ f ∈ fs, RecNodeWF f
  | .attach _ fs => ∀ f ∈ fs, RecNodeWF f

/-- B6's premise at a commit: the clock reads no earlier than any attempt's start + within S4's
`<t>` (through 9999-12-31T23:59:59Z). -/
def ClockS (st : State) (now : Nat) : Prop :=
  (∀ a ∈ st.attempts, a.started ≤ now) ∧ now ≤ 253402300799

/-- S4 (2): the open attempts. -/
def openCount (as : List Attempt) : Nat := (as.filter fun a => a.ended = none).length

end

end FvdepAudit.Grow.Move.Spec

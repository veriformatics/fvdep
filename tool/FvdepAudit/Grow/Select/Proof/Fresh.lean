import FvdepAudit.Grow.Select.Proof.Walk

/-! E2: a selection never asks one request twice (`Fresh`: each `ask` names a request outside those
already asked) — so one command's answers form a function of its requests (`next`'s order claim
builds that function from a run's answers) + a trace depends on the answers to its own requests
alone (`trace_congr`). -/

namespace FvdepAudit.Grow.Select.Proof

open FvdepCore.Grow FvdepCore.Index

/-- A selection whose every request lies outside `seen` + the requests asked before it. -/
inductive Fresh {α : Type} : List Req → Sel α → Prop
  | done (seen : List Req) (o : Out α) : Fresh seen (.done o)
  | base (seen : List Req) (k : IndexFile → Sel α) : (∀ b, Fresh seen (k b)) → Fresh seen (.base k)
  |
  ask (seen : List Req) (r : Req) (k : Answer α → Sel α) :
    r ∉ seen → (∀ a, Fresh (r :: seen) (k a)) → Fresh seen (.ask r k)

theorem visit_fresh {α : Type} {c : Config} {st : State} {b : IndexFile} {now r : Nat} {cand : Cand}
    {skips : List (Cand × Skip)} {next : Skip → Sel α} {seen : List Req} (a : Answer α)
    (h : ∀ s, Fresh seen (next s)) : Fresh seen (visit c st b now r cand skips next a) := by
  unfold visit
  split
  · exact Fresh.done _ _
  · split
    · exact h _
    · exact Fresh.done _ _

/-- E2: the walk asks only requests its memo lacks, each recorded before the walk goes on. -/
theorem walk_fresh {α : Type} (c : Config) (st : State) (b : IndexFile) (now r q n : Nat) :
    ∀ (cs : List Cand) (memo : List (Req × Answer α)) (walked : Nat) (skips : List (Cand × Skip))
      (seen : List Req),
      (∀ x ∈ seen, (memo.lookup x).isSome) → Fresh seen (walk c st b now r q n cs memo walked skips)
  | [], _, _, _, _, _ => Fresh.done _ _
  | cand :: cs, memo, walked, skips, seen, h => by
    simp only [walk]
    rcases hlk : memo.lookup cand.req with _ | a
    · by_cases hlim : c.resolveLimit ≤ memo.length
      · simp only [hlim, ↓reduceIte]
        exact Fresh.done _ _
      · simp only [hlim, ↓reduceIte]
        refine Fresh.ask _ _ _ (fun hm => ?_) fun a => visit_fresh a fun _ => ?_
        · have hs := h _ hm
          rw [hlk] at hs
          cases hs
        · refine walk_fresh c st b now r q n cs _ _ _ _ fun x hx => ?_
          by_cases hx' : x = cand.req
          · rw [hx']
            simp
          · have hb : (x == cand.req) = false := by simp [hx']
            rcases List.mem_cons.mp hx with hx | hx
            · exact absurd hx hx'
            · simp only [List.lookup, hb]
              exact h x hx
    · exact visit_fresh a fun _ => walk_fresh c st b now r q n cs memo _ _ seen h

/-- E2: the selection asks each request once at most. -/
theorem select_fresh {α : Type} (c : Config) (st : State) (snap : Option Snapshot) (now : Nat)
    (memo : List (Req × Answer α)) : Fresh [] (select c st snap now memo) := by
  unfold select
  split
  · exact Fresh.done _ _
  · split
    · exact Fresh.done _ _
    · split
      · exact Fresh.done _ _
      · exact
          Fresh.base _ _ fun b => walk_fresh c st b now _ _ _ _ memo 0 [] [] fun _ hx => nomatch hx

/-- A fresh selection's trace never asks a request of `seen`. -/
theorem fresh_asks {α : Type} {b : IndexFile} {ans : Req → Answer α} :
    ∀ {seen : List Req} {s : Sel α}, Fresh seen s → ∀ x ∈ (s.trace b ans).1, x ∉ seen := by
  intro seen s h
  induction h with
  | done => exact fun _ hx => nomatch hx
  | base _ _ _ ih => exact ih b
  | ask seen r k hr _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hr
    · exact fun hs => ih (ans r) x hx (List.mem_cons_of_mem _ hs)

/-- A fresh selection's trace depends on the answers off `seen` alone. -/
theorem trace_congr {α : Type} {b : IndexFile} :
    ∀ {seen : List Req} {s : Sel α},
      Fresh seen s →
        ∀ {ans ans' : Req → Answer α},
          (∀ x, x ∉ seen → ans x = ans' x) → s.trace b ans = s.trace b ans' := by
  intro seen s h
  induction h with
  | done => exact fun _ => rfl
  | base _ _ _ ih => exact fun hag => ih b hag
  | ask seen r k hr _ ih =>
    intro ans ans' hag
    have he : ans r = ans' r := hag r hr
    have ht : Sel.trace b ans (k (ans' r)) = Sel.trace b ans' (k (ans' r)) :=
      ih (ans' r) fun x hx => hag x fun hs => hx (List.mem_cons_of_mem _ hs)
    simp only [Sel.trace, he, ht]

end FvdepAudit.Grow.Select.Proof

import FvdepAudit.Grow.Download.Proof.Allowed
import FvdepAudit.Grow.Finish.Proof.Bridge

/-! Every effect of `fvdep-grow finish <n> …` + `attach <n>` (contract
`docs/contracts/U13-growth.md` A2, A6, A8, F1, F3, R3, N2): one `FinishAllowed` names — the root,
the state's + the settings' reads, the clock, attempt `n`'s four listings, the reads of its
`drop/` files, the commit step's lock, read, `statvfs`, replace + sweep, a removal of one of
attempt `n`'s unnamed files, its `record/files/` + a copy there —, every text write = escaped
lines (`finishAllowed`, `finishLines`). -/

namespace FvdepAudit.Grow.Finish.Proof

open FvdepCore FvdepCore.Grow
open FvdepCore.Grow.Overview (Dirs)
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Finish.Spec FvdepAudit.Grow.Download.Spec
  FvdepAudit.Grow.Run.Proof

/-- An event fit for a `finish` | `attach` run: its effect allowed, a text write = escaped
lines. -/
def FinishEv (n : Nat) (e : FvdepCore.Eff) : Prop := FinishAllowed n e ∧ LinesE e

theorem finishEv_quiet {n : Nat} {e : FvdepCore.Eff} (ha : FinishAllowed n e) (ho : ∀ s, e ≠ .out s)
    (he : ∀ s, e ≠ .err s) : FinishEv n e := by
  refine ⟨ha, fun s hs => ?_⟩
  rcases hs with hs | hs
  · exact absurd hs (ho s)
  · exact absurd hs (he s)

theorem finishEv_grow {n : Nat} {e : Grow.Eff} (ha : FinishAllowed n (.grow e)) :
    FinishEv n (.grow e) := finishEv_quiet ha (fun _ h => by cases h) fun _ h => by cases h

theorem finishEv_file {n : Nat} {d m : String} {c : Nat} (ha : FinishAllowed n (.file d m c)) :
    FinishEv n (.file d m c) := finishEv_quiet ha (fun _ h => by cases h) fun _ h => by cases h

theorem finishEv_out (n : Nat) (ms : List String) : FinishEv n (.out (Index.Command.lines ms)) := by
  refine ⟨by simp [FinishAllowed], fun s hs => ⟨ms, ?_⟩⟩
  rcases hs with hs | hs
  · cases hs
    rfl
  · cases hs

theorem finishEv_err (n : Nat) (ms : List String) : FinishEv n (.err (Index.Command.lines ms)) := by
  refine ⟨by simp [FinishAllowed], fun s hs => ⟨ms, ?_⟩⟩
  rcases hs with hs | hs
  · cases hs
  · cases hs
    rfl

/-! ## The allowed effects, one per kind -/

theorem allows_list (n : Nat) (root : String) (sub : List String)
    (hs : sub = ["inputs"] ∨ sub = ["record"] ∨ sub = ["record", "files"] ∨ sub = ["drop"]) :
    FinishAllowed n (.grow (.list root (["attempts", toString n] ++ sub) Overview.dirCap)) := by
  unfold FinishAllowed
  rcases hs with rfl | rfl | rfl | rfl
  all_goals
    repeat
      (first
        | exact Or.inl ⟨root, rfl⟩
        | refine Or.inr ?_)

theorem allows_read (n : Nat) (root x : String) :
    FinishAllowed n (.file (Overview.pathOf root (Drop.dropRel n)) x Drop.fileCap) := by
  unfold FinishAllowed
  repeat
    (first
      | exact Or.inl ⟨root, x, rfl⟩
      | refine Or.inr ?_)

theorem allows_lock (n : Nat) (root : String) :
    FinishAllowed n (.grow (.lock (lockPath root))) := by
  unfold FinishAllowed
  repeat
    (first
      | exact Or.inl ⟨root, rfl⟩
      | refine Or.inr ?_)

theorem allows_unlock (n : Nat) (root : String) :
    FinishAllowed n (.grow (.unlock (lockPath root))) := by
  unfold FinishAllowed
  repeat
    (first
      | exact Or.inl ⟨root, rfl⟩
      | refine Or.inr ?_)

theorem allows_remove (n : Nat) (root : String) (rel : List String) (h : StrayPathS n rel) :
    FinishAllowed n (.grow (.remove root rel)) := by
  unfold FinishAllowed
  repeat
    (first
      | exact Or.inl ⟨root, rel, rfl, h⟩
      | refine Or.inr ?_)

theorem allows_mkdir (n : Nat) (root : String) :
    FinishAllowed n (.grow (.mkdir root ["attempts", toString n, "record", "files"])) := by
  unfold FinishAllowed
  repeat
    (first
      | exact Or.inl ⟨root, rfl⟩
      | refine Or.inr ?_)

theorem allows_put (n : Nat) (root x : String) (b : ByteArray) :
    FinishAllowed n (.grow (.put root ["attempts", toString n, "record", "files"] x b)) := by
  unfold FinishAllowed
  repeat
    (first
      | exact Or.inl ⟨root, x, b, rfl⟩
      | refine Or.inr ?_)

/-! ## The commit (A2, A6, A8, F3, R3) -/

/-- R3: each copy = `record/files/` ensured or one file put there. -/
theorem copies_paths {n : Nat} {new : List Drop.Item} {op : Op} (h : op ∈ Drop.copies n new) :
    op = .mkdir ["attempts", toString n, "record", "files"] ∨
      ∃ x b, op = .put ["attempts", toString n, "record", "files"] x b := by
  unfold Drop.copies at h
  split at h
  · cases h
  · rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl rfl
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      exact Or.inr ⟨i.name, i.bytes, rfl⟩

/-- A6 + A8: a write `decide` returns = the next state's attempt `n`'s removals + the new
copies; no ref. -/
theorem decide_write {cfg : Config} {m : Finish.Mode} {n : Nat} {items : List Drop.Item} {d : Dirs}
    {st : State} {now : Nat} {next : State} {ops : List Op} {refs : List RefOp} {out : List String}
    (hd : Finish.decide cfg m n items d st now = .write next ops refs out) :
    ∃ (a : Attempt) (new : List Drop.Item),
      a.n = n ∧ ops = Download.removals a d ++ Drop.copies n new ∧ refs = [] := by
  simp only [Finish.decide] at hd
  split at hd
  · cases hd
  · split at hd
    · cases hd
    · rename_i new _
      split at hd
      · cases hd
      · cases hd
      · cases hd
      · split at hd
        · cases hd
        · split at hd
          · rename_i a ha
            cases hd
            exact ⟨a, new, by simpa using List.find?_some ha, rfl, rfl⟩
          · cases hd

theorem ops_allowed (n : Nat) (root : String) (a : Attempt) (ha : a.n = n) (d : Dirs)
    (new : List Drop.Item) :
    ∀ op ∈ Download.removals a d ++ Drop.copies n new, FinishEv n (.grow (opEff root op)) := by
  intro op hop
  rcases List.mem_append.mp hop with hr | hc
  · obtain ⟨rel, rfl, hs⟩ := FvdepAudit.Grow.Download.Proof.removals_paths hr
    rw [ha] at hs
    exact finishEv_grow (allows_remove n root rel hs)
  · rcases copies_paths hc with rfl | ⟨x, b, rfl⟩
    · exact finishEv_grow (allows_mkdir n root)
    · exact finishEv_grow (allows_put n root x b)

/-! ## The plan -/

theorem only_admitted (sha : ByteArray → String) (root : String) (cfg : Config) (m : Finish.Mode)
    (n : Nat) : Only (FinishEv n) (Finish.admitted sha root cfg m n) := by
  unfold Finish.admitted
  refine
    FvdepAudit.Grow.Overview.Proof.only_dirsOf root n _
      ⟨finishEv_grow (allows_list n root ["inputs"] (Or.inl rfl)),
        finishEv_grow (allows_list n root ["record"] (Or.inr (Or.inl rfl))),
        finishEv_grow (allows_list n root ["record", "files"] (Or.inr (Or.inr (Or.inl rfl))))⟩
      fun d => ?_
  refine
    FvdepAudit.Grow.Drop.Proof.only_intake sha root n _
      (finishEv_grow (allows_list n root ["drop"] (Or.inr (Or.inr (Or.inr rfl)))))
      (fun x => finishEv_file (allows_read n root x)) fun items => ?_
  refine
    only_commitOn root _ _ _ _ (finishEv_grow (allows_lock n root))
      (finishEv_grow (allows_unlock n root)) (finishEv_file (by simp [FinishAllowed]))
      (finishEv_grow (by simp [FinishAllowed])) (finishEv_grow (by simp [FinishAllowed]))
      (fun _ => finishEv_grow (by simp [FinishAllowed])) (finishEv_grow (by simp [FinishAllowed]))
      (.pure _) ?_ ?_
  · intro st now next ops refs out hd
    obtain ⟨a, new, ha, rfl, _⟩ := decide_write hd
    exact ops_allowed n root a ha d new
  · intro st now next ops refs out hd name oid hm
    obtain ⟨_, _, _, _, rfl⟩ := decide_write hd
    cases hm

theorem only_fromState (sha : ByteArray → String) (root : String) (m : Finish.Mode) (n : Nat)
    (st : State) : Only (FinishEv n) (Finish.fromState sha root m n st) := by
  unfold Finish.fromState
  refine
    only_withConfig root _ _ (finishEv_file (by simp [FinishAllowed])) (fun _ => .pure _) fun cfg =>
      ?_
  refine only_ask _ _ _ _ (finishEv_grow (by simp [FinishAllowed])) (.pure _) fun now => ?_
  split
  · exact .pure _
  · split
    · exact .pure _
    · exact only_admitted sha root cfg m n

theorem only_run (sha : ByteArray → String) (root : String) (m : Finish.Mode) (n : Nat) :
    Only (FinishEv n) (Finish.run sha root m n) := by
  unfold Finish.run
  refine .step _ _ (finishEv_file (by simp [FinishAllowed])) fun r _ => ?_
  split
  · split
    · exact .pure _
    · exact only_fromState sha root m n _
    · exact only_fromState sha root m n _
  · exact .pure _

/-- Every effect of `finish <n> …` | `attach <n>` = one `FinishAllowed` names, every text write
= escaped lines. -/
theorem only_plan (sha : ByteArray → String) (m : Finish.Mode) (n : Nat) :
    Only (FinishEv n) (Finish.plan sha m n) := by
  unfold Finish.plan
  refine
    only_bind
      (only_rooted true (finishEv_grow (by simp [FinishAllowed]))
        (fun _ => finishEv_grow (by simp [FinishAllowed])) fun _ =>
        finishEv_grow (by simp [FinishAllowed]))
      fun r => ?_
  split
  · exact only_bind (only_run sha _ m n) (only_emit (finishEv_out n) (finishEv_err n))
  · exact only_emit (finishEv_out n) (finishEv_err n) _
  · exact only_emit (finishEv_out n) (finishEv_err n) _

/-- A6 + A8 + N2 (`finishAllowed`): every effect of every run of `finish <n> …` | `attach <n>`,
completed or interrupted, = one `FinishAllowed` names. -/
theorem finish_allowed (sha : ByteArray → String) (m : Finish.Mode) (n : Nat) (evs : Evs)
    (r : Option UInt32) : Plan.Runs (Finish.plan sha m n) evs r → ∀ x ∈ evs, FinishAllowed n x.1 :=
  fun hr x hx => (only_runs (only_plan sha m n) hr x hx).1

/-- Interface §1's line rule for `finish` + `attach` (`finishLines`): every text write = lines,
each ending in LF, with no Unicode `Cc` character inside a line. -/
theorem finish_lines (sha : ByteArray → String) (m : Finish.Mode) (n : Nat) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (Finish.plan sha m n) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  obtain ⟨ms, rfl⟩ := (only_runs (only_plan sha m n) hr x hx).2 s hs
  refine ⟨ms.map FvdepCore.Doc.escapeControls, ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · intro l hl' c hc
    obtain ⟨m', _, rfl⟩ := List.mem_map.mp hl'
    exact
      FvdepAudit.Index.Command.Proof.isControl_false.mp
        (FvdepAudit.Index.Command.Proof.escapeControls_clean m' c hc)

end FvdepAudit.Grow.Finish.Proof

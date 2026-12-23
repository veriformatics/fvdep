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
abbrev FinishEv (n : Nat) : FvdepCore.Eff → Prop := EvOf (FinishAllowed n)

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
    FinishAllowed n (.file (pathOf root (Drop.dropRel n)) x Drop.fileCap) := by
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
    exact evOf_grow (allows_remove n root rel hs)
  · rcases copies_paths hc with rfl | ⟨x, b, rfl⟩
    · exact evOf_grow (allows_mkdir n root)
    · exact evOf_grow (allows_put n root x b)

/-! ## The plan -/

theorem only_admitted (sha : ByteArray → String) (root : String) (cfg : Config) (m : Finish.Mode)
    (n : Nat) : Only (FinishEv n) (Finish.admitted sha root cfg m n) := by
  unfold Finish.admitted
  refine
    FvdepAudit.Grow.Overview.Proof.only_dirsOf root n _
      ⟨evOf_grow (allows_list n root ["inputs"] (Or.inl rfl)),
        evOf_grow (allows_list n root ["record"] (Or.inr (Or.inl rfl))),
        evOf_grow (allows_list n root ["record", "files"] (Or.inr (Or.inr (Or.inl rfl))))⟩
      fun d => ?_
  refine
    FvdepAudit.Grow.Drop.Proof.only_intake sha root n _
      (evOf_grow (allows_list n root ["drop"] (Or.inr (Or.inr (Or.inr rfl)))))
      (fun x => evOf_file (allows_read n root x)) fun items => ?_
  refine
    only_commitOn root _ _ _ _ (evOf_grow (allows_lock n root)) (evOf_grow (allows_unlock n root))
      (evOf_file (by simp [FinishAllowed])) (evOf_grow (by simp [FinishAllowed]))
      (fun _ => evOf_grow (by simp [FinishAllowed])) (fun _ => evOf_grow (by simp [FinishAllowed]))
      (fun _ => evOf_grow (by simp [FinishAllowed])) (.pure _) ?_ ?_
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
    only_withConfig root _ _ (evOf_file (by simp [FinishAllowed])) (fun _ => .pure _) fun cfg => ?_
  refine
    only_clockThen st _ _ (evOf_grow (by simp [FinishAllowed])) (fun _ => .pure _) fun now => ?_
  split
  · exact .pure _
  · exact only_admitted sha root cfg m n

theorem only_run (sha : ByteArray → String) (root : String) (m : Finish.Mode) (n : Nat) :
    Only (FinishEv n) (Finish.run sha root m n) := by
  unfold Finish.run
  exact
    only_withState root _ _ (evOf_file (by simp [FinishAllowed])) (fun _ => .pure _) fun _ st =>
      only_fromState sha root m n st

/-- Every effect of `finish <n> …` | `attach <n>` = one `FinishAllowed` names, every text write
= escaped lines. -/
theorem only_plan (sha : ByteArray → String) (m : Finish.Mode) (n : Nat) :
    Only (FinishEv n) (Finish.plan sha m n) := by
  unfold Finish.plan
  exact
    only_overRoot true _ _ (evOf_grow (by simp [FinishAllowed]))
      (fun _ => evOf_grow (by simp [FinishAllowed]))
      (fun _ _ => evOf_grow (by simp [FinishAllowed])) (evOf_out fun _ => by simp [FinishAllowed])
      (evOf_err fun _ => by simp [FinishAllowed]) (fun _ => .pure _) fun root =>
      only_run sha root m n

/-- A6 + A8 + N2 (`finishAllowed`): every effect of every run of `finish <n> …` | `attach <n>`,
completed or interrupted, = one `FinishAllowed` names. -/
theorem finish_allowed (sha : ByteArray → String) (m : Finish.Mode) (n : Nat) (evs : Evs)
    (r : Option UInt32) : Plan.Runs (Finish.plan sha m n) evs r → ∀ x ∈ evs, FinishAllowed n x.1 :=
  only_allowed (only_plan sha m n)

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
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) :=
  fun hr => only_lines (only_plan sha m n) hr

end FvdepAudit.Grow.Finish.Proof

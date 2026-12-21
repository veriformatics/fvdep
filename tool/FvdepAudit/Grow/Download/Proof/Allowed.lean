import FvdepAudit.Grow.Download.Proof.Bridge
import FvdepAudit.Grow.Overview.Proof
import FvdepAudit.Grow.Rank.Proof

/-! Every effect of `fvdep-grow input <n> <url>` (contract `docs/contracts/U13-growth.md` A2, A7,
F1, F3, I4, I7, N2): one `InputAllowed` names — the root, the state's + the settings' reads, the
clock, attempt `n`'s three listings, F1's `statvfs`, the staging + its removal, the one request
to `url` (64 MiB, 300 s) + its answer's read, the commit step's lock, read, replace + sweep, a
removal of one of attempt `n`'s unnamed files, its `inputs/` + the input —, every text write =
escaped lines (`inputAllowed`, `inputLines`); the request's literals (`inputRequest`). -/

namespace FvdepAudit.Grow.Download.Proof

open FvdepCore FvdepCore.Grow
open FvdepCore.Grow.Overview (Dirs)
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Rank.Spec FvdepAudit.Grow.Download.Spec
  FvdepAudit.Grow.Run.Proof

/-- An event fit for an `input` run: its effect allowed, a text write = escaped lines. -/
def InputEv (n : Nat) (url : String) (e : FvdepCore.Eff) : Prop := InputAllowed n url e ∧ LinesE e

theorem inputEv_quiet {n : Nat} {url : String} {e : FvdepCore.Eff} (ha : InputAllowed n url e)
    (ho : ∀ s, e ≠ .out s) (he : ∀ s, e ≠ .err s) : InputEv n url e := by
  refine ⟨ha, fun s hs => ?_⟩
  rcases hs with hs | hs
  · exact absurd hs (ho s)
  · exact absurd hs (he s)

theorem inputEv_grow {n : Nat} {url : String} {e : Grow.Eff} (ha : InputAllowed n url (.grow e)) :
    InputEv n url (.grow e) := inputEv_quiet ha (fun _ h => by cases h) fun _ h => by cases h

theorem inputEv_file {n : Nat} {url : String} {d m : String} {c : Nat}
    (ha : InputAllowed n url (.file d m c)) : InputEv n url (.file d m c) :=
  inputEv_quiet ha (fun _ h => by cases h) fun _ h => by cases h

theorem inputEv_out (n : Nat) (url : String) (ms : List String) :
    InputEv n url (.out (Index.Command.lines ms)) := by
  refine ⟨by simp [InputAllowed], fun s hs => ⟨ms, ?_⟩⟩
  rcases hs with hs | hs
  · cases hs
    rfl
  · cases hs

theorem inputEv_err (n : Nat) (url : String) (ms : List String) :
    InputEv n url (.err (Index.Command.lines ms)) := by
  refine ⟨by simp [InputAllowed], fun s hs => ⟨ms, ?_⟩⟩
  rcases hs with hs | hs
  · cases hs
  · cases hs
    rfl

/-! ## The allowed effects, one per kind -/

theorem allows_list (n : Nat) (url root : String) (sub : List String)
    (hs : sub = ["inputs"] ∨ sub = ["record"] ∨ sub = ["record", "files"]) :
    InputAllowed n url (.grow (.list root (["attempts", toString n] ++ sub) Overview.dirCap)) := by
  unfold InputAllowed
  rcases hs with rfl | rfl | rfl
  · repeat
      (first
        | exact Or.inl ⟨root, rfl⟩
        | refine Or.inr ?_)
  · repeat
      (first
        | exact Or.inl ⟨root, rfl⟩
        | refine Or.inr ?_)
  · repeat
      (first
        | exact Or.inl ⟨root, rfl⟩
        | refine Or.inr ?_)

theorem allows_unstage (n : Nat) (url root u : String) (hP : PlainS u) :
    InputAllowed n url (.grow (.unstage (root ++ "/stage/" ++ u))) := by
  unfold InputAllowed
  repeat
    (first
      | exact Or.inl ⟨root, u, rfl, hP⟩
      | refine Or.inr ?_)

theorem allows_http (n : Nat) (url root u : String) (hP : PlainS u) :
    InputAllowed n url
      (.grow (.http url Download.inputCap Download.inputSecs (root ++ "/stage/" ++ u))) := by
  unfold InputAllowed
  repeat
    (first
      | exact Or.inl ⟨root, u, rfl, hP⟩
      | refine Or.inr ?_)

theorem allows_answer (n : Nat) (url root u : String) (hP : PlainS u) :
    InputAllowed n url (.file (root ++ "/stage/" ++ u) Rank.answerName Download.inputCap) := by
  unfold InputAllowed
  repeat
    (first
      | exact Or.inl ⟨root, u, rfl, hP⟩
      | refine Or.inr ?_)

theorem allows_lock (n : Nat) (url root : String) :
    InputAllowed n url (.grow (.lock (lockPath root))) := by
  unfold InputAllowed
  repeat
    (first
      | exact Or.inl ⟨root, rfl⟩
      | refine Or.inr ?_)

theorem allows_unlock (n : Nat) (url root : String) :
    InputAllowed n url (.grow (.unlock (lockPath root))) := by
  unfold InputAllowed
  repeat
    (first
      | exact Or.inl ⟨root, rfl⟩
      | refine Or.inr ?_)

theorem allows_remove (n : Nat) (url root : String) (rel : List String) (h : StrayPathS n rel) :
    InputAllowed n url (.grow (.remove root rel)) := by
  unfold InputAllowed
  repeat
    (first
      | exact Or.inl ⟨root, rel, rfl, h⟩
      | refine Or.inr ?_)

theorem allows_mkdir (n : Nat) (url root : String) :
    InputAllowed n url (.grow (.mkdir root ["attempts", toString n, "inputs"])) := by
  unfold InputAllowed
  repeat
    (first
      | exact Or.inl ⟨root, rfl⟩
      | refine Or.inr ?_)

theorem allows_put (n : Nat) (url root x : String) (b : ByteArray) :
    InputAllowed n url (.grow (.put root ["attempts", toString n, "inputs"] x b)) := by
  unfold InputAllowed
  repeat
    (first
      | exact Or.inl ⟨root, x, b, rfl⟩
      | refine Or.inr ?_)

/-! ## The commit (A2, A7, F3) -/

/-- F3: each removal names one entry of the attempt's `inputs/`, `record/` or `record/files/`. -/
theorem removals_paths {a : Attempt} {d : Dirs} {op : Op} (h : op ∈ Download.removals a d) :
    ∃ rel, op = .remove rel ∧ StrayPathS a.n rel := by
  unfold Download.removals at h
  obtain ⟨o, ho, hop⟩ := List.mem_filterMap.mp h
  unfold Overview.attemptStrays at ho
  simp only [List.mem_append, List.mem_map, or_assoc] at ho
  rcases ho with ⟨e, _, rfl⟩ | ⟨e, _, rfl⟩ | ⟨e, _, rfl⟩
  · cases hs : String.fromUTF8? ⟨e.name.toArray⟩ with
    | none => simp [hs] at hop
    | some s =>
      simp [hs] at hop
      subst hop
      exact ⟨_, rfl, ["inputs"], s, rfl, Or.inl rfl⟩
  · cases hs : String.fromUTF8? ⟨e.name.toArray⟩ with
    | none => simp [hs] at hop
    | some s =>
      simp [hs] at hop
      subst hop
      exact ⟨_, rfl, ["record"], s, rfl, Or.inr (Or.inl rfl)⟩
  · cases hs : String.fromUTF8? ⟨e.name.toArray⟩ with
    | none => simp [hs] at hop
    | some s =>
      simp [hs] at hop
      subst hop
      exact ⟨_, rfl, ["record", "files"], s, rfl, Or.inr (Or.inr rfl)⟩

/-- A7: a write `decide` returns = the next state's attempt `n`'s removals, `inputs/` + the
input; no ref. -/
theorem decide_write {cfg : Config} {n : Nat} {url : String} {b : ByteArray} {h : String} {d : Dirs}
    {st : State} {now : Nat} {next : State} {ops : List Op} {refs : List RefOp} {out : List String}
    (hd : Download.decide cfg n url b h d st now = .write next ops refs out) :
    ∃ (a : Attempt) (x : String),
      a.n = n ∧
        ops =
          Download.removals a d ++
            [.mkdir ["attempts", toString n, "inputs"],
              .put ["attempts", toString n, "inputs"] x b] ∧
        refs = [] := by
  simp only [Download.decide] at hd
  split at hd
  · cases hd
  · cases hd
  · cases hd
  · cases hd
  · split at hd
    · rename_i a ha
      cases hd
      exact ⟨a, _, by simpa using List.find?_some ha, rfl, rfl⟩
    · cases hd

theorem ops_allowed (n : Nat) (url root : String) (a : Attempt) (ha : a.n = n) (d : Dirs)
    (x : String) (b : ByteArray) :
    ∀
      op ∈
        Download.removals a d ++
          [.mkdir ["attempts", toString n, "inputs"], .put ["attempts", toString n, "inputs"] x b],
      InputEv n url (.grow (opEff root op)) := by
  intro op hop
  rcases List.mem_append.mp hop with hr | hm
  · obtain ⟨rel, rfl, hs⟩ := removals_paths hr
    rw [ha] at hs
    exact inputEv_grow (allows_remove n url root rel hs)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact inputEv_grow (allows_mkdir n url root)
    · exact inputEv_grow (allows_put n url root x b)

/-! ## The plan -/

theorem only_fetched (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat)
    (url : String) (d : Dirs) (u : String) (hP : PlainS u) (r : Except String ByteArray) :
    Only (InputEv n url) (Download.fetched sha root cfg n url d (root ++ "/stage/" ++ u) r) := by
  unfold Download.fetched Start.unstageThen
  refine .step _ _ (inputEv_grow (allows_unstage n url root u hP)) fun _ _ => ?_
  split
  · exact .pure _
  · refine
      only_commitOn root _ _ _ _ (inputEv_grow (allows_lock n url root))
        (inputEv_grow (allows_unlock n url root)) (inputEv_file (by simp [InputAllowed]))
        (inputEv_grow (by simp [InputAllowed])) (inputEv_grow (by simp [InputAllowed]))
        (fun _ => inputEv_grow (by simp [InputAllowed])) (inputEv_grow (by simp [InputAllowed]))
        (.pure _) ?_ ?_
    · intro st now next ops refs out hd
      obtain ⟨a, x, ha, rfl, _⟩ := decide_write hd
      exact ops_allowed n url root a ha d x _
    · intro st now next ops refs out hd name oid hm
      obtain ⟨_, _, _, _, rfl⟩ := decide_write hd
      cases hm

theorem only_stagedIn (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat)
    (url : String) (d : Dirs) : ∀ x, Only (InputEv n url) (Download.stagedIn sha root cfg n url d x)
  | .error _ => .pure _
  | .ok u => by
    simp only [Download.stagedIn]
    split
    · rename_i hp
      have hP := (FvdepAudit.Grow.Rank.Proof.plainName_iff u).mp hp
      exact
        only_bind
          (FvdepAudit.Grow.Rank.Proof.only_request _ _ _ _ url
            (inputEv_grow (allows_http n url root u hP))
            (inputEv_file (allows_answer n url root u hP)))
          (only_fetched sha root cfg n url d u hP)
    · exact .pure _

theorem only_admitted (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat)
    (url : String) : Only (InputEv n url) (Download.admitted sha root cfg n url) := by
  unfold Download.admitted
  refine
    FvdepAudit.Grow.Overview.Proof.only_dirsOf root n _
      ⟨inputEv_grow (allows_list n url root ["inputs"] (Or.inl rfl)),
        inputEv_grow (allows_list n url root ["record"] (Or.inr (Or.inl rfl))),
        inputEv_grow (allows_list n url root ["record", "files"] (Or.inr (Or.inr rfl)))⟩
      fun d => ?_
  exact
    only_floorThen root _ _ _ (inputEv_grow (by simp [InputAllowed])) (fun _ => .pure _)
      (only_ask _ _ _ _ (inputEv_grow (by simp [InputAllowed])) (.pure _)
        (only_stagedIn sha root cfg n url d))

theorem only_fromState (sha : ByteArray → String) (root : String) (n : Nat) (url : String)
    (st : State) : Only (InputEv n url) (Download.fromState sha root n url st) := by
  unfold Download.fromState
  refine
    only_withConfig root _ _ (inputEv_file (by simp [InputAllowed])) (fun _ => .pure _) fun cfg =>
      ?_
  refine only_ask _ _ _ _ (inputEv_grow (by simp [InputAllowed])) (.pure _) fun now => ?_
  split
  · exact .pure _
  · split
    · exact .pure _
    · exact only_admitted sha root cfg n url

theorem only_run (sha : ByteArray → String) (root : String) (n : Nat) (url : String) :
    Only (InputEv n url) (Download.run sha root n url) := by
  unfold Download.run
  refine .step _ _ (inputEv_file (by simp [InputAllowed])) fun r _ => ?_
  split
  · split
    · exact .pure _
    · exact only_fromState sha root n url _
    · exact only_fromState sha root n url _
  · exact .pure _

/-- Every effect of `input <n> <url>` = one `InputAllowed` names, every text write = escaped
lines. -/
theorem only_plan (sha : ByteArray → String) (n : Nat) (url : String) :
    Only (InputEv n url) (Download.plan sha n url) := by
  unfold Download.plan
  refine
    only_bind
      (only_rooted true (inputEv_grow (by simp [InputAllowed]))
        (fun _ => inputEv_grow (by simp [InputAllowed])) fun _ =>
        inputEv_grow (by simp [InputAllowed]))
      fun r => ?_
  split
  · exact only_bind (only_run sha _ n url) (only_emit (inputEv_out n url) (inputEv_err n url))
  · exact only_emit (inputEv_out n url) (inputEv_err n url) _
  · exact only_emit (inputEv_out n url) (inputEv_err n url) _

/-- A7 + N2 (`inputAllowed`): every effect of every run of `input <n> <url>`, completed or
interrupted, = one `InputAllowed` names. -/
theorem input_allowed (sha : ByteArray → String) (n : Nat) (url : String) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (Download.plan sha n url) evs r → ∀ x ∈ evs, InputAllowed n url x.1 := fun hr x hx =>
  (only_runs (only_plan sha n url) hr x hx).1

/-- Interface §1's line rule for `input` (`inputLines`): every text write = lines, each ending in
LF, with no Unicode `Cc` character inside a line. -/
theorem input_lines (sha : ByteArray → String) (n : Nat) (url : String) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (Download.plan sha n url) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  obtain ⟨ms, rfl⟩ := (only_runs (only_plan sha n url) hr x hx).2 s hs
  refine ⟨ms.map FvdepCore.Doc.escapeControls, ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · intro l hl' c hc
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hl'
    exact
      FvdepAudit.Index.Command.Proof.isControl_false.mp
        (FvdepAudit.Index.Command.Proof.escapeControls_clean m c hc)

/-- I4 + I7 (`inputRequest`): an input request's cap = 64 MiB, its time = 300 s, its accepted
status = 200 alone. -/
theorem input_request :
    Download.inputCap = 67108864 ∧ Download.inputSecs = 300 ∧ Download.inputAccepts = [200] :=
  ⟨rfl, rfl, rfl⟩

end FvdepAudit.Grow.Download.Proof

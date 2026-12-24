import FvdepAudit.Grow.Queue.Spec
import FvdepAudit.Grow.Run.Proof

/-! `fvdep-grow queue add|remove|list` against their relations (contract
`docs/contracts/U13-growth.md` Q2–Q4, S1, S3, A2): the shipped decisions = Q2's + Q3's written apart
(`addS`, `removeS`), a completed run = `EditRun` / `ListRun`, an interrupted run a prefix of
one, every effect `QueueAllowed`, every text write = escaped lines, a state write only inside A2's
commit window (the lock held, the state re-read, the clock within B6's rule, the decision, S7). -/

namespace FvdepAudit.Grow.Queue.Proof

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Queue
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Queue.Spec
open FvdepAudit.Grow.Run.Proof
open FvdepAudit.Index.Command.Proof (runs_fit runs_extends)

/-! ## The decisions -/

theorem addDecide_eq (t : String) : addDecide t = addS t := by
  funext st now
  unfold addDecide addS
  by_cases h1 : st.queue.any (·.target == t) = true
  · simp [step, need, h1, bind, Except.bind]
  · by_cases h2 : st.qnext < maxNext
    · have h2' : ¬2147483648 ≤ st.qnext := by
        simp only [maxNext] at h2
        omega
      simp [step, need, h1, h2, h2', bind, Except.bind, pure, Except.pure]
    · have h2' : 2147483648 ≤ st.qnext := by
        simp only [maxNext] at h2
        omega
      simp [step, need, h1, h2, h2', bind, Except.bind]

theorem removeDecide_eq (t : String) : removeDecide t = removeS t := by
  funext st now
  unfold removeDecide removeS
  by_cases h1 : st.queue.any (·.target == t) = true
  · simp [step, need, h1, bind, Except.bind, pure, Except.pure]
  · simp [step, need, h1, bind, Except.bind]

/-! ## The runs -/

theorem runs_edit (decide : State → Nat → Decision) (evs : Evs) (code : UInt32) :
    Plan.Runs (edit decide) evs (some code) ↔ EditRun decide evs code := by
  unfold edit EditRun
  exact
    runs_overRoot true _ _ evs code
      (fun _ rest => Emitted (refusal [internalText "the root"]) rest code)
      (fun root => CommitRun root {} decide) (fun root rest => runs_noRoot root rest code)
      fun root rest o => runs_commit root {} decide rest o

theorem runs_list (json : Bool) (evs : Evs) (code : UInt32) :
    Plan.Runs (listPlan json) evs (some code) ↔ ListRun json evs code := by
  unfold listPlan ListRun
  rw [Plan.runs_bind_some]
  refine
    exists_congr fun evs₁ =>
      exists_congr fun evs₂ =>
        exists_congr fun r => and_congr_right fun _ => and_congr (runs_rooted false evs₁ r) ?_
  cases r with
  | dir root =>
    exact
      runs_withState root _ _ evs₂ code (fun x rest => EmittedAs (queueAsS json) x rest code)
        (fun _ st rest => EmittedAs (queueAsS json) (listedS st.queue) rest code)
        (fun x rest => runs_emitAs (asJson json) x rest code) fun _ _ rest =>
        runs_emitAs (asJson json) _ rest code
  | absent _ => exact runs_emitAs (asJson json) _ evs₂ code
  | stop o => exact runs_emitAs (asJson json) o evs₂ code

/-- Q2: a completed run of `queue add <t>` = `EditRun (addS t)`. -/
theorem add_exact (t : String) (evs : Evs) (code : UInt32) :
    Plan.Runs (addPlan t) evs (some code) ↔ EditRun (addS t) evs code := by
  unfold addPlan
  rw [addDecide_eq]
  exact runs_edit _ evs code

/-- Q3: a completed run of `queue remove <t>` = `EditRun (removeS t)`. -/
theorem remove_exact (t : String) (evs : Evs) (code : UInt32) :
    Plan.Runs (removePlan t) evs (some code) ↔ EditRun (removeS t) evs code := by
  unfold removePlan
  rw [removeDecide_eq]
  exact runs_edit _ evs code

/-- An interrupted run of each queue command = a prefix of a completed one. -/
theorem queue_prefix :
    (∀ (t : String) (evs : Evs),
        Plan.Runs (addPlan t) evs none → ∃ rest code, EditRun (addS t) (evs ++ rest) code) ∧
      (∀ (t : String) (evs : Evs),
        Plan.Runs (removePlan t) evs none → ∃ rest code, EditRun (removeS t) (evs ++ rest) code) ∧
      ∀ (json : Bool) (evs : Evs),
        Plan.Runs (listPlan json) evs none → ∃ rest code, ListRun json (evs ++ rest) code := by
  refine ⟨fun t evs h => ?_, fun t evs h => ?_, fun json evs h => ?_⟩
  · obtain ⟨rest, code, hc⟩ := runs_extends h
    exact ⟨rest, code, (add_exact t _ code).mp hc⟩
  · obtain ⟨rest, code, hc⟩ := runs_extends h
    exact ⟨rest, code, (remove_exact t _ code).mp hc⟩
  · obtain ⟨rest, code, hc⟩ := runs_extends h
    exact ⟨rest, code, (runs_list json _ code).mp hc⟩

/-! ## The effects + the escaped lines -/

/-- A queue decision publishes nothing. -/
def NoPub (decide : State → Nat → Decision) : Prop :=
  ∀ st now next pubs out, decide st now = .write next pubs out → pubs = []

theorem addS_noPub (t : String) : NoPub (addS t) := by
  intro st now next pubs out h
  unfold addS at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
      rfl

theorem removeS_noPub (t : String) : NoPub (removeS t) := by
  intro st now next pubs out h
  unfold removeS at h
  split at h
  · cases h
    rfl
  · cases h

/-- `WriteRun` under queue's guard (no floor, no sweep) without a publish = the encoding, S7, the
replace, the release. -/
theorem writeRun_queue (root : String) (next : State) (out : List String) (evs : Evs)
    (res : Outcome) :
    WriteRun root {} next [] out evs res ↔
      match encodeState next with
      | .error e => Unlocked root evs res (refusal [encodeText e])
      | .ok b =>
        match capacityStop next b.size with
        | some m => Unlocked root evs res (refusal [m])
        | none =>
          Asked (.putState root b) Grow.Response.written evs fun w rest =>
            match w with
            | .ok () => Unlocked root rest res ⟨out, [], 0, []⟩
            | .error why => Unlocked root rest res (refusal [writeText root why]) := by
  simp only [WriteRun, PutRun, PublishRun, SweptRun, Bool.false_eq_true, ↓reduceIte]
  cases encodeState next with
  | error e => exact Iff.rfl
  | ok b =>
    dsimp only
    cases capacityStop next b.size with
    | some m => exact Iff.rfl
    | none =>
      dsimp only
      unfold Asked
      refine exists_congr fun w => exists_congr fun rest => and_congr_right fun _ => ?_
      cases w with
      | ok u =>
        cases u
        exact Iff.rfl
      | error why => exact Iff.rfl

abbrev QueueEv : FvdepCore.Eff → Prop := EvOf QueueAllowed

theorem allowed_lock (r : String) : QueueAllowed (.grow (.lock (lockPath r))) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨r, rfl⟩)))

theorem allowed_unlock (r : String) : QueueAllowed (.grow (.unlock (lockPath r))) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, rfl⟩))))

theorem only_edit (decide : State → Nat → Decision) (hd : NoPub decide) :
    Only QueueEv (edit decide) := by
  unfold edit
  refine
    only_overRoot true _ _ (evOf_grow (by simp [QueueAllowed]))
      (fun _ => evOf_grow (by simp [QueueAllowed])) (fun _ _ => evOf_grow (by simp [QueueAllowed]))
      (evOf_out fun _ => by simp [QueueAllowed]) (evOf_err fun _ => by simp [QueueAllowed])
      (fun _ => .pure _) fun root => ?_
  refine
    only_commit root _ _ (evOf_grow (allowed_lock root)) (evOf_grow (allowed_unlock root))
      (evOf_file (by simp [QueueAllowed])) (evOf_grow (by simp [QueueAllowed]))
      (fun h => absurd rfl h) (fun _ => evOf_grow (by simp [QueueAllowed])) (fun h => by cases h)
      fun st now next pubs out hw d n b hm => ?_
  rw [hd st now next pubs out hw] at hm
  cases hm

theorem only_list (json : Bool) : Only QueueEv (listPlan json) := by
  have he : ∀ o, Only QueueEv (emitAs (asJson json) o) :=
    only_emitAs _ (fun _ _ => evOf_outBytes (by simp [QueueAllowed]))
      (evOf_out fun _ => by simp [QueueAllowed]) (evOf_err fun _ => by simp [QueueAllowed])
  unfold listPlan
  refine
    only_bind
      (only_rooted false (evOf_grow (by simp [QueueAllowed]))
        (fun _ => evOf_grow (by simp [QueueAllowed])) fun h => by cases h)
      fun r => ?_
  split
  · exact only_withState _ _ _ (evOf_file (by simp [QueueAllowed])) he fun _ _ => he _
  · exact he _
  · exact he _

/-- Every effect of a queue command = one `QueueAllowed` names, every text write = escaped lines. -/
theorem only_plan (p : Plan UInt32)
    (hp : (∃ t, p = addPlan t) ∨ (∃ t, p = removePlan t) ∨ ∃ json, p = listPlan json) :
    Only QueueEv p := by
  rcases hp with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨json, rfl⟩
  · unfold addPlan
    rw [addDecide_eq]
    exact only_edit _ (addS_noPub t)
  · unfold removePlan
    rw [removeDecide_eq]
    exact only_edit _ (removeS_noPub t)
  · exact only_list json

/-- Every effect of every run of a queue command = one `QueueAllowed` names. -/
theorem queue_allowed (p : Plan UInt32)
    (hp : (∃ t, p = addPlan t) ∨ (∃ t, p = removePlan t) ∨ ∃ json, p = listPlan json) (evs : Evs)
    (r : Option UInt32) : Plan.Runs p evs r → ∀ x ∈ evs, QueueAllowed x.1 :=
  only_allowed (only_plan p hp)

/-- Interface §1's line rule for the queue commands: every text write = lines, each ending in LF,
with no Unicode `Cc` character inside a line. -/
theorem queue_lines (p : Plan UInt32)
    (hp : (∃ t, p = addPlan t) ∨ (∃ t, p = removePlan t) ∨ ∃ json, p = listPlan json) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs p evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) :=
  only_lines (only_plan p hp)

/-! ## A2's commit window -/

theorem unlocked_no_put {root : String} {evs : Evs} {res o : Outcome} (h : Unlocked root evs res o)
    (r : String) (b : ByteArray) (x : FvdepCore.Response) : (.grow (.putState r b), x) ∉ evs := by
  obtain ⟨u, rfl, -⟩ := h
  simp

theorem emitted_no_put {o : Outcome} {evs : Evs} {code : UInt32} (h : Emitted o evs code)
    (r : String) (b : ByteArray) (x : FvdepCore.Response) : (.grow (.putState r b), x) ∉ evs := by
  intro hx
  obtain ⟨rfl, -⟩ := h
  simp only [List.mem_append] at hx
  rcases hx with hx | hx <;> (split at hx <;> simp at hx)

theorem rooted_no_put {w : Bool} {evs : Evs} {res : Rooted} (h : RootedRun w evs res) (r : String)
    (b : ByteArray) (x : FvdepCore.Response) : (.grow (.putState r b), x) ∉ evs := by
  obtain ⟨v, rest, rfl, h⟩ := h
  intro hx
  rw [List.mem_cons] at hx
  rcases hx with hx | hx
  · simp at hx
  rcases h with ⟨-, rfl, -⟩ | ⟨-, k, rest2, rfl, h⟩
  · cases hx
  rw [List.mem_cons] at hx
  rcases hx with hx | hx
  · simp at hx
  cases k with
  | dir =>
    obtain ⟨rfl, -⟩ := h
    cases hx
  | other =>
    obtain ⟨rfl, -⟩ := h
    cases hx
  | fault why =>
    obtain ⟨rfl, -⟩ := h
    cases hx
  | absent =>
    cases w with
    | false =>
      obtain ⟨rfl, -⟩ := h
      cases hx
    | true =>
      obtain ⟨u, rest3, rfl, rfl, -⟩ := h
      simp at hx

/-- A2 inside a commit: a state write = the fourth event of the window lock (held) → `state.json`
read → clock → replace, its clock reading within B6's rule, the decision a write of `next`, the
replaced bytes = `next`'s encoding within S7's rule. -/
theorem commitRun_put {root : String} {decide : State → Nat → Decision} {evs : Evs} {res : Outcome}
    (hpub : NoPub decide) (h : CommitRun root {} decide evs res) (r : String) (b : ByteArray)
    (x : FvdepCore.Response) (hx : (.grow (.putState r b), x) ∈ evs) :
    ∃ o now next out post,
      r = root ∧
        evs =
          (.grow (.lock (lockPath root)), .grow (.lock .held)) ::
            (.file root "state.json" stateCap, .file o) ::
            (.grow .now, .grow (.now now)) :: (.grow (.putState root b), x) :: post ∧
        ClockOkS (readS o) now ∧
        decide (readS o) now = .write next [] out ∧
        encodeState next = .ok b ∧ CapOkS next b.size := by
  obtain ⟨l, rest, rfl, h⟩ := h
  rw [List.mem_cons] at hx
  rcases hx with hx | hx
  · simp at hx
  cases l with
  | busy =>
    obtain ⟨rfl, -⟩ := h
    cases hx
  | fault why =>
    obtain ⟨rfl, -⟩ := h
    cases hx
  | held =>
    obtain ⟨o, rest2, rfl, h⟩ := h
    rw [List.mem_cons] at hx
    rcases hx with hx | hx
    · simp at hx
    have hD : ∃ st, readS o = st ∧ DecideRun root {} decide st rest2 res := by
      unfold readS
      split at h
      · exact absurd hx (unlocked_no_put h r b x)
      · rename_i heq
        exact ⟨State.empty, by rw [heq], h⟩
      · rename_i st heq
        exact ⟨st, by rw [heq], h⟩
    obtain ⟨st, hst, hDec⟩ := hD
    obtain ⟨now, rest3, rfl, h2⟩ := hDec
    rw [List.mem_cons] at hx
    rcases hx with hx | hx
    · simp at hx
    cases hc : clockStop st now with
    | some m =>
      rw [hc] at h2
      exact absurd hx (unlocked_no_put h2 r b x)
    | none =>
      rw [hc] at h2
      dsimp only at h2
      cases hd : decide st now with
      | stop ls code =>
        rw [hd] at h2
        exact absurd hx (unlocked_no_put h2 r b x)
      | keep out =>
        rw [hd] at h2
        exact absurd hx (unlocked_no_put h2 r b x)
      | write next pubs out =>
        rw [hd] at h2
        dsimp only at h2
        have hp : pubs = [] := hpub _ _ _ _ _ hd
        subst hp
        rw [writeRun_queue] at h2
        cases he : encodeState next with
        | error e =>
          rw [he] at h2
          exact absurd hx (unlocked_no_put h2 r b x)
        | ok b' =>
          rw [he] at h2
          dsimp only at h2
          cases hcap : capacityStop next b'.size with
          | some m =>
            rw [hcap] at h2
            exact absurd hx (unlocked_no_put h2 r b x)
          | none =>
            rw [hcap] at h2
            dsimp only at h2
            obtain ⟨w, rest4, rfl, h3⟩ := h2
            rw [List.mem_cons] at hx
            rcases hx with hx | hx
            · simp only [Prod.mk.injEq, FvdepCore.Eff.grow.injEq, Grow.Eff.putState.injEq] at hx
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hx
              refine ⟨o, now, next, out, rest4, rfl, rfl, ?_, ?_, he, ?_⟩
              · rw [hst]
                exact (clockStop_none st now).mp hc
              · rw [hst]
                exact hd
              · exact (capacityStop_none next _).mp hcap
            · split at h3
              · exact absurd hx (unlocked_no_put h3 r b x)
              · exact absurd hx (unlocked_no_put h3 r b x)

/-- A2's phase order for a writing queue command: in a completed run, a state write = the fourth
event of its commit window (`commitRun_put`), `decide`'s write over the re-read state. -/
theorem editRun_put {decide : State → Nat → Decision} {evs : Evs} {code : UInt32}
    (hpub : NoPub decide) (h : EditRun decide evs code) (r : String) (b : ByteArray)
    (x : FvdepCore.Response) (hx : (.grow (.putState r b), x) ∈ evs) :
    ∃ pre post o now next out,
      evs =
          pre ++
            (.grow (.lock (lockPath r)), .grow (.lock .held)) ::
              (.file r "state.json" stateCap, .file o) ::
              (.grow .now, .grow (.now now)) :: (.grow (.putState r b), x) :: post ∧
        ClockOkS (readS o) now ∧
        decide (readS o) now = .write next [] out ∧
        encodeState next = .ok b ∧ CapOkS next b.size := by
  obtain ⟨evs₁, evs₂, rr, rfl, h1, h2⟩ := h
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact absurd hx (rooted_no_put h1 r b x)
  cases rr with
  | dir root =>
    obtain ⟨evs₃, evs₄, o, rfl, h3, h4⟩ := h2
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨o', now, next, out, post, rfl, rfl, hc, hd, he, hcap⟩ :=
        commitRun_put hpub h3 r b x hx
      exact ⟨evs₁, post ++ evs₄, o', now, next, out, by simp, hc, hd, he, hcap⟩
    · exact absurd hx (emitted_no_put h4 r b x)
  | absent _ => exact absurd hx (emitted_no_put h2 r b x)
  | stop o => exact absurd hx (emitted_no_put h2 r b x)

/-- A2 for `queue add <t>`: a completed run's state write = the fourth event of its commit
window, Q2's write over the re-read state at a clock reading within B6's rule, the bytes = the next
state's encoding within S7's rule. -/
theorem add_commit (t : String) (evs : Evs) (code : UInt32)
    (h : Plan.Runs (addPlan t) evs (some code)) (r : String) (b : ByteArray)
    (x : FvdepCore.Response) (hx : (.grow (.putState r b), x) ∈ evs) :
    ∃ pre post o now next out,
      evs =
          pre ++
            (.grow (.lock (lockPath r)), .grow (.lock .held)) ::
              (.file r "state.json" stateCap, .file o) ::
              (.grow .now, .grow (.now now)) :: (.grow (.putState r b), x) :: post ∧
        ClockOkS (readS o) now ∧
        addS t (readS o) now = .write next [] out ∧ encodeState next = .ok b ∧ CapOkS next b.size :=
  editRun_put (addS_noPub t) ((add_exact t evs code).mp h) r b x hx

/-- A2 for `queue remove <t>`: as `add_commit`, Q3's write. -/
theorem remove_commit (t : String) (evs : Evs) (code : UInt32)
    (h : Plan.Runs (removePlan t) evs (some code)) (r : String) (b : ByteArray)
    (x : FvdepCore.Response) (hx : (.grow (.putState r b), x) ∈ evs) :
    ∃ pre post o now next out,
      evs =
          pre ++
            (.grow (.lock (lockPath r)), .grow (.lock .held)) ::
              (.file r "state.json" stateCap, .file o) ::
              (.grow .now, .grow (.now now)) :: (.grow (.putState r b), x) :: post ∧
        ClockOkS (readS o) now ∧
        removeS t (readS o) now = .write next [] out ∧
        encodeState next = .ok b ∧ CapOkS next b.size :=
  editRun_put (removeS_noPub t) ((remove_exact t evs code).mp h) r b x hx

end FvdepAudit.Grow.Queue.Proof

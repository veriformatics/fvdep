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
  rw [Plan.runs_bind_some]
  refine
    exists_congr fun evs₁ =>
      exists_congr fun evs₂ =>
        exists_congr fun r => and_congr_right fun _ => and_congr (runs_rooted true evs₁ r) ?_
  cases r with
  | dir root =>
    dsimp only
    rw [Plan.runs_bind_some]
    exact
      exists_congr fun evs₃ =>
        exists_congr fun evs₄ =>
          exists_congr fun o =>
            and_congr_right fun _ =>
              and_congr (runs_commit root {} decide evs₃ o) (runs_emit o evs₄ code)
  | absent _ => exact runs_emit _ evs₂ code
  | stop o => exact runs_emit o evs₂ code

theorem runs_list (evs : Evs) (code : UInt32) :
    Plan.Runs listPlan evs (some code) ↔ ListRun evs code := by
  unfold listPlan ListRun
  rw [Plan.runs_bind_some]
  refine
    exists_congr fun evs₁ =>
      exists_congr fun evs₂ =>
        exists_congr fun r => and_congr_right fun _ => and_congr (runs_rooted false evs₁ r) ?_
  cases r with
  | dir root =>
    dsimp only
    rw [runs_fit (fits_file _ _ _)]
    refine exists_congr fun o => exists_congr fun rest => and_congr_right fun _ => ?_
    dsimp only
    cases readState o with
    | damaged why => exact runs_emit _ rest code
    | absent => exact runs_emit _ rest code
    | valid st => exact runs_emit _ rest code
  | absent _ => exact runs_emit _ evs₂ code
  | stop o => exact runs_emit o evs₂ code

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
      ∀ (evs : Evs), Plan.Runs listPlan evs none → ∃ rest code, ListRun (evs ++ rest) code := by
  refine ⟨fun t evs h => ?_, fun t evs h => ?_, fun evs h => ?_⟩
  · obtain ⟨rest, code, hc⟩ := runs_extends h
    exact ⟨rest, code, (add_exact t _ code).mp hc⟩
  · obtain ⟨rest, code, hc⟩ := runs_extends h
    exact ⟨rest, code, (remove_exact t _ code).mp hc⟩
  · obtain ⟨rest, code, hc⟩ := runs_extends h
    exact ⟨rest, code, (runs_list _ code).mp hc⟩

/-! ## The trace: allowed effects + escaped lines -/

/-- An event fit for a queue run: its effect allowed, a text write = escaped lines. -/
def QEv (x : FvdepCore.Eff × FvdepCore.Response) : Prop :=
  QueueAllowed x.1 ∧ ∀ s, x.1 = .out s ∨ x.1 = .err s → ∃ ms, s = Index.Command.lines ms

theorem allowed_lock (r : String) : QueueAllowed (.grow (.lock (lockPath r))) :=
  Or.inr (Or.inr (Or.inr (Or.inl ⟨r, rfl⟩)))

theorem allowed_unlock (r : String) : QueueAllowed (.grow (.unlock (lockPath r))) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨r, rfl⟩))))

theorem qev_quiet {e : FvdepCore.Eff} (r : FvdepCore.Response) (ha : QueueAllowed e)
    (ho : ∀ s, e ≠ .out s) (he : ∀ s, e ≠ .err s) : QEv (e, r) := by
  refine ⟨ha, fun s hs => ?_⟩
  rcases hs with hs | hs
  · exact absurd hs (ho s)
  · exact absurd hs (he s)

theorem qev_grow (e : Grow.Eff) (r : FvdepCore.Response) (ha : QueueAllowed (.grow e)) :
    QEv (.grow e, r) := qev_quiet r ha (fun _ h => by cases h) (fun _ h => by cases h)

theorem emitted_ev {o : Outcome} {evs : Evs} {code : UInt32} (h : Emitted o evs code) :
    ∀ x ∈ evs, QEv x := by
  obtain ⟨rfl, -⟩ := h
  intro x hx
  simp only [List.mem_append] at hx
  rcases hx with hx | hx
  · split at hx
    · cases hx
    · rw [List.mem_singleton] at hx
      subst hx
      refine ⟨by simp [QueueAllowed], fun s hs => ?_⟩
      rcases hs with hs | hs
      · cases hs
        exact ⟨o.out, rfl⟩
      · cases hs
  · split at hx
    · cases hx
    · rw [List.mem_singleton] at hx
      subst hx
      refine ⟨by simp [QueueAllowed], fun s hs => ?_⟩
      rcases hs with hs | hs
      · cases hs
      · cases hs
        exact ⟨o.err, rfl⟩

theorem rootedRun_ev {w : Bool} {evs : Evs} {r : Rooted} (h : RootedRun w evs r) :
    ∀ x ∈ evs, QEv x := by
  obtain ⟨v, rest, rfl, h⟩ := h
  intro x hx
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact qev_grow _ _ (by simp [QueueAllowed])
  rcases h with ⟨-, rfl, -⟩ | ⟨-, k, rest2, rfl, h⟩
  · cases hx
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact qev_grow _ _ (by simp [QueueAllowed])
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
      rw [List.mem_singleton] at hx
      subst hx
      exact qev_grow _ _ (by simp [QueueAllowed])

theorem unlocked_ev {root : String} {evs : Evs} {res o : Outcome} (h : Unlocked root evs res o) :
    ∀ x ∈ evs, QEv x := by
  obtain ⟨u, rfl, -⟩ := h
  intro x hx
  rw [List.mem_singleton] at hx
  subst hx
  exact qev_grow _ _ (allowed_unlock root)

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
            | .ok () => Unlocked root rest res ⟨out, [], 0⟩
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

theorem writeRun_ev {root : String} {next : State} {out : List String} {evs : Evs} {res : Outcome}
    (h : WriteRun root {} next [] out evs res) : ∀ x ∈ evs, QEv x := by
  rw [writeRun_queue] at h
  split at h
  · exact unlocked_ev h
  · split at h
    · exact unlocked_ev h
    · obtain ⟨w, rest, rfl, h⟩ := h
      intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact qev_grow _ _ (by simp [QueueAllowed])
      · split at h
        · exact unlocked_ev h x hx
        · exact unlocked_ev h x hx

theorem decideRun_ev {root : String} {decide : State → Nat → Decision} {st : State} {evs : Evs}
    {res : Outcome} (hd : NoPub decide) (h : DecideRun root {} decide st evs res) :
    ∀ x ∈ evs, QEv x := by
  obtain ⟨now, rest, rfl, h⟩ := h
  intro x hx
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact qev_grow _ _ (by simp [QueueAllowed])
  split at h
  · exact unlocked_ev h x hx
  · rename_i hc
    cases hde : decide st now with
    | stop ls code =>
      rw [hde] at h
      exact unlocked_ev h x hx
    | keep out =>
      rw [hde] at h
      exact unlocked_ev h x hx
    | write next pubs out =>
      rw [hde] at h
      have hp : pubs = [] := hd _ _ _ _ _ hde
      subst hp
      exact writeRun_ev h x hx

theorem commitRun_ev {root : String} {decide : State → Nat → Decision} {evs : Evs} {res : Outcome}
    (hd : NoPub decide) (h : CommitRun root {} decide evs res) : ∀ x ∈ evs, QEv x := by
  obtain ⟨l, rest, rfl, h⟩ := h
  intro x hx
  rw [List.mem_cons] at hx
  rcases hx with rfl | hx
  · exact qev_grow _ _ (allowed_lock root)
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
    rcases hx with rfl | hx
    · exact qev_quiet _ (by simp [QueueAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
    split at h
    · exact unlocked_ev h x hx
    · exact decideRun_ev hd h x hx
    · exact decideRun_ev hd h x hx

theorem editRun_ev {decide : State → Nat → Decision} {evs : Evs} {code : UInt32} (hd : NoPub decide)
    (h : EditRun decide evs code) : ∀ x ∈ evs, QEv x := by
  obtain ⟨evs₁, evs₂, r, rfl, h1, h2⟩ := h
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact rootedRun_ev h1 x hx
  cases r with
  | dir root =>
    obtain ⟨evs₃, evs₄, o, rfl, h3, h4⟩ := h2
    rw [List.mem_append] at hx
    rcases hx with hx | hx
    · exact commitRun_ev hd h3 x hx
    · exact emitted_ev h4 x hx
  | absent _ => exact emitted_ev h2 x hx
  | stop o => exact emitted_ev h2 x hx

theorem listRun_ev {evs : Evs} {code : UInt32} (h : ListRun evs code) : ∀ x ∈ evs, QEv x := by
  obtain ⟨evs₁, evs₂, r, rfl, h1, h2⟩ := h
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact rootedRun_ev h1 x hx
  cases r with
  | dir root =>
    obtain ⟨o, rest, rfl, h⟩ := h2
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact qev_quiet _ (by simp [QueueAllowed]) (fun _ h => by cases h) (fun _ h => by cases h)
    split at h
    · exact emitted_ev h x hx
    · exact emitted_ev h x hx
    · exact emitted_ev h x hx
  | absent _ => exact emitted_ev h2 x hx
  | stop o => exact emitted_ev h2 x hx

/-- Every run of a queue command, completed or interrupted, lies inside a completed one's events. -/
theorem queue_covered (p : Plan UInt32) (evs : Evs) (r : Option UInt32)
    (hp : (∃ t, p = addPlan t) ∨ (∃ t, p = removePlan t) ∨ p = listPlan) (hr : Plan.Runs p evs r) :
    ∃ rest, ∀ x ∈ evs ++ rest, QEv x := by
  obtain ⟨rest, code, hc⟩ : ∃ rest code, Plan.Runs p (evs ++ rest) (some code) := by
    cases r with
    | none => exact runs_extends hr
    | some code => exact ⟨[], code, by simpa using hr⟩
  refine ⟨rest, ?_⟩
  rcases hp with ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl
  · exact editRun_ev (addS_noPub t) ((add_exact t _ code).mp hc)
  · exact editRun_ev (removeS_noPub t) ((remove_exact t _ code).mp hc)
  · exact listRun_ev ((runs_list _ code).mp hc)

/-- Every effect of every run of a queue command = one `QueueAllowed` names. -/
theorem queue_allowed (p : Plan UInt32)
    (hp : (∃ t, p = addPlan t) ∨ (∃ t, p = removePlan t) ∨ p = listPlan) (evs : Evs)
    (r : Option UInt32) : Plan.Runs p evs r → ∀ x ∈ evs, QueueAllowed x.1 := by
  intro hr x hx
  obtain ⟨rest, h⟩ := queue_covered p evs r hp hr
  exact (h x (List.mem_append_left _ hx)).1

/-- Interface §1's line rule for the queue commands: every text write = lines, each ending in LF,
with no Unicode `Cc` character inside a line. -/
theorem queue_lines (p : Plan UInt32)
    (hp : (∃ t, p = addPlan t) ∨ (∃ t, p = removePlan t) ∨ p = listPlan) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs p evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  obtain ⟨rest, h⟩ := queue_covered p evs r hp hr
  obtain ⟨ms, rfl⟩ := (h x (List.mem_append_left _ hx)).2 s hs
  refine ⟨ms.map FvdepCore.Doc.escapeControls, ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · intro l hl' c hc
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hl'
    exact
      FvdepAudit.Index.Command.Proof.isControl_false.mp
        (FvdepAudit.Index.Command.Proof.escapeControls_clean m c hc)

/-! ## A2's commit window -/

theorem unlocked_no_put {root : String} {evs : Evs} {res o : Outcome} (h : Unlocked root evs res o)
    (r : String) (b : ByteArray) (x : FvdepCore.Response) : (.grow (.putState r b), x) ∉ evs := by
  obtain ⟨u, rfl, -⟩ := h
  simp

theorem emitted_no_put {o : Outcome} {evs : Evs} {code : UInt32} (h : Emitted o evs code)
    (r : String) (b : ByteArray) (x : FvdepCore.Response) : (.grow (.putState r b), x) ∉ evs := by
  intro hx
  have := (emitted_ev h _ hx).2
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

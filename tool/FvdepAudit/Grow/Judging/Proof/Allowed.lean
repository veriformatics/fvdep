import FvdepAudit.Admit.Run.Proof.Trace
import FvdepAudit.Grow.Finish.Proof.Allowed
import FvdepAudit.Grow.Judging.Proof.Run
import FvdepAudit.Grow.Next.Proof.Allowed

/-! Every effect of `fvdep-grow admit <n>` (contract `docs/contracts/U13-growth.md` A2, A5, A10,
F1, F3, G1–G3, I3, R3, R4, S3, N2): one `GrowAdmitAllowed` names — the root, the state's + the
settings' reads, the clock, attempt `n`'s admit lock, its leftovers' removal, its git calls, its
stored inputs' reads, its four listings, its drop files' reads, `statvfs`, one admission
directory + its removal, the admission's cache, the admission's own effects (`every_global`,
`every_loop`: admission effects alone), the commit step's lock, read, replace + sweep, attempt
`n`'s removals, `record/` + `admission.txt`, the copies, the refs phase at `admitted/<n>` —,
every text write = escaped lines (`growAdmitAllowed`, `growAdmitLines`). -/

namespace FvdepAudit.Grow.Judging.Proof

open FvdepCore FvdepCore.Grow
open FvdepCore.Ids (Commit)
open FvdepCore.Index (IndexFile)
open FvdepCore.Grow.Classify (Class)
open FvdepCore.Grow.Overview (Dirs)
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Judging.Spec FvdepAudit.Grow.Download.Spec
  FvdepAudit.Grow.Run.Proof
open FvdepAudit.Index.Command.Proof (Every)
open FvdepAudit.Grow.Rank.Spec (PlainS)

/-- An event fit for an `admit` run: its effect allowed, a text write = escaped lines. -/
def AdmitEv (n : Nat) (e : FvdepCore.Eff) : Prop := GrowAdmitAllowed n e ∧ LinesE e

theorem admitEv_quiet {n : Nat} {e : FvdepCore.Eff} (ha : GrowAdmitAllowed n e)
    (ho : ∀ s, e ≠ .out s) (he : ∀ s, e ≠ .err s) : AdmitEv n e := by
  refine ⟨ha, fun s hs => ?_⟩
  rcases hs with hs | hs
  · exact absurd hs (ho s)
  · exact absurd hs (he s)

theorem admitEv_grow {n : Nat} {e : Grow.Eff} (ha : GrowAdmitAllowed n (.grow e)) :
    AdmitEv n (.grow e) := admitEv_quiet ha (fun _ h => by cases h) fun _ h => by cases h

theorem admitEv_file {n : Nat} {d m : String} {c : Nat} (ha : GrowAdmitAllowed n (.file d m c)) :
    AdmitEv n (.file d m c) := admitEv_quiet ha (fun _ h => by cases h) fun _ h => by cases h

theorem admitEv_admit (n : Nat) (a : Admit.Eff) : AdmitEv n (.admit a) :=
  admitEv_quiet (by simp [GrowAdmitAllowed]) (fun _ h => by cases h) fun _ h => by cases h

theorem admitEv_out (n : Nat) (ms : List String) : AdmitEv n (.out (Index.Command.lines ms)) := by
  refine ⟨by simp [GrowAdmitAllowed], fun s hs => ⟨ms, ?_⟩⟩
  rcases hs with hs | hs
  · cases hs
    rfl
  · cases hs

theorem admitEv_err (n : Nat) (ms : List String) : AdmitEv n (.err (Index.Command.lines ms)) := by
  refine ⟨by simp [GrowAdmitAllowed], fun s hs => ⟨ms, ?_⟩⟩
  rcases hs with hs | hs
  · cases hs
  · cases hs
    rfl

/-! ## The allowed effects, one per kind -/

theorem allows_git {n : Nat} {e : FvdepCore.Eff} (h : GitAdmitS n e) : GrowAdmitAllowed n e := by
  unfold GrowAdmitAllowed
  iterate 9 refine Or.inr ?_
  exact Or.inl h

theorem allows_ref {n : Nat} {e : FvdepCore.Eff} (h : RefAdmitS n e) : GrowAdmitAllowed n e := by
  unfold GrowAdmitAllowed
  iterate 31 refine Or.inr ?_
  exact Or.inl h

/-- The commit step's state lock + its release, the admit lock + its release, the leftovers'
removal, the cache, the admission directory, the free space. -/
theorem allows_simple (n : Nat) (root : String) :
    GrowAdmitAllowed n (.grow (.lock (admitLockS root n))) ∧
      GrowAdmitAllowed n (.grow (.unlock (admitLockS root n))) ∧
      GrowAdmitAllowed n (.grow (.reclaim root n)) ∧
      GrowAdmitAllowed n (.grow (.admitDir root n)) ∧
      GrowAdmitAllowed n (.grow (.admitCache (root ++ "/cache"))) ∧
      GrowAdmitAllowed n (.grow (.lock (lockPath root))) ∧
      GrowAdmitAllowed n (.grow (.unlock (lockPath root))) := by
  unfold GrowAdmitAllowed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    repeat
      (first
        | exact Or.inl ⟨root, rfl⟩
        | refine Or.inr ?_)

theorem allows_unstage (n : Nat) (root u : String) (hu : PlainS u) :
    GrowAdmitAllowed n (.grow (.unstage (root ++ "/admit/" ++ u))) := by
  unfold GrowAdmitAllowed
  iterate 19 refine Or.inr ?_
  exact Or.inl ⟨root, u, rfl, hu⟩

theorem allows_input (n : Nat) (root : String) :
    GrowAdmitAllowed n
        (.file (Overview.pathOf root (Judging.inputsRel n)) "registry.json" Registry.cap) ∧
      GrowAdmitAllowed n
        (.file (Overview.pathOf root (Judging.inputsRel n)) "package.tgz" Start.archiveCap) := by
  unfold GrowAdmitAllowed
  refine ⟨?_, ?_⟩
  · iterate 10 refine Or.inr ?_
    exact Or.inl ⟨root, rfl⟩
  · iterate 11 refine Or.inr ?_
    exact Or.inl ⟨root, rfl⟩

theorem allows_list (n : Nat) (root : String) (sub : List String)
    (hs : sub = ["inputs"] ∨ sub = ["record"] ∨ sub = ["record", "files"] ∨ sub = ["drop"]) :
    GrowAdmitAllowed n (.grow (.list root (["attempts", toString n] ++ sub) Overview.dirCap)) := by
  unfold GrowAdmitAllowed
  rcases hs with rfl | rfl | rfl | rfl
  all_goals
    repeat
      (first
        | exact Or.inl ⟨root, rfl⟩
        | refine Or.inr ?_)

theorem allows_read (n : Nat) (root x : String) :
    GrowAdmitAllowed n (.file (Overview.pathOf root (Drop.dropRel n)) x Drop.fileCap) := by
  unfold GrowAdmitAllowed
  iterate 16 refine Or.inr ?_
  exact Or.inl ⟨root, x, rfl⟩

theorem allows_remove (n : Nat) (root : String) (rel : List String) (h : StrayPathS n rel) :
    GrowAdmitAllowed n (.grow (.remove root rel)) := by
  unfold GrowAdmitAllowed
  iterate 26 refine Or.inr ?_
  exact Or.inl ⟨root, rel, rfl, h⟩

theorem allows_record (n : Nat) (root : String) (b : ByteArray) :
    GrowAdmitAllowed n (.grow (.mkdir root (Judging.recordRel n))) ∧
      GrowAdmitAllowed n (.grow (.put root (Judging.recordRel n) Drop.reserved b)) := by
  unfold GrowAdmitAllowed
  refine ⟨?_, ?_⟩
  · iterate 27 refine Or.inr ?_
    exact Or.inl ⟨root, rfl⟩
  · iterate 28 refine Or.inr ?_
    exact Or.inl ⟨root, b, rfl⟩

theorem allows_files (n : Nat) (root x : String) (b : ByteArray) :
    GrowAdmitAllowed n (.grow (.mkdir root ["attempts", toString n, "record", "files"])) ∧
      GrowAdmitAllowed n (.grow (.put root ["attempts", toString n, "record", "files"] x b)) := by
  unfold GrowAdmitAllowed
  refine ⟨?_, ?_⟩
  · iterate 29 refine Or.inr ?_
    exact Or.inl ⟨root, rfl⟩
  · iterate 30 refine Or.inr ?_
    exact Or.inl ⟨root, x, b, rfl⟩

/-! ## The admission (A10) -/

/-- Every effect of a plan where each is one: `Every` as `Only`. -/
theorem only_of_every {P : FvdepCore.Eff → Prop} {α : Type} {p : Plan α} (h : Every P p) :
    Only P p := by
  induction p with
  | pure a => exact .pure a
  | step e k ih =>
    exact
      .step e k (FvdepAudit.Index.Command.Proof.every_step.mp h).1 fun r _ =>
        ih r ((FvdepAudit.Index.Command.Proof.every_step.mp h).2 r)

/-- A10: every effect of the bridge's judge = an admission effect (`fvdep admit`'s own). -/
theorem every_judge (h) (lim) (p) (dir) (rev) :
    Every FvdepAudit.Admit.Run.Proof.OnlyA (Admission.judge h lim p dir rev) := by
  unfold Admission.judge
  refine
    FvdepAudit.Admit.Run.Proof.every_bind (FvdepAudit.Admit.Run.Proof.every_global h lim dir rev)
      fun r => ?_
  cases r with
  | error g => trivial
  | ok c =>
    unfold Admission.judgeEntries
    rcases hts : FvdepCore.Admit.Plan.targets c.lists with _ | ⟨t, ts⟩
    · simp only [hts]
      trivial
    · simp only [hts]
      by_cases hi : ((t :: ts).all fun x => (x.idle c.lists).isSome) = true
      · simp only [hi, ↓reduceIte]
        trivial
      · simp only [hi]
        refine
          FvdepAudit.Admit.Run.Proof.every_ask (FvdepAudit.Admit.Run.Proof.onlyA_admit _) ?_
            fun r => ?_
        · trivial
        cases r with
        | ok cp =>
          exact
            FvdepAudit.Admit.Run.Proof.every_bind
              (FvdepAudit.Admit.Run.Proof.every_mono (fun _ hl => hl.1)
                (FvdepAudit.Admit.Run.Proof.every_loop h lim p c cp _))
              fun _ => trivial
        | error k => trivial

theorem only_judge (n : Nat) (sha : ByteArray → String) (tree base : String) :
    Only (AdmitEv n) (Judging.judgeOf sha tree base) := by
  unfold Judging.judgeOf
  refine only_of_every ?_
  exact
    FvdepAudit.Admit.Run.Proof.every_mono (P := FvdepAudit.Admit.Run.Proof.OnlyA) (Q := AdmitEv n)
      (fun _ h => by
        obtain ⟨a, rfl⟩ := h
        exact admitEv_admit n a)
      (every_judge sha {} FvdepCore.Judge.verification tree (some base))

/-! ## The commit (A2, A5, F3, R3, R4) -/

/-- R3: each copy = `record/files/` ensured or one file put there. -/
theorem copies_paths {n : Nat} {new : List Drop.Item} {op : Op} (h : op ∈ Drop.copies n new) :
    op = .mkdir ["attempts", toString n, "record", "files"] ∨
      ∃ x b, op = .put ["attempts", toString n, "record", "files"] x b :=
  FvdepAudit.Grow.Finish.Proof.copies_paths h

/-- A5: a write `decide` returns = a stop's state alone, or the next state's attempt `n`'s
removals, `record/` + `admission.txt`, the new copies + the class's refs. -/
theorem decide_write {cfg : Config} {n : Nat} {tip : Commit} {c : Class} {out : List String}
    {record : ByteArray} {rh : String} {items : List Drop.Item} {d : Dirs} {st : State} {now : Nat}
    {next : State} {ops : List Op} {refs : List RefOp} {lines : List String}
    (hd : Judging.decide cfg n tip c out record rh items d st now = .write next ops refs lines) :
    ops = [] ∧ refs = [] ∨
      ∃ (a : Attempt) (new : List Drop.Item),
        a.n = n ∧
          ops =
            Download.removals a d ++
              [.mkdir (Judging.recordRel n), .put (Judging.recordRel n) Drop.reserved record] ++
              Drop.copies n new ∧
          refs = Judging.refsOf n tip c := by
  simp only [Judging.decide] at hd
  split at hd
  · cases hd
  · split at hd
    · split at hd
      · cases hd
      · cases hd
      · cases hd
      · cases hd
        exact Or.inl ⟨rfl, rfl⟩
    · split at hd
      · cases hd
      · split at hd
        · cases hd
        · rename_i new _
          split at hd
          · cases hd
          · cases hd
          · cases hd
          · split at hd
            · rename_i a ha
              cases hd
              exact Or.inr ⟨a, new, by simpa using List.find?_some ha, rfl, rfl⟩
            · cases hd

theorem ops_allowed (n : Nat) (root : String) (a : Attempt) (ha : a.n = n) (d : Dirs)
    (record : ByteArray) (new : List Drop.Item) :
    ∀
      op ∈
        Download.removals a d ++
          [.mkdir (Judging.recordRel n), .put (Judging.recordRel n) Drop.reserved record] ++
          Drop.copies n new,
      AdmitEv n (.grow (opEff root op)) := by
  intro op hop
  rcases List.mem_append.mp hop with hop | hc
  · rcases List.mem_append.mp hop with hr | hm
    · obtain ⟨rel, rfl, hs⟩ := FvdepAudit.Grow.Download.Proof.removals_paths hr
      rw [ha] at hs
      exact admitEv_grow (allows_remove n root rel hs)
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact admitEv_grow (allows_record n root record).1
      · rcases List.mem_singleton.mp hm with rfl
        exact admitEv_grow (allows_record n root record).2
  · rcases copies_paths hc with rfl | ⟨x, b, rfl⟩
    · exact admitEv_grow (allows_files n root "" ByteArray.empty).1
    · exact admitEv_grow (allows_files n root x b).2

theorem refs_allowed (root : String) (n : Nat) (tip : Commit) (c : Class) :
    ∀ name o, RefOp.create name o ∈ Judging.refsOf n tip c → RefEffs (AdmitEv n) root name o := by
  intro name o h
  have hn : name = Judging.admittedRef n := by cases c <;> simp [Judging.refsOf] at h <;> exact h.1
  subst hn
  refine ⟨?_, fun o' => ?_, ?_⟩
  · exact
      admitEv_grow
        (allows_ref ⟨root, refListArgs (Judging.admittedRef n), refCap, rfl, Or.inl ⟨rfl, rfl⟩⟩)
  · exact
      admitEv_grow
        (allows_ref
          ⟨root, refDeleteArgs (Judging.admittedRef n) o', updateCap, rfl,
            Or.inr (Or.inl ⟨⟨o', rfl⟩, rfl⟩)⟩)
  · exact
      admitEv_grow
        (allows_ref
          ⟨root, refCreateArgs (Judging.admittedRef n) o, updateCap, rfl,
            Or.inr (Or.inr ⟨⟨o, rfl⟩, rfl⟩)⟩)

/-! ## The plan -/

theorem only_committed (root : String) (cfg : Config) (n : Nat) (tip : Commit) (c : Class)
    (out : List String) (record : ByteArray) (rh : String) (items : List Drop.Item) (d : Dirs) :
    Only (AdmitEv n) (Judging.committed root cfg n tip c out record rh items d) := by
  unfold Judging.committed
  refine only_bind ?_ fun _ => .pure _
  refine
    only_commitOn root _ _ _ _ (admitEv_grow (allows_simple n root).2.2.2.2.2.1)
      (admitEv_grow (allows_simple n root).2.2.2.2.2.2) (admitEv_file (by simp [GrowAdmitAllowed]))
      (admitEv_grow (by simp [GrowAdmitAllowed])) (admitEv_grow (by simp [GrowAdmitAllowed]))
      (fun _ => admitEv_grow (by simp [GrowAdmitAllowed]))
      (admitEv_grow (by simp [GrowAdmitAllowed])) (.pure _) ?_ ?_
  · intro st now next ops refs lines hd
    rcases decide_write hd with ⟨rfl, _⟩ | ⟨a, new, ha, rfl, _⟩
    · intro op hop
      cases hop
    · exact ops_allowed n root a ha d record new
  · intro st now next ops refs lines hd
    rcases decide_write hd with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩
    · intro name oid hm
      cases hm
    · exact refs_allowed root n tip c

theorem only_judged (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat)
    (a : Attempt) (tip : Commit) (idx : IndexFile) (hex : String) (items : List Drop.Item)
    (d : Dirs) (dir : String) (j : Admission.Judged) (hu : AdmitEv n (.grow (.unstage dir))) :
    Only (AdmitEv n) (Judging.judged sha root cfg n a tip idx hex items d dir j) := by
  unfold Judging.judged Judging.progress Start.unstageThen
  have hk :
    Only (AdmitEv n)
      (.step (.grow (.unstage dir)) fun _ =>
        Judging.committed root cfg n tip (Classify.classify a.target idx hex j) j.text.1
          (Judging.recordOf j.text.1 j.text.2.1) (sha (Judging.recordOf j.text.1 j.text.2.1)) items
          d) :=
    .step _ _ hu fun _ _ => only_committed root cfg n tip _ _ _ _ items d
  split
  · exact hk
  · exact .step _ _ (admitEv_err n _) fun _ _ => hk

theorem only_cloned (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat)
    (a : Attempt) (tip : Commit) (idx : IndexFile) (hex : String) (items : List Drop.Item)
    (d : Dirs) (u : String) (hu : PlainS u) :
    Only (AdmitEv n)
      (Judging.cloned sha root cfg n a tip idx hex items d (root ++ "/admit/" ++ u)) := by
  have hun : AdmitEv n (.grow (.unstage (root ++ "/admit/" ++ u))) :=
    admitEv_grow (allows_unstage n root u hu)
  have hgone {o : Outcome} :
    Only (AdmitEv n) (Start.unstageThen (root ++ "/admit/" ++ u) (.pure o)) := by
    unfold Start.unstageThen
    exact .step _ _ hun fun _ _ => .pure _
  unfold Judging.cloned Judging.gitRun
  dsimp only
  refine
    only_ask _ _ _ _ (admitEv_grow (allows_git (Or.inr ⟨root, u, hu, Or.inl rfl⟩))) hgone fun o =>
      ?_
  split
  · exact hgone
  · refine
      only_ask _ _ _ _ (admitEv_grow (allows_git (Or.inr ⟨root, u, hu, Or.inr ⟨_, rfl⟩⟩))) hgone
        fun o2 => ?_
    split
    · exact hgone
    · refine only_ask _ _ _ _ (admitEv_grow (allows_simple n root).2.2.2.2.1) hgone fun w => ?_
      split
      · exact
          only_bind (only_judge n sha _ _) fun j =>
            only_judged sha root cfg n a tip idx hex items d _ j hun
      · exact hgone

theorem only_staged (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat)
    (a : Attempt) (tip : Commit) (idx : IndexFile) (hex : String) (items : List Drop.Item)
    (d : Dirs) : ∀ s, Only (AdmitEv n) (Judging.staged sha root cfg n a tip idx hex items d s)
  | .error _ => .pure _
  | .ok u => by
    unfold Judging.staged
    dsimp only
    split
    · rename_i hu
      exact
        only_cloned sha root cfg n a tip idx hex items d u
          ((FvdepAudit.Grow.Rank.Proof.plainName_iff u).mp hu)
    · exact .pure _

theorem only_prepared (sha : ByteArray → String) (root : String) (cfg : Config) (n : Nat)
    (a : Attempt) (tip : Commit) (idx : IndexFile) (hex : String) :
    Only (AdmitEv n) (Judging.prepared sha root cfg n a tip idx hex) := by
  unfold Judging.prepared
  refine
    FvdepAudit.Grow.Overview.Proof.only_dirsOf root n _
      ⟨admitEv_grow (allows_list n root ["inputs"] (Or.inl rfl)),
        admitEv_grow (allows_list n root ["record"] (Or.inr (Or.inl rfl))),
        admitEv_grow (allows_list n root ["record", "files"] (Or.inr (Or.inr (Or.inl rfl))))⟩
      fun d => ?_
  refine
    FvdepAudit.Grow.Drop.Proof.only_intake sha root n _
      (admitEv_grow (allows_list n root ["drop"] (Or.inr (Or.inr (Or.inr rfl)))))
      (fun x => admitEv_file (allows_read n root x)) fun items => ?_
  refine
    only_floorThen root cfg.minFree _ _ (admitEv_grow (by simp [GrowAdmitAllowed]))
      (fun _ => .pure _) ?_
  exact
    only_ask _ _ _ _ (admitEv_grow (allows_simple n root).2.2.2.1) (.pure _)
      (only_staged sha root cfg n a tip idx hex items d)

theorem only_readInput (sha : ByteArray → String) (root : String) (n : Nat) (a : Attempt)
    (name : String) (cap : Nat) (k : ByteArray → Plan Outcome)
    (hr : AdmitEv n (.file (Overview.pathOf root (Judging.inputsRel n)) name cap))
    (hk : ∀ b, Only (AdmitEv n) (k b)) :
    Only (AdmitEv n) (Judging.readInput sha root n a name cap k) := by
  unfold Judging.readInput
  split
  · exact .pure _
  · refine .step _ _ hr fun r _ => ?_
    split
    · split
      · exact hk _
      · exact .pure _
    · exact .pure _
    · exact .pure _

theorem only_rehash (sha sha512 : ByteArray → String) (root : String) (n : Nat) (a : Attempt)
    (k : String → Plan Outcome) (hk : ∀ hex, Only (AdmitEv n) (k hex)) :
    Only (AdmitEv n) (Judging.rehash sha sha512 root n a k) := by
  unfold Judging.rehash
  refine
    only_readInput sha root n a "registry.json" _ _ (admitEv_file (allows_input n root).1) fun r =>
      ?_
  split
  · exact .pure _
  · refine
      only_readInput sha root n a "package.tgz" _ _ (admitEv_file (allows_input n root).2) fun t =>
        ?_
    split
    · exact hk _
    · exact .pure _

/-- G2 at a commit: the listing + the blob read alone. -/
theorem only_indexAt {α : Type} (n : Nat) (root what c : String) (k : String → IndexFile → α) :
    Only (AdmitEv n) (Base.indexAt root what c k) := by
  unfold Base.indexAt Base.git
  refine only_ask _ _ _ _ ?_ (.pure _) fun o => ?_
  · exact
      admitEv_grow
        (allows_git
          (Or.inl
            ⟨root, Base.listArgs c, Base.listCap, rfl,
              Or.inr (Or.inr (Or.inr (Or.inl ⟨⟨c, rfl⟩, rfl⟩)))⟩))
  split
  · exact .pure _
  · rename_i bl hbl
    refine only_ask _ _ _ _ ?_ (.pure _) fun o => ?_
    · exact
        admitEv_grow
          (allows_git
            (Or.inl
              ⟨root, Base.blobArgs (String.ofList (bl.oid.map Library.charOf)), bl.size, rfl,
                Or.inr
                  (Or.inr
                    (Or.inr (Or.inr ⟨⟨_, rfl⟩, FvdepAudit.Grow.Next.Proof.listOf_size hbl⟩)))⟩))
    split
    · exact .pure _
    · split
      · exact .pure _
      · exact .pure _

theorem only_checked (sha sha512 : ByteArray → String) (root : String) (cfg : Config) (n : Nat)
    (a : Attempt) (tip : Commit) :
    Only (AdmitEv n) (Judging.checked sha sha512 root cfg n a tip) := by
  unfold Judging.checked
  refine only_bind (only_indexAt n root "base" _ _) fun r => ?_
  cases r with
  | error o => exact .pure _
  | ok idx =>
    exact only_rehash sha sha512 root n a _ fun hex => only_prepared sha root cfg n a tip idx hex

theorem only_held (sha sha512 : ByteArray → String) (root : String) (cfg : Config) (n : Nat)
    (a : Attempt) : Only (AdmitEv n) (Judging.held sha sha512 root cfg n a) := by
  unfold Judging.held Judging.gitRun
  dsimp only
  refine .step _ _ (admitEv_grow (allows_simple n root).2.2.1) fun _ _ => ?_
  refine
    only_ask _ _ _ _ (admitEv_grow (allows_git (Or.inl ⟨root, _, 64, rfl, Or.inl ⟨rfl, rfl⟩⟩)))
      (.pure _) fun o => ?_
  split
  · exact .pure _
  · rename_i tip _
    refine
      only_ask _ _ _ _
        (admitEv_grow
          (allows_git (Or.inl ⟨root, _, 4096, rfl, Or.inr (Or.inl ⟨⟨_, _, rfl⟩, rfl⟩)⟩)))
        (.pure _) fun o2 => ?_
    split
    · exact .pure _
    · refine
        only_ask _ _ _ _
          (admitEv_grow
            (allows_git
              (Or.inl ⟨root, _, 16777216, rfl, Or.inr (Or.inr (Or.inl ⟨⟨_, _, rfl⟩, rfl⟩))⟩)))
          (.pure _) fun o3 => ?_
      split
      · exact .pure _
      · exact only_committed root cfg n tip _ _ _ _ _ _
      · exact only_checked sha sha512 root cfg n a tip

theorem only_locked (sha sha512 : ByteArray → String) (root : String) (cfg : Config) (n : Nat)
    (a : Attempt) : Only (AdmitEv n) (Judging.locked sha sha512 root cfg n a) := by
  unfold Judging.locked
  refine only_ask _ _ _ _ (admitEv_grow (allows_simple n root).1) (.pure _) fun l => ?_
  split
  · exact .pure _
  · exact .pure _
  · exact
      only_bind (only_held sha sha512 root cfg n a) fun _ =>
        .step _ _ (admitEv_grow (allows_simple n root).2.1) fun _ _ => .pure _

theorem only_fromState (sha sha512 : ByteArray → String) (root : String) (n : Nat) (st : State) :
    Only (AdmitEv n) (Judging.fromState sha sha512 root n st) := by
  unfold Judging.fromState
  refine
    only_withConfig root _ _ (admitEv_file (by simp [GrowAdmitAllowed])) (fun _ => .pure _)
      fun cfg => ?_
  refine only_ask _ _ _ _ (admitEv_grow (by simp [GrowAdmitAllowed])) (.pure _) fun now => ?_
  split
  · exact .pure _
  · split
    · exact .pure _
    · exact only_locked sha sha512 root _ n _

theorem only_run (sha sha512 : ByteArray → String) (root : String) (n : Nat) :
    Only (AdmitEv n) (Judging.run sha sha512 root n) := by
  unfold Judging.run
  refine .step _ _ (admitEv_file (by simp [GrowAdmitAllowed])) fun r _ => ?_
  split
  · split
    · exact .pure _
    · exact only_fromState sha sha512 root n _
    · exact only_fromState sha sha512 root n _
  · exact .pure _

/-- Every effect of `admit <n>` = one `GrowAdmitAllowed` names, every text write = escaped
lines. -/
theorem only_plan (sha sha512 : ByteArray → String) (n : Nat) :
    Only (AdmitEv n) (Judging.plan sha sha512 n) := by
  unfold Judging.plan
  refine
    only_bind
      (only_rooted true (admitEv_grow (by simp [GrowAdmitAllowed]))
        (fun _ => admitEv_grow (by simp [GrowAdmitAllowed])) fun _ =>
        admitEv_grow (by simp [GrowAdmitAllowed]))
      fun r => ?_
  split
  · exact only_bind (only_run sha sha512 _ n) (only_emit (admitEv_out n) (admitEv_err n))
  · exact only_emit (admitEv_out n) (admitEv_err n) _
  · exact only_emit (admitEv_out n) (admitEv_err n) _

/-- A5 + N2 (`growAdmitAllowed`): every effect of every run of `admit <n>`, completed or
interrupted, = one `GrowAdmitAllowed` names. -/
theorem grow_admit_allowed (sha sha512 : ByteArray → String) (n : Nat) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (Judging.plan sha sha512 n) evs r → ∀ x ∈ evs, GrowAdmitAllowed n x.1 :=
  fun hr x hx => (only_runs (only_plan sha sha512 n) hr x hx).1

/-- Interface §1's line rule for `admit` (`growAdmitLines`): every text write = lines, each ending
in LF, with no Unicode `Cc` character inside a line. -/
theorem grow_admit_lines (sha sha512 : ByteArray → String) (n : Nat) (evs : Evs)
    (r : Option UInt32) :
    Plan.Runs (Judging.plan sha sha512 n) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) := by
  intro hr x hx s hs
  obtain ⟨ms, rfl⟩ := (only_runs (only_plan sha sha512 n) hr x hx).2 s hs
  refine ⟨ms.map FvdepCore.Doc.escapeControls, ?_, ?_⟩
  · rw [List.map_map]
    rfl
  · intro l hl' c hc
    obtain ⟨m', _, rfl⟩ := List.mem_map.mp hl'
    exact
      FvdepAudit.Index.Command.Proof.isControl_false.mp
        (FvdepAudit.Index.Command.Proof.escapeControls_clean m' c hc)

end FvdepAudit.Grow.Judging.Proof

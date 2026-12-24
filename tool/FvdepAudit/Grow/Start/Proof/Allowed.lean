import FvdepAudit.Grow.Next.Proof.Allowed
import FvdepAudit.Grow.Start.Proof.Bridge

/-! Every effect of `fvdep-grow start` (contract `docs/contracts/U13-growth.md` A2, A3, F1, F3, G1,
G2, I2, I3, I7, N2): one `StartAllowed` names — G2's git reads, the registry + archive requests
into a staging directory under a root's `stage/`, the commit step's lock, reads, replace + sweep,
attempt `<n>`'s files + ref —, every text write = escaped lines (`startAllowed`, `startLines`); an
archive request's literals + a source archive's host (`archiveRequest`). -/

namespace FvdepAudit.Grow.Start.Proof

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Start FvdepCore.Ids FvdepCore.Index
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Rank.Spec FvdepAudit.Grow.Next.Spec
  FvdepAudit.Grow.Start.Spec FvdepAudit.Grow.Run.Proof FvdepAudit.Grow.Next.Proof

/-- An event fit for a `start` run: its effect allowed, a text write = escaped lines. -/
abbrev StartEv : FvdepCore.Eff → Prop := EvOf StartAllowed

/-! ## The allowed effects, one per kind -/

theorem allows_snapshot (root d : String) :
    StartAllowed (.file (root ++ "/rankings") (d ++ ".json") rankingCap) := by
  unfold StartAllowed
  exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨root, d, rfl⟩

theorem allows_git {e : FvdepCore.Eff} (h : GitReadS e) : StartAllowed e := by
  unfold StartAllowed
  exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h

theorem allows_unstage (root u : String) (hP : PlainS u) :
    StartAllowed (.grow (.unstage (root ++ "/stage/" ++ u))) := by
  unfold StartAllowed
  exact
    Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨root, u, rfl, hP⟩

theorem allows_registry (root u : String) (hP : PlainS u) (r : Req) :
    StartAllowed
      (.grow (.http (Registry.url r) Registry.cap Registry.secs (root ++ "/stage/" ++ u))) := by
  unfold StartAllowed
  exact
    Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨Registry.url r, root, u, rfl, registry_under r, hP⟩

theorem allows_archive (url root u : String) (hA : ArchiveUrlS url) (hP : PlainS u) :
    StartAllowed (.grow (.http url archiveCap archiveSecs (root ++ "/stage/" ++ u))) := by
  unfold StartAllowed
  exact
    Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨url, root, u, rfl, hA, hP⟩

theorem allows_answer (root u : String) (cap : Nat) (hP : PlainS u)
    (hc : cap = 16777216 ∨ cap = 268435456) :
    StartAllowed (.file (root ++ "/stage/" ++ u) Rank.answerName cap) := by
  unfold StartAllowed
  exact
    Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨root, u, cap, rfl, hP, hc⟩

theorem allows_lock (root : String) : StartAllowed (.grow (.lock (lockPath root))) := by
  unfold StartAllowed
  exact
    Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨root, rfl⟩

theorem allows_unlock (root : String) : StartAllowed (.grow (.unlock (lockPath root))) := by
  unfold StartAllowed
  exact
    Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨root, rfl⟩

theorem allows_remove (root : String) (k : Nat) :
    StartAllowed (.grow (.remove root ["attempts", toString k])) := by
  unfold StartAllowed
  exact
    Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨root, k, rfl⟩

theorem allows_mkdir (root : String) (k : Nat) (d : String)
    (hd : d = "inputs" ∨ d = "drop" ∨ d = "record") :
    StartAllowed (.grow (.mkdir root ["attempts", toString k, d])) := by
  unfold StartAllowed
  exact
    Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨root, k, d, rfl, hd⟩

theorem allows_put (root : String) (k : Nat) (n : String) (b : ByteArray) :
    StartAllowed (.grow (.put root ["attempts", toString k, "inputs"] n b)) := by
  unfold StartAllowed
  exact
    Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨root, k, n, b, rfl⟩

theorem allows_ref {e : FvdepCore.Eff} (h : RefGitS e) : StartAllowed e := by
  unfold StartAllowed
  exact
    Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <|
      Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl h

/-! ## The archives (I3, I7) -/

/-- I3: an archive URL its ecosystem's origin prefixes (`archives`' check passed) lies under it. -/
theorem tarball_under {e : Text.Eco} {t : String}
    (h : ¬(Text.afterPrefix (Registry.archiveOrigin e).toList t.toList).isNone = true) :
    ArchiveUrlS t := by
  have h2 : ∃ rest, t.toList = (Registry.archiveOrigin e).toList ++ rest :=
    Classical.byContradiction fun hc => h ((prefix_isNone _ _).mpr hc)
  obtain ⟨rest, hr⟩ := h2
  have ht : t = Registry.archiveOrigin e ++ String.ofList rest :=
    String.toList_inj.mp (by simp [String.toList_append, hr])
  cases e
  · exact ⟨_, Or.inl ht⟩
  · exact ⟨_, Or.inr (Or.inl ht)⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl ht))⟩

/-- I3: every GitHub source archive URL lies under `https://codeload.github.com/`. -/
theorem urlOf_codeload {ms : List (String × FvdepCore.Json.Value)} {u : String}
    (h : Source.urlOf ms = .ok u) : ∃ q, u = "https://codeload.github.com/" ++ q := by
  unfold Source.urlOf at h
  repeat'
    (first
      | (split at h)
      | (dsimp only at h))
  all_goals (cases h; try exact ⟨_, rfl⟩)

/-- I3: every source archive URL lies under GitHub's archive host or PyPI's file host. -/
theorem sourceOf_under {e : Text.Eco} {ms : List (String × FvdepCore.Json.Value)} {u : String}
    (h : Source.sourceOf e ms = .ok u) :
    ∃ q,
      u = "https://codeload.github.com/" ++ q ∨
        u = "https://files.pythonhosted.org/packages/" ++ q := by
  cases e with
  | npm =>
    obtain ⟨q, hq⟩ := urlOf_codeload h
    exact ⟨q, Or.inl hq⟩
  | crates => cases h
  | pypi =>
    unfold Source.sourceOf Source.sdistOf at h
    dsimp only at h
    split at h
    · split at h
      · rename_i hc
        cases h
        obtain ⟨rest, hr⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp hc).1
        have hl := (FvdepAudit.Grow.Text.Proof.afterPrefix_iff _ _ _).mp hr
        exact
          ⟨String.ofList rest,
            Or.inr
              (String.toList_inj.mp (by simpa [String.toList_append, Source.pythonFiles] using hl))⟩
      · cases h
    · cases h

/-- I3 + I7 (`archiveRequest`): an archive request = one `Rank.request` of 256 MiB, 300 s, status
200 alone; a source archive's URL lies under `https://codeload.github.com/` or PyPI's file host. -/
theorem archive_request :
    Start.archiveCap = 268435456 ∧
      Start.archiveSecs = 300 ∧
      Start.archiveAccepts = [200] ∧
      (∀ dir url : String, Start.archive dir url = Rank.request 268435456 300 [200] dir url) ∧
      ∀ (e : Text.Eco) (ms : List (String × FvdepCore.Json.Value)) (u : String),
        Source.sourceOf e ms = .ok u →
          ∃ q,
            u = "https://codeload.github.com/" ++ q ∨
              u = "https://files.pythonhosted.org/packages/" ++ q :=
  ⟨rfl, rfl, rfl, fun _ _ => rfl, fun _ _ _ h => sourceOf_under h⟩

theorem source_archive {e : Text.Eco} {ms : List (String × FvdepCore.Json.Value)} {u : String}
    (h : Source.sourceOf e ms = .ok u) : ArchiveUrlS u := by
  obtain ⟨q, hq | hq⟩ := sourceOf_under h
  · exact ⟨q, Or.inr (Or.inr (Or.inr hq))⟩
  · exact ⟨q, Or.inr (Or.inr (Or.inl hq))⟩

theorem only_archive (dir url : String)
    (hh : StartEv (.grow (.http url archiveCap archiveSecs dir)))
    (hf : StartEv (.file dir Rank.answerName archiveCap)) : Only StartEv (archive dir url) :=
  FvdepAudit.Grow.Rank.Proof.only_request _ _ _ dir url hh hf

theorem only_archives (sha sha512 : ByteArray → String) (dir : String) (r : Req)
    (doc : Registry.Doc)
    (hh : ∀ url, ArchiveUrlS url → StartEv (.grow (.http url archiveCap archiveSecs dir)))
    (hf : StartEv (.file dir Rank.answerName archiveCap)) :
    Only StartEv (archives sha sha512 dir r doc) := by
  unfold archives
  split
  · exact .pure _
  · rename_i hn
    refine only_bind (only_archive dir _ (hh _ (tarball_under hn)) hf) fun a => ?_
    split
    · exact .pure _
    · split
      · exact .pure _
      · dsimp only
        split
        · exact .pure _
        · rename_i u hu
          refine only_bind (only_archive dir u (hh u (source_archive hu)) hf) fun b => ?_
          split
          · exact .pure _
          · exact .pure _

/-! ## The commit (A2, A3) -/

/-- A3: a write `decide` returns = attempt `st.next`'s files (`Start.ops`) + its ref at the base. -/
theorem decide_write {root : String} {cfg : Config} {p : Pick} {base : Commit} {s : Staged}
    {st : State} {now : Nat} {next : State} {ops : List Op} {refs : List RefOp} {out : List String}
    (h : Start.decide root cfg p base s st now = .write next ops refs out) :
    ops = Start.ops st.next s ∧ refs = [.create (refName st.next) (toString base)] := by
  unfold Start.decide at h
  split at h
  · cases h
  · cases h
  · cases h
  · cases h
  · split at h
    · cases h
      exact ⟨rfl, rfl⟩
    · cases h

theorem ops_allowed (root : String) (n : Nat) (s : Staged) :
    ∀ op ∈ Start.ops n s, StartEv (.grow (opEff root op)) := by
  intro op hop
  simp only [Start.ops, List.cons_append, List.nil_append, List.mem_cons, List.mem_map] at hop
  rcases hop with rfl | rfl | rfl | rfl | ⟨g, _, rfl⟩
  · exact evOf_grow (allows_remove root n)
  · exact evOf_grow (allows_mkdir root n "inputs" (Or.inl rfl))
  · exact evOf_grow (allows_mkdir root n "drop" (Or.inr (Or.inl rfl)))
  · exact evOf_grow (allows_mkdir root n "record" (Or.inr (Or.inr rfl)))
  · exact evOf_grow (allows_put root n g.name g.bytes)

theorem refs_allowed (root : String) (n : Nat) (oid : String) :
    ∀ name o,
      RefOp.create name o ∈ [RefOp.create (refName n) oid] → RefEffs StartEv root name o := by
  intro name o h
  simp only [List.mem_singleton, RefOp.create.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1, h2]
  refine ⟨?_, fun o' => ?_, ?_⟩
  · exact evOf_grow (allows_ref ⟨root, n, refListArgs (refName n), refCap, rfl, Or.inl ⟨rfl, rfl⟩⟩)
  · exact
      evOf_grow
        (allows_ref
          ⟨root, n, refDeleteArgs (refName n) o', updateCap, rfl, Or.inr (Or.inl ⟨⟨o', rfl⟩, rfl⟩)⟩)
  · exact
      evOf_grow
        (allows_ref
          ⟨root, n, refCreateArgs (refName n) oid, updateCap, rfl,
            Or.inr (Or.inr ⟨⟨oid, rfl⟩, rfl⟩)⟩)

theorem only_committed (root : String) (cfg : Config) (s0 : FvdepCore.Project.FileObs)
    (base : Commit) (p : Pick) (changed : Plan Outcome) (hc : Only StartEv changed) :
    ∀ r, Only StartEv (committed root cfg s0 base p changed r)
  | .error _ => .pure _
  | .ok s =>
    only_commitOn root _ _ _ _ (evOf_grow (allows_lock root)) (evOf_grow (allows_unlock root))
      (evOf_file (by simp [StartAllowed])) (evOf_grow (by simp [StartAllowed]))
      (fun _ => evOf_grow (by simp [StartAllowed])) (fun _ => evOf_grow (by simp [StartAllowed]))
      (fun _ => evOf_grow (by simp [StartAllowed])) hc
      (fun st _ _ _ _ _ hd => by
        rw [(decide_write hd).1]
        exact ops_allowed root st.next s)
      (fun st _ _ _ _ _ hd => by
        rw [(decide_write hd).2]
        exact refs_allowed root st.next (toString base))

/-! ## The rounds -/

theorem only_readPair (root : String) : Only StartEv (Base.readPair root) :=
  only_mono (readWith_git root _) fun _ h =>
    ⟨allows_git ⟨root, h⟩, fun s hs => by
      obtain ⟨_, _, rfl, _⟩ := h
      rcases hs with hs | hs <;> cases hs⟩

theorem only_picked (sha sha512 : ByteArray → String) (root : String) (cfg : Config)
    (s0 : FvdepCore.Project.FileObs) (base : Commit) (now : Nat) (u : String) (hP : PlainS u)
    (onChanged : Answers → Plan Outcome) (hc : ∀ a, Only StartEv (onChanged a))
    (d : Out Registry.Doc × Answers) :
    Only StartEv (picked sha sha512 root cfg s0 base now (root ++ "/stage/" ++ u) onChanged d) := by
  have hun : StartEv (.grow (.unstage (root ++ "/stage/" ++ u))) :=
    evOf_grow (allows_unstage root u hP)
  unfold picked
  split
  · refine
      only_bind
        (only_archives sha sha512 _ _ _ (fun url hA => evOf_grow (allows_archive url root u hA hP))
          (evOf_file (allows_answer root u _ hP (Or.inr rfl))))
        fun r => ?_
    exact .step _ _ hun fun _ _ => only_committed root cfg s0 base _ _ (hc _) r
  · exact .step _ _ hun fun _ _ => .pure _

theorem only_stagedIn (sha sha512 : ByteArray → String) (root : String) (cfg : Config)
    (s0 : FvdepCore.Project.FileObs) (base : Commit) (b : IndexFile) (now : Nat)
    (sel : Sel Registry.Doc) (onChanged : Answers → Plan Outcome)
    (hc : ∀ a, Only StartEv (onChanged a)) :
    ∀ x, Only StartEv (stagedIn sha sha512 root cfg s0 base b now sel onChanged x)
  | .error _ => .pure _
  | .ok u => by
    simp only [stagedIn]
    split
    · rename_i hp
      have hP := (plain_iff u).mp hp
      exact
        only_bind
          (only_drive _ b (fun r => evOf_grow (allows_registry root u hP r))
            (evOf_file (allows_answer root u _ hP (Or.inl rfl))) sel [])
          (only_picked sha sha512 root cfg s0 base now u hP onChanged hc)
    · exact .pure _

theorem only_staged (sha sha512 : ByteArray → String) (root : String) (cfg : Config)
    (s0 : FvdepCore.Project.FileObs) (base : Commit) (b : IndexFile) (now : Nat)
    (sel : Sel Registry.Doc) (onChanged : Answers → Plan Outcome)
    (hc : ∀ a, Only StartEv (onChanged a)) :
    Only StartEv (staged sha sha512 root cfg s0 base b now sel onChanged) := by
  unfold staged
  exact
    only_floorThen root _ _ _ (evOf_grow (by simp [StartAllowed])) (fun _ => .pure _)
      (only_ask _ _ _ _ (evOf_grow (by simp [StartAllowed])) (.pure _)
        (only_stagedIn sha sha512 root cfg s0 base b now sel onChanged hc))

theorem only_based (sha sha512 : ByteArray → String) (root : String) (cfg : Config)
    (s0 : FvdepCore.Project.FileObs) (now : Nat) (sel : Sel Registry.Doc)
    (onChanged : Answers → Plan Outcome) (hc : ∀ a, Only StartEv (onChanged a)) :
    ∀ r, Only StartEv (based sha sha512 root cfg s0 now sel onChanged r)
  | .error _ => .pure _
  | .ok (c, b) => by
    simp only [based]
    split
    · exact .pure _
    · split
      · split
        · exact only_staged sha sha512 root cfg s0 _ b now _ onChanged hc
        · exact .pure _
      · exact only_staged sha sha512 root cfg s0 _ b now _ onChanged hc

theorem only_selected (sha sha512 : ByteArray → String) (root : String) (cfg : Config)
    (s0 : FvdepCore.Project.FileObs) (st : State) (snap : Option Snapshot) (now : Nat)
    (memo : Answers) (onChanged : Answers → Plan Outcome) (hc : ∀ a, Only StartEv (onChanged a)) :
    Only StartEv (selected sha sha512 root cfg s0 st snap now memo onChanged) := by
  unfold selected
  split
  · exact .pure _
  · exact only_bind (only_readPair root) (only_based sha sha512 root cfg s0 now _ onChanged hc)

theorem only_fromState (sha sha512 : ByteArray → String) (root : String) (memo : Answers)
    (onChanged : Answers → Plan Outcome) (hc : ∀ a, Only StartEv (onChanged a))
    (s0 : FvdepCore.Project.FileObs) (st : State) :
    Only StartEv (fromState sha sha512 root memo onChanged s0 st) := by
  unfold fromState
  split
  · refine
      only_withConfig root _ _ (evOf_file (by simp [StartAllowed])) (fun _ => .pure _) fun cfg => ?_
    refine
      only_withSnapshot sha root st _ (fun d => evOf_file (allows_snapshot root d)) fun snap => ?_
    exact
      only_clockThen st _ _ (evOf_grow (by simp [StartAllowed])) (fun _ => .pure _) fun now =>
        only_selected sha sha512 root cfg s0 st snap now memo onChanged hc
  · exact .pure _

theorem only_round (sha sha512 : ByteArray → String) (root : String) (memo : Answers)
    (onChanged : Answers → Plan Outcome) (hc : ∀ a, Only StartEv (onChanged a)) :
    Only StartEv (round sha sha512 root memo onChanged) := by
  unfold round
  exact
    only_withState root _ _ (evOf_file (by simp [StartAllowed])) (fun _ => .pure _) fun s0 st =>
      only_fromState sha sha512 root memo onChanged hc s0 st

/-- Every effect of `start` = one `StartAllowed` names, every text write = escaped lines. -/
theorem only_plan (sha sha512 : ByteArray → String) : Only StartEv (Start.plan sha sha512) := by
  unfold Start.plan
  exact
    only_overRoot true _ _ (evOf_grow (by simp [StartAllowed]))
      (fun _ => evOf_grow (by simp [StartAllowed])) (fun _ _ => evOf_grow (by simp [StartAllowed]))
      (evOf_out fun _ => by simp [StartAllowed]) (evOf_err fun _ => by simp [StartAllowed])
      (fun _ => .pure _) fun root =>
      only_round sha sha512 root [] _ fun ans => only_round sha sha512 root ans _ fun _ => .pure _

/-- N2 (`startAllowed`): every effect of every run of `start`, completed or interrupted, = one
`StartAllowed` names. -/
theorem start_allowed (sha sha512 : ByteArray → String) (evs : Evs) (r : Option UInt32) :
    Plan.Runs (Start.plan sha sha512) evs r → ∀ x ∈ evs, StartAllowed x.1 :=
  only_allowed (only_plan sha sha512)

/-- Interface §1's line rule for `start` (`startLines`): every text write = lines, each ending in
LF, with no Unicode `Cc` character inside a line. -/
theorem start_lines (sha sha512 : ByteArray → String) (evs : Evs) (r : Option UInt32) :
    Plan.Runs (Start.plan sha sha512) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) :=
  fun hr => only_lines (only_plan sha sha512) hr

end FvdepAudit.Grow.Start.Proof

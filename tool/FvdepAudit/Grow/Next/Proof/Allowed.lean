import FvdepAudit.Grow.Next.Proof.Only

/-! Every effect of `fvdep-grow next` (contract `docs/contracts/U13-growth.md` C3, G1, G2, I5, I7,
N2): one `NextAllowed` names — read-only, each registry request to `https://registry.npmjs.org/`
(16 MiB, 60 s) into a staging directory under a root, each git run one of G2's three reads under
G1's options —, every text write = escaped lines. -/

namespace FvdepAudit.Grow.Next.Proof

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Next FvdepCore.Index
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Rank.Spec FvdepAudit.Grow.Next.Spec
  FvdepAudit.Grow.Run.Proof

/-- An event fit for a `next` run: its effect allowed, a text write = escaped lines. -/
abbrev NextEv : FvdepCore.Eff → Prop := EvOf NextAllowed

theorem allowed_gitRead {e : FvdepCore.Eff} (h : GitReadS e) : NextAllowed e := by
  unfold NextAllowed
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))

theorem allowed_snapshot (root d : String) :
    NextAllowed (.file (root ++ "/rankings") (d ++ ".json") rankingCap) := by
  unfold NextAllowed
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨root, d, rfl⟩))))

theorem allowed_unstage (root u : String) (hP : PlainS u) :
    NextAllowed (.grow (.unstage (root ++ "/stage/" ++ u))) := by
  unfold NextAllowed
  exact
    Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨root, u, rfl, hP⟩))))))))

theorem allowed_http (root u : String) (hP : PlainS u) (r : Req) :
    NextAllowed
      (.grow (.http (Registry.url r) Registry.cap Registry.secs (root ++ "/stage/" ++ u))) := by
  unfold NextAllowed
  refine
    Or.inr
      (Or.inr
        (Or.inr
          (Or.inr
            (Or.inr
              (Or.inr
                (Or.inr
                  (Or.inr
                    (Or.inr
                      (Or.inl
                        ⟨Rank.transport r.pkg ++ "/" ++ r.ver.getD "latest", root, u, ?_,
                          hP⟩)))))))))
  simp [Registry.url, Registry.origin, Registry.cap, Registry.secs, String.append_assoc]

theorem allowed_answer (root u : String) (hP : PlainS u) :
    NextAllowed (.file (root ++ "/stage/" ++ u) Rank.answerName Registry.cap) := by
  unfold NextAllowed
  exact
    Or.inr
      (Or.inr
        (Or.inr
          (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨root, u, rfl, hP⟩))))))))))

/-- G2: a listed `index.json`'s size is at most 1 MiB. -/
theorem indexEntry_size {what c : String} {es : List Library.TreeEntry} {bl : Library.Blob}
    (h : Base.indexEntry what c es = .ok bl) : bl.size ≤ 1048576 := by
  unfold Base.indexEntry at h
  rcases es with _ | ⟨e, _ | ⟨e', es⟩⟩
  · cases h
  · simp only at h
    by_cases h1 : (e.path != "index.json") = true
    · simp [h1] at h
    · by_cases h2 : (e.kind == .blob && e.mode == Library.modeFile) = true
      · rcases hs : e.size with _ | n
        · simp [h1, h2, hs] at h
        · by_cases hn : n ≤ Base.indexCap
          · simp [h1, h2, hs, hn] at h
            subst h
            simpa [Base.indexCap] using hn
          · simp [h1, h2, hs, hn] at h
      · simp [h1, h2] at h
  · cases h

/-- G2: the blob `cat-file` reads = a listed one of at most 1 MiB. -/
theorem listOf_size {root what c : String} {o : GitObs} {bl : Library.Blob}
    (h : Base.listOf root what c o = .ok bl) : bl.size ≤ 1048576 := by
  unfold Base.listOf at h
  split at h
  · cases h
  · split at h
    · exact indexEntry_size h
    · cases h
  · cases h

/-- G1 + G2: every effect of an index read at a commit (any role, any continuation `k`) = one of
G2's listing + blob reads under G1's options at the read's own root. -/
theorem indexAt_git {α : Type} (root what c : String) (k : String → IndexFile → α) :
    Only (GitReadAt root) (Base.indexAt root what c k) := by
  unfold Base.indexAt Base.git
  refine only_ask _ _ _ _ ?_ (.pure _) fun o => ?_
  · exact ⟨Base.listArgs c, Base.listCap, rfl, Or.inr (Or.inl ⟨⟨c, rfl⟩, rfl⟩)⟩
  split
  · exact .pure _
  · rename_i bl hbl
    refine only_ask _ _ _ _ ?_ (.pure _) fun o => ?_
    · exact
        ⟨Base.blobArgs (String.ofList (bl.oid.map Library.charOf)), bl.size, rfl,
          Or.inr (Or.inr ⟨⟨_, rfl⟩, listOf_size hbl⟩)⟩
    split
    · exact .pure _
    · split
      · exact .pure _
      · exact .pure _

/-- G1 + G2: every effect of a base read (any continuation `k` over `main`'s commit + its index)
= one of G2's three git reads under G1's options at the read's own root. -/
theorem readWith_git {α : Type} (root : String) (k : String → IndexFile → α) :
    Only (GitReadAt root) (Base.readWith root k) := by
  unfold Base.readWith Base.git
  refine only_ask _ _ _ _ ?_ (.pure _) fun o => ?_
  · exact ⟨Base.mainArgs, Base.mainCap, rfl, Or.inl ⟨rfl, rfl⟩⟩
  split
  · exact .pure _
  · exact indexAt_git root "main" _ k

/-- `next`'s base read (`readWith_git` at the index alone). -/
theorem read_git (root : String) : Only (GitReadAt root) (Base.read root) := readWith_git root _

/-- G1 + G2 (`baseAllowed`): every effect of every run of a base read, completed or interrupted,
whatever its continuation (`next`'s index alone, `start`'s commit + index), = one of G2's three
git reads under G1's options at the read's own root. -/
theorem base_allowed {α : Type} (root : String) (k : String → FvdepCore.Index.IndexFile → α)
    (evs : FvdepAudit.Grow.Run.Spec.Evs) (r : Option (Except FvdepCore.Grow.Outcome α)) :
    Plan.Runs (FvdepCore.Grow.Base.readWith root k) evs r → ∀ x ∈ evs, GitReadAt root x.1 :=
  fun hr x hx => only_runs (readWith_git root k) hr x hx

/-- The base read's effects as `next`'s events (`read_git`: a git run writes no text). -/
theorem only_read (root : String) : Only NextEv (Base.read root) :=
  only_mono (read_git root) fun _ h =>
    ⟨allowed_gitRead ⟨root, h⟩, fun s hs => by
      obtain ⟨_, _, rfl, _⟩ := h
      rcases hs with hs | hs <;> cases hs⟩

/-- I1 + I5 + I7 (`registryRequest`): every registry request's URL lies under
`https://registry.npmjs.org/`; its cap = 16 MiB, its time = 60 s, its accepted statuses = 200 +
404; a 404 answers unavailable whatever its bytes. -/
theorem registry_request :
    (∀ r : FvdepCore.Grow.Req,
        ∃ q, FvdepCore.Grow.Registry.url r = "https://registry.npmjs.org/" ++ q) ∧
      FvdepCore.Grow.Registry.cap = 16777216 ∧
      FvdepCore.Grow.Registry.secs = 60 ∧
      FvdepCore.Grow.Registry.accepts = [200, 404] ∧
      ∀ (pkg : String) (b : ByteArray), FvdepCore.Grow.Registry.answerOf pkg 404 b = .unavailable :=
  ⟨fun r =>
    ⟨Rank.transport r.pkg ++ "/" ++ r.ver.getD "latest", by
      simp [Registry.url, Registry.origin, String.append_assoc]⟩,
    rfl, rfl, rfl, fun _ _ => by simp [Registry.answerOf]⟩

/-- Every effect of `next` = one `NextAllowed` names, every text write = escaped lines. -/
theorem only_plan (sha : ByteArray → String) (json : Bool) : Only NextEv (Next.plan sha json) := by
  unfold Next.plan
  exact
    only_planWith sha Base.read json (fun _ => evOf_outBytes (by simp [NextAllowed]))
      (evOf_grow (by simp [NextAllowed])) (fun _ => evOf_grow (by simp [NextAllowed]))
      (evOf_out fun _ => by simp [NextAllowed]) (evOf_err fun _ => by simp [NextAllowed])
      (fun _ => evOf_file (by simp [NextAllowed])) (fun _ => evOf_file (by simp [NextAllowed]))
      (fun root d => evOf_file (allowed_snapshot root d)) (evOf_grow (by simp [NextAllowed]))
      only_read (fun _ => evOf_grow (by simp [NextAllowed]))
      (fun root u hP => evOf_grow (allowed_unstage root u hP))
      (fun root u hP r => evOf_grow (allowed_http root u hP r)) fun root u hP =>
      evOf_file (allowed_answer root u hP)

/-- N2 (`nextAllowed`): every effect of every run of `next`, completed or interrupted, = one
`NextAllowed` names. -/
theorem next_allowed (sha : ByteArray → String) (json : Bool) (evs : Evs) (r : Option UInt32) :
    Plan.Runs (Next.plan sha json) evs r → ∀ x ∈ evs, NextAllowed x.1 :=
  only_allowed (only_plan sha json)

/-- Interface §1's line rule for `next` (`nextLines`): every text write = lines, each ending in LF,
with no Unicode `Cc` character inside a line. -/
theorem next_lines (sha : ByteArray → String) (json : Bool) (evs : Evs) (r : Option UInt32) :
    Plan.Runs (Next.plan sha json) evs r →
      ∀ x ∈ evs,
        ∀ s,
          (x.1 = .out s ∨ x.1 = .err s) →
            ∃ ls : List String,
              s = String.join (ls.map (· ++ "\n")) ∧
                ∀ l ∈ ls, ∀ c ∈ l.toList, ¬(c.toNat < 32 ∨ 127 ≤ c.toNat ∧ c.toNat ≤ 159) :=
  fun hr => only_lines (only_plan sha json) hr

end FvdepAudit.Grow.Next.Proof

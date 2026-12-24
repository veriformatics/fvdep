import FvdepAudit.Grow.Move.Proof.Step
import FvdepAudit.Grow.Next.Proof.Sel
import FvdepAudit.Grow.Start.Spec
import FvdepAudit.Grow.Text.Proof

/-! `fvdep-grow start`'s pieces against the spec (contract `docs/contracts/U13-growth.md` A3, E6,
I3): the premise check (`sameObs` = `sameS`), the decision over a staged value (`decide` =
`decideS`), the archives (`archives` = `ArchivesS`, the staged value `stagedOf` of its
outcome), a drive's recorded answers (`memoS`). -/

namespace FvdepAudit.Grow.Start.Proof

open FvdepCore FvdepCore.Grow FvdepCore.Grow.Start FvdepCore.Ids FvdepCore.Index
open FvdepAudit.Grow.Run.Spec FvdepAudit.Grow.Start.Spec FvdepAudit.Grow.Next.Spec
  FvdepAudit.Grow.Select.Spec FvdepAudit.Grow.Move.Spec FvdepAudit.Grow.Run.Proof

theorem runs_pureV {α : Type} (a b : α) (evs : Evs) :
    Plan.Runs (Plan.pure a) evs (some b) ↔ evs = [] ∧ b = a := by
  simp only [Plan.runs_pure_iff, Option.some.injEq, eq_comm]

/-- A3's premise check = `sameS`. -/
theorem sameObs_eq (s o : FvdepCore.Project.FileObs) : sameObs s o = sameS s o := by
  cases o with
  | absent => cases s <;> rfl
  | bytes b =>
    cases s with
    | bytes a =>
      show (a.data == b.data) = decide (a.data.toList = b.data.toList)
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, Array.toList_inj]
    | absent => rfl
    | nonregular k => rfl
    | tooLarge => rfl
    | fault why => rfl
  | nonregular k => cases s <;> rfl
  | tooLarge => cases s <;> rfl
  | fault why => cases s <;> rfl

theorem inputs_staged (sha : ByteArray → String) (now : Nat) (r : Req) (doc : Registry.Doc)
    (pkg : ByteArray) (src : SrcS) :
    (stagedS sha r doc pkg src).inputs now = inputsS sha now r doc pkg src := by cases src <;> rfl

theorem ops_staged (sha : ByteArray → String) (n : Nat) (r : Req) (doc : Registry.Doc)
    (pkg : ByteArray) (src : SrcS) : ops n (stagedS sha r doc pkg src) = opsS n r doc pkg src := by
  cases src <;> rfl

/-- A3's decision over the staged value of the spec's components = `decideS`. -/
theorem decide_staged (sha : ByteArray → String) (root : String) (cfg : Config) (p : Pick)
    (base : Commit) (r : Req) (doc : Registry.Doc) (pkg : ByteArray) (src : SrcS) (st : State)
    (now : Nat) :
    Start.decide root cfg p base (stagedS sha r doc pkg src) st now =
      decideS sha root cfg p base r doc pkg src st now := by
  simp only [Start.decide, decideS, FvdepAudit.Grow.Move.Proof.step_eq, inputs_staged, ops_staged,
    refName]
  cases stepS cfg st now (.start p base (inputsS sha now r doc pkg src)) with
  | error e => cases e <;> rfl
  | ok next =>
    dsimp only
    cases next.attempts.getLast? <;> rfl

/-! ## The archives -/

theorem prefix_isNone (p s : List Char) :
    (Text.afterPrefix p s).isNone = true ↔ ¬∃ rest, s = p ++ rest := by
  rw [Option.isNone_iff_eq_none]
  constructor
  · rintro h ⟨rest, hr⟩
    rw [(FvdepAudit.Grow.Text.Proof.afterPrefix_iff p s rest).mpr hr] at h
    cases h
  · intro h
    cases e : Text.afterPrefix p s with
    | none => rfl
    | some rest => exact absurd ⟨rest, (FvdepAudit.Grow.Text.Proof.afterPrefix_iff p s rest).mp e⟩ h

/-- The source archive after the package: its URL's refusal = absent, no request; else one archive
request — a failure = absent naming why, the URL kept. -/
theorem runs_source (sha : ByteArray → String) (dir : String) (r : Req) (doc : Registry.Doc)
    (pkg : ByteArray) (evs : Evs) (y : Except Outcome Staged) :
    Plan.Runs
        (match Source.sourceOf r.eco doc.members with
        | .error why =>
          Plan.pure
            (Except.ok
              (⟨⟨"registry.json", Registry.url r, doc.bytes, sha doc.bytes⟩,
                  ⟨Registry.file r.eco, doc.tarball, pkg, sha pkg⟩, .error (why, none)⟩ :
                Staged))
        | .ok u =>
          (archive dir u).bind fun
            | .error c =>
              Plan.pure
                (Except.ok
                  (⟨⟨"registry.json", Registry.url r, doc.bytes, sha doc.bytes⟩,
                      ⟨Registry.file r.eco, doc.tarball, pkg, sha pkg⟩,
                      .error (Source.fetchText c, some u)⟩ :
                    Staged))
            | .ok b =>
              Plan.pure
                (Except.ok
                  (⟨⟨"registry.json", Registry.url r, doc.bytes, sha doc.bytes⟩,
                      ⟨Registry.file r.eco, doc.tarball, pkg, sha pkg⟩,
                      .ok ⟨"source.tar.gz", u, b, sha b⟩⟩ :
                    Staged)))
        evs (some y) ↔
      ∃ src,
        (match Source.sourceOf r.eco doc.members with
          | .error why => evs = [] ∧ src = SrcS.absent why none
          | .ok u =>
            ∃ a₂,
              Plan.Runs (archive dir u) evs (some a₂) ∧
                match a₂ with
                | .error c => src = .absent (Source.fetchText c) (some u)
                | .ok b => src = .stored u b) ∧
          y = .ok (stagedS sha r doc pkg src) := by
  cases Source.sourceOf r.eco doc.members with
  | error why =>
    dsimp only
    rw [runs_pureV]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨.absent why none, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨src, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩
  | ok u =>
    dsimp only
    constructor
    · intro h
      have h' := (Plan.runs_bind_some ..).mp h
      obtain ⟨e₁, e₂, a₂, rfl, h₁, h₂⟩ := h'
      cases a₂ with
      | error c =>
        obtain ⟨rfl, rfl⟩ := (runs_pureV _ _ _).mp h₂
        refine ⟨.absent (Source.fetchText c) (some u), ⟨.error c, ?_, rfl⟩, rfl⟩
        simpa using h₁
      | ok b =>
        obtain ⟨rfl, rfl⟩ := (runs_pureV _ _ _).mp h₂
        refine ⟨.stored u b, ⟨.ok b, ?_, rfl⟩, rfl⟩
        simpa using h₁
    · rintro ⟨src, ⟨a₂, h₁, hs⟩, rfl⟩
      refine (Plan.runs_bind_some ..).mpr ⟨evs, [], a₂, by simp, h₁, ?_⟩
      cases a₂ with
      | error c =>
        subst hs
        exact (runs_pureV _ _ _).mpr ⟨rfl, rfl⟩
      | ok b =>
        subst hs
        exact (runs_pureV _ _ _).mpr ⟨rfl, rfl⟩

/-- I3: `archives` = `ArchivesS`, its value the staged value of the spec's outcome. -/
theorem runs_archives (sha sha512 : ByteArray → String) (dir : String) (r : Req)
    (doc : Registry.Doc) (evs : Evs) (y : Except Outcome Staged) :
    Plan.Runs (archives sha sha512 dir r doc) evs (some y) ↔
      ∃ x, ArchivesS sha sha512 dir r doc evs x ∧ y = stagedOf sha r doc x := by
  unfold archives ArchivesS
  by_cases hp : ∃ rest, doc.tarball.toList = (Registry.archiveOrigin r.eco).toList ++ rest
  · have hn :
      (Text.afterPrefix (Registry.archiveOrigin r.eco).toList doc.tarball.toList).isNone =
        false := by
      cases e :
        (Text.afterPrefix (Registry.archiveOrigin r.eco).toList doc.tarball.toList).isNone with
      | false => rfl
      | true => exact absurd hp ((prefix_isNone _ _).mp e)
    simp only [hn, Bool.false_eq_true, ↓reduceIte, hp, not_true_eq_false, false_and, true_and,
      false_or]
    constructor
    · intro h
      obtain ⟨e₁, e₂, a, rfl, h₁, h₂⟩ := (Plan.runs_bind_some ..).mp h
      cases a with
      | error c =>
        obtain ⟨rfl, rfl⟩ := (runs_pureV _ _ _).mp h₂
        exact
          ⟨.error (refusal [Rank.fetchLine doc.tarball c]), ⟨e₁, [], .error c, rfl, h₁, rfl, rfl⟩,
            rfl⟩
      | ok pkg =>
        dsimp only at h₂
        by_cases hd : Registry.identity sha sha512 r.eco pkg = doc.digest
        · have hb : (Registry.identity sha sha512 r.eco pkg != doc.digest) = false := by simp [hd]
          simp only [hb, Bool.false_eq_true, ↓reduceIte] at h₂
          obtain ⟨src, hsrc, rfl⟩ := (runs_source sha dir r doc pkg e₂ y).mp h₂
          refine ⟨.ok (pkg, src), ⟨e₁, e₂, .ok pkg, rfl, h₁, Or.inr ⟨hd, ?_⟩⟩, rfl⟩
          cases hu : Source.sourceOf r.eco doc.members with
          | error why =>
            rw [hu] at hsrc
            obtain ⟨rfl, rfl⟩ := hsrc
            exact ⟨rfl, rfl⟩
          | ok u =>
            rw [hu] at hsrc
            obtain ⟨a₂, h₃, hs⟩ := hsrc
            refine ⟨a₂, h₃, ?_⟩
            cases a₂ with
            | error c =>
              subst hs
              rfl
            | ok b =>
              subst hs
              rfl
        · have hb : (Registry.identity sha sha512 r.eco pkg != doc.digest) = true := by simp [hd]
          simp only [hb, ↓reduceIte] at h₂
          obtain ⟨rfl, rfl⟩ := (runs_pureV _ _ _).mp h₂
          exact
            ⟨.error (refusal [Rank.fetchLine doc.tarball integrityText]),
              ⟨e₁, [], .ok pkg, rfl, h₁, Or.inl ⟨hd, rfl, rfl⟩⟩, rfl⟩
    · rintro ⟨x, ⟨e₁, e₂, a, rfl, h₁, ha⟩, rfl⟩
      refine (Plan.runs_bind_some ..).mpr ⟨e₁, e₂, a, rfl, h₁, ?_⟩
      cases a with
      | error c =>
        obtain ⟨rfl, rfl⟩ := ha
        exact (runs_pureV _ _ _).mpr ⟨rfl, rfl⟩
      | ok pkg =>
        dsimp only
        rcases ha with ⟨hd, rfl, rfl⟩ | ⟨hd, hs⟩
        · have hb : (Registry.identity sha sha512 r.eco pkg != doc.digest) = true := by simp [hd]
          simp only [hb, ↓reduceIte]
          exact (runs_pureV _ _ _).mpr ⟨rfl, rfl⟩
        · have hb : (Registry.identity sha sha512 r.eco pkg != doc.digest) = false := by simp [hd]
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          refine (runs_source sha dir r doc pkg e₂ _).mpr ?_
          cases hu : Source.sourceOf r.eco doc.members with
          | error why =>
            rw [hu] at hs
            obtain ⟨rfl, rfl⟩ := hs
            exact ⟨.absent why none, ⟨rfl, rfl⟩, rfl⟩
          | ok u =>
            rw [hu] at hs
            obtain ⟨a₂, h₃, hx⟩ := hs
            cases a₂ with
            | error c =>
              subst hx
              exact ⟨.absent (Source.fetchText c) (some u), ⟨.error c, h₃, rfl⟩, rfl⟩
            | ok b =>
              subst hx
              exact ⟨.stored u b, ⟨.ok b, h₃, rfl⟩, rfl⟩
  · have hn :
      (Text.afterPrefix (Registry.archiveOrigin r.eco).toList doc.tarball.toList).isNone = true :=
      (prefix_isNone _ _).mpr hp
    simp only [hn, ↓reduceIte, hp, not_false_eq_true, true_and, false_and, or_false]
    rw [runs_pureV]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨_, ⟨rfl, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨rfl, rfl⟩

/-! ## A drive's recorded answers -/

theorem memoS_cons (q : Req) (qs : List Req) (ans : Req → Answer Registry.Doc)
    (acc : List (Req × Answer Registry.Doc)) :
    memoS (q :: qs) ans ++ acc = memoS qs ans ++ ((q, ans q) :: acc) := by simp [memoS]

/-- A selection driven over the run's answers `ans`: the requests' runs in order, then the
trace's outcome + its requests' answers recorded before `acc` (the latest first). -/
theorem drive_complete_memo (dir : String) (b : IndexFile) (ans : Req → Answer Registry.Doc) :
    ∀ (s : Sel Registry.Doc) (evs : Evs) (acc : List (Req × Answer Registry.Doc)),
      ReqsRun dir ans (s.trace b ans).1 evs →
        Plan.Runs (Next.drive dir b s acc) evs
          (some ((s.trace b ans).2, memoS (s.trace b ans).1 ans ++ acc))
  | .done o, evs, acc, h => by
    have he : evs = [] := h
    subst he
    exact .done _
  | .base k, evs, acc, h => drive_complete_memo dir b ans (k b) evs acc h
  | .ask r k, evs, acc, h => by
    obtain ⟨e₁, e₂, rfl, h₁, h₂⟩ := h
    have hr := drive_complete_memo dir b ans (k (ans r)) e₂ ((r, ans r) :: acc) h₂
    show
      Plan.Runs ((Next.fetchAnswer dir r).bind fun a => Next.drive dir b (k a) ((r, a) :: acc))
        (e₁ ++ e₂)
        (some (((k (ans r)).trace b ans).2, memoS (r :: ((k (ans r)).trace b ans).1) ans ++ acc))
    rw [Plan.runs_bind_some, memoS_cons]
    exact ⟨e₁, e₂, ans r, rfl, h₁, hr⟩

/-- A run of a fresh selection's drive = its trace under some answers, the recorded answers its
requests' (the latest first) before `acc`. -/
theorem drive_sound_memo (dir : String) (b : IndexFile) :
    ∀ {seen : List Req} {s : Sel Registry.Doc},
      FvdepAudit.Grow.Select.Proof.Fresh seen s →
        ∀ (evs : Evs) (acc : List (Req × Answer Registry.Doc)) (o : Out Registry.Doc)
          (acc' : List (Req × Answer Registry.Doc)),
          Plan.Runs (Next.drive dir b s acc) evs (some (o, acc')) →
            ∃ ans : Req → Answer Registry.Doc,
              ReqsRun dir ans (s.trace b ans).1 evs ∧
                (s.trace b ans).2 = o ∧ acc' = memoS (s.trace b ans).1 ans ++ acc := by
  intro seen s h
  induction h with
  | done seen o' =>
    intro evs acc o acc' hr
    have hr' : Plan.Runs (Plan.pure (o', acc)) evs (some (o, acc')) := hr
    rw [Plan.runs_pure_iff] at hr'
    obtain ⟨rfl, he⟩ := hr'
    cases he
    exact ⟨fun _ => .unavailable, rfl, rfl, rfl⟩
  | base seen k _ ih =>
    intro evs acc o acc' hr
    exact ih b evs acc o acc' hr
  | ask seen r k _ hk ih =>
    intro evs acc o acc' hrun
    have hrun' :
      Plan.Runs ((Next.fetchAnswer dir r).bind fun a => Next.drive dir b (k a) ((r, a) :: acc)) evs
        (some (o, acc')) :=
      hrun
    rw [Plan.runs_bind_some] at hrun'
    obtain ⟨e₁, e₂, a, rfl, h₁, h₂⟩ := hrun'
    obtain ⟨ans', hreq, hout, hacc⟩ := ih a e₂ ((r, a) :: acc) o acc' h₂
    let ans : Req → Answer Registry.Doc := fun x => if x = r then a else ans' x
    have har : ans r = a := by simp [ans]
    have hoff : ∀ x, x ∉ r :: seen → ans x = ans' x := fun x hx => by
      have hne : x ≠ r := fun e => hx (e ▸ List.mem_cons_self)
      simp [ans, hne]
    have ht : (k a).trace b ans = (k a).trace b ans' :=
      FvdepAudit.Grow.Select.Proof.trace_congr (hk a) hoff
    refine ⟨ans, ?_, ?_, ?_⟩
    · show ReqsRun dir ans (r :: ((k (ans r)).trace b ans).1) (e₁ ++ e₂)
      rw [har, ht]
      refine ⟨e₁, e₂, rfl, ?_, ?_⟩
      · rw [har]
        exact h₁
      · exact
          FvdepAudit.Grow.Next.Proof.reqs_congr dir hreq fun x hx =>
            (hoff x (FvdepAudit.Grow.Select.Proof.fresh_asks (hk a) x hx)).symm
    · show ((k (ans r)).trace b ans).2 = o
      rw [har, ht]
      exact hout
    · show acc' = memoS (r :: ((k (ans r)).trace b ans).1) ans ++ acc
      rw [memoS_cons, har, ht, hacc]
      have hm : memoS ((k a).trace b ans').1 ans = memoS ((k a).trace b ans').1 ans' := by
        unfold memoS
        congr 1
        refine List.map_congr_left fun x hx => ?_
        rw [hoff x (FvdepAudit.Grow.Select.Proof.fresh_asks (hk a) x hx)]
      rw [hm]

end FvdepAudit.Grow.Start.Proof

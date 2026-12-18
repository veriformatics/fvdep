import FvdepAudit.Admit.Run.Proof.Pure
import FvdepAudit.Grow.Classify.Spec
import FvdepAudit.Index.Command.Proof.Basic
import FvdepAudit.Profile.Proof

/-! R2: the classification = `ClassS` (`classify_exact`); every stop text + refusal reason = an S4
`<text>` (`classify_forms`); an infrastructure stop ⇔ the admission's exit 2, a refusal ⇔ exit 1
(`classify_exit`). -/

namespace FvdepAudit.Grow.Classify.Proof

open FvdepCore FvdepCore.Admit FvdepCore.Admit.Plan FvdepCore.Index FvdepCore.Index.Registry
open FvdepAudit.Doc.Spec FvdepAudit.Admit.Run.Spec FvdepAudit.Admit.Run.Proof
open FvdepCore.Grow.Admission FvdepCore.Grow.Classify FvdepAudit.Grow.Classify.Spec

/-! ## Texts -/

theorem stopText_eq (l : String) : stopText l = TextS l := by
  unfold stopText TextS noMessage
  by_cases hl : l = ""
  · subst hl
    rfl
  · have he : l.isEmpty = false := by
      cases h : l.isEmpty with
      | false => rfl
      | true => exact absurd (String.isEmpty_iff.mp h) hl
    simp only [he, Bool.false_eq_true, ↓reduceIte, hl]

theorem size_pos {s : String} (h : s ≠ "") : 1 ≤ s.utf8ByteSize := by
  have : ¬s.utf8ByteSize = 0 := fun h0 => h (String.isEmpty_iff.mp (by simp [String.isEmpty, h0]))
  omega

theorem escape_ne {l : String} (hl : l ≠ "") : FvdepCore.Doc.escapeControls l ≠ "" := by
  intro h
  apply hl
  rw [← String.toList_eq_nil_iff] at h ⊢
  unfold FvdepCore.Doc.escapeControls at h
  rw [String.toList_ofList, List.flatMap_eq_nil_iff] at h
  cases hl' : l.toList with
  | nil => rfl
  | cons c
    cs =>
    have hc :=
      h c
        (by
          rw [hl']; exact List.mem_cons_self ..)
    split at hc <;> (try split at hc) <;> simp at hc

theorem take_mem :
    ∀ (n : Nat) (cs : List Char) (c : Char), c ∈ FvdepCore.Profile.takeBytes n cs → c ∈ cs
  | _, [], c, h => by simp [FvdepCore.Profile.takeBytes] at h
  | n, d :: cs, c, h => by
    unfold FvdepCore.Profile.takeBytes at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (take_mem _ cs c h)
    · simp at h

/-- A5's stop line = an S4 `<text>`: 1 to 1,024 bytes, no control character. -/
theorem stop_fits (l : String) : TextFits 1024 (stopText l) := by
  unfold stopText
  cases hl : l.isEmpty with
  | true =>
    simp only [↓reduceIte, noMessage]
    unfold TextFits Control
    decide
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hne : l ≠ "" := fun h => by
      rw [String.isEmpty_iff.mpr h] at hl
      cases hl
    have he := escape_ne hne
    have hclean : ∀ c ∈ (FvdepCore.Doc.escapeControls l).toList, ¬Control c := fun c hc =>
      FvdepAudit.Index.Command.Proof.isControl_false.mp
        (FvdepAudit.Index.Command.Proof.escapeControls_clean l c hc)
    refine ⟨?_, ?_, ?_⟩
    · unfold FvdepCore.Profile.cutDetail
      split
      · exact size_pos he
      · have h3 : "...".utf8ByteSize = 3 := by decide
        rw [String.utf8ByteSize_append, h3]
        omega
    · have := FvdepAudit.Profile.Proof.detail_bytes (FvdepCore.Doc.escapeControls l)
      simpa only [FvdepCore.Profile.detailMax] using this
    · unfold FvdepCore.Profile.cutDetail
      split
      · exact hclean
      · intro c hc
        rw [String.toList_append, String.toList_ofList] at hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hclean c (take_mem _ _ c hc)
        · have h3 : "...".toList = ['.', '.', '.'] := by decide
          rw [h3] at hc
          simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hc
          subst hc
          unfold Control
          decide

/-! ## R2 (1) + (2): the first infrastructure outcome, the first refusal -/

theorem infraLine_some (rs : List (Admit.Outcome × List String)) (l : String) :
    infraLineOf rs = some l ↔
      ∃ pre x post,
        rs = pre ++ x :: post ∧
          (∀ y ∈ pre, infraS y.1 = false) ∧
          ∃ s r ds, x.1 = .infra s r ds ∧ l = infraMsg r.code (s ++ ": " ++ r.detail) := by
  unfold infraLineOf
  rw [List.findSome?_eq_some_iff]
  constructor
  · rintro ⟨pre, x, post, rfl, hx, hpre⟩
    refine ⟨pre, x, post, rfl, fun y hy => ?_, ?_⟩
    · have := hpre y hy
      obtain ⟨o, ws⟩ := y
      cases o <;> simp_all [infraS]
    · obtain ⟨o, ws⟩ := x
      rcases o with s | ⟨s, why, ds⟩ | ⟨s, c, ds⟩ | ⟨s, n, us⟩ | s
      · cases hx
      · cases hx
      · exact
          ⟨s, c, ds, rfl, by
            rw [← Option.some.inj hx, infraLine_eq]; rfl⟩
      · cases hx
      · cases hx
  · rintro ⟨pre, x, post, rfl, hpre, s, r, ds, hx, rfl⟩
    refine ⟨pre, x, post, rfl, ?_, fun y hy => ?_⟩
    · obtain ⟨o, ws⟩ := x
      simp only at hx
      subst hx
      simp only [infraLine_eq]
      rfl
    · have := hpre y hy
      obtain ⟨o, ws⟩ := y
      cases o <;> simp_all [infraS]

theorem infraLine_none (rs : List (Admit.Outcome × List String)) :
    infraLineOf rs = none ↔ ∀ y ∈ rs, infraS y.1 = false := by
  unfold infraLineOf
  rw [List.findSome?_eq_none_iff]
  refine forall_congr' fun y => imp_congr_right fun _ => ?_
  obtain ⟨o, ws⟩ := y
  cases o <;> simp [infraS]

theorem refused_some (rs : List (Admit.Outcome × List String)) (l : String) :
    rs.findSome? refusedOf = some l ↔
      ∃ pre x post,
        rs = pre ++ x :: post ∧
          (∀ y ∈ pre, refusedS y.1 = false) ∧
          ∃ s why ds, x.1 = .refused s why ds ∧ l = refusedMsg s why := by
  rw [List.findSome?_eq_some_iff]
  constructor
  · rintro ⟨pre, x, post, rfl, hx, hpre⟩
    refine ⟨pre, x, post, rfl, fun y hy => ?_, ?_⟩
    · have := hpre y hy
      obtain ⟨o, ws⟩ := y
      cases o <;> simp_all [refusedOf, refusedS]
    · obtain ⟨o, ws⟩ := x
      rcases o with s | ⟨s, why, ds⟩ | ⟨s, c, ds⟩ | ⟨s, n, us⟩ | s
      · cases hx
      · exact ⟨s, why, ds, rfl, (Option.some.inj hx).symm⟩
      · cases hx
      · cases hx
      · cases hx
  · rintro ⟨pre, x, post, rfl, hpre, s, why, ds, hx, rfl⟩
    refine ⟨pre, x, post, rfl, ?_, fun y hy => ?_⟩
    · obtain ⟨o, ws⟩ := x
      simp only at hx
      subst hx
      rfl
    · have := hpre y hy
      obtain ⟨o, ws⟩ := y
      cases o <;> simp_all [refusedOf, refusedS]

theorem refused_none (rs : List (Admit.Outcome × List String)) :
    rs.findSome? refusedOf = none ↔ ∀ y ∈ rs, refusedS y.1 = false := by
  rw [List.findSome?_eq_none_iff]
  refine forall_congr' fun y => imp_congr_right fun _ => ?_
  obtain ⟨o, ws⟩ := y
  cases o <;> simp [refusedOf, refusedS]

/-! ## R2 (3): the key's new entries -/

theorem listed_iff (base : IndexFile) (pe : ProfileEntry) :
    listed base pe = true ↔ ListedS base pe.id pe.version := by simp [listed, ListedS]

theorem fresh_iff (key : String) (base : IndexFile) (q : ProfileEntry) :
    (q.id == key && !listed base q) = true ↔ q.id = key ∧ ¬ListedS base q.id q.version := by
  rw [← listed_iff]
  simp

theorem keyEntry_some (key : String) (base : IndexFile) (t : Plan.Target) (pub : Bool)
    (pe : ProfileEntry) : keyEntry key base t = some (pub, pe) ↔ NewS key base t pub pe := by
  cases t with
  | op e => simp [keyEntry, NewS]
  | pub q =>
    simp only [keyEntry, NewS]
    by_cases hc : (q.id == key && !listed base q) = true
    · have hf := (fresh_iff key base q).mp hc
      simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨.inl ⟨rfl, rfl⟩, hf⟩
      · rintro ⟨⟨h1, rfl⟩ | ⟨h1, -⟩, -, -⟩
        · cases h1
          exact ⟨rfl, rfl⟩
        · cases h1
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨⟨h1, -⟩ | ⟨h1, -⟩, hid, hl⟩
      · cases h1
        exact hc ((fresh_iff key base _).mpr ⟨hid, hl⟩)
      · cases h1
  | pre q =>
    simp only [keyEntry, NewS]
    by_cases hc : (q.id == key && !listed base q) = true
    · have hf := (fresh_iff key base q).mp hc
      simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨.inr ⟨rfl, rfl⟩, hf⟩
      · rintro ⟨⟨h1, -⟩ | ⟨h1, rfl⟩, -, -⟩
        · cases h1
        · cases h1
          exact ⟨rfl, rfl⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨⟨h1, -⟩ | ⟨h1, -⟩, hid, hl⟩
      · cases h1
      · cases h1
        exact hc ((fresh_iff key base _).mpr ⟨hid, hl⟩)

theorem pair_eq (ts : List Plan.Target) (rs : List (Admit.Outcome × List String)) :
    pair ts rs = padS ts rs := by
  induction ts generalizing rs with
  | nil => rfl
  | cons t ts ih =>
    cases rs with
    | nil => simp [pair, ih, padS, List.mapIdx_cons]
    | cons r rs => simp [pair, ih, padS, List.mapIdx_cons]

theorem mem_news (key : String) (base : IndexFile) (ps : List (Plan.Target × Option Admit.Outcome))
    (y : (Bool × ProfileEntry) × Option Admit.Outcome) :
    y ∈ newsOf key base ps ↔
      ∃ x ∈ ps, ∃ pub pe, NewS key base x.1 pub pe ∧ y = ((pub, pe), x.2) := by
  unfold newsOf
  rw [List.mem_filterMap]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨pub, pe⟩, hk, rfl⟩
    exact ⟨pub, pe, (keyEntry_some key base x.1 pub pe).mp hk, rfl⟩
  · rintro ⟨pub, pe, hn, rfl⟩
    exact ⟨(pub, pe), (keyEntry_some key base x.1 pub pe).mpr hn, rfl⟩

/-! ## R2 (4) -/

theorem any_admitted (o : Option Admit.Outcome) :
    o.any Admit.Outcome.isAdmitted = true ↔ ∃ s, o = some (.admitted s) := by
  cases o with
  | none => simp
  | some o => cases o <;> simp [Admit.Outcome.isAdmitted]

theorem any_preview (o : Option Admit.Outcome) :
    o.any isPreview = true ↔ ∃ s n us, o = some (.preview s n us) := by
  cases o with
  | none => simp
  | some o => cases o <;> simp [isPreview]

theorem adm_iff (key : String) (base : IndexFile) (ps : List (Plan.Target × Option Admit.Outcome)) :
    admittedAll (newsOf key base ps) = true ↔ AdmS key base ps := by
  unfold admittedAll AdmS
  rw [Bool.and_eq_true]
  constructor
  · rintro ⟨h1, h2⟩
    have hne : (newsOf key base ps).filter (·.1.1) ≠ [] := by
      intro h
      rw [h] at h1
      cases h1
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_filter] at hy
    obtain ⟨hy, hy1⟩ := hy
    obtain ⟨x, hx, pub, pe, hn, rfl⟩ := (mem_news ..).mp hy
    simp only at hy1
    subst hy1
    refine ⟨⟨x, hx, pe, hn⟩, fun x' hx' pe' hn' => ?_⟩
    rw [List.all_eq_true] at h2
    exact
      (any_admitted _).mp
        (h2 ((true, pe'), x'.2)
          (List.mem_filter.mpr ⟨(mem_news ..).mpr ⟨x', hx', true, pe', hn', rfl⟩, rfl⟩))
  · rintro ⟨⟨x, hx, pe, hn⟩, hall⟩
    refine ⟨?_, ?_⟩
    · have hm : ((true, pe), x.2) ∈ (newsOf key base ps).filter (·.1.1) :=
        List.mem_filter.mpr ⟨(mem_news ..).mpr ⟨x, hx, true, pe, hn, rfl⟩, rfl⟩
      cases h : ((newsOf key base ps).filter (·.1.1)).isEmpty with
      | false => rfl
      | true =>
        rw [List.isEmpty_iff] at h
        rw [h] at hm
        cases hm
    · rw [List.all_eq_true]
      intro y hy
      rw [List.mem_filter] at hy
      obtain ⟨hy, hy1⟩ := hy
      obtain ⟨x', hx', pub, pe', hn', rfl⟩ := (mem_news ..).mp hy
      simp only at hy1
      subst hy1
      exact (any_admitted _).mpr (hall x' hx' pe' hn')

theorem drf_iff (key : String) (base : IndexFile) (ps : List (Plan.Target × Option Admit.Outcome)) :
    draftedAny (newsOf key base ps) = true ↔ DrfS key base ps := by
  unfold draftedAny DrfS
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y, hy, hq⟩
    obtain ⟨x, hx, pub, pe, hn, rfl⟩ := (mem_news ..).mp hy
    rw [Bool.and_eq_true] at hq
    obtain ⟨h1, h2⟩ := hq
    cases pub with
    | true => cases h1
    | false => exact ⟨x, hx, pe, hn, (any_preview _).mp h2⟩
  · rintro ⟨x, hx, pe, hn, hp⟩
    refine ⟨((false, pe), x.2), (mem_news ..).mpr ⟨x, hx, false, pe, hn, rfl⟩, ?_⟩
    rw [Bool.and_eq_true]
    exact ⟨rfl, (any_preview _).mpr hp⟩

theorem verdict_none (key : String) (base : IndexFile)
    (ps : List (Plan.Target × Option Admit.Outcome)) :
    verdictOf (newsOf key base ps) = none ↔ ¬AdmS key base ps ∧ ¬DrfS key base ps := by
  unfold verdictOf
  rw [← adm_iff, ← drf_iff]
  cases admittedAll (newsOf key base ps) <;> cases draftedAny (newsOf key base ps) <;> simp

theorem verdict_some (key : String) (base : IndexFile)
    (ps : List (Plan.Target × Option Admit.Outcome)) (v : Class) :
    verdictOf (newsOf key base ps) = some v ↔
      AdmS key base ps ∧ v = .admitted ∨ ¬AdmS key base ps ∧ DrfS key base ps ∧ v = .drafted := by
  unfold verdictOf
  rw [← adm_iff, ← drf_iff]
  cases admittedAll (newsOf key base ps) <;> cases draftedAny (newsOf key base ps) <;>
    simp [eq_comm]

/-! ## R2 (5) -/

theorem not_true_iff (b : Bool) : (!b) = true ↔ ¬b = true := by cases b <;> simp

theorem bad_iff (key : String) (base : IndexFile) (sha : String)
    (x : Plan.Target × Option Admit.Outcome) :
    (((keyEntry key base x.1).map (·, x.2)).any fun y => y.1.2.artifact != "sha512:" ++ sha) =
        true ↔
      ∃ pub pe, NewS key base x.1 pub pe ∧ pe.artifact ≠ "sha512:" ++ sha := by
  cases hk : keyEntry key base x.1 with
  | none =>
    simp only [Option.map_none, Option.any_none, Bool.false_eq_true, false_iff]
    rintro ⟨pub, pe, hn, -⟩
    rw [← keyEntry_some, hk] at hn
    cases hn
  | some e =>
    obtain ⟨pub, pe⟩ := e
    simp only [Option.map_some, Option.any_some, bne_iff_ne, ne_eq]
    constructor
    · intro h
      exact ⟨pub, pe, (keyEntry_some ..).mp hk, h⟩
    · rintro ⟨pub', pe', hn, h⟩
      rw [← keyEntry_some, hk] at hn
      simp only [Option.some.injEq, Prod.mk.injEq] at hn
      obtain ⟨rfl, rfl⟩ := hn
      exact h

theorem good_iff (key : String) (base : IndexFile) (sha : String)
    (x : Plan.Target × Option Admit.Outcome) :
    (!(((keyEntry key base x.1).map (·, x.2)).any fun y => y.1.2.artifact != "sha512:" ++ sha)) =
        true ↔
      ∀ pub pe, NewS key base x.1 pub pe → pe.artifact = "sha512:" ++ sha := by
  rw [not_true_iff, bad_iff]
  constructor
  · intro h pub pe hn
    exact Classical.byContradiction fun hne => h ⟨pub, pe, hn, hne⟩
  · rintro h ⟨pub, pe, hn, hne⟩
    exact hne (h pub pe hn)

theorem art_exact (key : String) (base : IndexFile) (sha : String)
    (ps : List (Plan.Target × Option Admit.Outcome)) (v cl : Class) :
    artifactCheck sha (newsOf key base ps) v = cl ↔ ArtS key base sha ps v cl := by
  unfold artifactCheck newsOf ArtS
  rw [List.find?_filterMap]
  cases hf :
    ps.find? fun a =>
      ((keyEntry key base a.1).map (·, a.2)).any fun y => y.1.2.artifact != "sha512:" ++ sha with
  | none =>
    simp only [Option.bind_none]
    rw [List.find?_eq_none] at hf
    have hall : ∀ x ∈ ps, ∀ pub pe, NewS key base x.1 pub pe → pe.artifact = "sha512:" ++ sha :=
      fun x hx pub pe hn =>
      Classical.byContradiction fun hne => hf x hx ((bad_iff ..).mpr ⟨pub, pe, hn, hne⟩)
    constructor
    · rintro rfl
      exact .inr ⟨hall, rfl⟩
    · rintro (⟨pre, x, post, pub, pe, rfl, hn, hne, -, -⟩ | ⟨-, rfl⟩)
      · exact absurd (hall x (by simp) pub pe hn) hne
      · rfl
  | some x =>
    rw [List.find?_eq_some_iff_append] at hf
    obtain ⟨hq, pre, post, rfl, hpre⟩ := hf
    obtain ⟨pub, pe, hn, hne⟩ := (bad_iff ..).mp hq
    have hk := (keyEntry_some ..).mpr hn
    simp only [Option.bind_some, hk, Option.map_some]
    constructor
    · rintro rfl
      refine
        .inl ⟨pre, x, post, pub, pe, rfl, hn, hne, fun z hz => (good_iff ..).mp (hpre z hz), ?_⟩
      rw [stopText_eq]
      rfl
    · rintro (⟨pre', x', post', pub', pe', he, hn', hne', hpre', rfl⟩ | ⟨hall, -⟩)
      · have hf' :
          (pre ++ x :: post).find?
              (fun a =>
                ((keyEntry key base a.1).map (·, a.2)).any fun y =>
                  y.1.2.artifact != "sha512:" ++ sha) =
            some x' := by
          rw [he, List.find?_eq_some_iff_append]
          exact
            ⟨(bad_iff ..).mpr ⟨pub', pe', hn', hne'⟩, pre', post', rfl, fun z hz =>
              (good_iff ..).mpr (hpre' z hz)⟩
        have hf0 :
          (pre ++ x :: post).find?
              (fun a =>
                ((keyEntry key base a.1).map (·, a.2)).any fun y =>
                  y.1.2.artifact != "sha512:" ++ sha) =
            some x := by
          rw [List.find?_eq_some_iff_append]
          exact ⟨hq, pre, post, rfl, hpre⟩
        rw [hf0] at hf'
        have hxx := Option.some.inj hf'
        subst hxx
        rw [← keyEntry_some, hk] at hn'
        simp only [Option.some.injEq, Prod.mk.injEq] at hn'
        obtain ⟨rfl, rfl⟩ := hn'
        rw [stopText_eq]
        rfl
      · exact absurd (hall x (by simp) pub pe hn) hne

/-! ## R2 -/

theorem keyed_exact (key : String) (base : IndexFile) (sha : String) (ts : List Plan.Target)
    (rs : List (Admit.Outcome × List String)) (cl : Class) :
    keyed key base sha ts rs = cl ↔ KeyedS key base sha (padS ts rs) cl := by
  unfold keyed
  rw [pair_eq]
  generalize padS ts rs = ps
  simp only []
  cases hv : verdictOf (newsOf key base ps) with
  | none =>
    obtain ⟨hA, hD⟩ := (verdict_none ..).mp hv
    simp only [KeyedS, hA, hD, false_and, and_false, not_false_eq_true, true_and, false_or,
      stopText_eq, noEntryText]
    exact eq_comm
  | some v =>
    simp only
    rw [art_exact]
    rcases (verdict_some ..).mp hv with ⟨hA, rfl⟩ | ⟨hA, hD, rfl⟩
    · simp only [KeyedS, hA, true_and, not_true_eq_false, false_and, or_false]
    · simp only [KeyedS, hA, hD, false_and, not_false_eq_true, true_and, false_or,
        not_true_eq_false, or_false]

/-- R2 `classifyExact`. -/
theorem classify_exact (key : String) (base : IndexFile) (sha : String) (j : Judged) (cl : Class) :
    classify key base sha j = cl ↔ ClassS key base sha j cl := by
  cases j with
  | global g =>
    cases g with
    | fail l =>
      simp only [classify, ClassS, stopText_eq]
      exact eq_comm
    | refused ls =>
      cases ls with
      | nil =>
        simp only [classify, ClassS, List.headD_nil, stopText_eq]
        exact eq_comm
      | cons l ls =>
        simp only [classify, ClassS, List.headD_cons, stopText_eq]
        exact eq_comm
  | empty =>
    simp only [classify, ClassS, noEntryText, stopText_eq]
    exact eq_comm
  | build l =>
    simp only [classify, ClassS, stopText_eq]
    exact eq_comm
  | results c pid rs =>
    simp only [classify, ClassS]
    cases hi : infraLineOf rs with
    | some l =>
      simp only
      constructor
      · rintro rfl
        obtain ⟨pre, x, post, he, hpre, s, r, ds, hx, rfl⟩ := (infraLine_some rs l).mp hi
        exact .inl ⟨pre, x, post, he, hpre, s, r, ds, hx, by rw [stopText_eq]⟩
      · rintro (⟨pre, x, post, he, hpre, s, r, ds, hx, rfl⟩ | ⟨hall, -⟩)
        · have := (infraLine_some rs _).mpr ⟨pre, x, post, he, hpre, s, r, ds, hx, rfl⟩
          rw [hi] at this
          rw [Option.some.inj this, stopText_eq]
        · rw [(infraLine_none rs).mpr hall] at hi
          cases hi
    | none =>
      simp only
      have hall := (infraLine_none rs).mp hi
      have hnl :
        ¬∃ pre x post,
            rs = pre ++ x :: post ∧
              (∀ y ∈ pre, infraS y.1 = false) ∧
              ∃ s r ds,
                x.1 = .infra s r ds ∧
                  cl = .infra (TextS (infraMsg r.code (s ++ ": " ++ r.detail))) := by
        rintro ⟨pre, x, post, rfl, -, s, r, ds, hx, -⟩
        have := hall x (by simp)
        rw [hx] at this
        cases this
      simp only [hnl, false_or, eq_true hall, true_and]
      cases hr : rs.findSome? refusedOf with
      | some l =>
        simp only
        constructor
        · rintro rfl
          obtain ⟨pre, x, post, he, hpre, s, why, ds, hx, rfl⟩ := (refused_some rs l).mp hr
          exact .inl ⟨pre, x, post, he, hpre, s, why, ds, hx, by rw [stopText_eq]⟩
        · rintro (⟨pre, x, post, he, hpre, s, why, ds, hx, rfl⟩ | ⟨hall', -⟩)
          · have := (refused_some rs _).mpr ⟨pre, x, post, he, hpre, s, why, ds, hx, rfl⟩
            rw [hr] at this
            rw [Option.some.inj this, stopText_eq]
          · rw [(refused_none rs).mpr hall'] at hr
            cases hr
      | none =>
        simp only
        have hall' := (refused_none rs).mp hr
        have hnr :
          ¬∃ pre x post,
              rs = pre ++ x :: post ∧
                (∀ y ∈ pre, refusedS y.1 = false) ∧
                ∃ s why ds, x.1 = .refused s why ds ∧ cl = .refused (TextS (refusedMsg s why)) := by
          rintro ⟨pre, x, post, rfl, -, s, why, ds, hx, -⟩
          have := hall' x (by simp)
          rw [hx] at this
          cases this
        simp only [hnr, false_or, eq_true hall', true_and]
        rw [targets_eq]
        exact keyed_exact key base sha _ rs cl

/-! ## `classifyForms` + `classifyExit` -/

theorem verdict_ends (news : List ((Bool × ProfileEntry) × Option Admit.Outcome)) (v : Class)
    (h : verdictOf news = some v) : v = .admitted ∨ v = .drafted := by
  unfold verdictOf at h
  split at h
  · exact .inl (Option.some.inj h).symm
  · split at h
    · exact .inr (Option.some.inj h).symm
    · cases h

theorem keyed_shape (key : String) (base : IndexFile) (sha : String) (ts : List Plan.Target)
    (rs : List (Admit.Outcome × List String)) :
    (∃ l, keyed key base sha ts rs = .growth (stopText l)) ∨
      keyed key base sha ts rs = .admitted ∨ keyed key base sha ts rs = .drafted := by
  unfold keyed
  simp only []
  cases hv : verdictOf (newsOf key base (pair ts rs)) with
  | none => exact .inl ⟨_, rfl⟩
  | some v =>
    simp only
    unfold artifactCheck
    cases hb : (newsOf key base (pair ts rs)).find? fun x => x.1.2.artifact != "sha512:" ++ sha with
    | some y => exact .inl ⟨_, rfl⟩
    | none =>
      rcases verdict_ends _ v hv with rfl | rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)

/-- Every class: a stop text or refusal reason in A5's stop-line form, or an end. -/
theorem classify_shape (key : String) (base : IndexFile) (sha : String) (j : Judged) :
    (∃ l, classify key base sha j = .growth (stopText l)) ∨
      (∃ l, classify key base sha j = .infra (stopText l)) ∨
      (∃ l, classify key base sha j = .refused (stopText l)) ∨
      classify key base sha j = .admitted ∨ classify key base sha j = .drafted := by
  cases j with
  | global g =>
    cases g with
    | fail l => exact .inr (.inl ⟨l, rfl⟩)
    | refused ls => exact .inr (.inr (.inl ⟨_, rfl⟩))
  | empty => exact .inl ⟨_, rfl⟩
  | build l => exact .inr (.inl ⟨l, rfl⟩)
  | results c pid rs =>
    simp only [classify]
    split
    · exact .inr (.inl ⟨_, rfl⟩)
    · split
      · exact .inr (.inr (.inl ⟨_, rfl⟩))
      · rcases keyed_shape key base sha (targets c.lists) rs with h | h | h
        · exact .inl h
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr h)))

/-- R2 `classifyForms`. -/
theorem classify_forms (key : String) (base : IndexFile) (sha : String) (j : Judged) (t : String)
    (h :
      classify key base sha j = .growth t ∨
        classify key base sha j = .infra t ∨ classify key base sha j = .refused t) :
    TextFits 1024 t := by
  rcases classify_shape key base sha j with ⟨l, hc⟩ | ⟨l, hc⟩ | ⟨l, hc⟩ | hc | hc <;>
    rw [hc] at h <;>
    rcases h with h | h | h <;>
    first
    | ( cases h
        exact stop_fits l)
    | cases h

theorem refused_isSome (rs : List (Admit.Outcome × List String)) :
    (rs.findSome? refusedOf).isSome = rs.any fun r => r.1.isRefused := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨o, ws⟩ := r
    cases o <;> simp_all [List.findSome?_cons, refusedOf, Admit.Outcome.isRefused]

/-- R2 + C2 `classifyExit`. -/
theorem classify_exit (key : String) (base : IndexFile) (sha : String) (j : Judged) :
    ((∃ t, classify key base sha j = .infra t) ↔ (Judged.text j).2.2 = 2) ∧
      ((∃ t, classify key base sha j = .refused t) ↔ (Judged.text j).2.2 = 1) := by
  cases j with
  | global g => cases g <;> simp [classify, Judged.text]
  | empty => simp [classify, Judged.text]
  | build l => simp [classify, Judged.text]
  | results c pid rs =>
    simp only [classify, Judged.text, render]
    rw [← refused_isSome]
    cases hi : infraLineOf rs with
    | some l => simp
    | none =>
      cases hr : rs.findSome? refusedOf with
      | some l => simp
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rcases keyed_shape key base sha (targets c.lists) rs with ⟨l, hk⟩ | hk | hk <;> rw [hk] <;>
          simp

end FvdepAudit.Grow.Classify.Proof

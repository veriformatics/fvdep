import FvdepAudit.Scan.Layout.Proof
import FvdepAudit.Scan.Model.Proof.Sri
import FvdepAudit.Scan.Pnpm.Spec
import FvdepAudit.Scan.Yaml.Proof.Regex

/-! F1's slots + keys: Y5's slot checks decide the spec's forms, N4's exact SemVer (`semver_iff`),
packages keys (`splitKey_iff`), the version forms' classes (`classOf_iff`). -/

namespace FvdepAudit.Scan.Pnpm.Proof

open FvdepCore.Scan FvdepCore.Scan.Layout FvdepCore.Scan.Pnpm
open FvdepAudit.Scan.Layout.Spec FvdepAudit.Scan.Layout.Proof FvdepAudit.Scan.Pnpm.Spec
open FvdepCore.Scan.Yaml (Node)

/-! ## Slots (Y5) -/

theorem strOf_iff (v : Node) (s : String) : strOf v = some s ↔ StrS v s := by
  unfold StrS
  cases v with
  | scalar st t =>
    cases st with
    | plain =>
      simp only [strOf, Node.scalar.injEq, reduceCtorEq, false_and, false_or, true_and]
      by_cases ht : FvdepCore.Scan.Yaml.typed t.toList = true
      · simp only [ht, ↓reduceIte, reduceCtorEq, false_iff, not_and]
        intro he hT
        subst he
        exact hT ((FvdepAudit.Scan.Yaml.Proof.typed_iff _).mp ht)
      · simp only [ht, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          exact ⟨rfl, fun h => ht ((FvdepAudit.Scan.Yaml.Proof.typed_iff _).mpr h)⟩
        · rintro ⟨rfl, -⟩
          rfl
    | quoted => simp [strOf]
    | block => simp [strOf]
  | seq _ => simp [strOf]
  | map _ => simp [strOf]

theorem strS_det {v : Node} {s s' : String} (h : StrS v s) (h' : StrS v s') : s = s' := by
  have := (strOf_iff v s).mpr h
  rw [(strOf_iff v s').mpr h'] at this
  exact (Option.some.inj this).symm

theorem ystr_ok (v : Node) (s : String) : ystr v = .ok s ↔ StrS v s := by
  rw [← strOf_iff]
  unfold ystr
  cases strOf v <;> simp

theorem ystrChk_ok (v : Node) : ystrChk v = .ok () ↔ IsStrS v := by
  rw [ystrChk, unit_ok]
  simp only [ystr_ok, IsStrS]

theorem ymap_ok (v : Node) (ms : List (String × Node)) : ymap v = .ok ms ↔ v = .map ms := by
  cases v <;> simp [ymap]

theorem yboolChk_ok (v : Node) : yboolChk v = .ok () ↔ IsBoolS v := by
  unfold IsBoolS
  cases v with
  | scalar st t =>
    cases st with
    | plain =>
      by_cases h : (t == "true" || t == "false") = true
      · simp only [yboolChk, h, ↓reduceIte, true_iff, Node.scalar.injEq, true_and]
        simpa using h
      · simp only [yboolChk, h, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff,
          Node.scalar.injEq, true_and]
        simpa using h
    | quoted => simp [yboolChk]
    | block => simp [yboolChk]
  | seq _ => simp [yboolChk]
  | map _ => simp [yboolChk]

theorem digit_iff (c : Char) : digit c = true ↔ DigitS c := by simp [digit, DigitS]

theorem numId_iff (cs : List Char) : numId cs = true ↔ NumIdS cs := by
  unfold NumIdS
  cases cs with
  | nil => simp [numId]
  | cons c r =>
    by_cases h0 : c = '0'
    · subst h0
      simp only [numId, beq_self_eq_true, ↓reduceIte, List.isEmpty_iff, List.cons.injEq, true_and]
      constructor
      · intro h
        exact .inl h
      · rintro (h | ⟨c', r', ⟨rfl, rfl⟩, h1, -⟩)
        · exact h
        · exact absurd h1 (by decide)
    · have hb : (c == '0') = false := by simpa using h0
      simp only [numId, hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
        List.all_eq_true, digit_iff, List.cons.injEq, h0, false_and, false_or]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨c, r, ⟨rfl, rfl⟩, h1, h2, h3⟩
      · rintro ⟨c', r', ⟨rfl, rfl⟩, h1, h2, h3⟩
        exact ⟨⟨h1, h2⟩, h3⟩

theorem yintChk_ok (v : Node) : yintChk v = .ok () ↔ IsIntS v := by
  unfold IsIntS
  cases v with
  | scalar st t =>
    cases st with
    | plain =>
      by_cases h : numId t.toList = true
      · simp only [yintChk, h, ↓reduceIte, true_iff]
        exact ⟨t, rfl, (numId_iff _).mp h⟩
      · simp only [yintChk, h, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_exists,
          not_and, Node.scalar.injEq, true_and]
        rintro t' rfl h'
        exact h ((numId_iff _).mpr h')
    | quoted => simp [yintChk]
    | block => simp [yintChk]
  | seq _ => simp [yintChk]
  | map _ => simp [yintChk]

theorem versionChk_ok (v : Node) : versionChk v = .ok () ↔ VersionV v := by
  unfold versionChk VersionV
  cases h : ystr v with
  | error e =>
    simp only [bind, Except.bind, reduceCtorEq, false_iff, not_exists, not_and]
    intro s hs
    rw [(ystr_ok v s).mpr hs] at h
    cases h
  | ok s =>
    have hs := (ystr_ok v s).mp h
    simp only [bind, Except.bind]
    by_cases he : s = ""
    · subst he
      have h0 : ("" : String).isEmpty = true := rfl
      simp only [h0, ↓reduceIte, reduceCtorEq, false_iff, not_exists, not_and]
      intro s' hs' hne
      exact hne (strS_det hs' hs)
    · have hb : s.isEmpty = false := by simpa using he
      simp only [hb, Bool.false_eq_true, ↓reduceIte, true_iff]
      exact ⟨s, hs, he⟩

theorem sriChk_ok (v : Node) : sriChk v = .ok () ↔ SriV v := by
  unfold sriChk SriV
  cases h : ystr v with
  | error e =>
    simp only [bind, Except.bind, reduceCtorEq, false_iff, not_exists, not_and]
    intro s _ hs
    rw [(ystr_ok v s).mpr hs] at h
    cases h
  | ok s =>
    have hs := (ystr_ok v s).mp h
    simp only [bind, Except.bind]
    cases hp : Sri.parse s with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff,
        not_exists, not_and]
      intro s' outs hs' ho
      rw [strS_det hs' hs] at ho
      rw [(FvdepAudit.Scan.Model.Proof.parse_iff s outs).mpr ho] at hp
      cases hp
    | some outs =>
      simp only [Option.isSome_some, ↓reduceIte, true_iff]
      exact ⟨s, outs, hs, (FvdepAudit.Scan.Model.Proof.parse_iff s outs).mp hp⟩

/-! ## Splits -/

theorem prepend_free (p : Char → Bool) :
    ∀ (l acc : List Char),
      (∀ a ∈ acc, p a = false) → ∀ c ∈ List.splitOnPPrepend p l acc, ∀ a ∈ c, p a = false
  | [], acc, h => by
    intro c hc a ha
    rw [List.splitOnPPrepend_nil, List.mem_singleton] at hc
    subst hc
    exact h a (List.mem_reverse.mp ha)
  | x :: l, acc, h => by
    intro c hc a ha
    cases hx : p x with
    | true =>
      rw [List.splitOnPPrepend_cons_pos hx] at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact h a (List.mem_reverse.mp ha)
      · rw [List.splitOnP_eq_splitOnPPrepend] at hc
        exact prepend_free p l [] (by simp) c hc a ha
    | false =>
      rw [List.splitOnPPrepend_cons_neg hx] at hc
      refine prepend_free p l (x :: acc) ?_ c hc a ha
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hx
      · exact h b hb

/-- The parts of a split hold no separator. -/
theorem split_free (sep : Char) (l : List Char) : ∀ c ∈ l.splitOn sep, sep ∉ c := by
  intro c hc ha
  rw [List.splitOn_eq_splitOnP, List.splitOnP_eq_splitOnPPrepend] at hc
  have := prepend_free (· == sep) l [] (by simp) c hc sep ha
  simp at this

theorem splitOn_ne (sep : Char) (l : List Char) : l.splitOn sep ≠ [] := by
  intro h
  have := List.intercalate_splitOn (xs := l) sep
  rw [h] at this
  have hl : l = [] := by simpa using this.symm
  subst hl
  simp at h

/-! ## N4: exact SemVer -/

theorem identChar_iff (c : Char) : identChar c = true ↔ IdCharS c := by
  simp [identChar, IdCharS, digit_iff, or_assoc]

theorem preId_iff (cs : List Char) : preId cs = true ↔ PreIdS cs := by
  simp only [preId, PreIdS, Bool.or_eq_true, Bool.and_eq_true, List.isEmpty_eq_false_iff,
    List.all_eq_true, identChar_iff, List.any_eq_true, numId_iff, Bool.not_eq_eq_eq_not,
    Bool.not_true, ne_eq]
  constructor
  · rintro (h | ⟨⟨h1, h2⟩, x, hx, h3⟩)
    · exact .inl h
    · refine .inr ⟨h1, h2, x, hx, fun h => ?_⟩
      rw [(digit_iff x).mpr h] at h3
      cases h3
  · rintro (h | ⟨h1, h2, x, hx, h3⟩)
    · exact .inl h
    · refine .inr ⟨⟨h1, h2⟩, x, hx, ?_⟩
      cases hd : digit x with
      | false => rfl
      | true => exact absurd ((digit_iff x).mp hd) h3

theorem buildId_iff (cs : List Char) : buildId cs = true ↔ BuildIdS cs := by
  simp only [buildId, BuildIdS, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, identChar_iff, ne_eq]

/-! ## Prefixes -/

theorem pre_iff (p s : String) : pre p s = true ↔ PrefixS p s := by
  unfold pre PrefixS
  rw [List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨String.ofList u, ?_⟩
    rw [← String.toList_inj, String.toList_append, String.toList_ofList, hu]
  · rintro ⟨u, rfl⟩
    exact ⟨u.toList, by rw [String.toList_append]⟩

/-! ## SemVer's characters -/

/-- A character of SemVer's alphabet: a digit, an identifier character, `.`, `-`, `+`. -/
def SvChar (x : Char) : Prop := IdCharS x ∨ x = '.' ∨ x = '+'

theorem numId_digits {cs : List Char} (h : NumIdS cs) : ∀ x ∈ cs, DigitS x := by
  rcases h with rfl | ⟨c, r, rfl, h1, h2, h3⟩
  · simp [DigitS]
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨Char.le_trans (by decide) h1, h2⟩
    · exact h3 x hx

theorem numId_ne {cs : List Char} (h : NumIdS cs) : cs ≠ [] := by
  rcases h with rfl | ⟨c, r, rfl, -⟩ <;> simp

theorem digit_not {x : Char} (h : DigitS x) : x ≠ '.' ∧ x ≠ '-' ∧ x ≠ '+' ∧ x ≠ ':' ∧ x ≠ '/' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; revert h1 h2; decide)

theorem idChar_not {x : Char} (h : IdCharS x) : x ≠ '.' ∧ x ≠ '+' ∧ x ≠ ':' ∧ x ≠ '/' := by
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | rfl
  · obtain ⟨a, -, b, c, d⟩ := digit_not h
    exact ⟨a, b, c, d⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; revert h1 h2; decide)
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; revert h1 h2; decide)
  · decide

theorem preId_chars {cs : List Char} (h : PreIdS cs) : ∀ x ∈ cs, IdCharS x := by
  rcases h with h | ⟨-, h, -⟩
  · exact fun x hx => .inl (numId_digits h x hx)
  · exact h

theorem preId_ne {cs : List Char} (h : PreIdS cs) : cs ≠ [] := by
  rcases h with h | ⟨h, -⟩
  · exact numId_ne h
  · exact h

theorem mem_intercalate {sep : Char} {ids : List (List Char)} {x : Char}
    (h : x ∈ [sep].intercalate ids) : x = sep ∨ ∃ i ∈ ids, x ∈ i := by
  induction ids with
  | nil => simp at h
  | cons i is ih =>
    cases is with
    | nil =>
      simp only [List.intercalate_singleton] at h
      exact .inr ⟨i, by simp, h⟩
    | cons j js =>
      rw [List.intercalate_cons_cons] at h
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with (h | h) | h
      · exact .inr ⟨i, by simp, h⟩
      · exact .inl h
      · rcases ih h with h | ⟨k, hk, hx⟩
        · exact .inl h
        · exact .inr ⟨k, List.mem_cons_of_mem _ hk, hx⟩

theorem mem_tailS {sep : Char} {ids : List (List Char)} {x : Char} (h : x ∈ tailS sep ids) :
    x = sep ∨ x = '.' ∨ ∃ i ∈ ids, x ∈ i := by
  unfold tailS at h
  split at h
  · simp at h
  · rcases List.mem_cons.mp h with rfl | h
    · exact .inl rfl
    · rcases mem_intercalate h with rfl | h
      · exact .inr (.inl rfl)
      · exact .inr (.inr h)

theorem tailS_ne (sep : Char) {ids : List (List Char)} (h : ids ≠ []) :
    tailS sep ids = sep :: ['.'].intercalate ids := by simp [tailS, h]

/-- The version's core + pre-release part, before `+`. -/
def MainS (cs : List Char) : Prop :=
  ∃ (a b c : List Char) (pre : List (List Char)),
    NumIdS a ∧
      NumIdS b ∧ NumIdS c ∧ (∀ p ∈ pre, PreIdS p) ∧ cs = a ++ '.' :: b ++ '.' :: c ++ tailS '-' pre

theorem core_chars {a b c : List Char} (ha : NumIdS a) (hb : NumIdS b) (hc : NumIdS c) :
    ∀ x ∈ a ++ '.' :: b ++ '.' :: c, x ≠ '-' ∧ x ≠ '+' ∧ x ≠ ':' ∧ x ≠ '/' := by
  intro x hx
  simp only [List.mem_append, List.mem_cons] at hx
  have dot : x = '.' → x ≠ '-' ∧ x ≠ '+' ∧ x ≠ ':' ∧ x ≠ '/' := by
    rintro rfl; decide
  have dig : DigitS x → x ≠ '-' ∧ x ≠ '+' ∧ x ≠ ':' ∧ x ≠ '/' := fun h =>
    let ⟨_, a2, a3, a4, a5⟩ := digit_not h;
    ⟨a2, a3, a4, a5⟩
  rcases hx with (hx | rfl | hx) | rfl | hx
  · exact dig (numId_digits ha x hx)
  · exact dot rfl
  · exact dig (numId_digits hb x hx)
  · exact dot rfl
  · exact dig (numId_digits hc x hx)

theorem main_chars {cs : List Char} (h : MainS cs) : ∀ x ∈ cs, x ≠ '+' ∧ x ≠ ':' ∧ x ≠ '/' := by
  obtain ⟨a, b, c, pre, ha, hb, hc, hp, rfl⟩ := h
  intro x hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · obtain ⟨-, h2, h3, h4⟩ := core_chars ha hb hc x hx
    exact ⟨h2, h3, h4⟩
  · rcases mem_tailS hx with rfl | rfl | ⟨i, hi, hx⟩
    · decide
    · decide
    · obtain ⟨-, h2, h3, h4⟩ := idChar_not (preId_chars (hp i hi) x hx)
      exact ⟨h2, h3, h4⟩

theorem splitOn_three {a b c : List Char} (ha : '.' ∉ a) (hb : '.' ∉ b) (hc : '.' ∉ c) :
    (a ++ '.' :: b ++ '.' :: c).splitOn '.' = [a, b, c] := by
  have := List.splitOn_intercalate (ls := [a, b, c]) '.' (by simp [ha, hb, hc]) (by simp)
  simpa [List.intercalate_cons_cons] using this

theorem dot_free_num {cs : List Char} (h : NumIdS cs) : '.' ∉ cs := fun hx =>
  (digit_not (numId_digits h _ hx)).1 rfl

theorem core_iff (cs : List Char) :
    core cs = true ↔ ∃ a b c, NumIdS a ∧ NumIdS b ∧ NumIdS c ∧ cs = a ++ '.' :: b ++ '.' :: c := by
  unfold core
  constructor
  · intro h
    split at h
    · rename_i a b c hs
      simp only [Bool.and_eq_true, numId_iff] at h
      obtain ⟨⟨ha, hb⟩, hc⟩ := h
      refine ⟨a, b, c, ha, hb, hc, ?_⟩
      have := List.intercalate_splitOn (xs := cs) '.'
      rw [hs] at this
      simpa [List.intercalate_cons_cons] using this.symm
    · cases h
  · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
    rw [splitOn_three (dot_free_num ha) (dot_free_num hb) (dot_free_num hc)]
    simp [numId_iff, ha, hb, hc]

theorem span_loop {α : Type} (p : α → Bool) :
    ∀ (as acc : List α), List.span.loop p as acc = (acc.reverse ++ as.takeWhile p, as.dropWhile p)
  | [], acc => by simp [List.span.loop]
  | a :: as, acc => by
    cases h : p a
    · simp [List.span.loop, h]
    · simp [List.span.loop, h, span_loop p as]

theorem span_eq {α : Type} (p : α → Bool) (l : List α) :
    l.span p = (l.takeWhile p, l.dropWhile p) := by simp [List.span, span_loop]

theorem span_free {p : Char → Bool} {l r : List Char} (hl : ∀ x ∈ l, p x = true)
    (hr : ∀ x ∈ r.head?, p x = false) : (l ++ r).span p = (l, r) := by
  rw [span_eq]
  induction l with
  | nil =>
    cases r with
    | nil => rfl
    | cons x r' =>
      have : p x = false := hr x (by simp)
      simp [this]
  | cons y l ih =>
    have hy : p y = true := hl y (by simp)
    have ih' := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    simp only [Prod.mk.injEq] at ih'
    simp [hy, ih'.1, ih'.2]

theorem dot_free_pre {ids : List (List Char)} (h : ∀ p ∈ ids, PreIdS p) : ∀ i ∈ ids, '.' ∉ i :=
  fun i hi hx => (idChar_not (preId_chars (h i hi) '.' hx)).1 rfl

theorem semverMain_iff (cs : List Char) : semverMain cs = true ↔ MainS cs := by
  unfold semverMain MainS
  constructor
  · intro h
    split at h
    · rename_i c hs
      obtain ⟨a, b, c', ha, hb, hc, rfl⟩ := (core_iff c).mp h
      refine ⟨a, b, c', [], ha, hb, hc, by simp, ?_⟩
      have := span_eq (p := (· != '-')) (l := cs)
      rw [hs] at this
      simp only [Prod.mk.injEq] at this
      rw [← List.takeWhile_append_dropWhile (p := (· != '-')) (l := cs), ← this.1, ← this.2]
      simp [tailS]
    · rename_i c x pre hs
      simp only [Bool.and_eq_true, List.all_eq_true, preId_iff] at h
      obtain ⟨hcore, hpre⟩ := h
      obtain ⟨a, b, c', ha, hb, hc, rfl⟩ := (core_iff c).mp hcore
      refine ⟨a, b, c', pre.splitOn '.', ha, hb, hc, hpre, ?_⟩
      have := span_eq (p := (· != '-')) (l := cs)
      rw [hs] at this
      simp only [Prod.mk.injEq] at this
      have hx : x = '-' := by
        have hd :=
          List.head_dropWhile_not (p := (· != '-')) (l := cs)
            (by
              rw [← this.2]; simp)
        simp only [← this.2, List.head_cons] at hd
        simpa using hd
      subst hx
      rw [← List.takeWhile_append_dropWhile (p := (· != '-')) (l := cs), ← this.1, ← this.2,
        tailS_ne _ (splitOn_ne '.' pre), List.intercalate_splitOn]
  · rintro ⟨a, b, c, pre, ha, hb, hc, hp, rfl⟩
    have hl : ∀ x ∈ a ++ '.' :: b ++ '.' :: c, (x != '-') = true := fun x hx => by
      simpa using (core_chars ha hb hc x hx).1
    by_cases hpre : pre = []
    · subst hpre
      have := span_free (p := (· != '-')) hl (r := tailS '-' []) (by simp [tailS])
      rw [this]
      exact (core_iff _).mpr ⟨a, b, c, ha, hb, hc, rfl⟩
    · rw [tailS_ne _ hpre]
      have := span_free (p := (· != '-')) hl (r := '-' :: ['.'].intercalate pre) (by simp)
      rw [this]
      simp only [Bool.and_eq_true, List.all_eq_true, preId_iff]
      refine ⟨(core_iff _).mpr ⟨a, b, c, ha, hb, hc, rfl⟩, ?_⟩
      rw [List.splitOn_intercalate '.' (dot_free_pre hp) hpre]
      exact hp

theorem build_free {ids : List (List Char)} (h : ∀ q ∈ ids, BuildIdS q) :
    ∀ i ∈ ids, '.' ∉ i ∧ '+' ∉ i := fun i hi =>
  ⟨fun hx => (idChar_not ((h i hi).2 '.' hx)).1 rfl, fun hx =>
    (idChar_not ((h i hi).2 '+' hx)).2.1 rfl⟩

theorem semver_iff (v : String) : semver v = true ↔ SemverS v := by
  have hS :
    SemverS v ↔ ∃ m bld, MainS m ∧ (∀ q ∈ bld, BuildIdS q) ∧ v.toList = m ++ tailS '+' bld := by
    constructor
    · rintro ⟨a, b, c, pre, bld, ha, hb, hc, hp, hq, he⟩
      exact ⟨_, bld, ⟨a, b, c, pre, ha, hb, hc, hp, rfl⟩, hq, by rw [he]⟩
    · rintro ⟨m, bld, ⟨a, b, c, pre, ha, hb, hc, hp, rfl⟩, hq, he⟩
      exact ⟨a, b, c, pre, bld, ha, hb, hc, hp, hq, by rw [he]⟩
  rw [hS]
  unfold semver
  constructor
  · intro h
    split at h
    · rename_i x hs
      refine ⟨x, [], (semverMain_iff x).mp h, by simp, ?_⟩
      have := List.intercalate_splitOn (xs := v.toList) '+'
      rw [hs] at this
      simpa [tailS] using this.symm
    · rename_i x y hs
      simp only [Bool.and_eq_true, List.all_eq_true, buildId_iff] at h
      refine ⟨x, y.splitOn '.', (semverMain_iff x).mp h.1, h.2, ?_⟩
      have := List.intercalate_splitOn (xs := v.toList) '+'
      rw [hs] at this
      rw [tailS_ne _ (splitOn_ne '.' y), List.intercalate_splitOn]
      simpa [List.intercalate_cons_cons] using this.symm
    · cases h
  · rintro ⟨m, bld, hm, hq, he⟩
    have hmp : '+' ∉ m := fun hx => (main_chars hm '+' hx).1 rfl
    rw [he]
    by_cases hb : bld = []
    · subst hb
      have : m.splitOn '+' = [m] := by
        simpa using List.splitOn_intercalate (ls := [m]) '+' (by simp [hmp]) (by simp)
      simp only [tailS, ↓reduceIte, List.append_nil, this]
      exact (semverMain_iff m).mpr hm
    · rw [tailS_ne _ hb]
      have hy : '+' ∉ ['.'].intercalate bld := fun hx => by
        rcases mem_intercalate hx with h | ⟨i, hi, hx⟩
        · cases h
        · exact (build_free hq i hi).2 hx
      have : (m ++ '+' :: ['.'].intercalate bld).splitOn '+' = [m, ['.'].intercalate bld] := by
        simpa [List.intercalate_cons_cons] using
          List.splitOn_intercalate (ls := [m, ['.'].intercalate bld]) '+' (by simp [hmp, hy])
            (by simp)
      rw [this]
      simp only [Bool.and_eq_true, List.all_eq_true, buildId_iff]
      refine ⟨(semverMain_iff m).mpr hm, ?_⟩
      rw [List.splitOn_intercalate '.' (fun i hi => (build_free hq i hi).1) hb]
      exact hq

/-! ## N4: packages keys -/

theorem takeWhile_free {p : Char → Bool} : ∀ (l : List Char), ∀ x ∈ l.takeWhile p, p x = true
  | [], _, h => by simp at h
  | y :: l, x, h => by
    cases hy : p y with
    | false => simp [hy] at h
    | true =>
      simp only [List.takeWhile_cons, hy, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | h
      · exact hy
      · exact takeWhile_free l x h

theorem dropWhile_head {p : Char → Bool} {l : List Char} {x : Char} {rest : List Char}
    (h : l.dropWhile p = x :: rest) : p x = false := by
  have :=
    List.head_dropWhile_not (p := p) (l := l)
      (by
        rw [h]; simp)
  simp only [h, List.head_cons] at this
  simpa using this

theorem split_at {p : Char → Bool} {l : List Char} {x : Char} {rest : List Char}
    (h : l.dropWhile p = x :: rest) : l = l.takeWhile p ++ x :: rest := by
  rw [← h, List.takeWhile_append_dropWhile]

theorem tw_dw {p : Char → Bool} {s n : List Char} {x : Char} (hs : ∀ y ∈ s, p y = true)
    (hx : p x = false) : (s ++ x :: n).takeWhile p = s ∧ (s ++ x :: n).dropWhile p = x :: n := by
  have := span_free (p := p) (l := s) (r := x :: n) hs (by simp [hx])
  rw [span_eq, Prod.mk.injEq] at this
  exact this

theorem free_of {c : Char} {s : List Char} (h : c ∉ s) : ∀ y ∈ s, (y != c) = true := fun y hy => by
  have : y ≠ c := fun e => h (e ▸ hy)
  simpa using this

theorem first_at {c : Char} {l1 l2 t1 t2 : List Char} (h1 : c ∉ l1) (h2 : c ∉ l2)
    (he : l1 ++ c :: t1 = l2 ++ c :: t2) : l1 = l2 ∧ t1 = t2 := by
  have a := tw_dw (n := t1) (free_of h1) (by simp : (c != c) = false)
  have b := tw_dw (n := t2) (free_of h2) (by simp : (c != c) = false)
  rw [he] at a
  refine ⟨a.1.symm.trans b.1, ?_⟩
  have := a.2.symm.trans b.2
  simpa using this

theorem nameOk_at (r : List Char) :
    nameOk ('@' :: r) = true ↔ ∃ s n, r = s ++ '/' :: n ∧ s ≠ [] ∧ '/' ∉ s ∧ n ≠ [] ∧ '/' ∉ n := by
  have hk :
    nameOk ('@' :: r) =
      match r.span (· != '/') with
      | (s, _ :: n) => !s.isEmpty && !n.isEmpty && !n.contains '/'
      | (_, []) => false :=
    rfl
  rw [hk, span_eq]
  constructor
  · intro h
    cases hd : r.dropWhile (· != '/') with
    | nil =>
      rw [hd] at h
      cases h
    | cons x n =>
      rw [hd] at h
      have hx : x = '/' := by simpa using dropWhile_head hd
      subst hx
      have h3 : n.contains '/' = false := by cases hn : n.contains '/' <;> simp_all
      have h2 : n.isEmpty = false := by cases hn : n.isEmpty <;> simp_all
      have h1 : (r.takeWhile (· != '/')).isEmpty = false := by
        cases hn : (r.takeWhile (· != '/')).isEmpty <;> simp_all
      refine
        ⟨r.takeWhile (· != '/'), n, split_at hd, by simpa using h1, fun hm => ?_, by simpa using h2,
          fun hm => ?_⟩
      · simpa using takeWhile_free r '/' hm
      · rw [← List.contains_iff_mem] at hm
        rw [hm] at h3
        cases h3
  · rintro ⟨s, n, rfl, h1, h2, h3, h4⟩
    obtain ⟨e1, e2⟩ := tw_dw (n := n) (free_of h2) (by simp : ('/' != '/') = false)
    rw [e1, e2]
    have a1 : s.isEmpty = false := by simpa using h1
    have a2 : n.isEmpty = false := by simpa using h3
    have a3 : n.contains '/' = false := by
      cases hn : n.contains '/' with
      | false => rfl
      | true => exact absurd (List.contains_iff_mem.mp hn) h4
    simp [a1, a2, h4]

theorem nameOk_iff (cs : List Char) : nameOk cs = true ↔ PkgNameS cs := by
  unfold PkgNameS
  cases cs with
  | nil => simp [nameOk]
  | cons c r =>
    by_cases hc : c = '@'
    · subst hc
      rw [nameOk_at]
      constructor
      · rintro ⟨s, n, rfl, h⟩
        exact .inl ⟨s, n, rfl, h⟩
      · rintro (⟨s, n, he, h⟩ | ⟨hh, -⟩)
        · rw [List.cons_append, List.cons.injEq] at he
          exact ⟨s, n, he.2, h⟩
        · exact absurd rfl hh
    · have hb : nameOk (c :: r) = !(c :: r).contains '/' := by
        rw [nameOk.eq_def]
        split
        · rename_i h
          simp only [List.cons.injEq] at h
          exact absurd h.1 hc
        · rfl
      rw [hb]
      have hnot : ¬∃ s n, c :: r = '@' :: s ++ '/' :: n ∧ s ≠ [] ∧ '/' ∉ s ∧ n ≠ [] ∧ '/' ∉ n := by
        rintro ⟨s, n, he, -⟩
        rw [List.cons_append, List.cons.injEq] at he
        exact hc he.1
      have hh : (c :: r).head? ≠ some '@' := by simpa using hc
      constructor
      · intro h
        refine .inr ⟨hh, fun hm => ?_⟩
        rw [← List.contains_iff_mem] at hm
        rw [hm] at h
        cases h
      · rintro (h | ⟨-, h⟩)
        · exact absurd h hnot
        · cases hn : (c :: r).contains '/' with
          | false => rfl
          | true => exact absurd (List.contains_iff_mem.mp hn) h

theorem splitKey_nil {key : String} (h : key.toList = []) : splitKey key = none := by
  simp [splitKey, h]

theorem splitKey_none {key : String} {c : Char} {r : List Char} (h : key.toList = c :: r)
    (hd : r.dropWhile (· != '@') = []) : splitKey key = none := by simp [splitKey, h, span_eq, hd]

theorem splitKey_cons {key : String} {c : Char} {r v' : List Char} (h : key.toList = c :: r)
    (hd : r.dropWhile (· != '@') = '@' :: v') :
    splitKey key =
      if (!v'.isEmpty && nameOk (c :: r.takeWhile (· != '@'))) = true then
        some (String.ofList (c :: r.takeWhile (· != '@')), String.ofList v')
      else none := by
  simp [splitKey, h, span_eq, hd]

theorem splitKey_iff (key name v : String) :
    splitKey key = some (name, v) ↔ PkgKeyS key name v := by
  unfold PkgKeyS
  cases hkey : key.toList with
  | nil =>
    rw [splitKey_nil hkey]
    simp only [reduceCtorEq, false_iff, not_exists, not_and]
    intro c nm hn _ he
    simp [hn] at he
  | cons c r =>
    constructor
    · intro h
      cases hd : r.dropWhile (· != '@') with
      | nil =>
        rw [splitKey_none hkey hd] at h
        cases h
      | cons x v' =>
        have hx : x = '@' := by simpa using dropWhile_head hd
        subst hx
        rw [splitKey_cons hkey hd] at h
        by_cases hcond : (!v'.isEmpty && nameOk (c :: r.takeWhile (· != '@'))) = true
        · simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hv : v'.isEmpty = false := by cases hn : v'.isEmpty <;> simp_all
          have hn : nameOk (c :: r.takeWhile (· != '@')) = true := by
            cases hn : nameOk (c :: r.takeWhile (· != '@')) <;> simp_all
          refine ⟨c, r.takeWhile (· != '@'), String.toList_ofList, fun hm => ?_, ?_, ?_, ?_⟩
          · simpa using takeWhile_free r '@' hm
          · rw [String.toList_ofList, String.toList_ofList, List.cons_append, ← split_at hd]
          · intro he
            have := congrArg String.toList he
            rw [String.toList_ofList] at this
            simp [this] at hv
          · rw [String.toList_ofList]
            exact (nameOk_iff _).mp hn
        · simp only [hcond, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at h
    · rintro ⟨c', nm, hn, hat, hkey', hv, hname⟩
      rw [hn, List.cons_append, List.cons.injEq] at hkey'
      obtain ⟨rfl, rfl⟩ := hkey'
      obtain ⟨e1, e2⟩ := tw_dw (n := v.toList) (free_of hat) (by simp : ('@' != '@') = false)
      rw [splitKey_cons hkey e2, e1]
      have hv' : v.toList.isEmpty = false := by
        cases he : v.toList.isEmpty with
        | false => rfl
        | true =>
          have : v.toList = [] := by simpa using he
          exact
            absurd
              (by
                rw [← String.toList_inj, this]; rfl)
              hv
      rw [hn] at hname
      have hc : (!v.toList.isEmpty && nameOk (c :: nm)) = true := by
        rw [hv', (nameOk_iff _).mpr hname]
        rfl
      simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      rw [← hn, String.ofList_toList, String.ofList_toList]
      exact ⟨rfl, rfl⟩

/-! ## N4: the version forms' classes -/

theorem classOf_iff (v : String) (c : Class) : classOf v = some c ↔ ClassOfS v c := by
  unfold ClassOfS
  rw [← semver_iff, ← pre_iff, ← pre_iff, ← pre_iff]
  unfold classOf
  by_cases h1 : semver v = true
  · simp only [h1, ↓reduceIte, Option.some.injEq, true_and, not_true_eq_false, false_and, or_false]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  · by_cases h2 : (pre "http://" v = true ∨ pre "https://" v = true)
    · have h2' : (pre "http://" v || pre "https://" v) = true := by simpa using h2
      simp only [h1, Bool.false_eq_true, ↓reduceIte, h2', Option.some.injEq, false_and, false_or,
        not_false_eq_true, true_and, h2, not_true_eq_false, false_and, or_false]
      exact ⟨fun h => h.symm, fun h => h.symm⟩
    · have h2' : (pre "http://" v || pre "https://" v) = false := by
        cases hb : (pre "http://" v || pre "https://" v) with
        | false => rfl
        | true => exact absurd (by simpa using hb) h2
      by_cases h3 : pre "file:" v = true
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2', h3, Option.some.injEq, false_and,
          false_or, not_false_eq_true, true_and, h2]
        exact ⟨fun h => h.symm, fun h => h.symm⟩
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2', h3, reduceCtorEq, false_and, false_or,
          h2, false_iff]
        simp

theorem semver_head {v : String} (h : SemverS v) : ∃ d rest, v.toList = d :: rest ∧ DigitS d := by
  obtain ⟨a, b, c, pre, bld, ha, -, -, -, -, he⟩ := h
  cases a with
  | nil => exact absurd rfl (numId_ne ha)
  | cons d r =>
    exact
      ⟨d, r ++ ['.'] ++ b ++ ['.'] ++ c ++ tailS '-' pre ++ tailS '+' bld, by
        rw [he]; simp, numId_digits ha d (by simp)⟩

theorem semver_colon {v : String} (h : SemverS v) : ':' ∉ v.toList := by
  obtain ⟨a, b, c, pre, bld, ha, hb, hc, hp, hq, he⟩ := h
  rw [he]
  intro hm
  rw [List.mem_append] at hm
  rcases hm with hm | hm
  · exact (main_chars ⟨a, b, c, pre, ha, hb, hc, hp, rfl⟩ ':' hm).2.1 rfl
  · rcases mem_tailS hm with h | h | ⟨i, hi, hm⟩
    · cases h
    · cases h
    · exact (idChar_not ((hq i hi).2 ':' hm)).2.2.1 rfl

theorem prefix_parts {p v : String} {u : String} (h : v = p ++ u) :
    v.toList = p.toList ++ u.toList := by rw [h, String.toList_append]

/-- N4's named-registry rule decides a cause alone: such a version text has no class. -/
theorem namedRegistry_classOf {v : String} (h : namedRegistry v = true) : classOf v = none := by
  have hk :
    namedRegistry v =
      match v.toList.span (· != ':') with
      | (c :: r, _ :: s) =>
        (identChar c && c != '-') && r.all (fun x => identChar x || x == '.' || x == '_') &&
          c :: r != "file".toList &&
          semver (String.ofList s)
      | _ => false :=
    rfl
  rw [hk, span_eq] at h
  cases hd : v.toList.dropWhile (· != ':') with
  | nil =>
    rw [hd] at h
    cases ht : v.toList.takeWhile (· != ':') <;> (rw [ht] at h; cases h)
  | cons x s =>
    have hx : x = ':' := by simpa using dropWhile_head hd
    subst hx
    cases ht : v.toList.takeWhile (· != ':') with
    | nil =>
      rw [hd, ht] at h
      cases h
    | cons c r =>
      rw [hd, ht] at h
      have hfile : (c :: r != "file".toList) = true := by
        cases hf : (c :: r != "file".toList) <;> simp_all
      have hsem : semver (String.ofList s) = true := by
        cases hf : semver (String.ofList s) <;> simp_all
      have hsem' := (semver_iff _).mp hsem
      have hv : v.toList = (c :: r) ++ ':' :: s := by
        rw [← ht]
        exact split_at hd
      have hcol : ':' ∉ c :: r := fun hm => by
        have := takeWhile_free v.toList ':' (ht ▸ hm)
        simp at this
      obtain ⟨d, rest, hd', hdig⟩ := semver_head hsem'
      rw [String.toList_ofList] at hd'
      cases h1 : classOf v with
      | none => rfl
      | some k =>
        exfalso
        rcases (classOf_iff v k).mp h1 with ⟨hS, -⟩ | ⟨-, hP, -⟩ | ⟨-, -, hF, -⟩
        · exact
            semver_colon hS
              (by
                rw [hv]; simp)
        · rcases hP with ⟨u, hu⟩ | ⟨u, hu⟩
          · have hp := prefix_parts hu
            have hp2 :
              (c :: r) ++ ':' :: s = ['h', 't', 't', 'p'] ++ ':' :: (['/', '/'] ++ u.toList) := by
              rw [← hv, hp]
              rfl
            obtain ⟨-, e2⟩ := first_at hcol (by decide) hp2
            rw [e2] at hd'
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hd'
            exact (digit_not hdig).2.2.2.2 hd'.1.symm
          · have hp := prefix_parts hu
            have hp2 :
              (c :: r) ++ ':' :: s =
                ['h', 't', 't', 'p', 's'] ++ ':' :: (['/', '/'] ++ u.toList) := by
              rw [← hv, hp]
              rfl
            obtain ⟨-, e2⟩ := first_at hcol (by decide) hp2
            rw [e2] at hd'
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hd'
            exact (digit_not hdig).2.2.2.2 hd'.1.symm
        · obtain ⟨u, hu⟩ := hF
          have hp := prefix_parts hu
          have hp2 : (c :: r) ++ ':' :: s = ['f', 'i', 'l', 'e'] ++ ':' :: u.toList := by
            rw [← hv, hp]
            rfl
          obtain ⟨e1, -⟩ := first_at hcol (by decide) hp2
          rw [e1] at hfile
          exact absurd hfile (by decide)

end FvdepAudit.Scan.Pnpm.Proof

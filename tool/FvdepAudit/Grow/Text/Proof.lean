import FvdepAudit.Grow.Text.Spec
import FvdepAudit.Package.Grammar.Proof

/-! Each growth text check decides its spec (`FvdepAudit.Grow.Text.Spec`): I1's names + versions,
Q1's targets (a parse ⇔ well-formed parts spelled), S4's names + URLs, S6's dates + window. -/

namespace FvdepAudit.Grow.Text.Proof

open FvdepCore.Ids FvdepCore.Package.Grammar FvdepCore.Grow.Text
open FvdepAudit.Package.Grammar.Spec FvdepAudit.Package.Grammar.Proof FvdepAudit.Grow.Text.Spec

/-! ## Prefixes -/

theorem afterPrefix_iff : ∀ (p cs r : List Char), afterPrefix p cs = some r ↔ cs = p ++ r
  | [], cs, r => by simp [afterPrefix]
  | _ :: _, [], r => by simp [afterPrefix]
  | a :: ps, c :: cs, r => by
    by_cases h : a = c
    · subst h
      simp [afterPrefix, afterPrefix_iff ps cs r]
    · have hb : (a == c) = false := by simpa using h
      simp only [afterPrefix, hb, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff,
        List.cons_append, List.cons.injEq, not_and]
      intro e
      exact absurd e.symm h

/-! ## Character classes -/

theorem segChar_iff (c : Char) : segChar c = true ↔ SegChar c := by
  simp [segChar, SegChar, alnum_iff]

theorem verChar_iff' (c : Char) : verChar c = true ↔ VerChar c := by
  simp [verChar, VerChar, alnum_iff]

theorem nameChar_iff (c : Char) : nameChar c = true ↔ NameChar c := by
  simp [nameChar, NameChar, alnum_iff]

theorem alnum_not {c : Char} (h : Alnum c) : c ≠ '@' ∧ c ≠ '#' ∧ c ≠ '/' ∧ c ≠ '.' := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rintro rfl
      revert h
      unfold Alnum Upper Lower Dig
      decide

theorem segChar_not {c : Char} (h : SegChar c) : c ≠ '@' ∧ c ≠ '#' ∧ c ≠ '/' := by
  rcases h with h | h
  · exact ⟨(alnum_not h).1, (alnum_not h).2.1, (alnum_not h).2.2.1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> decide

theorem verChar_not {c : Char} (h : VerChar c) : c ≠ '@' ∧ c ≠ '#' := by
  rcases h with h | h
  · exact ⟨(alnum_not h).1, (alnum_not h).2.1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

theorem seg_not {cs : List Char} (h : SegText cs) : '@' ∉ cs ∧ '#' ∉ cs ∧ '/' ∉ cs := by
  obtain ⟨c, rest, rfl, hc, hr⟩ := h
  refine ⟨?_, ?_, ?_⟩ <;> intro hm <;> rcases List.mem_cons.mp hm with he | he
  · exact (alnum_not hc).1 he.symm
  · exact (segChar_not (hr _ he)).1 rfl
  · exact (alnum_not hc).2.1 he.symm
  · exact (segChar_not (hr _ he)).2.1 rfl
  · exact (alnum_not hc).2.2.1 he.symm
  · exact (segChar_not (hr _ he)).2.2 rfl

/-! ## I1 transport names + versions -/

theorem isSeg_iff (cs : List Char) : isSeg cs = true ↔ SegText cs := by
  cases cs with
  | nil => simp [isSeg, SegText]
  | cons c
    rest =>
    simp only [isSeg, Bool.and_eq_true, alnum_iff, List.all_eq_true, segChar_iff, SegText,
      List.cons.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨c, rest, ⟨rfl, rfl⟩, h1, h2⟩
    · rintro ⟨c', rest', ⟨rfl, rfl⟩, h1, h2⟩
      exact ⟨h1, h2⟩

theorem nodd_nil : NoDotDot [] := by
  rintro ⟨a, b, h⟩
  cases a <;> simp at h

theorem nodd_cons (c : Char) (cs : List Char) :
    NoDotDot (c :: cs) ↔ ¬(c = '.' ∧ cs.head? = some '.') ∧ NoDotDot cs := by
  unfold NoDotDot
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl, hh⟩
      cases cs with
      | nil => simp at hh
      | cons d ds =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst hh
        exact h ⟨[], ds, rfl⟩
    · rintro ⟨a, b, rfl⟩
      exact h ⟨c :: a, b, rfl⟩
  · rintro ⟨h1, h2⟩ ⟨a, b, he⟩
    cases a with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact h1 ⟨rfl, rfl⟩
    | cons a0 a' =>
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact h2 ⟨a', b, rfl⟩

theorem noDotDot_iff : ∀ cs : List Char, noDotDot cs = true ↔ NoDotDot cs
  | [] => by
    simp only [noDotDot, true_iff]; exact nodd_nil
  | c :: cs => by
    rw [nodd_cons, ← noDotDot_iff cs]
    simp only [noDotDot, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne, ne_eq, not_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun hc hh => ?_, h2⟩
      rcases h1 with h1 | h1
      · exact h1 hc
      · exact h1 hh
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_cases hc : c = '.'
      · exact .inr (h1 hc)
      · exact .inl hc

theorem isNameBody_iff (cs : List Char) :
    isNameBody cs = true ↔
      SegText cs ∨
        ∃ scope name, cs = '@' :: (scope ++ '/' :: name) ∧ SegText scope ∧ SegText name := by
  cases cs with
  | nil => simp [isNameBody, SegText]
  | cons c rest =>
    by_cases hc : c = '@'
    · subst hc
      have hns : ¬SegText ('@' :: rest) := by
        rintro ⟨c', r', he, ha, -⟩
        simp only [List.cons.injEq] at he
        exact (alnum_not ha).1 he.1.symm
      simp only [isNameBody, beq_self_eq_true, ↓reduceIte]
      constructor
      · intro h
        rcases hb : brk '/' rest with ⟨scope, _ | name⟩
        · rw [hb] at h
          simp at h
        · rw [hb] at h
          obtain ⟨e, -⟩ := brk_some hb
          simp only [Bool.and_eq_true, isSeg_iff] at h
          exact .inr ⟨scope, name, by rw [e], h.1, h.2⟩
      · rintro (h | ⟨scope, name, he, hs, hn⟩)
        · exact absurd h hns
        · simp only [List.cons.injEq, true_and] at he
          subst he
          rw [brk_append '/' scope name (seg_not hs).2.2]
          simp [isSeg_iff, hs, hn]
    · have hb : (c == '@') = false := by simpa using hc
      simp only [isNameBody, hb, Bool.false_eq_true, ↓reduceIte, isSeg_iff]
      constructor
      · exact .inl
      · rintro (h | ⟨scope, name, he, -, -⟩)
        · exact h
        · simp only [List.cons.injEq] at he
          exact absurd he.1 hc

theorem isTransportName_iff (s : String) : isTransportName s = true ↔ TransportNameText s := by
  simp only [isTransportName, Bool.and_eq_true, decide_eq_true_eq, noDotDot_iff, isNameBody_iff,
    TransportNameText, and_assoc]

theorem isVersion_iff (s : String) : isVersion s = true ↔ VersionText s := by
  unfold isVersion VersionText
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  apply and_congr_right
  intro _
  cases s.toList with
  | nil => simp
  | cons c
    cs =>
    simp only [Bool.and_eq_true, List.cons.injEq, bne_iff_ne, ne_eq, List.all_eq_true, verChar_iff']
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨c, cs, ⟨rfl, rfl⟩, h1, h2, h3⟩
    · rintro ⟨c', cs', ⟨rfl, rfl⟩, h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩

theorem version_not {v : String} (h : VersionText v) : '@' ∉ v.toList ∧ '#' ∉ v.toList := by
  obtain ⟨-, c, rest, he, -, hc, hr⟩ := h
  rw [he]
  refine ⟨?_, ?_⟩ <;> intro hm <;> rcases List.mem_cons.mp hm with e | e
  · exact (verChar_not hc).1 e.symm
  · exact (verChar_not (hr _ e)).1 rfl
  · exact (verChar_not hc).2 e.symm
  · exact (verChar_not (hr _ e)).2 rfl

/-! ## S4 names -/

theorem isName_iff (s : String) : isName s = true ↔ GrowNameText s := by
  unfold isName GrowNameText
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  apply and_congr_right
  intro _
  cases s.toList with
  | nil => simp
  | cons c
    cs =>
    simp only [Bool.and_eq_true, List.cons.injEq, bne_iff_ne, ne_eq, List.all_eq_true, nameChar_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨c, cs, ⟨rfl, rfl⟩, h1, h2, h3⟩
    · rintro ⟨c', cs', ⟨rfl, rfl⟩, h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩

/-! ## Q1 targets -/

theorem text_toList (t : Target) : t.text.toList = t.chars := String.toList_ofList

/-- `splitVer` parts its input: the package, then `@` + the version when one follows. -/
theorem splitVer_cases (cs : List Char) :
    cs = (splitVer cs).1 ++ ((splitVer cs).2.map ('@' :: ·)).getD [] := by
  cases cs with
  | nil => rfl
  | cons c rest =>
    by_cases hc : c = '@'
    · subst hc
      obtain ⟨-, h2⟩ := brk_cases '@' rest
      rcases hb : brk '@' rest with ⟨p, v⟩
      rw [hb] at h2
      simp only [splitVer, beq_self_eq_true, ↓reduceIte, hb, List.cons_append]
      exact congrArg ('@' :: ·) h2
    · have hb : (c == '@') = false := by simpa using hc
      simp only [splitVer, hb, Bool.false_eq_true, ↓reduceIte]
      exact (brk_cases '@' (c :: rest)).2

theorem mem_join {sep x : Char} :
    ∀ {parts : List (List Char)}, x ∈ join sep parts → x = sep ∨ ∃ p ∈ parts, x ∈ p
  | [], h => by simp [join] at h
  | [p], h => Or.inr ⟨p, by simp, by simpa [join] using h⟩
  | p :: q :: ps, h => by
    simp only [join, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact Or.inr ⟨p, by simp, h⟩
    · exact Or.inl h
    · rcases mem_join h with h | ⟨p', hp, hx⟩
      · exact Or.inl h
      · exact Or.inr ⟨p', List.mem_cons_of_mem _ hp, hx⟩

theorem join_ne {sep : Char} {parts : List (List Char)} (h : parts ≠ [])
    (hp : ∀ p ∈ parts, p ≠ []) : join sep parts ≠ [] := by
  match parts with
  | [] => exact absurd rfl h
  | [p] => simpa [join] using hp p (by simp)
  | p :: q :: ps => simp [join]

theorem crateChar_not {c : Char} (h : Alnum c ∨ c ∈ ['_', '-']) : c ≠ '@' ∧ c ≠ '#' := by
  rcases h with h | h
  · exact ⟨(alnum_not h).1, (alnum_not h).2.1⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> decide

/-- A crates.io or PyPI name: nonempty, no `@`, no `#`. -/
theorem plain_pkg {e : Eco} {p : String} (he : e ≠ .npm) (h : PkgText e p) :
    p.toList ≠ [] ∧ '@' ∉ p.toList ∧ '#' ∉ p.toList := by
  cases e with
  | npm => exact absurd rfl he
  | crates =>
    obtain ⟨-, c, rest, hs, hc, hr⟩ := h
    have hca : Alnum c := by
      rcases hc with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    rw [hs]
    refine ⟨by simp, ?_, ?_⟩ <;> intro hm <;> rcases List.mem_cons.mp hm with e | e
    · exact (alnum_not hca).1 e.symm
    · exact (crateChar_not (hr _ e)).1 rfl
    · exact (alnum_not hca).2.1 e.symm
    · exact (crateChar_not (hr _ e)).2 rfl
  | pypi =>
    obtain ⟨-, parts, hne, hs, hp⟩ := h
    have hx : ∀ x : Char, x ≠ '-' → ¬Alnum x → x ∉ p.toList := by
      intro x hx hna hm
      rw [hs] at hm
      rcases mem_join hm with h | ⟨q, hq, hxq⟩
      · exact hx h
      · exact hna (Or.inr ((hp q hq).2 x hxq))
    refine
      ⟨?_, hx '@' (by decide) fun h => (alnum_not h).1 rfl,
        hx '#' (by decide) fun h => (alnum_not h).2.1 rfl⟩
    rw [hs]
    exact join_ne hne fun q hq => (hp q hq).1

theorem isCrateName_iff (s : String) : isCrateName s = true ↔ CrateNameText s := by
  unfold isCrateName CrateNameText
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  apply and_congr_right
  intro _
  cases s.toList with
  | nil => simp
  | cons c
    rest =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, upper_iff, lower_iff, List.all_eq_true,
      List.cons.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨c, rest, ⟨rfl, rfl⟩, h1, fun x hx => ?_⟩
      simpa [crateChar, alnum_iff] using h2 x hx
    · rintro ⟨c', rest', ⟨rfl, rfl⟩, h1, h2⟩
      refine ⟨h1, fun x hx => ?_⟩
      simpa [crateChar, alnum_iff] using h2 x hx

theorem isPypiName_iff (s : String) : isPypiName s = true ↔ PypiNameText s := by
  simp [isPypiName, PypiNameText, isKebab_iff]

/-- I1: `isPkg` decides an ecosystem's package name. -/
theorem isPkg_iff (e : Eco) (s : String) : isPkg e s = true ↔ PkgText e s := by
  cases e with
  | npm => exact isTransportName_iff s
  | crates => exact isCrateName_iff s
  | pypi => exact isPypiName_iff s

/-- Q1: a text's ecosystem + the rest = its spelling read back. -/
theorem splitEco_iff (cs r : List Char) (e : Eco) :
    splitEco cs = some (e, r) ↔ cs = e.chars ++ r := by
  constructor
  · intro h
    unfold splitEco at h
    split at h
    · rename_i r' h1
      cases h
      exact (afterPrefix_iff _ _ _).mp h1
    · split at h
      · rename_i r' h1
        cases h
        exact (afterPrefix_iff _ _ _).mp h1
      · split at h
        · rename_i r' h1
          cases h
          exact (afterPrefix_iff _ _ _).mp h1
        · cases h
  · rintro rfl
    cases e <;> simp [splitEco, Eco.chars, afterPrefix]

/-- An npm name's package part reads back from `splitVer` whatever version follows. -/
theorem splitVer_npm {p : String} (h : TransportNameText p) (v : Option (List Char)) :
    splitVer (p.toList ++ (v.map ('@' :: ·)).getD []) = (p.toList, v) := by
  obtain ⟨-, -, hb⟩ := h
  rcases hb with ⟨c, rest, he, hc, hr⟩ | ⟨scope, name, he, hs, hn⟩
  · have hca : c ≠ '@' := (alnum_not hc).1
    have hfree : '@' ∉ c :: rest := (seg_not ⟨c, rest, rfl, hc, hr⟩).1
    have hb' : (c == '@') = false := by simpa using hca
    rw [he]
    simp only [List.cons_append, splitVer, hb', Bool.false_eq_true, ↓reduceIte]
    cases v with
    | none => simpa using brk_free '@' (c :: rest) hfree
    | some x => simpa using brk_append '@' (c :: rest) x hfree
  · have hfree : '@' ∉ scope ++ '/' :: name := by
      simp only [List.mem_append, List.mem_cons, not_or]
      exact ⟨(seg_not hs).1, by decide, (seg_not hn).1⟩
    rw [he]
    simp only [List.cons_append, splitVer, beq_self_eq_true, ↓reduceIte]
    cases v with
    | none =>
      simp only [Option.map_none, Option.getD_none, List.append_nil]
      rw [brk_free '@' _ hfree]
    | some x =>
      simp only [Option.map_some, Option.getD_some]
      rw [brk_append '@' _ x hfree]

/-- A target's package part reads back from `splitVer` whatever version follows. -/
theorem splitVer_pkg {e : Eco} {p : String} (h : PkgText e p) (v : Option (List Char)) :
    splitVer (p.toList ++ (v.map ('@' :: ·)).getD []) = (p.toList, v) := by
  by_cases he : e = .npm
  · subst he
    exact splitVer_npm h v
  · obtain ⟨hne, hfree, -⟩ := plain_pkg he h
    cases hs : p.toList with
    | nil => exact absurd hs hne
    | cons c rest =>
      rw [hs] at hfree
      have hc : (c == '@') = false := by
        have : c ≠ '@' := fun h => hfree (h ▸ List.mem_cons_self)
        simpa using this
      simp only [List.cons_append, splitVer, hc, Bool.false_eq_true, ↓reduceIte]
      cases v with
      | none => simpa using brk_free '@' (c :: rest) hfree
      | some x => simpa using brk_append '@' (c :: rest) x hfree

/-- `#` lies outside a target's package + version part. -/
theorem hash_free {t : Target} (h : TargetWF t) :
    '#' ∉ t.pkg.toList ++ (t.ver.map fun v => '@' :: v.toList).getD [] := by
  obtain ⟨hpk, hv, -⟩ := h
  have hp : '#' ∉ t.pkg.toList := by
    by_cases hn : t.eco = .npm
    · rw [hn] at hpk
      obtain ⟨-, -, hb⟩ := hpk
      rcases hb with hs | ⟨scope, name, he, hs, hn⟩
      · exact (seg_not hs).2.1
      · rw [he]
        simp only [List.mem_cons, List.mem_append, not_or]
        exact ⟨by decide, (seg_not hs).2.1, by decide, (seg_not hn).2.1⟩
    · exact (plain_pkg hn hpk).2.2
  cases hver : t.ver with
  | none => simpa using hp
  | some x =>
    have hx := version_not (hv x hver)
    simp only [Option.map_some, Option.getD_some, List.mem_append, List.mem_cons, not_or]
    exact ⟨hp, by decide, hx.2⟩

theorem kebab_ofList (v : List Char) : KebabText (String.ofList v).toList ↔ KebabText v := by
  rw [String.toList_ofList]

theorem partsOf_text {eco : Eco} {pkg : String} {ver var : Option String}
    (h : TargetWF ⟨eco, pkg, ver, var⟩) :
    partsOf eco
        (pkg.toList ++ (ver.map fun v => '@' :: v.toList).getD [] ++
          (var.map fun v => '#' :: v.toList).getD []) =
      some ⟨eco, pkg, ver, var⟩ := by
  have hfree := hash_free h
  have hsplit0 := splitVer_pkg h.1 (ver.map String.toList)
  obtain ⟨hp, hv, hk, -, -⟩ := h
  simp only at hfree hp hv hk
  have hbrk :
    brk '#'
        (pkg.toList ++ (ver.map fun v => '@' :: v.toList).getD [] ++
          (var.map fun v => '#' :: v.toList).getD []) =
      (pkg.toList ++ (ver.map fun v => '@' :: v.toList).getD [], var.map String.toList) := by
    cases var with
    | none => simpa using brk_free '#' _ hfree
    | some x => simpa using brk_append '#' _ x.toList hfree
  have hsplit :
    splitVer (pkg.toList ++ (ver.map fun v => '@' :: v.toList).getD []) =
      (pkg.toList, ver.map String.toList) := by
    simpa [Option.map_map, Function.comp_def] using hsplit0
  have hcheck :
    (isPkg eco pkg && (ver.map String.toList).all (fun v => isVersion (String.ofList v)) &&
        (var.map String.toList).all isKebab) =
      true := by
    simp only [Bool.and_eq_true, isPkg_iff]
    refine ⟨⟨hp, ?_⟩, ?_⟩
    · cases ver with
      | none => rfl
      | some x =>
        simp only [Option.map_some, Option.all_some, String.ofList_toList]
        exact (isVersion_iff x).mpr (hv x rfl)
    · cases var with
      | none => rfl
      | some x =>
        simp only [Option.map_some, Option.all_some]
        exact (isKebab_iff _).mpr (hk x rfl)
  unfold partsOf
  rw [hbrk]
  simp only
  rw [hsplit]
  simp only [String.ofList_toList, hcheck, ↓reduceIte, Option.map_map, Function.comp_def,
    Option.map_id']

/-- Q1: a text parses exactly when it spells well-formed parts, giving those parts. -/
theorem parse_iff (s : String) (t : Target) :
    Target.parse s = some t ↔ TargetWF t ∧ s = t.text := by
  constructor
  · intro h
    unfold Target.parse at h
    by_cases hsz : s.utf8ByteSize ≤ 256
    · simp only [hsz, ↓reduceIte] at h
      rcases hp : splitEco s.toList with _ | ⟨eco, rest⟩
      · rw [hp] at h
        simp at h
      · simp only [hp] at h
        have hs := (splitEco_iff s.toList rest eco).mp hp
        rcases hpo : partsOf eco rest with _ | t'
        · simp [hpo] at h
        · simp only [hpo] at h
          simp only [Bool.or_eq_true, Option.isNone_iff_eq_none] at h
          by_cases hc : t'.ver = none ∨ isPackageId s = true
          · simp only [hc, ↓reduceIte, Option.some.injEq] at h
            subst h
            unfold partsOf at hpo
            rcases hbrk : brk '#' rest with ⟨body, var⟩
            rw [hbrk] at hpo
            rcases hsp : splitVer body with ⟨pkg, ver⟩
            simp only [hsp] at hpo
            split at hpo
            · rename_i hchk
              simp only [Option.some.injEq] at hpo
              subst hpo
              have hrest := (brk_cases '#' rest).2
              rw [hbrk] at hrest
              have hbody := splitVer_cases body
              rw [hsp] at hbody
              have hchars :
                (Target.mk eco (String.ofList pkg) (ver.map String.ofList)
                      (var.map String.ofList)).chars =
                  s.toList := by
                rw [hs]
                simp only [Target.chars, String.toList_ofList, Option.map_map, Function.comp_def,
                  List.append_assoc]
                rw [hrest]
                simp only [Option.map, hbody]
                cases ver <;> cases var <;> simp
              have hst :
                s =
                  (Target.mk eco (String.ofList pkg) (ver.map String.ofList)
                      (var.map String.ofList)).text := by
                rw [Target.text, hchars, String.ofList_toList]
              simp only [Bool.and_eq_true, isPkg_iff] at hchk
              obtain ⟨⟨hpk, hvr⟩, hkb⟩ := hchk
              refine ⟨⟨hpk, ?_, ?_, ?_, ?_⟩, hst⟩
              · intro v hv
                cases ver with
                | none => simp at hv
                | some x =>
                  simp only [Option.map_some, Option.some.injEq] at hv
                  subst hv
                  simpa [isVersion_iff] using hvr
              · intro v hv
                cases var with
                | none => simp at hv
                | some x =>
                  simp only [Option.map_some, Option.some.injEq] at hv
                  subst hv
                  rw [String.toList_ofList]
                  simpa [isKebab_iff] using hkb
              · rw [← hst]
                exact hsz
              · intro hne
                rcases hc with hc | hc
                · exact absurd hc hne
                · rw [← hst]
                  exact (isPackageId_iff s).mp hc
            · simp at hpo
          · simp only [hc, ↓reduceIte, reduceCtorEq] at h
    · simp [hsz] at h
  · rintro ⟨h, rfl⟩
    have hp :
      splitEco t.text.toList =
        some
          (t.eco,
            t.pkg.toList ++ (t.ver.map fun v => '@' :: v.toList).getD [] ++
              (t.variant.map fun v => '#' :: v.toList).getD []) := by
      rw [splitEco_iff, text_toList]
      simp only [Target.chars, List.append_assoc]
    have hsz := h.2.2.2.1
    have hpid := h.2.2.2.2
    have hpt :
      partsOf t.eco
          (t.pkg.toList ++ (t.ver.map fun v => '@' :: v.toList).getD [] ++
            (t.variant.map fun v => '#' :: v.toList).getD []) =
        some t := by
      rcases t with ⟨eco, pkg, ver, var⟩
      exact partsOf_text h
    unfold Target.parse
    simp only [hsz, ↓reduceIte, hp, hpt]
    by_cases hv : t.ver = none
    · simp [hv]
    · simp [(isPackageId_iff _).mpr (hpid hv)]

theorem isTarget_iff (s : String) : isTarget s = true ↔ TargetText s := by
  unfold isTarget TargetText
  constructor
  · intro h
    rcases hp : Target.parse s with _ | t
    · rw [hp] at h
      simp at h
    · exact ⟨t, ((parse_iff s t).mp hp)⟩
  · rintro ⟨t, h⟩
    rw [(parse_iff s t).mpr h]
    rfl

theorem isPid_iff (s : String) : isPid s = true ↔ PidText s := by
  unfold isPid PidText
  constructor
  · intro h
    rcases hp : Target.parse s with _ | t
    · rw [hp] at h
      simp at h
    · rw [hp] at h
      obtain ⟨hw, he⟩ := (parse_iff s t).mp hp
      simp only [Option.any_some, Option.isSome_iff_ne_none] at h
      exact ⟨t, hw, h, he⟩
  · rintro ⟨t, hw, hv, he⟩
    rw [(parse_iff s t).mpr ⟨hw, he⟩]
    simpa [Option.isSome_iff_ne_none] using hv

/-! ## S4 URLs -/

theorem urlChar_iff (c : Char) : urlChar c = true ↔ 0x21 ≤ c.toNat ∧ c.toNat ≤ 0x7E := by
  simp [urlChar]

theorem authEnd_iff (c : Char) : authEnd c = true ↔ c ∈ ['/', '?', '#'] := by
  simp [authEnd, or_assoc]

theorem contains_false {l : List Char} {a : Char} : l.contains a = false ↔ a ∉ l := by
  rw [← Bool.not_eq_true, List.contains_iff_mem]

theorem isUrl_iff (s : String) : isUrl s = true ↔ UrlText s := by
  unfold isUrl UrlText
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h
    rcases hp : afterPrefix httpsChars s.toList with _ | rest
    · rw [hp] at h
      simp at h
    · rw [hp] at h
      have hs := (afterPrefix_iff httpsChars s.toList rest).mp hp
      simp only [Bool.and_eq_true, List.all_eq_true, urlChar_iff, Bool.not_eq_true',
        List.isEmpty_eq_false_iff, contains_false] at h
      obtain ⟨⟨⟨hch, hne⟩, hat⟩, hbs⟩ := h
      refine
        ⟨rest.takeWhile (fun c => !authEnd c), rest.dropWhile (fun c => !authEnd c), ?_, hne, ?_,
          ?_, ?_⟩
      · rw [hs, List.append_assoc, List.takeWhile_append_dropWhile]
        rfl
      · intro c hc
        rw [List.takeWhile_append_dropWhile] at hc
        exact hch c hc
      · intro c hc hm
        have hp' := List.all_eq_true.mp List.all_takeWhile c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl
        · simp [authEnd] at hp'
        · simp [authEnd] at hp'
        · simp [authEnd] at hp'
        · exact hat hc
        · exact hbs hc
      · intro c t' ht
        have hne' : rest.dropWhile (fun c => !authEnd c) ≠ [] := by
          rw [ht]
          simp
        have hhd := List.head_dropWhile_not (fun c => !authEnd c) hne'
        simp only [ht, List.head_cons, Bool.not_eq_eq_eq_not, Bool.not_false] at hhd
        exact (authEnd_iff c).mp hhd
  · rintro ⟨auth, tail, hs, hne, hch, hauth, htail⟩
    have hp : afterPrefix httpsChars s.toList = some (auth ++ tail) := by
      rw [afterPrefix_iff, hs]
      rfl
    have hpos : ∀ c ∈ auth, (!authEnd c) = true := by
      intro c hc
      have := hauth c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
      simp [authEnd, this.1, this.2.1, this.2.2.1]
    have htw : (auth ++ tail).takeWhile (fun c => !authEnd c) = auth := by
      rw [List.takeWhile_append_of_pos hpos]
      cases tail with
      | nil => simp
      | cons c t' =>
        have hc := htail c t' rfl
        have hc' : ¬(!authEnd c) = true := by simp [(authEnd_iff c).mpr hc]
        rw [List.takeWhile_cons_of_neg (p := fun a => !authEnd a) hc', List.append_nil]
    rw [hp]
    simp only [htw, Bool.and_eq_true, List.all_eq_true, urlChar_iff, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, contains_false]
    exact ⟨⟨⟨hch, hne⟩, fun hm => hauth '@' hm (by simp)⟩, fun hm => hauth '\\' hm (by simp)⟩

/-! ## S6 dates -/

theorem leap_iff (y : Nat) : leap y = true ↔ (y % 400 = 0 ∨ y % 4 = 0 ∧ y % 100 ≠ 0) := by
  simp only [leap, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, bne_iff_ne, ne_eq]
  omega

theorem monthDays_eq (y m : Nat) (h1 : 1 ≤ m) (h2 : m ≤ 12) : monthDays y m = daysInS y m := by
  have hl := leap_iff y
  rcases
    (by omega :
      m = 1 ∨
        m = 2 ∨
        m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · simp only [monthDays, daysInS, beq_self_eq_true, ↓reduceIte]
    by_cases h : leap y = true
    · simp only [h, ↓reduceIte, hl.mp h]
    · have h' : ¬(y % 400 = 0 ∨ y % 4 = 0 ∧ y % 100 ≠ 0) := fun e => h (hl.mpr e)
      simp only [Bool.not_eq_true] at h
      simp only [h, Bool.false_eq_true, ↓reduceIte, h']
  all_goals rfl

theorem monthDays_pos (y m : Nat) : 28 ≤ monthDays y m := by
  unfold monthDays
  split
  · split <;> omega
  · split <;> omega

theorem dval_eq (c : Char) : dval c = digitS c := rfl

/-- S6: a date text's characters denote the date `ofChars` reads. -/
theorem ofChars_iff (s : String) (x : Ymd) :
    Ymd.ofChars s.toList = some x ↔ DateIs s x.y x.m x.d := by
  constructor
  · intro h
    unfold Ymd.ofChars at h
    split at h
    · rename_i y1 y2 y3 y4 s1 m1 m2 s2 d1 d2 hl
      split at h
      · rename_i hc
        simp only at h
        split at h
        · rename_i hv
          simp only [Option.some.injEq] at h
          subst h
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, digit_iff] at hc
          obtain ⟨⟨hs1, hs2⟩, hd⟩ := hc
          subst hs1 hs2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
          obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hv
          refine ⟨y1, y2, y3, y4, m1, m2, d1, d2, hl, hd, rfl, rfl, rfl, h1, h2, h3, ?_⟩
          rw [← monthDays_eq _ _ h1 h2]
          exact h4
        · simp at h
      · simp at h
    · simp at h
  · rintro ⟨y1, y2, y3, y4, m1, m2, d1, d2, hl, hd, hy, hm, hdd, h1, h2, h3, h4⟩
    rw [hl]
    have hc : [y1, y2, y3, y4, m1, m2, d1, d2].all digit = true := by
      simp only [List.all_eq_true, digit_iff]
      exact hd
    rcases x with ⟨y, m, d⟩
    simp only at hy hm hdd h1 h2 h3 h4
    subst hy hm hdd
    simp only [Ymd.ofChars, beq_self_eq_true, hc, ↓reduceIte, dval_eq, monthDays_eq _ _ h1 h2, h1,
      h2, h3, h4, decide_true, Bool.and_self]

theorem isDate_iff (s : String) : isDate s = true ↔ DateText s := by
  unfold isDate DateText
  constructor
  · intro h
    rcases hx : Ymd.ofChars s.toList with _ | x
    · rw [hx] at h
      simp at h
    · exact ⟨x.y, x.m, x.d, (ofChars_iff s x).mp hx⟩
  · rintro ⟨y, m, d, h⟩
    rw [(ofChars_iff s ⟨y, m, d⟩).mpr h]
    rfl

/-- A date's month + day within the calendar. -/
def Valid (x : Ymd) : Prop := 1 ≤ x.m ∧ x.m ≤ 12 ∧ 1 ≤ x.d ∧ x.d ≤ monthDays x.y x.m

theorem next_valid {x : Ymd} (h : Valid x) : Valid x.next := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold Ymd.next Valid
  split
  · simp only
    omega
  · split
    · have := monthDays_pos x.y (x.m + 1)
      simp only
      omega
    · have := monthDays_pos (x.y + 1) 1
      simp only
      omega

theorem next_succ {x : Ymd} (h : Valid x) :
    (x.next.y, x.next.m, x.next.d) = succS (x.y, x.m, x.d) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have he := monthDays_eq x.y x.m h1 h2
  unfold Ymd.next succS
  simp only
  rw [← he]
  by_cases hd : x.d < monthDays x.y x.m
  · simp only [hd, ↓reduceIte]
  · simp only [hd, ↓reduceIte]
    by_cases hm : x.m < 12
    · simp only [hm, ↓reduceIte]
      split
      · exfalso
        omega
      · rfl
    · simp only [hm, ↓reduceIte]
      split
      · rfl
      · exfalso
        omega

theorem valid_of {s : String} {x : Ymd} (h : DateIs s x.y x.m x.d) : Valid x := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h1, h2, h3, h4⟩ := h
  exact
    ⟨h1, h2, h3, by
      rw [monthDays_eq _ _ h1 h2]; exact h4⟩

theorem six_succ {x : Ymd} (h : Valid x) :
    (x.next.next.next.next.next.next.y, x.next.next.next.next.next.next.m,
        x.next.next.next.next.next.next.d) =
      succS (succS (succS (succS (succS (succS (x.y, x.m, x.d)))))) := by
  have v1 := next_valid h
  have v2 := next_valid v1
  have v3 := next_valid v2
  have v4 := next_valid v3
  have v5 := next_valid v4
  rw [next_succ v5, next_succ v4, next_succ v3, next_succ v2, next_succ v1, next_succ h]

/-- S6: `sixDays` decides the six-day window. -/
theorem sixDays_iff (a b : String) : sixDays a b = true ↔ SixDaysS a b := by
  unfold sixDays SixDaysS
  constructor
  · intro h
    rcases ha : Ymd.ofChars a.toList with _ | x
    · rw [ha] at h
      simp at h
    · rcases hb : Ymd.ofChars b.toList with _ | z
      · rw [ha, hb] at h
        simp at h
      · rw [ha, hb] at h
        simp only [beq_iff_eq] at h
        have hxa := (ofChars_iff a x).mp ha
        refine ⟨(x.y, x.m, x.d), (z.y, z.m, z.d), hxa, (ofChars_iff b z).mp hb, ?_⟩
        rw [← six_succ (valid_of hxa), h]
  · rintro ⟨p, q, hp, hq, he⟩
    rw [(ofChars_iff a ⟨p.1, p.2.1, p.2.2⟩).mpr hp, (ofChars_iff b ⟨q.1, q.2.1, q.2.2⟩).mpr hq]
    have hv : Valid ⟨p.1, p.2.1, p.2.2⟩ := valid_of hp
    have := six_succ hv
    simp only at this
    rw [← he] at this
    simp only [beq_iff_eq]
    rcases q with ⟨q1, q2, q3⟩
    simp only [Prod.mk.injEq] at this
    obtain ⟨e1, e2, e3⟩ := this
    cases hn : (Ymd.next (Ymd.next (Ymd.next (Ymd.next (Ymd.next (Ymd.next ⟨p.1, p.2.1, p.2.2⟩))))))
    rw [hn] at e1 e2 e3
    simp only at e1 e2 e3
    subst e1 e2 e3
    rfl

end FvdepAudit.Grow.Text.Proof

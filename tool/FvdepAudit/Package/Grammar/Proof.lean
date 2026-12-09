import FvdepAudit.Package.Grammar.Spec
import FvdepCore.Manifest
import FvdepCore.Package.Grammar

/-! Each shipped grammar check decides its spec (`FvdepAudit.Package.Grammar.Spec`); `isComp` =
T3's `FvdepCore.Manifest.isComponent` (the grammar module cannot import it: a cycle through the
document module). -/

namespace FvdepAudit.Package.Grammar.Proof

open FvdepCore.Ids FvdepCore.Package.Grammar FvdepAudit.Package.Grammar.Spec

/-! ## `brk` -/

theorem brk_append (sep : Char) :
    ∀ (a b : List Char), sep ∉ a → brk sep (a ++ sep :: b) = (a, some b)
  | [], b, _ => by simp [brk]
  | c :: a, b, h => by
    have hc : (c == sep) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      exact fun e => h (e ▸ List.mem_cons_self)
    have ih := brk_append sep a b fun hm => h (List.mem_cons_of_mem _ hm)
    simp [brk, hc, ih]

theorem brk_free (sep : Char) : ∀ a : List Char, sep ∉ a → brk sep a = (a, none)
  | [], _ => rfl
  | c :: a, h => by
    have hc : (c == sep) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      exact fun e => h (e ▸ List.mem_cons_self)
    have ih := brk_free sep a fun hm => h (List.mem_cons_of_mem _ hm)
    simp [brk, hc, ih]

theorem brk_cases (sep : Char) :
    ∀ cs : List Char,
      sep ∉ (brk sep cs).1 ∧ cs = (brk sep cs).1 ++ ((brk sep cs).2.map (sep :: ·)).getD []
  | [] => by simp [brk]
  | c :: cs => by
    by_cases hc : c = sep
    · subst hc
      simp [brk]
    · have hb : (c == sep) = false := by simpa using hc
      obtain ⟨h1, h2⟩ := brk_cases sep cs
      rcases hr : brk sep cs with ⟨x, y⟩
      rw [hr] at h1 h2
      simp only [brk, hb, Bool.false_eq_true, ↓reduceIte, hr, List.mem_cons, not_or]
      exact
        ⟨⟨fun e => hc e.symm, h1⟩, by
          rw [h2]; simp⟩

theorem brk_some {sep : Char} {cs a b : List Char} (h : brk sep cs = (a, some b)) :
    cs = a ++ sep :: b ∧ sep ∉ a := by
  obtain ⟨h1, h2⟩ := brk_cases sep cs
  rw [h] at h1 h2
  exact ⟨by simpa using h2, h1⟩

theorem brk_none {sep : Char} {cs a : List Char} (h : brk sep cs = (a, none)) :
    cs = a ∧ sep ∉ a := by
  obtain ⟨h1, h2⟩ := brk_cases sep cs
  rw [h] at h1 h2
  exact ⟨by simpa using h2, h1⟩

/-! ## Character classes -/

theorem lower_iff (c : Char) : lower c = true ↔ Lower c := by simp [lower, Lower]

theorem upper_iff (c : Char) : upper c = true ↔ Upper c := by simp [upper, Upper]

theorem digit_iff (c : Char) : digit c = true ↔ Dig c := by
  simp [FvdepCore.Package.Grammar.digit, Dig]

theorem lowerAlnum_iff (c : Char) : lowerAlnum c = true ↔ LowerAlnum c := by
  simp [lowerAlnum, LowerAlnum, lower_iff, digit_iff]

theorem alnum_iff (c : Char) : alnum c = true ↔ Alnum c := by
  simp [alnum, Alnum, lower_iff, upper_iff, digit_iff, or_assoc]

theorem hexChar_iff (c : Char) : hexChar c = true ↔ HexDigit c := by
  simp [FvdepCore.Package.Grammar.hexChar, HexDigit, digit_iff]

/-- `isComp` = T3's component check. -/
theorem isComp_eq : isComp = FvdepCore.Manifest.isComponent := by
  funext cs
  cases cs <;> rfl

theorem nonempty_iff (p : List Char) : (!p.isEmpty) = true ↔ p ≠ [] := by cases p <;> simp

/-! ## Joined parts -/

theorem isKebab_iff (cs : List Char) : isKebab cs = true ↔ KebabText cs := by
  unfold isKebab KebabText
  simp only [List.all_eq_true, Bool.and_eq_true, nonempty_iff, lowerAlnum_iff]
  constructor
  · intro h
    exact ⟨cut '-' cs, cut_ne_nil '-' cs, (join_cut '-' cs).symm, h⟩
  · rintro ⟨parts, hne, rfl, hp⟩
    have hfree : ∀ p ∈ parts, '-' ∉ p := fun p hp' hm => by
      have := (hp p hp').2 '-' hm
      simp [LowerAlnum, Lower, Dig, Char.le_def] at this
    rw [cut_join '-' parts hne hfree]
    exact hp

theorem isDevName_iff (s : String) : isDevName s = true ↔ DevNameText s := by
  simp [isDevName, DevNameText, isKebab_iff]

theorem isAlpha_iff (c : Char) : c.isAlpha = true ↔ Upper c ∨ Lower c := by
  simp [Char.isAlpha, Char.isUpper, Char.isLower, Upper, Lower, Char.le_def]

theorem isAlphanum_iff (c : Char) : c.isAlphanum = true ↔ Alnum c := by
  simp [Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit, Alnum, Upper,
    Lower, Dig, Char.le_def, or_assoc]

theorem isComp_iff (cs : List Char) : isComp cs = true ↔ CompText cs := by
  cases cs with
  | nil => simp [isComp, CompText]
  | cons c
    rest =>
    simp only [isComp, CompText, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true,
      isAlpha_iff, isAlphanum_iff, List.cons.injEq, or_assoc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨c, rest, ⟨rfl, rfl⟩, h1, h2⟩
    · rintro ⟨c', rest', ⟨rfl, rfl⟩, h1, h2⟩
      exact ⟨h1, h2⟩

/-- A component holds no `.`. -/
theorem dot_not_mem {cs : List Char} (h : CompText cs) : '.' ∉ cs := by
  obtain ⟨c, rest, rfl, hc, hr⟩ := h
  intro hm
  rcases List.mem_cons.mp hm with he | hm
  · subst he
    rcases hc with h | h | h <;> simp [Upper, Lower, Char.le_def] at h
  · rcases hr '.' hm with h | h | h <;> simp [Alnum, Upper, Lower, Dig, Char.le_def] at h

theorem isPlainText_iff (s : String) : isPlainText s = true ↔ PlainNameText s := by
  unfold isPlainText PlainNameText
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, isComp_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact ⟨cut '.' s.toList, cut_ne_nil '.' _, (join_cut '.' _).symm, h⟩
  · rintro ⟨parts, hne, he, hp⟩
    rw [he, cut_join '.' parts hne fun p hp' => dot_not_mem (hp p hp')]
    exact hp

/-! ## P5 operation names -/

theorem isOpName_iff (s : String) : isOpName s = true ↔ OpNameText s := by
  unfold isOpName OpNameText
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  apply and_congr_right
  intro _
  generalize s.toList = l
  cases l with
  | nil => simp
  | cons c
    cs =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, upper_iff,
      lower_iff, alnum_iff, List.cons.injEq, or_assoc]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨c, cs, ⟨rfl, rfl⟩, h1, h2⟩
    · rintro ⟨c', cs', ⟨rfl, rfl⟩, h1, h2⟩
      exact ⟨h1, h2⟩

/-! ## P10 runtimes + options -/

theorem isKey_iff (cs : List Char) : isKey cs = true ↔ KeyText cs := by
  cases cs with
  | nil => simp [isKey, KeyText]
  | cons c
    rest =>
    simp only [isKey, KeyText, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      lower_iff, lowerAlnum_iff, List.cons.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨c, rest, ⟨rfl, rfl⟩, h1, h2⟩
    · rintro ⟨c', rest', ⟨rfl, rfl⟩, h1, h2⟩
      exact ⟨h1, h2⟩

/-- A key's characters are none of `d` when `d` is outside `[a-z0-9-]`. -/
theorem key_not_mem {cs : List Char} (h : KeyText cs) (d : Char) (hl : ¬Lower d) (hd : ¬Dig d)
    (hm : d ≠ '-') : d ∉ cs := by
  obtain ⟨c, rest, rfl, hc, hr⟩ := h
  intro hmem
  rcases List.mem_cons.mp hmem with he | hmem
  · subst he
    exact hl hc
  · rcases hr d hmem with h | h
    · rcases h with h | h
      · exact hl h
      · exact hd h
    · exact hm h

theorem isRuntime_iff (s : String) : isRuntime s = true ↔ RuntimeText s := by
  unfold isRuntime RuntimeText
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h
    rcases hb : brk ' ' s.toList with ⟨n, _ | v⟩
    · rw [hb] at h
      simp at h
    · rw [hb] at h
      obtain ⟨e, -⟩ := brk_some hb
      simp only [Bool.and_eq_true, isKey_iff, nonempty_iff, List.all_eq_true, Bool.or_eq_true,
        alnum_iff] at h
      refine ⟨n, v, e, h.1.1, h.1.2, fun c hc => ?_⟩
      have := h.2 c hc
      simpa [or_assoc] using this
  · rintro ⟨n, v, he, hn, hv, hc⟩
    have hsp : ' ' ∉ n :=
      key_not_mem hn ' ' (by simp [Lower, Char.le_def]) (by simp [Dig, Char.le_def]) (by decide)
    rw [he, brk_append ' ' n v hsp]
    simp only [Bool.and_eq_true, isKey_iff, nonempty_iff, List.all_eq_true, Bool.or_eq_true,
      alnum_iff]
    exact ⟨⟨hn, hv⟩, fun c h => by simpa [or_assoc] using hc c h⟩

theorem isOption_iff (s : String) : isOption s = true ↔ OptionText s := by
  unfold isOption OptionText
  constructor
  · intro h
    rcases hb : brk '=' s.toList with ⟨k, _ | v⟩
    · rw [hb] at h
      simp at h
    · rw [hb] at h
      obtain ⟨e, -⟩ := brk_some hb
      simp only [Bool.and_eq_true, isKey_iff, decide_eq_true_eq, nonempty_iff] at h
      exact ⟨k, v, e, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · rintro ⟨k, v, he, hk, hl, hv, hb⟩
    have heq : '=' ∉ k :=
      key_not_mem hk '=' (by simp [Lower, Char.le_def]) (by simp [Dig, Char.le_def]) (by decide)
    rw [he, brk_append '=' k v heq]
    simp only [Bool.and_eq_true, isKey_iff, decide_eq_true_eq, nonempty_iff]
    exact ⟨⟨⟨hk, hl⟩, hv⟩, hb⟩

theorem brk_fst_takeWhile (sep : Char) : ∀ cs : List Char, (brk sep cs).1 = cs.takeWhile (· ≠ sep)
  | [] => rfl
  | c :: cs => by
    by_cases hc : c = sep
    · subst hc
      simp [brk]
    · have hb : (c == sep) = false := by simpa using hc
      rcases hr : brk sep cs with ⟨x, y⟩
      have ih := brk_fst_takeWhile sep cs
      rw [hr] at ih
      simp only at ih
      rw [List.takeWhile_cons_of_pos (by simpa using hc), ← ih]
      simp [brk, hb, hr]

/-- An option's key = the spec's (the characters before the first `=`). -/
theorem keyOf_eq (s : String) : keyOf s = optKey s := brk_fst_takeWhile '=' s.toList

/-! ## P10 artifacts -/

theorem isHex_iff (n : Nat) (cs : List Char) :
    isHex n cs = true ↔ cs.length = n ∧ ∀ c ∈ cs, HexDigit c := by simp [isHex, hexChar_iff]

theorem isArtifact_iff (s : String) : isArtifact s = true ↔ ArtifactText s := by
  unfold isArtifact ArtifactText
  constructor
  · intro h
    rcases hb : brk ':' s.toList with ⟨a, _ | x⟩
    · rw [hb] at h
      simp at h
    · rw [hb] at h
      obtain ⟨e, -⟩ := brk_some hb
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, isHex_iff] at h
      rcases h with ⟨rfl, hl, hx⟩ | ⟨rfl, hl, hx⟩
      · exact ⟨x, .inl ⟨by simpa [sha256Chars] using e, hl⟩, hx⟩
      · exact ⟨x, .inr ⟨by simpa [sha512Chars] using e, hl⟩, hx⟩
  · rintro ⟨x, (⟨he, hl⟩ | ⟨he, hl⟩), hx⟩
    · have hb : brk ':' s.toList = (sha256Chars, some x) := by
        rw [he]
        exact brk_append ':' sha256Chars x (by decide)
      rw [hb]
      simp [isHex_iff, hl]
      exact hx
    · have hb : brk ':' s.toList = (sha512Chars, some x) := by
        rw [he]
        exact brk_append ':' sha512Chars x (by decide)
      rw [hb]
      simp [isHex_iff, hl, sha256Chars, sha512Chars]
      exact hx

/-! ## P2 ids -/

theorem isEco_iff (cs : List Char) :
    isEco cs = true ↔ ∃ e rest, cs = e :: rest ∧ Lower e ∧ ∀ c ∈ rest, LowerAlnum c := by
  cases cs with
  | nil => simp [isEco]
  | cons c
    rest =>
    simp only [isEco, Bool.and_eq_true, List.all_eq_true, lower_iff, lowerAlnum_iff,
      List.cons.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨c, rest, ⟨rfl, rfl⟩, h1, h2⟩
    · rintro ⟨c', rest', ⟨rfl, rfl⟩, h1, h2⟩
      exact ⟨h1, h2⟩

theorem pkgChar_iff (c : Char) :
    pkgChar c = true ↔ Alnum c ∨ c ∈ ['/', '.', '_', '~', '+', '-'] := by simp [pkgChar, alnum_iff]

theorem verChar_iff (c : Char) : verChar c = true ↔ Alnum c ∨ c ∈ ['.', '_', '~', '+', '-'] := by
  simp [verChar, alnum_iff]

theorem unscoped_split :
    ∀ r : List Char, ∃ scope, (scope = [] ∨ scope = ['@']) ∧ r = scope ++ unscoped r
  | [] => ⟨[], .inl rfl, rfl⟩
  | c :: cs => by
    by_cases hc : c = '@'
    · subst hc
      exact ⟨['@'], .inr rfl, by simp [unscoped]⟩
    · exact ⟨[], .inl rfl, by simp [unscoped, hc]⟩

theorem brk_hashed {cs ver : List Char} {var : Option (List Char)} (h : brk '#' cs = (ver, var)) :
    cs = ver ++ hashed var ∧ '#' ∉ ver := by
  obtain ⟨h1, h2⟩ := brk_cases '#' cs
  rw [h] at h1 h2
  refine ⟨?_, h1⟩
  cases var <;> simpa [hashed] using h2

theorem isPackageId_iff (s : String) : isPackageId s = true ↔ PackageIdText s := by
  unfold isPackageId PackageIdText
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h
    rcases h1 : brk ':' s.toList with ⟨eco, _ | r⟩
    · rw [h1] at h
      simp at h
    rw [h1] at h
    obtain ⟨e1, -⟩ := brk_some h1
    simp only [Bool.and_eq_true] at h
    obtain ⟨he, h⟩ := h
    obtain ⟨e, eco', rfl, hel, heco⟩ := (isEco_iff _).mp he
    rcases h2 : brk '@' (unscoped r) with ⟨pkg, _ | r'⟩
    · rw [h2] at h
      simp at h
    rw [h2] at h
    simp only at h
    obtain ⟨e2, -⟩ := brk_some h2
    rcases h3 : brk '#' r' with ⟨ver, var⟩
    rw [h3] at h
    simp only [Bool.and_eq_true, nonempty_iff, List.all_eq_true, pkgChar_iff, verChar_iff] at h
    obtain ⟨⟨hpn, hpc⟩, ⟨hvn, hvc⟩, hvar⟩ := h
    obtain ⟨scope, hsc, hr⟩ := unscoped_split r
    obtain ⟨e3, -⟩ := brk_hashed h3
    refine ⟨e, eco', scope, pkg, ver, var, ?_, hel, heco, hsc, hpn, hpc, hvn, hvc, ?_⟩
    · rw [e1, hr, e2, e3]
      simp [List.append_assoc]
    · intro v hv
      subst hv
      exact (isKebab_iff v).mp (by simpa using hvar)
  · rintro ⟨e, eco, scope, pkg, ver, var, hs, hel, heco, hsc, hpn, hpc, hvn, hvc, hvar⟩
    have hcolon : ':' ∉ e :: eco := by
      intro hm
      rcases List.mem_cons.mp hm with he | hm
      · subst he
        simp [Lower, Char.le_def] at hel
      · have := heco _ hm
        simp [LowerAlnum, Lower, Dig, Char.le_def] at this
    have hat : '@' ∉ pkg := fun hm => by
      have := hpc _ hm
      simp [Alnum, Upper, Lower, Dig, Char.le_def] at this
    have hhash : '#' ∉ ver := fun hm => by
      have := hvc _ hm
      simp [Alnum, Upper, Lower, Dig, Char.le_def] at this
    have hun :
      unscoped (scope ++ pkg ++ '@' :: (ver ++ hashed var)) =
        pkg ++ '@' :: (ver ++ hashed var) := by
      rcases hsc with rfl | rfl
      · obtain ⟨p, ps, rfl⟩ := List.exists_cons_of_ne_nil hpn
        have hp : (p == '@') = false := by
          have := hpc p List.mem_cons_self
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro e
          subst e
          simp [Alnum, Upper, Lower, Dig, Char.le_def] at this
        simp [unscoped, hp]
      · simp [unscoped]
    have hb3 : brk '#' (ver ++ hashed var) = (ver, var) := by
      cases var with
      | none => simpa [hashed] using brk_free '#' ver hhash
      | some v => exact brk_append '#' ver v hhash
    rw [hs,
      show
        e :: eco ++ ':' :: (scope ++ pkg ++ '@' :: (ver ++ hashed var)) =
          (e :: eco) ++ ':' :: (scope ++ pkg ++ '@' :: (ver ++ hashed var))
        from rfl,
      brk_append ':' (e :: eco) _ hcolon]
    simp only [hun, brk_append '@' pkg _ hat, hb3, Bool.and_eq_true, nonempty_iff, List.all_eq_true,
      pkgChar_iff, verChar_iff]
    refine ⟨(isEco_iff _).mpr ⟨e, eco, rfl, hel, heco⟩, ⟨hpn, hpc⟩, ⟨hvn, hvc⟩, ?_⟩
    cases var with
    | none => rfl
    | some v => simpa using (isKebab_iff v).mpr (hvar v rfl)

/-! ## R3 entry modules -/

theorem map_dotOf {l : List Char} (h : '_' ∉ l) : l.map dotOf = l := by
  induction l with
  | nil => rfl
  | cons c cs
    ih =>
    have hc : (c == '_') = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      exact fun e => h (e ▸ List.mem_cons_self)
    simp [dotOf, hc, ih fun hm => h (List.mem_cons_of_mem _ hm)]

theorem vPart_tail (v : EntryVersion) : ((vPart v).drop 1).map dotOf = v.chars := by
  simp only [vPart, EntryVersion.chars, List.drop_succ_cons, List.drop_zero, decimalFast_eq,
    List.map_append, List.map_cons]
  rw [map_dotOf (decimal_free _ _ (.inr (.inl rfl))),
    map_dotOf (decimal_free _ _ (.inr (.inl rfl))), map_dotOf (decimal_free _ _ (.inr (.inl rfl)))]
  simp [dotOf]

theorem isVPart_iff (cs : List Char) : isVPart cs = true ↔ ∃ v, cs = vPart v := by
  cases cs with
  | nil => simp [isVPart, vPart]
  | cons c rest =>
    simp only [isVPart, Bool.and_eq_true, beq_iff_eq, Option.any_eq_true]
    constructor
    · rintro ⟨-, v, -, hv⟩
      exact ⟨v, (by simpa using hv : vPart v = c :: rest).symm⟩
    · rintro ⟨v, hv⟩
      have hc : c = 'V' := by
        have := congrArg List.head? hv
        simpa [vPart] using this
      refine ⟨hc, v, ?_, by simp [hv]⟩
      have ht := vPart_tail v
      rw [← hv] at ht
      simp only [List.drop_succ_cons, List.drop_zero] at ht
      rw [ht]
      simp [EntryVersion.parseChars, EntryVersion.rough_chars, canon_some]

theorem dot_not_mem_vPart (v : EntryVersion) : '.' ∉ vPart v := by
  simp only [vPart, decimalFast_eq, List.mem_cons, List.mem_append, not_or]
  exact
    ⟨by decide, decimal_free _ _ (.inl rfl), by decide, decimal_free _ _ (.inl rfl), by decide,
      decimal_free _ _ (.inl rfl)⟩

theorem isUpperComp_iff (cs : List Char) : isUpperComp cs = true ↔ UpperCompText cs := by
  cases cs with
  | nil => simp [isUpperComp, UpperCompText]
  | cons c
    rest =>
    simp only [isUpperComp, UpperCompText, Bool.and_eq_true, List.all_eq_true, upper_iff, alnum_iff,
      List.cons.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨c, rest, ⟨rfl, rfl⟩, h1, h2⟩
    · rintro ⟨c', rest', ⟨rfl, rfl⟩, h1, h2⟩
      exact ⟨h1, h2⟩

theorem dot_not_mem_upper {cs : List Char} (h : UpperCompText cs) : '.' ∉ cs := by
  obtain ⟨c, rest, rfl, hc, hr⟩ := h
  intro hm
  rcases List.mem_cons.mp hm with he | hm
  · subst he
    simp [Upper, Char.le_def] at hc
  · have := hr _ hm
    simp [Alnum, Upper, Lower, Dig, Char.le_def] at this

theorem isProfileModule_iff (s : String) : isProfileModule s = true ↔ ProfileModuleText s := by
  unfold isProfileModule ProfileModuleText
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h
    have hj := join_cut '.' s.toList
    generalize hc : cut '.' s.toList = parts at h hj
    match parts, h with
    | a :: b :: c :: rest,
      h =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
        isUpperComp_iff, Option.any_eq_true] at h
      obtain ⟨⟨⟨⟨⟨hlib, rfl⟩, rfl⟩, hlen⟩, hmid⟩, last, hlast, hv⟩ := h
      obtain ⟨v, rfl⟩ := (isVPart_iff _).mp hv
      have hrest : rest = rest.dropLast ++ [vPart v] := by
        obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hlast
        rw [hys, List.dropLast_concat]
      refine ⟨a, rest.dropLast, v, ?_, ?_, ?_, hmid⟩
      · rw [← hj, hrest]
        simp [registryChars, profilesChars]
      · simpa [fvdepChars, previewChars] using hlib
      · simp only [List.length_dropLast]
        omega
  · rintro ⟨lib, mid, v, hs, hlib, hlen, hmid⟩
    have hne :
      ([lib, ['R', 'e', 'g', 'i', 's', 't', 'r', 'y'], ['P', 'r', 'o', 'f', 'i', 'l', 'e', 's']] ++
          mid ++
          [vPart v]) ≠
        [] := by
      simp
    have hfree :
      ∀
        p ∈
          ([lib, ['R', 'e', 'g', 'i', 's', 't', 'r', 'y'],
              ['P', 'r', 'o', 'f', 'i', 'l', 'e', 's']] ++
            mid ++
            [vPart v]),
        '.' ∉ p := by
      intro p hp
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with ((rfl | rfl | rfl) | hp) | rfl
      · rcases hlib with rfl | rfl <;> decide
      · decide
      · decide
      · exact dot_not_mem_upper (hmid p hp)
      · exact dot_not_mem_vPart v
    rw [hs, cut_join '.' _ hne hfree]
    obtain ⟨m1, m2, ms, rfl⟩ : ∃ m1 m2 ms, mid = m1 :: m2 :: ms := by
      match mid, hlen with
      | m1 :: m2 :: ms, _ => exact ⟨m1, m2, ms, rfl⟩
    simp only [List.cons_append, List.nil_append, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq, List.all_eq_true, isUpperComp_iff, Option.any_eq_true]
    refine
      ⟨⟨⟨⟨⟨?_, rfl⟩, rfl⟩, by simp⟩, ?_⟩, vPart v,
        List.getLast?_eq_some_iff.mpr ⟨m1 :: m2 :: ms, by simp⟩, (isVPart_iff _).mpr ⟨v, rfl⟩⟩
    · rcases hlib with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · intro x hx
      rw [← List.cons_append, ← List.cons_append, List.dropLast_concat] at hx
      exact hmid x hx

end FvdepAudit.Package.Grammar.Proof

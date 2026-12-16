import FvdepAudit.Scan.Yaml.Proof.Regex

/-! Y4's scalars: the shipped character, plain + quoted scalar readers against their relations
(`FvdepAudit.Scan.Yaml.Spec`). Each reader returns `.ok` exactly when its relation holds. -/

namespace FvdepAudit.Scan.Yaml.Proof

open FvdepCore.Scan.Yaml hiding u16 hexValue hexNumber indent chomp Chomp digit sign hexd exponent
  infs nans coreInt coreFloat jsInt jsFloat digits12 blankC date timestamp literals
open FvdepAudit.Scan.Yaml.Spec

/-! ## Characters -/

theorem printable_iff (c : Char) : printable c = true ↔ Printable c := by
  simp [printable, Printable, or_assoc]

theorem indicator_iff (c : Char) : indicators.contains c = true ↔ Indicator c := by
  rw [List.contains_iff_mem]
  exact Iff.rfl

theorem hasPair_iff (a b : Char) : ∀ cs : List Char, hasPair a b cs = true ↔ [a, b] <:+: cs
  | [] => by simp [hasPair]
  | [x] => by
    have e : hasPair a b [x] = false := rfl
    rw [e]
    simp only [Bool.false_eq_true, false_iff]
    intro h
    have := h.length_le
    simp at this
  | x :: y :: r => by
    have e : hasPair a b (x :: y :: r) = ((x == a && y == b) || hasPair a b (y :: r)) := rfl
    have ih := hasPair_iff a b (y :: r)
    have hi : [a, b] <:+: x :: y :: r ↔ a = x ∧ b = y ∨ [a, b] <:+: y :: r := by
      rw [List.infix_cons_iff, List.cons_prefix_cons, List.cons_prefix_cons]
      simp only [List.nil_prefix, and_true]
    rw [e, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, ih, hi]
    constructor
    · rintro (⟨rfl, rfl⟩ | h)
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr h
    · rintro (⟨rfl, rfl⟩ | h)
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr h

theorem u16_eq (cs : List Char) : FvdepCore.Scan.Yaml.u16 cs = u16 cs := rfl

/-! ## Plain scalars -/

theorem plainOK_iff (flow : Bool) (p : List Char) : plainOK flow p = true ↔ PlainP flow p := by
  cases p with
  | nil =>
    simp only [plainOK, Bool.false_eq_true, false_iff]
    rintro ⟨⟨c, r, h, _⟩, _⟩
    cases h
  | cons c
    r =>
    have e :
      plainOK flow (c :: r) =
        (!indicators.contains c && !hasPair ':' ' ' (c :: r) && !hasPair ' ' '#' (c :: r) &&
          !(c :: r).contains '\t' &&
          (c :: r).getLast? != some ':' &&
          (c :: r).getLast? != some ' ' &&
          (!flow || !(c :: r).any flowIndicators.contains) &&
          decide ((String.ofList (c :: r)).utf8ByteSize ≤ maxScalar)) :=
      rfl
    rw [e]
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, decide_eq_true_eq,
      Bool.or_eq_true, Bool.eq_false_iff, hasPair_iff, List.contains_iff_mem, List.any_eq_true,
      PlainP, flowIndicators, and_assoc, not_exists, not_and]
    constructor
    · rintro ⟨hi, h1, h2, ht, hl1, hl2, hf, hs⟩
      refine ⟨⟨c, r, rfl, hi⟩, h1, h2, ht, hl1, hl2, ?_, hs⟩
      intro hfl x hx hm
      rcases hf with hf | hf
      · exact hf hfl
      · exact hf x hx hm
    · rintro ⟨⟨c', r', he, hi⟩, h1, h2, ht, hl1, hl2, hf, hs⟩
      simp only [List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨hi, h1, h2, ht, hl1, hl2, ?_, hs⟩
      cases flow with
      | false => exact .inl Bool.false_ne_true
      | true => exact .inr fun x hx hm => hf rfl x hx hm

theorem plain_iff {flow : Bool} {p rest : List Char} :
    plain flow p rest = .ok () ↔ PlainP flow p := by
  rw [← plainOK_iff]
  unfold plain
  split
  · rename_i h
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact h

/-! ## Single-quoted scalars -/

theorem singleGo_sound :
    ∀ (cs acc : List Char) {s rest : List Char},
      (singleGo cs false acc = .ok (s, rest) →
          ∃ body t,
            cs = body ++ '\'' :: rest ∧
              SingleP body t ∧ s = acc.reverse ++ t ∧ rest.head? ≠ some '\'') ∧
        (singleGo cs true acc = .ok (s, rest) →
          (cs = rest ∧ s = acc.reverse ∧ rest.head? ≠ some '\'') ∨
            ∃ body t,
              cs = '\'' :: (body ++ '\'' :: rest) ∧
                SingleP body t ∧ s = acc.reverse ++ '\'' :: t ∧ rest.head? ≠ some '\'')
  | [], acc, s, rest => by
    refine ⟨fun h => by simp [singleGo] at h, fun h => ?_⟩
    have e : singleGo [] true acc = .ok (acc.reverse, []) := rfl
    rw [e] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .inl ⟨rfl, rfl, by simp⟩
  | c :: r, acc, s, rest => by
    constructor
    · intro h
      by_cases hc : c = '\''
      · subst hc
        have e : singleGo ('\'' :: r) false acc = singleGo r true acc := by simp [singleGo]
        rw [e] at h
        rcases (singleGo_sound r acc).2 h with ⟨rfl, rfl, hn⟩ | ⟨body, t, rfl, hb, rfl, hn⟩
        · exact ⟨[], [], rfl, .nil, by simp, hn⟩
        · exact ⟨'\'' :: '\'' :: body, '\'' :: t, by simp, .quote hb, by simp, hn⟩
      · have e : singleGo (c :: r) false acc = singleGo r false (c :: acc) := by simp [singleGo, hc]
        rw [e] at h
        obtain ⟨body, t, rfl, hb, rfl, hn⟩ := (singleGo_sound r (c :: acc)).1 h
        exact ⟨c :: body, c :: t, by simp, .char hc hb, by simp, hn⟩
    · intro h
      by_cases hc : c = '\''
      · subst hc
        have e : singleGo ('\'' :: r) true acc = singleGo r false ('\'' :: acc) := by
          simp [singleGo]
        rw [e] at h
        obtain ⟨body, t, rfl, hb, rfl, hn⟩ := (singleGo_sound r ('\'' :: acc)).1 h
        exact .inr ⟨body, t, rfl, hb, by simp, hn⟩
      · have e : singleGo (c :: r) true acc = .ok (acc.reverse, c :: r) := by simp [singleGo, hc]
        rw [e] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .inl ⟨rfl, rfl, by simpa using hc⟩

theorem singleGo_complete {body t : List Char} (h : SingleP body t) :
    ∀ (acc rest : List Char),
      rest.head? ≠ some '\'' →
        singleGo (body ++ '\'' :: rest) false acc = .ok (acc.reverse ++ t, rest) := by
  induction h with
  | nil =>
    intro acc rest hn
    have e : singleGo ([] ++ '\'' :: rest) false acc = singleGo rest true acc := by simp [singleGo]
    rw [e]
    cases rest with
    | nil => simp [singleGo]
    | cons x r =>
      have hx : x ≠ '\'' := by simpa using hn
      simp [singleGo, hx]
  | @char c cs s hc _ ih =>
    intro acc rest hn
    have e :
      singleGo ((c :: cs) ++ '\'' :: rest) false acc =
        singleGo (cs ++ '\'' :: rest) false (c :: acc) := by
      simp [singleGo, hc]
    rw [e, ih (c :: acc) rest hn]
    simp
  | @quote cs s _ ih =>
    intro acc rest hn
    have e :
      singleGo (('\'' :: '\'' :: cs) ++ '\'' :: rest) false acc =
        singleGo (cs ++ '\'' :: rest) false ('\'' :: acc) := by
      simp [singleGo]
    rw [e, ih ('\'' :: acc) rest hn]
    simp

/-! ## Escapes -/

theorem escChar_iff {e d : Char} : escChar e = some d ↔ EscP e d := by
  constructor
  · intro h
    unfold escChar at h
    split at h <;> cases h <;> constructor
  · intro h
    cases h <;> rfl

theorem hexValue_eq (c : Char) : FvdepCore.Scan.Yaml.hexValue c = hexValue c := rfl

theorem hexNumber_eq (hs : List Char) : FvdepCore.Scan.Yaml.hexNumber hs = hexNumber hs := rfl

theorem hexWidth_cases {w : Char} (h : hexWidth w ≠ 0) :
    w = 'x' ∧ hexWidth w = 2 ∨ w = 'u' ∧ hexWidth w = 4 ∨ w = 'U' ∧ hexWidth w = 8 := by
  by_cases hx : w = 'x'
  · subst hx
    exact .inl ⟨rfl, rfl⟩
  · by_cases hu : w = 'u'
    · subst hu
      exact .inr (.inl ⟨rfl, rfl⟩)
    · by_cases hU : w = 'U'
      · subst hU
        exact .inr (.inr ⟨rfl, rfl⟩)
      · simp [hexWidth, hx, hu, hU] at h

theorem toNat_ofNat_valid {n : Nat} (h : n.isValidChar) : (Char.ofNat n).toNat = n := by
  simp only [Char.ofNat, h, ↓reduceDIte]
  rfl

/-- An escape's text after its backslash: a one-character escape or a hex escape, then `rest`. -/
def EscapeR (r : List Char) (d : Char) (rest : List Char) : Prop :=
  (∃ e, r = e :: rest ∧ EscP e d) ∨ ∃ w hs, r = w :: (hs ++ rest) ∧ HexEscP w hs d

theorem escape_sound {r rest : List Char} {d : Char} (h : escape r = .ok (d, rest)) :
    EscapeR r d rest := by
  cases r with
  | nil => simp [escape] at h
  | cons e r' =>
    cases he : escChar e with
    | some d' =>
      simp only [escape, he, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inl ⟨e, rfl, escChar_iff.1 he⟩
    | none =>
      simp only [escape, he] at h
      split at h
      · simp at h
      · rename_i hw
        have hw' : hexWidth e ≠ 0 := by simpa using hw
        split at h
        · simp at h
        · rename_i hl
          have hl' : (r'.take (hexWidth e)).length = hexWidth e := by simpa using hl
          split at h
          · simp at h
          · rename_i n hn
            split at h
            · rename_i hv
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine .inr ⟨e, r'.take (hexWidth e), by simp, ?_⟩
              refine .mk ?_ ((hexNumber_eq _).symm.trans hn) (toNat_ofNat_valid hv)
              rcases hexWidth_cases hw' with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩
              · exact .inl ⟨rfl, hl'.trans h2⟩
              · exact .inr (.inl ⟨rfl, hl'.trans h2⟩)
              · exact .inr (.inr ⟨rfl, hl'.trans h2⟩)
            · simp at h

theorem escape_complete {r rest : List Char} {d : Char} (h : EscapeR r d rest) :
    escape r = .ok (d, rest) := by
  rcases h with ⟨e, rfl, he⟩ | ⟨w, hs, rfl, hx⟩
  · simp [escape, escChar_iff.2 he]
  · rcases hx with ⟨hw, hn, hd⟩
    subst hd
    · have hnone : escChar w = none := by rcases hw with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
      have hwid : hexWidth w = hs.length := by
        rcases hw with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> simp [hexWidth, h]
      have hne : hs.length ≠ 0 := by rcases hw with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      have hv : d.toNat.isValidChar := d.valid
      have hc : Char.ofNat d.toNat = d := Char.ofNat_toNat d
      have hn' : FvdepCore.Scan.Yaml.hexNumber hs = some d.toNat := (hexNumber_eq hs).trans hn
      simp [escape, hnone, hwid, hne, hn', hv, hc]

/-! ## Double-quoted scalars -/

theorem doubleGo_sound :
    ∀ (cs acc : List Char) {s rest : List Char},
      doubleGo cs acc = .ok (s, rest) →
        ∃ body t, cs = body ++ '"' :: rest ∧ DoubleP body t ∧ s = acc.reverse ++ t
  | [], acc, s, rest, h => by simp [doubleGo] at h
  | c :: r, acc, s, rest, h => by
    rw [doubleGo] at h
    by_cases hq : c = '"'
    · subst hq
      simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], [], rfl, .nil, by simp⟩
    · by_cases hb : c = '\\'
      · subst hb
        simp only [beq_iff_eq, hq, ↓reduceIte, beq_self_eq_true] at h
        split at h
        · rename_i d r' he
          have := escape_le he
          obtain ⟨body, t, rfl, hd, rfl⟩ := doubleGo_sound r' (d :: acc) h
          rcases escape_sound he with ⟨e, rfl, hesc⟩ | ⟨w, hs, rfl, hx⟩
          · exact ⟨'\\' :: e :: body, d :: t, rfl, .esc hesc hd, by simp⟩
          · exact ⟨'\\' :: w :: (hs ++ body), d :: t, by simp, .hex hx hd, by simp⟩
        · simp [stop] at h
      · simp only [beq_iff_eq, hq, hb, ↓reduceIte] at h
        obtain ⟨body, t, rfl, hd, rfl⟩ := doubleGo_sound r (c :: acc) h
        exact ⟨c :: body, c :: t, rfl, .char hq hb hd, by simp⟩
termination_by cs => cs.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

theorem doubleGo_complete {body t : List Char} (h : DoubleP body t) :
    ∀ (acc rest : List Char),
      doubleGo (body ++ '"' :: rest) acc = .ok (acc.reverse ++ t, rest) := by
  induction h with
  | nil =>
    intro acc rest
    rw [List.nil_append, doubleGo]
    simp
  | @char c cs s hq hb _ ih =>
    intro acc rest
    rw [List.cons_append, doubleGo]
    simp only [beq_iff_eq, hq, hb, ↓reduceIte, ih]
    simp
  | @esc e d cs s he _ ih =>
    intro acc rest
    rw [List.cons_append, List.cons_append, doubleGo]
    have h1 : ('\\' : Char) ≠ '"' := by decide
    simp only [beq_iff_eq, h1, ↓reduceIte]
    split
    · rename_i d' r' he'
      rw [escape_complete (.inl ⟨e, rfl, he⟩)] at he'
      simp only [Except.ok.injEq, Prod.mk.injEq] at he'
      obtain ⟨rfl, rfl⟩ := he'
      rw [ih]
      simp
    · rename_i msg he'
      rw [escape_complete (.inl ⟨e, rfl, he⟩)] at he'
      simp at he'
  | @hex w d hs cs s hx _ ih =>
    intro acc rest
    rw [List.cons_append, List.cons_append, List.append_assoc, doubleGo]
    have h1 : ('\\' : Char) ≠ '"' := by decide
    simp only [beq_iff_eq, h1, ↓reduceIte]
    split
    · rename_i d' r' he'
      rw [escape_complete (.inr ⟨w, hs, rfl, hx⟩)] at he'
      simp only [Except.ok.injEq, Prod.mk.injEq] at he'
      obtain ⟨rfl, rfl⟩ := he'
      rw [ih]
      simp
    · rename_i msg he'
      rw [escape_complete (.inr ⟨w, hs, rfl, hx⟩)] at he'
      simp at he'

/-! ## Quoted scalars -/

/-- A quoted scalar's span (its quotes included) + its text, before B2's cap. -/
def QSpan (span s : List Char) : Prop :=
  (∃ body, span = '\'' :: (body ++ ['\'']) ∧ SingleP body s) ∨
    ∃ body, span = '"' :: (body ++ ['"']) ∧ DoubleP body s

theorem quotedP_iff {span s : List Char} : QuotedP span s ↔ QSpan span s ∧ Fits s := by
  constructor
  · rintro (⟨hb, hf⟩ | ⟨hb, hf⟩)
    · exact ⟨.inl ⟨_, rfl, hb⟩, hf⟩
    · exact ⟨.inr ⟨_, rfl, hb⟩, hf⟩
  · rintro ⟨⟨body, rfl, hb⟩ | ⟨body, rfl, hb⟩, hf⟩
    · exact .single hb hf
    · exact .double hb hf

theorem qspan_head {span s : List Char} (h : QSpan span s) :
    ∃ q r, span = q :: r ∧ (q = '\'' ∨ q = '"') := by
  rcases h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩
  · exact ⟨_, _, rfl, .inl rfl⟩
  · exact ⟨_, _, rfl, .inr rfl⟩

theorem qspan_length {span s : List Char} (h : QSpan span s) : 2 ≤ span.length := by
  rcases h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> simp

theorem quoteScan_sound {cs s rest : List Char} (h : quoteScan cs = .ok (s, rest)) :
    ∃ span, cs = span ++ rest ∧ QSpan span s := by
  cases cs with
  | nil => simp [quoteScan, stop] at h
  | cons c r =>
    by_cases h1 : c = '\''
    · subst h1
      simp only [quoteScan, beq_self_eq_true, ↓reduceIte] at h
      obtain ⟨body, t, rfl, hb, e, _⟩ := (singleGo_sound r []).1 h
      simp only [List.reverse_nil, List.nil_append] at e
      subst e
      exact ⟨'\'' :: (body ++ ['\'']), by simp, .inl ⟨body, rfl, hb⟩⟩
    · by_cases h2 : c = '"'
      · subst h2
        simp only [quoteScan, beq_iff_eq, h1, ↓reduceIte] at h
        obtain ⟨body, t, rfl, hb, e⟩ := doubleGo_sound r [] h
        simp only [List.reverse_nil, List.nil_append] at e
        subst e
        exact ⟨'"' :: (body ++ ['"']), by simp, .inr ⟨body, rfl, hb⟩⟩
      · simp [quoteScan, h1, h2, stop] at h

theorem quoteScan_complete {span s rest : List Char} (h : QSpan span s)
    (hn : rest.head? ≠ some '\'') : quoteScan (span ++ rest) = .ok (s, rest) := by
  rcases h with ⟨body, rfl, hb⟩ | ⟨body, rfl, hb⟩
  · have e := singleGo_complete hb [] rest hn
    simp only [List.reverse_nil, List.nil_append] at e
    simp only [List.cons_append, List.append_assoc, List.nil_append, quoteScan, beq_self_eq_true,
      ↓reduceIte, e]
  · have e := doubleGo_complete hb [] rest
    simp only [List.reverse_nil, List.nil_append] at e
    have h1 : ('"' : Char) ≠ '\'' := by decide
    simp only [List.cons_append, List.append_assoc, List.nil_append, quoteScan, beq_iff_eq, h1,
      ↓reduceIte, e]

theorem quoted_sound {cs s rest : List Char} (h : quoted cs = .ok (s, rest)) :
    ∃ span, cs = span ++ rest ∧ QuotedP span s := by
  unfold quoted at h
  cases hq : quoteScan cs with
  | error e => simp [hq] at h
  | ok p =>
    obtain ⟨s', r'⟩ := p
    simp only [hq] at h
    by_cases hf : (String.ofList s').utf8ByteSize ≤ maxScalar
    · simp only [hf, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨span, rfl, hs⟩ := quoteScan_sound hq
      exact ⟨span, rfl, quotedP_iff.2 ⟨hs, hf⟩⟩
    · simp [hf, stop] at h

theorem quoted_complete {span s rest : List Char} (h : QuotedP span s)
    (hn : rest.head? ≠ some '\'') : quoted (span ++ rest) = .ok (s, rest) := by
  obtain ⟨hs, hf⟩ := quotedP_iff.1 h
  have hf' : (String.ofList s).utf8ByteSize ≤ maxScalar := hf
  simp [quoted, quoteScan_complete hs hn, hf']

end FvdepAudit.Scan.Yaml.Proof

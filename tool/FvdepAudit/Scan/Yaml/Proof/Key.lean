import FvdepAudit.Scan.Yaml.Proof.Lex

/-! Y3 + Y4 + Y5's keys: the shipped implicit, explicit + flow key readers against their relations
(`FvdepAudit.Scan.Yaml.Spec`), the entry test that picks a compact mapping over a value, and the
runs that end a flow scalar or key. -/

namespace FvdepAudit.Scan.Yaml.Proof

open FvdepCore.Scan.Yaml hiding u16 hexValue hexNumber indent chomp Chomp digit sign hexd exponent
  infs nans coreInt coreFloat jsInt jsFloat digits12 blankC date timestamp literals
open FvdepAudit.Scan.Yaml.Spec

/-! ## Characters -/

theorem isQuote {q : Char} (h : q = '\'' ∨ q = '"') : (q == '\'' || q == '"') = true := by
  rcases h with rfl | rfl <;> decide

theorem notQuote {c : Char} (hi : ¬Indicator c) : (c == '\'' || c == '"') = false := by
  have h1 : c ≠ '\'' := fun e =>
    hi
      (by
        rw [e]; simp [Indicator])
  have h2 : c ≠ '"' := fun e =>
    hi
      (by
        rw [e]; simp [Indicator])
  simp [h1, h2]

theorem notOpen {c : Char} (hi : ¬Indicator c) : (c == '[' || c == '{' || c == '|') = false := by
  have h1 : c ≠ '[' := fun e =>
    hi
      (by
        rw [e]; simp [Indicator])
  have h2 : c ≠ '{' := fun e =>
    hi
      (by
        rw [e]; simp [Indicator])
  have h3 : c ≠ '|' := fun e =>
    hi
      (by
        rw [e]; simp [Indicator])
  simp [h1, h2, h3]

theorem head_ne_quote {x : Char} {r : List Char} (h : x ≠ '\'') : (x :: r).head? ≠ some '\'' := by
  simpa using h

theorem colon_ne_quote : (':' : Char) ≠ '\'' := by decide

theorem typed_false {t : List Char} (h : ¬Typed t) : typed t = false := by
  cases e : typed t with
  | false => rfl
  | true => exact absurd ((typed_iff t).1 e) h

theorem take_front (a b : List Char) : (a ++ b).take ((a ++ b).length - b.length) = a := by
  rw [List.length_append, Nat.add_sub_cancel]
  simp

theorem plainP_true_chars {p : List Char} (h : PlainP true p) :
    ∀ c ∈ p, c ≠ ',' ∧ c ≠ '[' ∧ c ≠ ']' ∧ c ≠ '{' ∧ c ≠ '}' := by
  intro c hc
  have := h.2.2.2.2.2.2.1 rfl c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
  exact this

/-! ## Implicit keys -/

theorem splitKey_cons (c : Char) (r acc : List Char) :
    splitKey (c :: r) acc =
      if (c == ':' && (r.isEmpty || r.head? == some ' ')) = true then some (acc.reverse, r)
      else splitKey r (c :: acc) := rfl

theorem splitKey_sound :
    ∀ (text acc : List Char) {p after : List Char},
      splitKey text acc = some (p, after) →
        ∃ p0,
          text = p0 ++ ':' :: after ∧ p = acc.reverse ++ p0 ∧ (after = [] ∨ after.head? = some ' ')
  | [], _, _, _, h => by simp [splitKey] at h
  | c :: r, acc, p, after, h => by
    rw [splitKey_cons] at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.isEmpty_iff] at hc
      obtain ⟨rfl, hr⟩ := hc
      exact ⟨[], rfl, by simp, hr⟩
    · obtain ⟨p0, rfl, rfl, ha⟩ := splitKey_sound r (c :: acc) h
      exact ⟨c :: p0, rfl, by simp, ha⟩

theorem splitKey_complete {after : List Char} (ha : after = [] ∨ after.head? = some ' ') :
    ∀ (p0 acc : List Char),
      ¬[':', ' '] <:+: p0 → splitKey (p0 ++ ':' :: after) acc = some (acc.reverse ++ p0, after)
  | [], acc, _ => by
    rw [List.nil_append, splitKey_cons]
    have hc : (':' == ':' && (after.isEmpty || after.head? == some ' ')) = true := by
      rcases ha with rfl | ha
      · decide
      · simp [ha]
    simp only [hc, ↓reduceIte, List.append_nil]
  | x :: xs, acc, hp => by
    have hn : ¬[':', ' '] <:+: xs := fun h => hp (h.trans (List.suffix_cons x xs).isInfix)
    rw [List.cons_append, splitKey_cons]
    split
    · rename_i hc
      exfalso
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.isEmpty_iff,
        List.append_eq_nil_iff, reduceCtorEq, and_false, false_or] at hc
      obtain ⟨rfl, hh⟩ := hc
      cases xs with
      | nil =>
        have : (':' : Char) ≠ ' ' := by decide
        simp_all
      | cons y ys =>
        simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hh
        subst hh
        exact hp ⟨[], ys, rfl⟩
    · rw [splitKey_complete ha xs (x :: acc) hn]
      simp

theorem keyCap_iff (start pres : List Char) : keyCap start pres = .ok () ↔ u16 pres ≤ 1024 := by
  unfold keyCap
  split
  · rename_i h
    exact ⟨fun _ => h, fun _ => rfl⟩
  · rename_i h
    simp only [stop, reduceCtorEq, false_iff]
    exact h

/-- The reader's implicit key, given the text after its `:` that `keyed` accepts (nothing, or a
space first): a quoted key's reader leaves that text unchecked. -/
theorem key_sound {text aft : List Char} {k : String} (h : key text = .ok (k, aft))
    (ha : aft = [] ∨ aft.head? = some ' ') : ImplicitKeyP text k aft := by
  cases text with
  | nil => simp [key, stop] at h
  | cons c t =>
    simp only [key] at h
    by_cases hq : (c == '\'' || c == '"') = true
    · simp only [hq, ↓reduceIte] at h
      cases hqs : quoted (c :: t) with
      | error e =>
        simp only [hqs] at h
        cases h
      | ok sr =>
        obtain ⟨s, r⟩ := sr
        simp only [hqs] at h
        by_cases hr : (r.head? == some ':') = true
        · simp only [hr, ↓reduceIte] at h
          cases hk : keyCap (c :: t) ((c :: t).take ((c :: t).length - r.length)) with
          | error e =>
            simp only [hk] at h
            cases h
          | ok u =>
            cases u
            simp only [hk, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨span, hspan, hQ⟩ := quoted_sound hqs
            obtain ⟨r', rfl⟩ : ∃ r', r = ':' :: r' := by
              cases r with
              | nil => simp at hr
              | cons x r' =>
                simp only [List.head?_cons, beq_iff_eq, Option.some.injEq] at hr
                exact ⟨r', by rw [hr]⟩
            have hcap := (keyCap_iff _ _).1 hk
            rw [hspan, take_front] at hcap
            rw [hspan]
            exact .quoted hQ hcap ha
        · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
          simp [stop] at h
    · simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
      cases hs : splitKey (c :: t) [] with
      | none =>
        simp only [hs] at h
        simp [stop] at h
      | some pa =>
        obtain ⟨p, after⟩ := pa
        simp only [hs] at h
        obtain ⟨p0, htext, hp, hafter⟩ := splitKey_sound _ _ hs
        simp only [List.reverse_nil, List.nil_append] at hp
        rw [← hp] at htext
        cases hpl : plain false p (':' :: after) with
        | error e =>
          simp only [hpl] at h
          cases h
        | ok u =>
          cases u
          simp only [hpl] at h
          by_cases ht : typed p = true
          · simp only [ht, ↓reduceIte] at h
            simp [stop] at h
          · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
            cases hk : keyCap (c :: t) p with
            | error e =>
              simp only [hk] at h
              cases h
            | ok u =>
              cases u
              simp only [hk, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              rw [htext]
              exact
                .plain (plain_iff.1 hpl) (fun hT => ht ((typed_iff p).2 hT)) ((keyCap_iff _ _).1 hk)
                  hafter

theorem key_complete {text aft : List Char} {k : String} (h : ImplicitKeyP text k aft) :
    key text = .ok (k, aft) := by
  cases h with
  | @plain p _ hp ht hcap ha =>
    obtain ⟨c, r, rfl, hi⟩ := hp.1
    have hs : splitKey ((c :: r) ++ ':' :: aft) [] = some (c :: r, aft) := by
      simpa using splitKey_complete ha (c :: r) [] hp.2.1
    have hpl : plain false (c :: r) (':' :: aft) = .ok () := plain_iff.2 hp
    have hk : keyCap ((c :: r) ++ ':' :: aft) (c :: r) = .ok () := (keyCap_iff _ _).2 hcap
    simp only [List.cons_append] at hs hk
    simp only [List.cons_append, key, notQuote hi, Bool.false_eq_true, ↓reduceIte, hs, hpl,
      typed_false ht, hk]
  | @quoted span s _ hQ hcap _ =>
    obtain ⟨hs, _⟩ := quotedP_iff.1 hQ
    obtain ⟨q, r, rfl, hq⟩ := qspan_head hs
    have hqt : quoted ((q :: r) ++ ':' :: aft) = .ok (s, ':' :: aft) :=
      quoted_complete hQ (head_ne_quote colon_ne_quote)
    have htk := take_front (q :: r) (':' :: aft)
    have hk : keyCap ((q :: r) ++ ':' :: aft) (q :: r) = .ok () := (keyCap_iff _ _).2 hcap
    simp only [List.cons_append] at hqt htk hk
    simp only [List.cons_append, key, isQuote hq, ↓reduceIte, hqt, List.head?_cons,
      beq_self_eq_true, htk, hk, List.tail_cons]

theorem implicitKey_head {text after : List Char} {k : String} (h : ImplicitKeyP text k after) :
    ∃ c r, text = c :: r ∧ (c = '\'' ∨ c = '"' ∨ ¬Indicator c) := by
  cases h with
  | @plain p after hp _ _ _ =>
    obtain ⟨c, r, rfl, hi⟩ := hp.1
    exact ⟨c, r ++ ':' :: after, rfl, .inr (.inr hi)⟩
  | @quoted span s after hQ _
    _ =>
    obtain ⟨q, r, rfl, hq⟩ := qspan_head (quotedP_iff.1 hQ).1
    exact ⟨q, r ++ ':' :: after, rfl, by rcases hq with h | h <;> simp [h]⟩

/-! ## Explicit keys -/

theorem explicitKey_sound {kt : List Char} {k : String} (h : explicitKey kt = .ok k) :
    ExplicitKeyP kt k := by
  cases kt with
  | nil => simp [explicitKey, stop] at h
  | cons c t =>
    simp only [explicitKey] at h
    split at h
    · cases h
    · rename_i s hs
      split at h
      · cases h
      · rename_i hu
        simp only [Except.ok.injEq] at h
        subst h
        have hu' : 1024 < u16 (c :: t) := Nat.lt_of_not_le hu
        split at hs
        · split at hs
          · cases hs
          · rename_i s' r hqs
            split at hs
            · rename_i hr
              simp only [Except.ok.injEq] at hs
              subst hs
              obtain ⟨span, he, hQ⟩ := quoted_sound hqs
              simp only [List.isEmpty_iff] at hr
              subst hr
              rw [List.append_nil] at he
              rw [he] at hu' ⊢
              exact .quoted hQ hu'
            · simp [stop] at hs
        · split at hs
          · cases hs
          · rename_i hpl
            split at hs
            · simp [stop] at hs
            · rename_i ht
              simp only [Except.ok.injEq] at hs
              subst hs
              exact .plain (plain_iff.1 hpl) (fun hT => ht ((typed_iff _).2 hT)) hu'

theorem explicitKey_complete {kt : List Char} {k : String} (h : ExplicitKeyP kt k) :
    explicitKey kt = .ok k := by
  cases h with
  | plain hp ht hu =>
    obtain ⟨c, r, rfl, hi⟩ := hp.1
    have hpl : plain false (c :: r) [] = .ok () := plain_iff.2 hp
    have hu' : ¬FvdepCore.Scan.Yaml.u16 (c :: r) ≤ maxKey := Nat.not_le_of_lt hu
    simp only [explicitKey, notQuote hi, Bool.false_eq_true, ↓reduceIte, hpl, typed_false ht, hu']
  | @quoted s hQ hu =>
    obtain ⟨hs, _⟩ := quotedP_iff.1 hQ
    obtain ⟨q, r, rfl, hq⟩ := qspan_head hs
    have hqt : quoted (q :: r) = .ok (s, []) := by
      simpa using quoted_complete hQ (rest := []) (by simp)
    have hu' : ¬FvdepCore.Scan.Yaml.u16 (q :: r) ≤ maxKey := Nat.not_le_of_lt hu
    simp only [explicitKey, isQuote hq, ↓reduceIte, hqt, List.isEmpty_nil, hu']

theorem explicitKey_iff {kt : List Char} {k : String} :
    explicitKey kt = .ok k ↔ ExplicitKeyP kt k := ⟨explicitKey_sound, explicitKey_complete⟩

/-! ## The entry test -/

theorem startsEntry_key {text after : List Char} {k : String} (h : ImplicitKeyP text k after) :
    startsEntry text = true := by
  cases h with
  | @plain p after hp _ _ ha =>
    obtain ⟨c, r, rfl, hi⟩ := hp.1
    have hend :
      (hasPair ':' ' ' ((c :: r) ++ ':' :: after) ||
          ((c :: r) ++ ':' :: after).getLast? == some ':') =
        true := by
      rcases ha with rfl | ha
      · rw [List.getLast?_concat]
        simp
      · cases after with
        | nil => simp at ha
        | cons y ys =>
          simp only [List.head?_cons, Option.some.injEq] at ha
          subst ha
          rw [Bool.or_eq_true, hasPair_iff]
          exact .inl ⟨c :: r, ys, by simp⟩
    simp only [List.cons_append] at hend
    simp only [List.cons_append, startsEntry, notQuote hi, Bool.false_eq_true, ↓reduceIte,
      notOpen hi, Bool.not_false, Bool.true_and, hend]
  | @quoted span s after hQ _ _ =>
    obtain ⟨hs, _⟩ := quotedP_iff.1 hQ
    obtain ⟨q, r, rfl, hq⟩ := qspan_head hs
    have hqs : quoteScan ((q :: r) ++ ':' :: after) = .ok (s, ':' :: after) :=
      quoteScan_complete hs (head_ne_quote colon_ne_quote)
    simp only [List.cons_append] at hqs
    simp only [List.cons_append, startsEntry, isQuote hq, ↓reduceIte, hqs, List.head?_cons,
      beq_self_eq_true]

theorem startsEntry_inline {vt : List Char} {v : Node} (h : InlineP vt v) :
    startsEntry vt = false := by
  cases h with
  | flow hf => cases hf <;> rfl
  | @quoted s hQ =>
    obtain ⟨hs, _⟩ := quotedP_iff.1 hQ
    obtain ⟨q, r, rfl, hq⟩ := qspan_head hs
    have hqs : quoteScan (q :: r) = .ok (s, []) := by
      simpa using quoteScan_complete hs (rest := []) (by simp)
    simp only [startsEntry, isQuote hq, ↓reduceIte, hqs, List.head?_nil]
    rfl
  | plain hp =>
    obtain ⟨c, r, rfl, hi⟩ := hp.1
    have h1 : hasPair ':' ' ' (c :: r) = false := by
      cases e : hasPair ':' ' ' (c :: r) with
      | false => rfl
      | true => exact absurd ((hasPair_iff _ _ _).1 e) hp.2.1
    have h2 : ((c :: r).getLast? == some ':') = false := by simpa using hp.2.2.2.2.1
    simp only [startsEntry, notQuote hi, Bool.false_eq_true, ↓reduceIte, notOpen hi, Bool.not_false,
      Bool.true_and, h1, h2, Bool.or_self]

theorem startsEntry_bar (h : List Char) : startsEntry ('|' :: h) = false := rfl

/-! ## Flow runs -/

theorem plainRun_sound :
    ∀ (cs acc : List Char) {p r : List Char},
      plainRun cs acc = (p, r) → ∃ p0, cs = p0 ++ r ∧ p = acc.reverse ++ p0
  | [], acc, p, r, h => by
    simp only [plainRun, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, by simp⟩
  | c :: cs, acc, p, r, h => by
    by_cases hc : plainRun.flowEnd c = true
    · have e : plainRun (c :: cs) acc = (acc.reverse, c :: cs) := by simp [plainRun, hc]
      rw [e, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, by simp⟩
    · have e : plainRun (c :: cs) acc = plainRun cs (c :: acc) := by simp [plainRun, hc]
      rw [e] at h
      obtain ⟨p0, rfl, rfl⟩ := plainRun_sound cs (c :: acc) h
      exact ⟨c :: p0, rfl, by simp⟩

theorem flowEnd_false {c : Char} (h1 : c ≠ ',') (h2 : c ≠ ']') (h3 : c ≠ '}') :
    plainRun.flowEnd c = false := by simp [plainRun.flowEnd, h1, h2, h3]

theorem plainRun_complete {r : List Char}
    (hr : r = [] ∨ ∃ c r', r = c :: r' ∧ plainRun.flowEnd c = true) :
    ∀ (p0 acc : List Char),
      (∀ c ∈ p0, plainRun.flowEnd c = false) → plainRun (p0 ++ r) acc = (acc.reverse ++ p0, r)
  | [], acc, _ => by
    rcases hr with rfl | ⟨c, r', rfl, hc⟩
    · simp [plainRun]
    · simp [plainRun, hc]
  | x :: xs, acc, hp => by
    have hx : plainRun.flowEnd x = false := hp x (by simp)
    have e : plainRun ((x :: xs) ++ r) acc = plainRun (xs ++ r) (x :: acc) := by simp [plainRun, hx]
    rw [e, plainRun_complete hr xs (x :: acc) (fun c hc => hp c (by simp [hc]))]
    simp

theorem keyRun_sound :
    ∀ (cs acc : List Char) {p r : List Char},
      keyRun cs acc = (p, r) → ∃ p0, cs = p0 ++ r ∧ p = acc.reverse ++ p0
  | [], acc, p, r, h => by
    simp only [keyRun, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], rfl, by simp⟩
  | c :: cs, acc, p, r, h => by
    by_cases hc : ((c == ':' && cs.head? == some ' ') || c == ',' || c == ']' || c == '}') = true
    · have e : keyRun (c :: cs) acc = (acc.reverse, c :: cs) := by
        simp only [keyRun, hc, ↓reduceIte]
      rw [e, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, by simp⟩
    · have e : keyRun (c :: cs) acc = keyRun cs (c :: acc) := by
        simp only [keyRun, hc, Bool.false_eq_true, ↓reduceIte]
      rw [e] at h
      obtain ⟨p0, rfl, rfl⟩ := keyRun_sound cs (c :: acc) h
      exact ⟨c :: p0, rfl, by simp⟩

theorem keyRun_complete {r : List Char} :
    ∀ (p0 acc : List Char),
      (∀ c ∈ p0, c ≠ ',' ∧ c ≠ ']' ∧ c ≠ '}') →
        ¬[':', ' '] <:+: p0 →
        keyRun (p0 ++ ':' :: ' ' :: r) acc = (acc.reverse ++ p0, ':' :: ' ' :: r)
  | [], acc, _, _ => by simp [keyRun]
  | x :: xs, acc, hp, hn => by
    have hx := hp x (by simp)
    have hn' : ¬[':', ' '] <:+: xs := fun h => hn (h.trans (List.suffix_cons x xs).isInfix)
    have hc :
      ((x == ':' && (xs ++ ':' :: ' ' :: r).head? == some ' ') || x == ',' || x == ']' ||
          x == '}') =
        false := by
      refine Bool.eq_false_iff.2 fun ht => ?_
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ht
      rcases ht with ((⟨rfl, hh⟩ | h1) | h2) | h3
      · cases xs with
        | nil =>
          have : (':' : Char) ≠ ' ' := by decide
          simp_all
        | cons y ys =>
          simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hh
          subst hh
          exact hn ⟨[], ys, rfl⟩
      · exact hx.1 h1
      · exact hx.2.1 h2
      · exact hx.2.2 h3
    have e :
      keyRun ((x :: xs) ++ ':' :: ' ' :: r) acc = keyRun (xs ++ ':' :: ' ' :: r) (x :: acc) := by
      simp only [List.cons_append, keyRun, hc, Bool.false_eq_true, ↓reduceIte]
    rw [e, keyRun_complete xs (x :: acc) (fun c hc => hp c (by simp [hc])) hn']
    simp

/-! ## Flow keys -/

theorem flowKey_sound {cs r : List Char} {k : String} (h : flowKey cs = .ok (k, r)) :
    FKeyP cs k r := by
  cases cs with
  | nil => simp [flowKey, stop] at h
  | cons c t =>
    simp only [flowKey] at h
    by_cases hq : (c == '\'' || c == '"') = true
    · simp only [hq, ↓reduceIte] at h
      cases hqs : quoted (c :: t) with
      | error e =>
        simp only [hqs] at h
        cases h
      | ok sr =>
        obtain ⟨s, r'⟩ := sr
        simp only [hqs] at h
        cases hk : keyCap (c :: t) ((c :: t).take ((c :: t).length - r'.length)) with
        | error e =>
          simp only [hk] at h
          cases h
        | ok u =>
          cases u
          simp only [hk, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨span, hspan, hQ⟩ := quoted_sound hqs
          have hcap := (keyCap_iff _ _).1 hk
          rw [hspan, take_front] at hcap
          rw [hspan]
          exact .quoted hQ hcap
    · simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
      cases hkr : keyRun (c :: t) [] with
      | mk p r' =>
        simp only [hkr] at h
        cases hpl : plain true p r' with
        | error e =>
          simp only [hpl] at h
          cases h
        | ok u =>
          cases u
          simp only [hpl] at h
          by_cases ht : typed p = true
          · simp only [ht, ↓reduceIte] at h
            simp [stop] at h
          · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
            cases hk : keyCap (c :: t) p with
            | error e =>
              simp only [hk] at h
              cases h
            | ok u =>
              cases u
              simp only [hk, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨p0, hcs, hp⟩ := keyRun_sound _ _ hkr
              simp only [List.reverse_nil, List.nil_append] at hp
              rw [← hp] at hcs
              rw [hcs]
              exact
                .plain (plain_iff.1 hpl) (fun hT => ht ((typed_iff p).2 hT)) ((keyCap_iff _ _).1 hk)

theorem flowKey_complete {cs r : List Char} {k : String} (h : FKeyP cs k (':' :: ' ' :: r)) :
    flowKey cs = .ok (k, ':' :: ' ' :: r) := by
  cases h with
  | @quoted span s _ hQ hcap =>
    obtain ⟨hs, _⟩ := quotedP_iff.1 hQ
    obtain ⟨q, t, rfl, hq⟩ := qspan_head hs
    have hqt : quoted ((q :: t) ++ ':' :: ' ' :: r) = .ok (s, ':' :: ' ' :: r) :=
      quoted_complete hQ (head_ne_quote colon_ne_quote)
    have htk := take_front (q :: t) (':' :: ' ' :: r)
    have hk : keyCap ((q :: t) ++ ':' :: ' ' :: r) (q :: t) = .ok () := (keyCap_iff _ _).2 hcap
    simp only [List.cons_append] at hqt htk hk
    simp only [List.cons_append, flowKey, isQuote hq, ↓reduceIte, hqt, htk, hk]
  | @plain p _ hp ht hcap =>
    obtain ⟨c, t, rfl, hi⟩ := hp.1
    have hch := plainP_true_chars hp
    have hkr : keyRun ((c :: t) ++ ':' :: ' ' :: r) [] = (c :: t, ':' :: ' ' :: r) := by
      simpa using
        keyRun_complete (c :: t) []
          (fun x hx => ⟨(hch x hx).1, (hch x hx).2.2.1, (hch x hx).2.2.2.2⟩) hp.2.1
    have hpl : plain true (c :: t) (':' :: ' ' :: r) = .ok () := plain_iff.2 hp
    have hk : keyCap ((c :: t) ++ ':' :: ' ' :: r) (c :: t) = .ok () := (keyCap_iff _ _).2 hcap
    simp only [List.cons_append] at hkr hk
    simp only [List.cons_append, flowKey, notQuote hi, Bool.false_eq_true, ↓reduceIte, hkr, hpl,
      typed_false ht, hk]

end FvdepAudit.Scan.Yaml.Proof

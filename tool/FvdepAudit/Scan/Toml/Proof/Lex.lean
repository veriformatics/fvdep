import FvdepAudit.Scan.Toml.Spec

/-! M's lexical readers against their relations (`FvdepAudit.Scan.Toml.Spec`): blanks, line ends,
comments, gaps. Each reader returns `.ok` exactly when its relation holds. -/

namespace FvdepAudit.Scan.Toml.Proof

open FvdepCore.Scan.Toml
open FvdepAudit.Scan.Toml.Spec

/-! ## Characters -/

theorem char_le_iff (a b : Char) : a ≤ b ↔ a.toNat ≤ b.toNat := Iff.rfl

theorem isWs_iff (c : Char) : isWs c = true ↔ IsWs c := by simp [isWs, IsWs]

theorem allowed_iff (c : Char) : allowed c = true ↔ Allowed c := by simp [allowed, Allowed]

theorem isBare_iff (c : Char) : isBare c = true ↔ IsBare c := by
  have h1 : 'A'.toNat = 65 := rfl
  have h2 : 'Z'.toNat = 90 := rfl
  have h3 : 'a'.toNat = 97 := rfl
  have h4 : 'z'.toNat = 122 := rfl
  have h5 : '0'.toNat = 48 := rfl
  have h6 : '9'.toNat = 57 := rfl
  simp only [isBare, IsBare, char_le_iff, h1, h2, h3, h4, h5, h6, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, or_assoc]

theorem isDigit_iff (c : Char) : isDigit c = true ↔ IsDigit c := by
  have h5 : '0'.toNat = 48 := rfl
  have h6 : '9'.toNat = 57 := rfl
  simp only [isDigit, IsDigit, char_le_iff, h5, h6, Bool.and_eq_true, decide_eq_true_eq]

theorem Allowed.ne_nl {c : Char} (h : Allowed c) : c ≠ '\n' := by
  intro e; subst e; rcases h with h | ⟨h, _⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem Allowed.ne_cr {c : Char} (h : Allowed c) : c ≠ '\r' := by
  intro e; subst e; rcases h with h | ⟨h, _⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-! ## Blanks -/

theorem skipWs_sound : ∀ cs : List Char, WsP cs (skipWs cs)
  | [] => .stop (by simp)
  | c :: r => by
    by_cases h : isWs c = true
    · simp only [skipWs, h, ↓reduceIte]
      exact .skip ((isWs_iff c).1 h) (skipWs_sound r)
    · simp only [skipWs, h, Bool.false_eq_true, ↓reduceIte]
      exact .stop (by simpa [← isWs_iff] using h)

theorem skipWs_complete {cs rest : List Char} (h : WsP cs rest) : skipWs cs = rest := by
  induction h with
  | @stop rest hr =>
    cases rest with
    | nil => rfl
    | cons c r =>
      have : isWs c = false := by simpa [← isWs_iff] using hr
      simp [skipWs, this]
  | @skip c cs rest hc _ ih => simp [skipWs, (isWs_iff c).2 hc, ih]

theorem wsP_iff {cs rest : List Char} : WsP cs rest ↔ skipWs cs = rest :=
  ⟨skipWs_complete, fun h => h ▸ skipWs_sound cs⟩

theorem skipWs_length_le : ∀ cs : List Char, (skipWs cs).length ≤ cs.length
  | [] => by simp [skipWs]
  | c :: r => by
    have := skipWs_length_le r
    by_cases h : isWs c = true
    · simp only [skipWs, h, ↓reduceIte, List.length_cons]; omega
    · simp only [skipWs, h, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _

theorem wsP_length {cs rest : List Char} (h : WsP cs rest) : rest.length ≤ cs.length := by
  rw [← skipWs_complete h]; exact skipWs_length_le cs

/-- The first character after a maximal blank run is no blank. -/
theorem wsP_head {cs rest : List Char} (h : WsP cs rest) : ∀ c ∈ rest.head?, ¬IsWs c := by
  induction h with
  | stop hr => exact hr
  | skip _ _ ih => exact ih

/-! ## Comments + line ends -/

theorem comment_sound : ∀ {cs rest : List Char}, comment cs = .ok rest → CommentP cs rest
  | [], rest, h => by
    simp [comment] at h; subst h; exact .stop (.inl rfl)
  | c :: r, rest, h => by
    by_cases ha : allowed c = true
    · simp only [comment, ha, ↓reduceIte] at h
      exact .more ((allowed_iff c).1 ha) (comment_sound h)
    · simp only [comment, ha, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hn : (c == '\n' || c == '\r') = true
      · simp only [hn, ↓reduceIte, Except.ok.injEq] at h
        subst h
        refine .stop (.inr ?_)
        simpa using hn
      · simp [hn, stop] at h

theorem comment_complete {cs rest : List Char} (h : CommentP cs rest) : comment cs = .ok rest := by
  induction h with
  | @stop rest hr =>
    rcases hr with hr | hr | hr
    · subst hr; rfl
    · cases rest with
      | nil => simp at hr
      | cons c r =>
        simp at hr; subst hr; rfl
    · cases rest with
      | nil => simp at hr
      | cons c r =>
        simp at hr; subst hr; rfl
  | @more c cs rest hc _ ih => simp [comment, (allowed_iff c).2 hc, ih]

theorem commentP_iff {cs rest : List Char} : CommentP cs rest ↔ comment cs = .ok rest :=
  ⟨comment_complete, comment_sound⟩

theorem commentP_length {cs rest : List Char} (h : CommentP cs rest) : rest.length ≤ cs.length := by
  induction h with
  | stop _ => exact Nat.le_refl _
  | more _ _ ih =>
    simp; omega

/-- A line end or the end at the front, + the rest after it. -/
def LineEnd (cs rest : List Char) : Prop := (cs = [] ∧ rest = []) ∨ NewlineP cs rest

theorem lineEnd_sound {cs rest : List Char} (h : lineEnd cs = .ok rest) : LineEnd cs rest := by
  cases cs with
  | nil =>
    simp [lineEnd] at h; subst h; exact .inl ⟨rfl, rfl⟩
  | cons c r =>
    by_cases h1 : c = '\n'
    · subst h1; simp [lineEnd] at h; subst h; exact .inr .lf
    · by_cases h2 : c = '\r' ∧ r.head? = some '\n'
      · obtain ⟨rfl, hr⟩ := h2
        cases r with
        | nil => simp at hr
        | cons d r' =>
          simp at hr; subst hr; simp [lineEnd] at h; subst h; exact .inr .crlf
      · have h2' : (c == '\r' && r.head? == some '\n') = false :=
          Bool.eq_false_iff.mpr fun e => h2 (by simpa using e)
        simp [lineEnd, h1, h2', stop] at h

theorem lineEnd_complete {cs rest : List Char} (h : LineEnd cs rest) : lineEnd cs = .ok rest := by
  rcases h with ⟨rfl, rfl⟩ | h
  · rfl
  · cases h <;> simp [lineEnd]

theorem lineEnd_iff {cs rest : List Char} : lineEnd cs = .ok rest ↔ LineEnd cs rest :=
  ⟨lineEnd_sound, lineEnd_complete⟩

theorem lineEnd_length {cs rest : List Char} (h : LineEnd cs rest) : rest.length ≤ cs.length := by
  rcases h with ⟨rfl, rfl⟩ | h
  · exact Nat.le_refl _
  · cases h <;> simp only [List.length_cons] <;> omega

/-- The end of a statement's line: blanks, an optional comment, a line end or the end. -/
def LineTail (cs rest : List Char) : Prop :=
  ∃ r1 r2, WsP cs r1 ∧ OptCommentP r1 r2 ∧ LineEnd r2 rest

theorem eol_sound {cs rest : List Char} (h : eol cs = .ok rest) : LineTail cs rest := by
  unfold eol at h
  have hw := skipWs_sound cs
  generalize skipWs cs = s at h hw
  cases s with
  | nil =>
    simp at h; subst h
    exact ⟨[], [], hw, .none (by simp), .inl ⟨rfl, rfl⟩⟩
  | cons c r =>
    by_cases hc : c = '#'
    · subst hc
      simp only [beq_self_eq_true, ↓reduceIte] at h
      cases hm : comment r with
      | error e => simp [hm] at h
      | ok r' =>
        simp only [hm] at h
        exact ⟨'#' :: r, r', hw, .some (comment_sound hm), lineEnd_sound h⟩
    · simp only [beq_iff_eq, hc, ↓reduceIte] at h
      exact ⟨c :: r, c :: r, hw, .none (by simpa using hc), lineEnd_sound h⟩

theorem eol_complete {cs rest : List Char} (h : LineTail cs rest) : eol cs = .ok rest := by
  obtain ⟨r1, r2, hw, ho, hl⟩ := h
  unfold eol
  rw [skipWs_complete hw]
  cases ho with
  | none hr =>
    cases r1 with
    | nil =>
      rcases hl with ⟨_, rfl⟩ | hl
      · rfl
      · cases hl
    | cons c r =>
      have : c ≠ '#' := by simpa using hr
      simp only [beq_iff_eq, this, ↓reduceIte]
      exact lineEnd_complete hl
  | some hc =>
    simp only [beq_self_eq_true, ↓reduceIte, comment_complete hc]
    exact lineEnd_complete hl

theorem eol_iff {cs rest : List Char} : eol cs = .ok rest ↔ LineTail cs rest :=
  ⟨eol_sound, eol_complete⟩

/-! ## Gaps (ws-comment-newline) -/

theorem wcn_sound :
    ∀ (cs : List Char) {rest : List Char},
      (wcn .blank cs = .ok rest → WcnP cs rest) ∧
        (wcn .comment cs = .ok rest →
          ∃ cs' cs'', CommentP cs cs' ∧ NewlineP cs' cs'' ∧ WcnP cs'' rest) ∧
        (wcn .cr cs = .ok rest → ∃ cs', cs = '\n' :: cs' ∧ WcnP cs' rest)
  | [], rest =>
    ⟨fun h => by
      simp [wcn] at h; subst h; exact .stop (by simp), fun h => by simp [wcn, stop] at h, fun h =>
      by simp [wcn, stop] at h⟩
  | c :: r, rest => by
    have ih := wcn_sound r (rest := rest)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · by_cases h1 : isWs c = true
      · simp only [wcn, h1, Bool.true_or, ↓reduceIte] at h
        exact .ws ((isWs_iff c).1 h1) (ih.1 h)
      · have h1' : isWs c = false := by simpa using h1
        by_cases h2 : c = '\n'
        · subst h2
          simp only [wcn, h1', Bool.false_or, beq_self_eq_true, ↓reduceIte] at h
          exact .nl .lf (ih.1 h)
        · by_cases h3 : c = '#'
          · subst h3
            simp only [wcn, h1', Bool.false_or, beq_iff_eq, h2, ↓reduceIte] at h
            obtain ⟨cs', cs'', hc, hn, hw⟩ := ih.2.1 h
            exact .comment hc hn hw
          · by_cases h4 : c = '\r'
            · subst h4
              simp only [wcn, h1', Bool.false_or, beq_iff_eq, h2, h3, ↓reduceIte] at h
              obtain ⟨cs', rfl, hw⟩ := ih.2.2 h
              exact .nl .crlf hw
            · simp only [wcn, h1', Bool.false_or, beq_iff_eq, h2, h3, h4, ↓reduceIte,
                Except.ok.injEq] at h
              subst h
              refine .stop ?_
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
              exact ⟨fun hw => h1 ((isWs_iff c).2 hw), h2, h4, h3⟩
    · by_cases h2 : c = '\n'
      · subst h2
        simp only [wcn, beq_self_eq_true, ↓reduceIte] at h
        exact ⟨'\n' :: r, r, .stop (.inr (.inl rfl)), .lf, ih.1 h⟩
      · by_cases h4 : c = '\r'
        · subst h4
          simp only [wcn, beq_iff_eq, h2, ↓reduceIte] at h
          obtain ⟨cs', rfl, hw⟩ := ih.2.2 h
          exact ⟨'\r' :: '\n' :: cs', cs', .stop (.inr (.inr rfl)), .crlf, hw⟩
        · by_cases ha : allowed c = true
          · simp only [wcn, beq_iff_eq, h2, h4, ha, ↓reduceIte] at h
            obtain ⟨cs', cs'', hc, hn, hw⟩ := ih.2.1 h
            exact ⟨cs', cs'', .more ((allowed_iff c).1 ha) hc, hn, hw⟩
          · simp [wcn, h2, h4, ha, stop] at h
    · by_cases h2 : c = '\n'
      · subst h2
        simp only [wcn, beq_self_eq_true, ↓reduceIte] at h
        exact ⟨r, rfl, ih.1 h⟩
      · simp [wcn, h2, stop] at h

theorem wcnC_complete {cs cs' cs'' : List Char} (hc : CommentP cs cs') (hn : NewlineP cs' cs'') :
    wcn .comment cs = wcn .blank cs'' := by
  induction hc with
  | stop _ => cases hn <;> simp [wcn]
  | @more c cs rest ha _ ih =>
    rw [← ih hn]
    have h1 := Allowed.ne_nl ha
    have h2 := Allowed.ne_cr ha
    simp [wcn, h1, h2, (allowed_iff c).2 ha]

theorem wcn_complete {cs rest : List Char} (h : WcnP cs rest) : wcn .blank cs = .ok rest := by
  induction h with
  | @stop rest hr =>
    cases rest with
    | nil => rfl
    | cons c
      r =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq'] at hr
      obtain ⟨h1, h2, h3, h4⟩ := hr
      have h1' : isWs c = false := by simpa [← isWs_iff] using h1
      simp [wcn, h1', h2, h3, h4]
  | @ws c cs rest hc _ ih => simp [wcn, (isWs_iff c).2 hc, ih]
  | nl hn _ ih => cases hn <;> simp [wcn, isWs, ih]
  | @comment cs cs' cs'' rest hc hn _
    ih =>
    have e : wcn .blank ('#' :: cs) = wcn .comment cs := by simp [wcn, isWs]
    rw [e, wcnC_complete hc hn, ih]

theorem wcnP_iff {cs rest : List Char} : WcnP cs rest ↔ wcn .blank cs = .ok rest :=
  ⟨wcn_complete, fun h => (wcn_sound cs).1 h⟩

theorem gap_iff {ml : Bool} {cs rest : List Char} : gap ml cs = .ok rest ↔ GapP ml cs rest := by
  cases ml
  · simp only [gap, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, GapP, wsP_iff]
  · simp only [gap, ↓reduceIte, GapP, wcnP_iff]

theorem wcnP_length {cs rest : List Char} (h : WcnP cs rest) : rest.length ≤ cs.length := by
  induction h with
  | stop _ => exact Nat.le_refl _
  | ws _ _ ih =>
    simp only [List.length_cons]; omega
  | nl hn _ ih => cases hn <;> simp only [List.length_cons] <;> omega
  | comment hc hn _ ih =>
    have := commentP_length hc
    cases hn <;> simp only [List.length_cons] at * <;> omega

theorem gapP_length {ml : Bool} {cs rest : List Char} (h : GapP ml cs rest) :
    rest.length ≤ cs.length := by
  cases ml
  · exact wsP_length h
  · exact wcnP_length h

/-! ## What may follow a value -/

theorem delim_of_ws {r r' : List Char} {c : Char} (h : WsP r (c :: r'))
    (hc : c = ',' ∨ c = '}' ∨ c = ']') : delim r = true := by
  cases h with
  | stop _ => rcases hc with rfl | rfl | rfl <;> rfl
  | @skip d _ _ hd _ => simp [delim, (isWs_iff d).2 hd]

theorem delim_of_gap {ml : Bool} {r r' : List Char} {c : Char} (h : GapP ml r (c :: r'))
    (hc : c = ',' ∨ c = ']') : delim r = true := by
  cases ml
  · exact delim_of_ws h (by rcases hc with rfl | rfl <;> simp)
  · cases h with
    | stop _ => rcases hc with rfl | rfl <;> rfl
    | @ws d _ _ hd _ => simp [delim, (isWs_iff d).2 hd]
    | nl hn _ => cases hn <;> rfl
    | comment _ _ _ => rfl

/-! ## Strings (M3) -/

theorem hexDigit_eq (c : Char) : hexDigit c = hexValue c := by
  have e0 : '0'.toNat = 48 := rfl
  have e9 : '9'.toNat = 57 := rfl
  have ea : 'a'.toNat = 97 := rfl
  have ef : 'f'.toNat = 102 := rfl
  have eA : 'A'.toNat = 65 := rfl
  have eF : 'F'.toNat = 70 := rfl
  unfold hexDigit hexValue
  simp only [char_le_iff, e0, e9, ea, ef, eA, eF]
  by_cases h1 : 48 ≤ c.toNat ∧ c.toNat ≤ 57
  · simp [h1]
  · by_cases h2 : 97 ≤ c.toNat ∧ c.toNat ≤ 102
    · have h3 : ¬(65 ≤ c.toNat ∧ c.toNat ≤ 70) := by omega
      simp only [h1, h2, h3, and_self, ↓reduceIte, Option.some.injEq]
      omega
    · by_cases h3 : 65 ≤ c.toNat ∧ c.toNat ≤ 70
      · simp only [h1, h2, h3, and_self, ↓reduceIte, Option.some.injEq]
        omega
      · simp only [h1, h2, h3, ↓reduceIte]

theorem hexVal_eq :
    ∀ (hs : List Char) (acc : Nat),
      hexVal hs acc = (hs.mapM hexValue).map fun ds => ds.foldl (fun a d => 16 * a + d) acc
  | [], acc => by simp [hexVal]
  | c :: cs, acc => by
    rw [hexVal, hexDigit_eq, List.mapM_cons]
    cases hc : hexValue c with
    | none => simp
    | some d =>
      simp only [hexVal_eq cs (16 * acc + d)]
      cases cs.mapM hexValue <;> simp

theorem hexP_iff {k : Nat} {cs rest : List Char} {n : Nat} :
    HexP k cs n rest ↔ ∃ hs, cs = hs ++ rest ∧ hs.length = k ∧ hexVal hs 0 = some n := by
  constructor
  · rintro ⟨hs, ds, rfl, hl, hm, rfl⟩
    exact ⟨hs, rfl, hl, by simp [hexVal_eq, hm]⟩
  · rintro ⟨hs, rfl, hl, hv⟩
    rw [hexVal_eq] at hv
    cases hm : hs.mapM hexValue with
    | none => simp [hm] at hv
    | some ds =>
      simp only [hm, Option.map_some, Option.some.injEq] at hv
      exact ⟨hs, ds, rfl, hl, hm, hv.symm⟩

theorem unicode_ok {hs : List Char} {c : Char} (h : unicode hs = .ok c) :
    ∃ n, hexVal hs 0 = some n ∧ n.isValidChar ∧ c = Char.ofNat n := by
  unfold unicode at h
  cases hv : hexVal hs 0 with
  | none => simp [hv] at h
  | some n =>
    simp only [hv] at h
    by_cases hc : n.isValidChar
    · simp only [hc, ↓reduceIte, Except.ok.injEq] at h
      exact ⟨n, rfl, hc, h.symm⟩
    · simp [hc] at h

theorem unicode_of {hs : List Char} {n : Nat} (hv : hexVal hs 0 = some n) (hc : n.isValidChar) :
    unicode hs = .ok (Char.ofNat n) := by simp [unicode, hv, hc]

theorem escape_sound {cs rest : List Char} {c : Char} (h : escape cs = .ok (c, rest)) :
    EscapeP cs c rest := by
  unfold escape at h
  split at h
  · cases h; exact .b
  · cases h; exact .t
  · cases h; exact .n
  · cases h; exact .f
  · cases h; exact .r
  · cases h; exact .quote
  · cases h; exact .backslash
  · rename_i a b c' d r
    cases hu : unicode [a, b, c', d] with
    | error e => simp [hu, Except.map] at h
    | ok ch =>
      simp only [hu, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨n, hn, hv, rfl⟩ := unicode_ok hu
      exact .u (hexP_iff.2 ⟨[a, b, c', d], rfl, rfl, hn⟩) hv
  · rename_i a b c' d e f g h' r
    cases hu : unicode [a, b, c', d, e, f, g, h'] with
    | error e => simp [hu, Except.map] at h
    | ok ch =>
      simp only [hu, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨n, hn, hv, rfl⟩ := unicode_ok hu
      exact .U (hexP_iff.2 ⟨[a, b, c', d, e, f, g, h'], rfl, rfl, hn⟩) hv
  · simp at h
  · simp at h
  · simp at h

theorem escape_complete {cs rest : List Char} {c : Char} (h : EscapeP cs c rest) :
    escape cs = .ok (c, rest) := by
  cases h with
  | b => simp [escape]
  | t => simp [escape]
  | n => simp [escape]
  | f => simp [escape]
  | r => simp [escape]
  | quote => simp [escape]
  | backslash => simp [escape]
  | u hx hv =>
    obtain ⟨hs, rfl, hl, hn⟩ := hexP_iff.1 hx
    match hs, hl, hn with
    | [a, b, c', d], _, hn => simp [escape, unicode_of hn hv, Except.map]
  | U hx hv =>
    obtain ⟨hs, rfl, hl, hn⟩ := hexP_iff.1 hx
    match hs, hl, hn with
    | [a, b, c', d, e, f, g, h'], _, hn => simp [escape, unicode_of hn hv, Except.map]

theorem basicBody_sound :
    ∀ (cs acc : List Char) {d rest : List Char},
      basicBody cs acc = .ok (d, rest) → ∃ d', BasicBodyP cs d' rest ∧ d = acc.reverse ++ d'
  | [], acc, d, rest, h => by simp [basicBody, stop] at h
  | c :: r, acc, d, rest, h => by
    rw [basicBody] at h
    by_cases hq : c = '"'
    · subst hq
      simp only [beq_self_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], .close, by simp⟩
    · by_cases hb : c = '\\'
      · subst hb
        simp only [beq_iff_eq, hq, ↓reduceIte, beq_self_eq_true] at h
        split at h
        · rename_i ch r' he
          have := escape_lt he
          obtain ⟨d', hd, rfl⟩ := basicBody_sound r' (ch :: acc) h
          exact ⟨ch :: d', .esc (escape_sound he) hd, by simp⟩
        · simp [stop] at h
      · by_cases ha : allowed c = true
        · simp only [beq_iff_eq, hq, hb, ha, ↓reduceIte] at h
          obtain ⟨d', hd, rfl⟩ := basicBody_sound r (c :: acc) h
          exact ⟨c :: d', .raw ((allowed_iff c).1 ha) hq hb hd, by simp⟩
        · simp [hq, hb, ha, stop] at h
termination_by cs => cs.length
decreasing_by all_goals (simp only [List.length_cons]; omega)

theorem basicBody_complete {cs d rest : List Char} (h : BasicBodyP cs d rest) :
    ∀ acc, basicBody cs acc = .ok (acc.reverse ++ d, rest) := by
  induction h with
  | close =>
    intro acc; rw [basicBody]; simp
  | @raw c cs d rest ha hq hb _ ih =>
    intro acc
    rw [basicBody]
    simp only [beq_iff_eq, hq, hb, (allowed_iff c).2 ha, ↓reduceIte, ih]
    simp
  | @esc c cs cs' d rest he _ ih =>
    intro acc
    rw [basicBody]
    have h1 : ('\\' : Char) ≠ '"' := by decide
    simp only [beq_iff_eq, h1, ↓reduceIte, beq_self_eq_true]
    split
    · rename_i ch r' he'
      rw [escape_complete he] at he'
      simp only [Except.ok.injEq, Prod.mk.injEq] at he'
      obtain ⟨rfl, rfl⟩ := he'
      rw [ih]
      simp
    · rename_i msg he'
      rw [escape_complete he] at he'
      simp at he'

theorem literalBody_sound :
    ∀ (cs acc : List Char) {d rest : List Char},
      literalBody cs acc = .ok (d, rest) → ∃ d', LiteralBodyP cs d' rest ∧ d = acc.reverse ++ d'
  | [], acc, d, rest, h => by simp [literalBody, stop] at h
  | c :: r, acc, d, rest, h => by
    by_cases hq : c = '\''
    · subst hq
      simp only [literalBody, beq_self_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], .close, by simp⟩
    · by_cases ha : allowed c = true
      · simp only [literalBody, beq_iff_eq, hq, ha, ↓reduceIte] at h
        obtain ⟨d', hd, rfl⟩ := literalBody_sound r (c :: acc) h
        exact ⟨c :: d', .raw ((allowed_iff c).1 ha) hq hd, by simp⟩
      · simp [literalBody, hq, ha, stop] at h

theorem literalBody_complete {cs d rest : List Char} (h : LiteralBodyP cs d rest) :
    ∀ acc, literalBody cs acc = .ok (acc.reverse ++ d, rest) := by
  induction h with
  | close =>
    intro acc; simp [literalBody]
  | @raw c cs d rest ha hq _ ih =>
    intro acc
    simp only [literalBody, beq_iff_eq, hq, (allowed_iff c).2 ha, ↓reduceIte, ih]
    simp

theorem capped_iff {start d : List Char} {s : String} :
    capped start d = .ok s ↔ Fits d ∧ s = String.ofList d := by
  unfold capped Fits maxScalar
  split
  · rename_i hf
    simp only [Except.ok.injEq]
    exact ⟨fun e => ⟨hf, e.symm⟩, fun e => e.2.symm⟩
  · rename_i hf
    simp only [stop, reduceCtorEq, false_iff, not_and]
    exact fun h => absurd h hf

/-- What follows a string or key: no quote, so no multi-line string reads as an empty one. -/
def NoQuote (r : List Char) : Prop := ∀ c ∈ r.head?, c ≠ '"' ∧ c ≠ '\''

theorem noQuote_of_delim {r : List Char} (h : delim r = true) : NoQuote r := by
  cases r with
  | nil => simp [NoQuote]
  | cons c
    r =>
    simp only [NoQuote, List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
    simp only [delim, isWs, Bool.or_eq_true, beq_iff_eq] at h
    constructor <;> intro e <;> subst e <;> simp at h

theorem noQuote_of_ws {r r' : List Char} {c : Char} (h : WsP r (c :: r')) (h1 : c ≠ '"')
    (h2 : c ≠ '\'') : NoQuote r := by
  cases h with
  | stop _ => simp [NoQuote, h1, h2]
  | @skip d _ _ hd
    _ =>
    simp only [NoQuote, List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
    rcases hd with rfl | rfl <;> simp

theorem str_sound {cs rest : List Char} {s : String} (h : str cs = .ok (s, rest)) :
    StrP cs s rest := by
  cases cs with
  | nil => simp [str, stop] at h
  | cons q r =>
    by_cases hm : (r.take 2 == [q, q] && (q == '"' || q == '\'')) = true
    · simp [str, hm, stop] at h
    · by_cases hq : q = '"'
      · subst hq
        have hm' : ¬r.take 2 = ['"', '"'] := by simpa using hm
        cases hb : basicBody r [] with
        | error e => simp [str, hm', hb] at h
        | ok p =>
          obtain ⟨d, rest'⟩ := p
          cases hc : capped ('"' :: r) d with
          | error e => simp [str, hm', hb, hc, Except.map] at h
          | ok s' =>
            simp [str, hm', hb, hc, Except.map] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hf, rfl⟩ := capped_iff.1 hc
            obtain ⟨d', hd, e⟩ := basicBody_sound r [] hb
            simp only [List.reverse_nil, List.nil_append] at e
            subst e
            exact .basic hd hf
      · by_cases hq' : q = '\''
        · subst hq'
          have hm' : ¬r.take 2 = ['\'', '\''] := by simpa using hm
          cases hb : literalBody r [] with
          | error e => simp [str, hm', hb] at h
          | ok p =>
            obtain ⟨d, rest'⟩ := p
            cases hc : capped ('\'' :: r) d with
            | error e => simp [str, hm', hb, hc, Except.map] at h
            | ok s' =>
              simp [str, hm', hb, hc, Except.map] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨hf, rfl⟩ := capped_iff.1 hc
              obtain ⟨d', hd, e⟩ := literalBody_sound r [] hb
              simp only [List.reverse_nil, List.nil_append] at e
              subst e
              exact .literal hd hf
        · simp [str, hm, hq, hq', stop] at h

theorem str_complete {cs rest : List Char} {s : String} (h : StrP cs s rest) (hn : NoQuote rest) :
    str cs = .ok (s, rest) := by
  cases h with
  | @basic body d rest hb
    hf =>
    have hm : (body.take 2 == ['"', '"']) = false := by
      cases hb with
      | close =>
        cases rest with
        | nil => rfl
        | cons x r =>
          simp only [NoQuote, List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq'] at hn;
          simp [hn.1]
      | raw _ hq _ _ => simp [hq]
      | esc _ _ => simp
    have e := basicBody_complete hb []
    simp only [List.reverse_nil, List.nil_append] at e
    simp only [str, hm, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, e]
    simp [Except.map, (capped_iff (start := '"' :: body)).2 ⟨hf, rfl⟩]
  | @literal body d rest hb
    hf =>
    have hm : (body.take 2 == ['\'', '\'']) = false := by
      cases hb with
      | close =>
        cases rest with
        | nil => rfl
        | cons x r =>
          simp only [NoQuote, List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq'] at hn;
          simp [hn.2]
      | raw _ hq _ => simp [hq]
    have e := literalBody_complete hb []
    simp only [List.reverse_nil, List.nil_append] at e
    have h1 : ('\'' : Char) ≠ '"' := by decide
    simp only [str, hm, Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_iff_eq, h1,
      beq_self_eq_true, e]
    simp [Except.map, (capped_iff (start := '\'' :: body)).2 ⟨hf, rfl⟩]

theorem escapeP_length {cs rest : List Char} {c : Char} (h : EscapeP cs c rest) :
    rest.length < cs.length := by
  cases h with
  | u hx _ =>
    obtain ⟨hs, rfl, hl, _⟩ := hexP_iff.1 hx
    simp only [List.length_cons, List.length_append, hl]; omega
  | U hx _ =>
    obtain ⟨hs, rfl, hl, _⟩ := hexP_iff.1 hx
    simp only [List.length_cons, List.length_append, hl]; omega
  | _ => simp

theorem basicBodyP_length {cs d rest : List Char} (h : BasicBodyP cs d rest) :
    rest.length < cs.length := by
  induction h with
  | close => simp
  | raw _ _ _ _ ih =>
    simp only [List.length_cons]; omega
  | esc he _ ih =>
    have := escapeP_length he
    simp only [List.length_cons]; omega

theorem literalBodyP_length {cs d rest : List Char} (h : LiteralBodyP cs d rest) :
    rest.length < cs.length := by
  induction h with
  | close => simp
  | raw _ _ _ ih =>
    simp only [List.length_cons]; omega

theorem strP_length {cs rest : List Char} {s : String} (h : StrP cs s rest) :
    rest.length < cs.length := by
  cases h with
  | basic hb _ =>
    have := basicBodyP_length hb
    simp only [List.length_cons]; omega
  | literal hb _ =>
    have := literalBodyP_length hb
    simp only [List.length_cons]; omega

theorem strP_head {cs rest : List Char} {s : String} (h : StrP cs s rest) :
    cs.head? = some '"' ∨ cs.head? = some '\'' := by cases h <;> simp

/-! ## Keys (M2) -/

theorem IsBare.ne_quote {c : Char} (h : IsBare c) : c ≠ '"' ∧ c ≠ '\'' := by
  have := (isBare_iff c).2 h
  constructor <;> intro e <;> subst e <;> simp [isBare] at this

theorem bareRun_complete {cs s rest : List Char} (h : BareP cs s rest) :
    ∀ acc, bareRun cs acc = (acc.reverse ++ s, rest) := by
  induction h with
  | @stop rest hr =>
    intro acc
    cases rest with
    | nil => simp [bareRun]
    | cons c r =>
      have : isBare c = false := by simpa [← isBare_iff] using hr
      simp [bareRun, this]
  | @more c cs s rest hc _ ih =>
    intro acc
    simp [bareRun, (isBare_iff c).2 hc, ih]

theorem bareRun_spec : ∀ cs : List Char, ∃ s rest, BareP cs s rest
  | [] => ⟨[], [], .stop (by simp)⟩
  | c :: r => by
    by_cases hc : IsBare c
    · obtain ⟨s, rest, hb⟩ := bareRun_spec r
      exact ⟨c :: s, rest, .more hc hb⟩
    · exact ⟨[], c :: r, .stop (by simpa using hc)⟩

theorem bareP_length {cs s rest : List Char} (h : BareP cs s rest) :
    rest.length + s.length = cs.length := by
  induction h with
  | stop _ => simp
  | more _ _ ih =>
    simp only [List.length_cons]; omega

theorem keyP_length {cs rest : List Char} {k : String} (h : KeyP cs k rest) :
    rest.length < cs.length := by
  cases h with
  | bare hb hs _ =>
    have := bareP_length hb
    have := List.length_pos_iff.2 hs
    omega
  | str hs => exact strP_length hs

theorem key_sound {cs rest : List Char} {k : String} (h : key cs = .ok (k, rest)) :
    KeyP cs k rest := by
  unfold key at h
  split at h
  · exact .str (str_sound h)
  · obtain ⟨s, rest', hb⟩ := bareRun_spec cs
    have e := bareRun_complete hb []
    simp only [List.reverse_nil, List.nil_append] at e
    rw [e] at h
    cases s with
    | nil => simp [stop] at h
    | cons c run =>
      simp only at h
      cases hc : capped cs (c :: run) with
      | error _ => simp [hc, Except.map] at h
      | ok s' =>
        simp only [hc, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hf, rfl⟩ := capped_iff.1 hc
        exact .bare hb (by simp) hf

theorem key_bare {cs s rest : List Char} (hb : BareP cs s rest) (hs : s ≠ []) (hf : Fits s) :
    key cs = .ok (String.ofList s, rest) := by
  have hq : (cs.head? == some '"' || cs.head? == some '\'') = false := by
    cases hb with
    | stop _ => exact absurd rfl hs
    | more hc _ =>
      have := IsBare.ne_quote hc
      simp [this.1, this.2]
  have e := bareRun_complete hb []
  simp only [List.reverse_nil, List.nil_append] at e
  unfold key
  simp only [hq, Bool.false_eq_true, ↓reduceIte, e]
  cases s with
  | nil => exact absurd rfl hs
  | cons c run => simp [Except.map, (capped_iff (start := cs)).2 ⟨hf, rfl⟩]

theorem key_str {cs rest : List Char} {k : String} (hs : StrP cs k rest) (hn : NoQuote rest) :
    key cs = .ok (k, rest) := by
  have hq : (cs.head? == some '"' || cs.head? == some '\'') = true := by
    rcases strP_head hs with e | e <;> simp [e]
  unfold key
  simp only [hq, ↓reduceIte]
  exact str_complete hs hn

theorem key_complete {cs rest : List Char} {k : String} (h : KeyP cs k rest) (hn : NoQuote rest) :
    key cs = .ok (k, rest) := by
  cases h with
  | bare hb hs hf => exact key_bare hb hs hf
  | str hs => exact key_str hs hn

theorem noQuote_of_wsP {r rest : List Char} (h : WsP r rest) (hn : NoQuote rest) : NoQuote r := by
  cases h with
  | stop _ => exact hn
  | @skip d _ _ hd
    _ =>
    simp only [NoQuote, List.head?_cons, Option.mem_def, Option.some.injEq, forall_eq']
    rcases hd with rfl | rfl <;> simp

theorem keyPath_sound :
    ∀ (f : Nat) (cs : List Char) (acc : List String) {ks : List String} {rest : List Char},
      keyPath f cs acc = .ok (ks, rest) → ∃ ks', KeyPathP cs ks' rest ∧ ks = acc.reverse ++ ks'
  | 0, cs, acc, ks, rest, h => by simp [keyPath, stop] at h
  | f + 1, cs, acc, ks, rest, h => by
    simp only [keyPath] at h
    cases hk : key cs with
    | error e => simp [hk] at h
    | ok p =>
      obtain ⟨k, r⟩ := p
      simp only [hk] at h
      have hkey := key_sound hk
      have hw := skipWs_sound r
      cases hs : skipWs r with
      | nil =>
        simp only [hs, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [hs] at hw
        exact ⟨[k], .one hkey hw (by simp), by simp⟩
      | cons c r' =>
        rw [hs] at hw
        simp only [hs] at h
        by_cases hd : c = '.'
        · subst hd
          simp only [beq_self_eq_true, ↓reduceIte] at h
          obtain ⟨ks', hp, rfl⟩ := keyPath_sound f _ _ h
          exact ⟨k :: ks', .more hkey hw (skipWs_sound r') hp, by simp⟩
        · simp only [beq_iff_eq, hd, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨[k], .one hkey hw (by simpa using hd), by simp⟩

theorem keyPath_complete {cs rest : List Char} {ks : List String} (h : KeyPathP cs ks rest)
    (hn : NoQuote rest) :
    ∀ f acc, cs.length < f → keyPath f cs acc = .ok (acc.reverse ++ ks, rest) := by
  induction h with
  | @one cs r rest k hk hw hd =>
    intro f acc hf
    match f, hf with
    | f + 1,
      _ =>
      simp only [keyPath, key_complete hk (noQuote_of_wsP hw hn), skipWs_complete hw]
      cases rest with
      | nil => simp
      | cons c r' =>
        have : c ≠ '.' := by simpa using hd
        simp [this]
  | @more cs r r' r'' rest k ks hk hw hw' _
    ih =>
    intro f acc hf
    have h1 := keyP_length hk
    have h2 := wsP_length hw
    have h3 := wsP_length hw'
    simp only [List.length_cons] at h2
    match f, hf with
    | f + 1, _ =>
      have hq : NoQuote r := noQuote_of_ws hw (by decide) (by decide)
      simp only [keyPath, key_complete hk hq, skipWs_complete hw, beq_self_eq_true, ↓reduceIte,
        skipWs_complete hw']
      rw [ih hn f (k :: acc) (by omega)]
      simp

/-! ## Integers (M3) -/

theorem digitRun_complete {cs ds rest : List Char} (h : DigitsP cs ds rest) :
    ∀ acc, digitRun cs acc = (acc.reverse ++ ds, rest) := by
  induction h with
  | @stop rest hr =>
    intro acc
    cases rest with
    | nil => simp [digitRun]
    | cons c r =>
      have : isDigit c = false := by simpa [← isDigit_iff] using hr
      simp [digitRun, this]
  | @more c cs ds rest hc _ ih =>
    intro acc
    simp [digitRun, (isDigit_iff c).2 hc, ih]

theorem digits_spec : ∀ cs : List Char, ∃ ds rest, DigitsP cs ds rest
  | [] => ⟨[], [], .stop (by simp)⟩
  | c :: r => by
    by_cases hc : IsDigit c
    · obtain ⟨ds, rest, hb⟩ := digits_spec r
      exact ⟨c :: ds, rest, .more hc hb⟩
    · exact ⟨[], c :: r, .stop (by simpa using hc)⟩

theorem unsigned_sound {cs ds rest : List Char} (h : unsigned cs = some (ds, rest)) :
    UnsignedP cs ds rest := by
  cases cs with
  | nil => simp [unsigned] at h
  | cons c r =>
    by_cases h0 : c = '0'
    · subst h0
      simp only [unsigned, beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .zero
    · by_cases h1 : (49 ≤ c.toNat && c.toNat ≤ 57) = true
      · obtain ⟨ds', rest', hd⟩ := digits_spec r
        have e := digitRun_complete hd []
        simp only [List.reverse_nil, List.nil_append] at e
        simp only [unsigned, beq_iff_eq, h0, ↓reduceIte, h1, e, Option.some.injEq,
          Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        exact
          .nonzero
            (by
              rw [char_le_iff]; exact h1.1)
            (by
              rw [char_le_iff]; exact h1.2)
            hd
      · simp [unsigned, h0, h1] at h

theorem unsigned_complete {cs ds rest : List Char} (h : UnsignedP cs ds rest) :
    unsigned cs = some (ds, rest) := by
  cases h with
  | zero => simp [unsigned]
  | @nonzero d cs ds rest h1 h2 hd =>
    rw [char_le_iff] at h1 h2
    have e1 : '1'.toNat = 49 := rfl
    have e9 : '9'.toNat = 57 := rfl
    rw [e1] at h1
    rw [e9] at h2
    have h0 : d ≠ '0' := by
      intro e; subst e; exact absurd h1 (by decide)
    have e := digitRun_complete hd []
    simp only [List.reverse_nil, List.nil_append] at e
    simp [unsigned, h0, h1, h2, e]

theorem decimal_eq (ds : List Char) : decimal ds = decimalVal ds := rfl

theorem foldl_digits_ge :
    ∀ (l : List Char) (acc : Nat),
      acc * 10 ^ l.length ≤ l.foldl (fun a c => 10 * a + (c.toNat - 48)) acc
  | [], acc => by simp
  | c :: l, acc => by
    simp only [List.foldl_cons, List.length_cons]
    have := foldl_digits_ge l (10 * acc + (c.toNat - 48))
    have h2 : acc * 10 ^ (l.length + 1) = 10 * acc * 10 ^ l.length := by
      rw [Nat.pow_succ]; rw [Nat.mul_comm (10 ^ l.length) 10, ← Nat.mul_assoc, Nat.mul_comm acc 10]
    have h3 : 10 * acc * 10 ^ l.length ≤ (10 * acc + (c.toNat - 48)) * 10 ^ l.length :=
      Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    omega

theorem unsigned_short {cs ds rest : List Char} (h : UnsignedP cs ds rest)
    (hv : decimal ds ≤ maxInt) : ds.length ≤ 19 := by
  cases h with
  | zero => simp
  | @nonzero d cs ds rest h1 _ _ =>
    rw [char_le_iff] at h1
    have e1 : '1'.toNat = 49 := rfl
    rw [e1] at h1
    by_cases hl : ds.length + 1 ≤ 19
    · simpa using hl
    · exfalso
      have hge := foldl_digits_ge ds (d.toNat - 48)
      have hpow : 10 ^ 19 ≤ 10 ^ ds.length := Nat.pow_le_pow_right (by decide) (by omega)
      have hd1 : 1 ≤ d.toNat - 48 := by omega
      have : 10 ^ ds.length ≤ (d.toNat - 48) * 10 ^ ds.length := Nat.le_mul_of_pos_left _ (by omega)
      have hdec :
        decimal (d :: ds) = ds.foldl (fun a c => 10 * a + (c.toNat - 48)) (d.toNat - 48) := by
        simp [decimal]
      have hm : maxInt < 10 ^ 19 := by
        unfold maxInt; decide
      omega

/-! ## Integers + scalars -/

theorem ne_of_toNat {c d : Char} (h : c.toNat ≠ d.toNat) : c ≠ d := fun e =>
  h (congrArg Char.toNat e)

theorem unsigned_head {cs ds rest : List Char} (h : UnsignedP cs ds rest) :
    ∃ c r, cs = c :: r ∧ 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  cases h with
  | zero => exact ⟨'0', _, rfl, by decide, by decide⟩
  | @nonzero d cs ds rest h1 h2 _ =>
    rw [char_le_iff] at h1 h2
    have e1 : '1'.toNat = 49 := rfl
    have e9 : '9'.toNat = 57 := rfl
    rw [e1] at h1
    rw [e9] at h2
    exact ⟨d, cs, rfl, by omega, h2⟩

theorem intP_head {cs rest : List Char} {n : Int} (h : IntP cs n rest) :
    ∃ c r, cs = c :: r ∧ 43 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  cases h with
  | plain hu _ =>
    obtain ⟨c, r, rfl, h1, h2⟩ := unsigned_head hu
    exact ⟨c, r, rfl, by omega, h2⟩
  | plus _ _ => exact ⟨'+', _, rfl, by decide, by decide⟩
  | minus _ _ => exact ⟨'-', _, rfl, by decide, by decide⟩

theorem intText_plain {cs ds rest : List Char} (h : UnsignedP cs ds rest) :
    intText cs = some (false, ds, rest) := by
  have hu := unsigned_complete h
  obtain ⟨c, r, rfl, h1, _⟩ := unsigned_head h
  have hp : c ≠ '+' :=
    ne_of_toNat
      (by
        rw [show ('+' : Char).toNat = 43 from rfl]; omega)
  have hm : c ≠ '-' :=
    ne_of_toNat
      (by
        rw [show ('-' : Char).toNat = 45 from rfl]; omega)
  simp [intText, hp, hm, hu]

theorem intText_plus {cs ds rest : List Char} (h : UnsignedP cs ds rest) :
    intText ('+' :: cs) = some (false, ds, rest) := by simp [intText, unsigned_complete h]

theorem intText_minus {cs ds rest : List Char} (h : UnsignedP cs ds rest) :
    intText ('-' :: cs) = some (true, ds, rest) := by simp [intText, unsigned_complete h]

theorem intText_sound {cs ds rest : List Char} {neg : Bool}
    (h : intText cs = some (neg, ds, rest)) :
    (neg = false ∧ (UnsignedP cs ds rest ∨ ∃ cs', cs = '+' :: cs' ∧ UnsignedP cs' ds rest)) ∨
      (neg = true ∧ ∃ cs', cs = '-' :: cs' ∧ UnsignedP cs' ds rest) := by
  cases cs with
  | nil => simp [intText] at h
  | cons c r =>
    by_cases hp : c = '+'
    · subst hp
      cases hu : unsigned r with
      | none => simp [intText, hu] at h
      | some p =>
        obtain ⟨ds', rest'⟩ := p
        simp [intText, hu] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .inl ⟨rfl, .inr ⟨r, rfl, unsigned_sound hu⟩⟩
    · by_cases hm : c = '-'
      · subst hm
        cases hu : unsigned r with
        | none => simp [intText, hu] at h
        | some p =>
          obtain ⟨ds', rest'⟩ := p
          simp [intText, hu] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .inr ⟨rfl, r, rfl, unsigned_sound hu⟩
      · cases hu : unsigned (c :: r) with
        | none => simp [intText, hu, hp, hm] at h
        | some p =>
          obtain ⟨ds', rest'⟩ := p
          simp [intText, hu, hp, hm] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact .inl ⟨rfl, .inl (unsigned_sound hu)⟩

theorem take4_true {cs : List Char} (h : (cs.take 4 == ['t', 'r', 'u', 'e']) = true) :
    cs = 't' :: 'r' :: 'u' :: 'e' :: cs.drop 4 := by
  have e := List.take_append_drop 4 cs
  rw [beq_iff_eq.1 h] at e
  exact e.symm

theorem take5_false {cs : List Char} (h : (cs.take 5 == ['f', 'a', 'l', 's', 'e']) = true) :
    cs = 'f' :: 'a' :: 'l' :: 's' :: 'e' :: cs.drop 5 := by
  have e := List.take_append_drop 5 cs
  rw [beq_iff_eq.1 h] at e
  exact e.symm

theorem scalar_sound {cs rest : List Char} {v : Value} (h : scalar cs = .ok (v, rest)) :
    delim rest = true ∧ vdepth v = 0 ∧ ∀ ml, ValP ml cs v rest := by
  unfold scalar at h
  by_cases ht : (cs.take 4 == ['t', 'r', 'u', 'e']) = true
  · have e := take4_true ht
    simp only [ht, ↓reduceIte] at h
    by_cases hd : delim (cs.drop 4) = true
    · simp only [hd, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hd, by simp [vdepth], fun ml => ?_⟩
      obtain ⟨r, rfl⟩ : ∃ r, cs = 't' :: 'r' :: 'u' :: 'e' :: r := ⟨_, e⟩
      exact .true'
    · simp [hd, unsupported, stop] at h
  · simp only [Bool.not_eq_true] at ht
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hf : (cs.take 5 == ['f', 'a', 'l', 's', 'e']) = true
    · have e := take5_false hf
      simp only [hf, ↓reduceIte] at h
      by_cases hd : delim (cs.drop 5) = true
      · simp only [hd, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨hd, by simp [vdepth], fun ml => ?_⟩
        obtain ⟨r, rfl⟩ : ∃ r, cs = 'f' :: 'a' :: 'l' :: 's' :: 'e' :: r := ⟨_, e⟩
        exact .false'
      · simp [hd, unsupported, stop] at h
    · simp only [Bool.not_eq_true] at hf
      simp only [hf, Bool.false_eq_true, ↓reduceIte] at h
      cases hi : intText cs with
      | none => simp [hi, unsupported, stop] at h
      | some p =>
        obtain ⟨neg, ds, r⟩ := p
        simp only [hi] at h
        by_cases hd : delim r = true
        · by_cases hr : (decide (ds.length ≤ 19) && decide (decimal ds ≤ maxInt)) = true
          · simp only [hd, hr, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            refine ⟨hd, by simp [vdepth], fun ml => .int ?_⟩
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
            have hb : decimalVal ds ≤ 2 ^ 63 - 1 := hr.2
            rcases intText_sound hi with ⟨rfl, hu | ⟨cs', rfl, hu⟩⟩ | ⟨rfl, cs', rfl, hu⟩
            · exact .plain hu hb
            · exact .plus hu hb
            · exact .minus hu hb
          · simp only [Bool.not_eq_true] at hr
            simp [hd, hr, stop] at h
        · simp [hd, unsupported, stop] at h

theorem scalar_true {rest : List Char} (hd : delim rest = true) :
    scalar ('t' :: 'r' :: 'u' :: 'e' :: rest) = .ok (.bool true, rest) := by
  have h4 : (List.take 4 ('t' :: 'r' :: 'u' :: 'e' :: rest) == ['t', 'r', 'u', 'e']) = true := rfl
  have h6 : List.drop 4 ('t' :: 'r' :: 'u' :: 'e' :: rest) = rest := rfl
  simp only [scalar, h4, h6, hd, ↓reduceIte]

theorem scalar_false {rest : List Char} (hd : delim rest = true) :
    scalar ('f' :: 'a' :: 'l' :: 's' :: 'e' :: rest) = .ok (.bool false, rest) := by
  have h4 :
    (List.take 4 ('f' :: 'a' :: 'l' :: 's' :: 'e' :: rest) == ['t', 'r', 'u', 'e']) = false := rfl
  have h5 :
    (List.take 5 ('f' :: 'a' :: 'l' :: 's' :: 'e' :: rest) == ['f', 'a', 'l', 's', 'e']) = true :=
    rfl
  have h6 : List.drop 5 ('f' :: 'a' :: 'l' :: 's' :: 'e' :: rest) = rest := rfl
  simp only [scalar, h4, h5, h6, hd, Bool.false_eq_true, ↓reduceIte]

theorem scalar_int {cs rest : List Char} {n : Int} (h : IntP cs n rest) (hd : delim rest = true) :
    scalar cs = .ok (.int n, rest) := by
  obtain ⟨c, r, e, h1, h2⟩ := intP_head h
  have ht : c ≠ 't' :=
    ne_of_toNat
      (by
        rw [show ('t' : Char).toNat = 116 from rfl]; omega)
  have hf : c ≠ 'f' :=
    ne_of_toNat
      (by
        rw [show ('f' : Char).toNat = 102 from rfl]; omega)
  have h4 : (cs.take 4 == ['t', 'r', 'u', 'e']) = false := by
    subst e
    simp [ht]
  have h5 : (cs.take 5 == ['f', 'a', 'l', 's', 'e']) = false := by
    subst e
    simp [hf]
  cases h with
  | @plain cs ds rest hu hb =>
    have hs := unsigned_short hu hb
    have hb' : decide (decimal ds ≤ maxInt) = true := decide_eq_true hb
    have hs' : decide (ds.length ≤ 19) = true := decide_eq_true hs
    simp only [scalar, h4, h5, Bool.false_eq_true, ↓reduceIte, intText_plain hu, hd, hb', hs',
      Bool.and_self]
    rfl
  | @plus cs ds rest hu hb =>
    have hs := unsigned_short hu hb
    have hb' : decide (decimal ds ≤ maxInt) = true := decide_eq_true hb
    have hs' : decide (ds.length ≤ 19) = true := decide_eq_true hs
    simp only [scalar, h4, h5, Bool.false_eq_true, ↓reduceIte, intText_plus hu, hd, hb', hs',
      Bool.and_self]
    rfl
  | @minus cs ds rest hu hb =>
    have hs := unsigned_short hu hb
    have hb' : decide (decimal ds ≤ maxInt) = true := decide_eq_true hb
    have hs' : decide (ds.length ≤ 19) = true := decide_eq_true hs
    simp only [scalar, h4, h5, Bool.false_eq_true, ↓reduceIte, intText_minus hu, hd, hb', hs',
      Bool.and_self]
    rfl

end FvdepAudit.Scan.Toml.Proof

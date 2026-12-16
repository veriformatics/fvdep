import FvdepAudit.Scan.Yaml.Proof.Flow
import FvdepAudit.Scan.Yaml.Proof.Lines

/-! Y3 + Y4's values: the shipped block scalar, one-line value + value readers (`block`, `inline`,
`value`) against `BlockP`, `InlineP` + `ValP`; the first characters + line counts of the block
relations that the collection proofs (`Sound`, `Complete`) read. -/

namespace FvdepAudit.Scan.Yaml.Proof

open FvdepCore.Scan.Yaml hiding u16 hexValue hexNumber indent chomp Chomp digit sign hexd exponent
  infs nans coreInt coreFloat jsInt jsFloat digits12 blankC date timestamp literals
open FvdepAudit.Scan.Yaml.Spec

/-! ## Block scalars -/

/-- The reader's chomping indicator as the spec's. -/
def chompSpec : FvdepCore.Scan.Yaml.Chomp → Chomp
  | .clip => .clip
  | .strip => .strip
  | .keep => .keep

theorem chomp_eq (ch : FvdepCore.Scan.Yaml.Chomp) (xs : List (List Char)) (brk : Bool) :
    FvdepCore.Scan.Yaml.chomp ch xs brk = chomp (chompSpec ch) xs brk := by cases ch <;> rfl

theorem mem_head {α : Type} {y x : α} {l : List α} (h : y ∈ (x :: l).head?) : y = x := by
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at h
  exact h.symm

theorem leadBlanks_app :
    ∀ {b d : List Line} (acc : List Line),
      (∀ x ∈ b, blank x = true) →
        (∀ y ∈ d.head?, blank y = false) → leadBlanks (b ++ d) acc = (b.reverse ++ acc, d)
  | [], [], _, _, _ => by simp [leadBlanks]
  | [], y :: d, acc, _, hd => by
    have hy : isBlank y = false := hd y (by simp)
    simp [leadBlanks, hy]
  | x :: b, d, acc, hb, hd => by
    have hx : isBlank x = true := hb x (by simp)
    simp only [List.cons_append, leadBlanks, hx, ↓reduceIte]
    rw [leadBlanks_app (x :: acc) (fun y hy => hb y (by simp [hy])) hd]
    simp

theorem leadBlanks_spec :
    ∀ {ls acc bs d : List Line},
      leadBlanks ls acc = (bs, d) →
        ∃ b,
          ls = b ++ d ∧
            bs = b.reverse ++ acc ∧ (∀ x ∈ b, blank x = true) ∧ ∀ y ∈ d.head?, blank y = false
  | [], acc, bs, d, h => by
    simp only [leadBlanks, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, by simp, by simp, by simp⟩
  | l :: ls, acc, bs, d, h => by
    cases hl : isBlank l
    · simp only [leadBlanks, hl, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact
        ⟨[], by simp, by simp, by simp, fun y hy => by
          rw [mem_head hy]; exact hl⟩
    · simp only [leadBlanks, hl, ↓reduceIte] at h
      obtain ⟨b, rfl, rfl, hb, hd⟩ := leadBlanks_spec h
      exact ⟨l :: b, by simp, by simp, List.forall_mem_cons.mpr ⟨hl, hb⟩, hd⟩

theorem bodyGo_app {m : Nat} :
    ∀ {body rest : List Line} (acc : List Line),
      (∀ x ∈ body, blank x = true ∨ m ≤ indent x) →
        (∀ y ∈ rest.head?, blank y = false ∧ indent y < m) →
        bodyGo m (body ++ rest) acc = (body.reverse ++ acc, rest)
  | [], [], _, _, _ => by simp [bodyGo]
  | [], y :: rest, acc, _, hr => by
    obtain ⟨h1, h2⟩ := hr y (by simp)
    have hq : (isBlank y || decide (m ≤ FvdepCore.Scan.Yaml.indent y)) = false := by
      simp [isBlank_blank, h1, indent_eq, h2]
    simp [bodyGo, hq]
  | x :: body, rest, acc, hb, hr => by
    have hq : (isBlank x || decide (m ≤ FvdepCore.Scan.Yaml.indent x)) = true := by
      rcases hb x (by simp) with h | h <;> simp [isBlank_blank, h, indent_eq]
    simp only [List.cons_append, bodyGo, hq, ↓reduceIte]
    rw [bodyGo_app (x :: acc) (fun y hy => hb y (by simp [hy])) hr]
    simp

theorem bodyGo_spec {m : Nat} :
    ∀ {ls acc bd rest : List Line},
      bodyGo m ls acc = (bd, rest) →
        ∃ body,
          ls = body ++ rest ∧
            bd = body.reverse ++ acc ∧
            (∀ x ∈ body, blank x = true ∨ m ≤ indent x) ∧
            ∀ y ∈ rest.head?, blank y = false ∧ indent y < m
  | [], acc, bd, rest, h => by
    simp only [bodyGo, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, by simp, by simp, by simp⟩
  | l :: ls, acc, bd, rest, h => by
    by_cases hq : (isBlank l || decide (m ≤ FvdepCore.Scan.Yaml.indent l)) = true
    · simp only [bodyGo, hq, ↓reduceIte] at h
      obtain ⟨body, rfl, rfl, hb, hr⟩ := bodyGo_spec h
      refine ⟨l :: body, by simp, by simp, List.forall_mem_cons.mpr ⟨?_, hb⟩, hr⟩
      simpa [isBlank_blank, indent_eq] using hq
    · simp only [Bool.not_eq_true] at hq
      simp only [bodyGo, hq, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨[], by simp, by simp, by simp, fun y hy => ?_⟩
      rw [mem_head hy]
      simpa [isBlank_blank, indent_eq] using hq

theorem block_sound {e : Nat} {ch : FvdepCore.Scan.Yaml.Chomp} {hl : Line} {ls rest : List Line}
    {v : Node} (h : block e ch hl ls = .ok (v, rest)) :
    ∃ s, v = .scalar .block (String.ofList s) ∧ BlockP e (chompSpec ch) ls s rest := by
  cases hlb : leadBlanks ls [] with
  | mk bs d =>
    obtain ⟨b, rfl, rfl, hb, hd⟩ := leadBlanks_spec hlb
    cases d with
    | nil =>
      rw [List.append_nil] at hlb h
      simp [block, hlb] at h
    | cons c r =>
      have hc : blank c = false := hd c (by simp)
      cases hbg : bodyGo (FvdepCore.Scan.Yaml.indent c) r [] with
      | mk bd rest' =>
        obtain ⟨body, rfl, rfl, hbody, hrest⟩ := bodyGo_spec hbg
        simp only [block, hlb, hbg, List.append_nil, List.reverse_reverse, List.head?_reverse,
          chomp_eq] at h
        split at h
        · simp at h
        · rename_i hme
          split at h
          · simp at h
          · rename_i hany
            split at h
            · rename_i hfit
              simp only [Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              refine ⟨_, rfl, ?_⟩
              have hb' :
                ∀ x ∈ b, blank x = true ∧ x.chars.length ≤ FvdepCore.Scan.Yaml.indent c := by
                intro x hx
                refine ⟨hb x hx, ?_⟩
                have h2 :=
                  List.any_eq_false.mp (Bool.eq_false_iff.mpr hany) x (List.mem_reverse.mpr hx)
                simpa using h2
              exact .mk hb' (indent_eq c).symm (by omega) hc hbody hrest hfit
            · simp at h

theorem block_complete {e m : Nat} {ch : FvdepCore.Scan.Yaml.Chomp} {b body rest : List Line}
    {c : Line} (hb : ∀ x ∈ b, blank x = true ∧ x.chars.length ≤ m) (hi : indent c = m) (he : e < m)
    (hc : blank c = false) (hbody : ∀ x ∈ body, blank x = true ∨ m ≤ indent x)
    (hrest : ∀ r ∈ rest.head?, blank r = false ∧ indent r < m)
    (hfits :
      Fits
        (chomp (chompSpec ch) ((b ++ c :: body).map fun x => x.chars.drop m)
          (body.getLast?.getD c).brk))
    (hl : Line) :
    block e ch hl (b ++ c :: (body ++ rest)) =
      .ok
        (.scalar .block
            (String.ofList
              (chomp (chompSpec ch) ((b ++ c :: body).map fun x => x.chars.drop m)
                (body.getLast?.getD c).brk)),
          rest) := by
  have hic : FvdepCore.Scan.Yaml.indent c = m := by rw [indent_eq, hi]
  have hlb :=
    leadBlanks_app (d := c :: (body ++ rest)) [] (fun x hx => (hb x hx).1)
      (fun y hy => by
        rw [mem_head hy]; exact hc)
  have hbg := bodyGo_app (m := m) (body := body) (rest := rest) [] hbody hrest
  simp only [block, hlb, hic, hbg, List.append_nil, List.reverse_reverse, List.head?_reverse,
    chomp_eq]
  split
  · omega
  · split
    · rename_i hy
      obtain ⟨x, hx, hlt⟩ := List.any_eq_true.mp hy
      have := (hb x (List.mem_reverse.mp hx)).2
      simp only [decide_eq_true_eq] at hlt
      omega
    · split
      · rfl
      · rename_i hno
        exact absurd hfits hno

theorem blockP_complete {e : Nat} {ch : FvdepCore.Scan.Yaml.Chomp} {ls rest : List Line}
    {s : List Char} (h : BlockP e (chompSpec ch) ls s rest) (hl : Line) :
    block e ch hl ls = .ok (.scalar .block (String.ofList s), rest) := by
  cases h with
  | mk hb hi he hc hbody hrest hfits => exact block_complete hb hi he hc hbody hrest hfits hl

/-! ## One-line values -/

theorem inline_sound {dep : Nat} {vt : List Char} {v : Node} (hd : dep ≤ 65)
    (h : inline dep vt = .ok v) : InlineP vt v ∧ vdepth v + dep ≤ 65 ∧ KeysOK v := by
  cases vt with
  | nil => simp [FvdepCore.Scan.Yaml.inline, stop] at h
  | cons c t =>
    by_cases hb : (c == '[' || c == '{') = true
    · cases hf : flow (3 * (c :: t).length + 3) dep (c :: t) with
      | error x =>
        simp only [List.length_cons] at hf
        simp [FvdepCore.Scan.Yaml.inline, hb, hf] at h
      | ok p =>
        obtain ⟨w, r⟩ := p
        cases r with
        | cons x r' =>
          simp only [List.length_cons] at hf
          simp [FvdepCore.Scan.Yaml.inline, hb, hf, stop] at h
        | nil =>
          simp only [FvdepCore.Scan.Yaml.inline, hb, ↓reduceIte, hf, List.isEmpty_nil,
            Except.ok.injEq] at h
          subst h
          have hc : (c :: t).head? = some '[' ∨ (c :: t).head? = some '{' := by simpa using hb
          obtain ⟨hF, hvd, hk⟩ := flow_sound hc hf
          exact ⟨.flow hF, hvd, hk⟩
    · simp only [Bool.not_eq_true] at hb
      by_cases hq : (c == '\'' || c == '"') = true
      · cases hqt : quoted (c :: t) with
        | error x => simp [FvdepCore.Scan.Yaml.inline, hb, hq, hqt] at h
        | ok p =>
          obtain ⟨s, r⟩ := p
          cases r with
          | cons x r' => simp [FvdepCore.Scan.Yaml.inline, hb, hq, hqt, stop] at h
          | nil =>
            simp only [FvdepCore.Scan.Yaml.inline, hb, Bool.false_eq_true, ↓reduceIte, hq, hqt,
              List.isEmpty_nil, Except.ok.injEq] at h
            subst h
            obtain ⟨span, he, hQ⟩ := quoted_sound hqt
            rw [List.append_nil] at he
            rw [he]
            exact ⟨.quoted hQ, by simpa [vdepth] using hd, by simp only [KeysOK]⟩
      · simp only [Bool.not_eq_true] at hq
        cases hp : plain false (c :: t) [] with
        | error x => simp [FvdepCore.Scan.Yaml.inline, hb, hq, hp] at h
        | ok
          u =>
          simp only [FvdepCore.Scan.Yaml.inline, hb, Bool.false_eq_true, ↓reduceIte, hq, hp,
            Except.ok.injEq] at h
          subst h
          exact ⟨.plain (plain_iff.mp hp), by simpa [vdepth] using hd, by simp only [KeysOK]⟩

theorem inline_complete {dep : Nat} {vt : List Char} {v : Node} (h : InlineP vt v)
    (hv : vdepth v + dep ≤ 65) (hk : KeysOK v) : inline dep vt = .ok v := by
  cases h with
  | flow
    hF =>
    obtain ⟨c, t, rfl, hc⟩ : ∃ c t, vt = c :: t ∧ (c == '[' || c == '{') = true := by
      cases hF <;> exact ⟨_, _, rfl, by decide⟩
    have hfc := flow_complete (fuel := 3 * (c :: t).length + 3) (dep := dep) hF hv hk (by omega)
    simp only [FvdepCore.Scan.Yaml.inline, hc, ↓reduceIte, hfc, List.isEmpty_nil]
  | quoted hQ =>
    obtain ⟨q, t, rfl, hq⟩ := qspan_head (quotedP_iff.1 hQ).1
    have hqt := quoted_complete (rest := []) hQ (by simp)
    rw [List.append_nil] at hqt
    have hb : (q == '[' || q == '{') = false := by rcases hq with rfl | rfl <;> decide
    simp only [FvdepCore.Scan.Yaml.inline, hb, Bool.false_eq_true, ↓reduceIte, isQuote hq, hqt,
      List.isEmpty_nil]
  | plain hp =>
    obtain ⟨c, t, rfl, hi⟩ := hp.1
    simp only [FvdepCore.Scan.Yaml.inline, notBracket hi, Bool.false_eq_true, ↓reduceIte,
      notQuote hi, plain_iff.mpr hp]

/-! ## Values -/

theorem chompOf_cases {h : List Char} {ch : Chomp} (hc : chompOf h = some ch) :
    (h = [] ∧ ch = .clip) ∨ (h = ['-'] ∧ ch = .strip) ∨ (h = ['+'] ∧ ch = .keep) := by
  unfold chompOf at hc
  split at hc <;> simp_all

theorem value_sound {dep e : Nat} {l : Line} {vt : List Char} {ls r : List Line} {v : Node}
    (hd : dep ≤ 65) (h : value dep e l vt ls = .ok (v, r)) :
    ValP e vt ls v r ∧ vdepth v + dep ≤ 65 ∧ KeysOK v := by
  by_cases h1 : (vt == ['|']) = true
  · simp only [value, h1, ↓reduceIte] at h
    obtain ⟨s, rfl, hB⟩ := block_sound h
    obtain rfl : vt = ['|'] := by simpa using h1
    exact ⟨.block rfl hB, by simpa [vdepth] using hd, by simp only [KeysOK]⟩
  · simp only [Bool.not_eq_true] at h1
    by_cases h2 : (vt == ['|', '-']) = true
    · simp only [value, h1, Bool.false_eq_true, ↓reduceIte, h2] at h
      obtain ⟨s, rfl, hB⟩ := block_sound h
      obtain rfl : vt = ['|', '-'] := by simpa using h2
      exact ⟨.block rfl hB, by simpa [vdepth] using hd, by simp only [KeysOK]⟩
    · simp only [Bool.not_eq_true] at h2
      by_cases h3 : (vt == ['|', '+']) = true
      · simp only [value, h1, h2, Bool.false_eq_true, ↓reduceIte, h3] at h
        obtain ⟨s, rfl, hB⟩ := block_sound h
        obtain rfl : vt = ['|', '+'] := by simpa using h3
        exact ⟨.block rfl hB, by simpa [vdepth] using hd, by simp only [KeysOK]⟩
      · simp only [Bool.not_eq_true] at h3
        cases hi : inline dep vt with
        | error x =>
          obtain ⟨rem, cause⟩ := x
          simp [value, h1, h2, h3, hi, onLine] at h
        | ok
          w =>
          simp only [value, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, hi, onLine, Except.ok.injEq,
            Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hI, hvd, hk⟩ := inline_sound hd hi
          exact ⟨.inline hI, hvd, hk⟩

/-- A one-line value's, an implicit key's or a compact mapping's first character. -/
def HeadOK (c : Char) : Prop := c = '[' ∨ c = '{' ∨ c = '\'' ∨ c = '"' ∨ ¬Indicator c

theorem headOK_ne {c : Char} (h : HeadOK c) : c ≠ '-' ∧ c ≠ '?' ∧ c ≠ '|' := by
  rcases h with rfl | rfl | rfl | rfl | hi
  · decide
  · decide
  · decide
  · decide
  · refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; exact hi (by simp [Indicator]))

theorem inlineP_head {vt : List Char} {v : Node} (h : InlineP vt v) :
    ∃ c t, vt = c :: t ∧ HeadOK c := by
  cases h with
  | flow hF => cases hF <;> exact ⟨_, _, rfl, by simp [HeadOK]⟩
  | quoted hQ =>
    obtain ⟨q, t, rfl, hq⟩ := qspan_head (quotedP_iff.1 hQ).1
    exact ⟨q, t, rfl, by rcases hq with rfl | rfl <;> simp [HeadOK]⟩
  | plain hp =>
    obtain ⟨c, t, rfl, hi⟩ := hp.1
    exact ⟨c, t, rfl, .inr (.inr (.inr (.inr hi)))⟩

theorem value_complete {dep e : Nat} {vt : List Char} {ls r : List Line} {v : Node}
    (h : ValP e vt ls v r) (hv : vdepth v + dep ≤ 65) (hk : KeysOK v) (l : Line) :
    value dep e l vt ls = .ok (v, r) := by
  cases h with
  | block hc hB =>
    rcases chompOf_cases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [value, beq_self_eq_true, ↓reduceIte]
      exact blockP_complete (ch := .clip) hB l
    · have h1 : (['|', '-'] == ['|']) = false := by decide
      simp only [value, h1, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
      exact blockP_complete (ch := .strip) hB l
    · have h1 : (['|', '+'] == ['|']) = false := by decide
      have h2 : (['|', '+'] == ['|', '-']) = false := by decide
      simp only [value, h1, h2, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
      exact blockP_complete (ch := .keep) hB l
  | inline hI =>
    obtain ⟨c, t, rfl, hc⟩ := inlineP_head hI
    have hb := (headOK_ne hc).2.2
    have h1 : ((c :: t) == ['|']) = false := by simp [hb]
    have h2 : ((c :: t) == ['|', '-']) = false := by simp [hb]
    have h3 : ((c :: t) == ['|', '+']) = false := by simp [hb]
    simp only [value, h1, h2, h3, Bool.false_eq_true, ↓reduceIte, inline_complete hI hv hk, onLine]

theorem valP_head {e : Nat} {vt : List Char} {ls r : List Line} {v : Node} (h : ValP e vt ls v r) :
    ∃ c t, vt = c :: t ∧ c ≠ '-' := by
  cases h with
  | block _ _ => exact ⟨'|', _, rfl, by decide⟩
  | inline hI =>
    obtain ⟨c, t, rfl, hc⟩ := inlineP_head hI
    exact ⟨c, t, rfl, (headOK_ne hc).1⟩

theorem valP_startsEntry {e : Nat} {vt : List Char} {ls r : List Line} {v : Node}
    (h : ValP e vt ls v r) : startsEntry vt = false := by
  cases h with
  | block _ _ => exact startsEntry_bar _
  | inline hI => exact startsEntry_inline hI

theorem valP_length {e : Nat} {vt : List Char} {ls r : List Line} {v : Node}
    (h : ValP e vt ls v r) : r.length ≤ ls.length := by
  cases h with
  | block _ hB =>
    cases hB
    simp only [List.length_append, List.length_cons]
    omega
  | inline _ => exact Nat.le_refl _

/-! ## Block collections: first characters + line counts -/

theorem implicitKey_headOK {text after : List Char} {k : String} (h : ImplicitKeyP text k after) :
    ∃ c t, text = c :: t ∧ HeadOK c := by
  obtain ⟨c, t, rfl, hc⟩ := implicitKey_head h
  exact ⟨c, t, rfl, by rcases hc with rfl | rfl | hi <;> simp_all [HeadOK]⟩

theorem keyedP_key {c : Nat} {text : List Char} {ls r : List Line} {kv : String × Node}
    (h : KeyedP c text ls kv r) : ∃ k after, ImplicitKeyP text k after := by
  cases h with
  | child hK _ => exact ⟨_, _, hK⟩
  | value hK _ _ => exact ⟨_, _, hK⟩

theorem compactP_text {c : Nat} {t : List Char} {ls r : List Line} {kvs : List (String × Node)}
    (h : CompactP c t ls kvs r) : startsEntry t = true ∧ ∃ x t', t = x :: t' ∧ HeadOK x := by
  cases h with
  | mk hK _ =>
    obtain ⟨k, after, hI⟩ := keyedP_key hK
    exact ⟨startsEntry_key hI, implicitKey_headOK hI⟩

theorem afterP_head {n : Nat} {vt : List Char} {ls r : List Line} {v : Node}
    (h : AfterP n vt ls v r) : ∃ c t, vt = c :: t ∧ c ≠ '-' := by
  cases h with
  | compact hC =>
    obtain ⟨-, c, t, rfl, hc⟩ := compactP_text hC
    exact ⟨c, t, rfl, (headOK_ne hc).1⟩
  | value hV => exact valP_head hV

theorem afterP_startsEntry {n : Nat} {vt : List Char} {ls r : List Line} {v : Node}
    (h : AfterP n vt ls v r) :
    (∃ kvs, v = .map kvs ∧ startsEntry vt = true ∧ CompactP (n + 2) vt ls kvs r) ∨
      (startsEntry vt = false ∧ ValP n vt ls v r) := by
  cases h with
  | compact hC => exact .inl ⟨_, rfl, (compactP_text hC).1, hC⟩
  | value hV => exact .inr ⟨valP_startsEntry hV, hV⟩

theorem entryP_head {n : Nat} {ls r : List Line} {kv : String × Node} (h : EntryP n ls kv r) :
    ∃ l ls' c t, skipB ls = l :: ls' ∧ Struct l n (c :: t) ∧ c ≠ '-' := by
  cases h with
  | implicit hsb hst hK =>
    obtain ⟨k, after, hI⟩ := keyedP_key hK
    obtain ⟨c, t, rfl, hc⟩ := implicitKey_headOK hI
    exact ⟨_, _, c, t, hsb, hst, (headOK_ne hc).1⟩
  | explicit hsb hst _ _ _ _ _ _ => exact ⟨_, _, '?', _, hsb, hst, by decide⟩

theorem mapP_head {n : Nat} {ls r : List Line} {kvs : List (String × Node)} (h : MapP n ls kvs r) :
    ∃ l ls' c t, skipB ls = l :: ls' ∧ Struct l n (c :: t) ∧ c ≠ '-' := by
  cases h with
  | mk hE _ => exact entryP_head hE

theorem itemP_line {m : Nat} {ls r : List Line} {v : Node} (h : ItemP m ls v r) :
    ∃ l ls' t, skipB ls = l :: ls' ∧ Struct l m ('-' :: ' ' :: t) := by
  cases h with
  | compact hsb hst _ _ => exact ⟨_, _, _, hsb, hst⟩
  | value hsb hst _ _ => exact ⟨_, _, _, hsb, hst⟩

theorem seqP_line {m : Nat} {ls r : List Line} {vs : List Node} (h : SeqP m ls vs r) :
    ∃ l ls' t, skipB ls = l :: ls' ∧ Struct l m ('-' :: ' ' :: t) := by
  cases h with
  | mk hI _ => exact itemP_line hI

theorem seqTail_seq {m : Nat} {ls ls' rest : List Line} {vs : List Node} {l : Line}
    (hsb : skipB ls = l :: ls') (hi : indent l = m) (h : SeqTailP m ls vs rest) :
    SeqP m ls vs rest := by
  cases h with
  | stop he => exact absurd ((ends_cons hsb).mp he) (by omega)
  | more hI hT => exact .mk hI hT

theorem mapTail_map {n : Nat} {ls ls' rest : List Line} {kvs : List (String × Node)} {l : Line}
    (hsb : skipB ls = l :: ls') (hi : indent l = n) (h : MapTailP n ls kvs rest) :
    MapP n ls kvs rest := by
  cases h with
  | stop he => exact absurd ((ends_cons hsb).mp he) (by omega)
  | more hE hT => exact .mk hE hT

theorem seqP_tail {m : Nat} {ls rest : List Line} {vs : List Node} (h : SeqP m ls vs rest) :
    SeqTailP m ls vs rest := by
  cases h with
  | mk hI hT => exact .more hI hT

theorem mapP_tail {n : Nat} {ls rest : List Line} {kvs : List (String × Node)}
    (h : MapP n ls kvs rest) : MapTailP n ls kvs rest := by
  cases h with
  | mk hE hT => exact .more hE hT

theorem take2_eq {l : List Char} {a b : Char} (h : l.take 2 = [a, b]) : l = a :: b :: l.drop 2 := by
  rcases l with _ | ⟨x, _ | ⟨y, t⟩⟩
  · simp at h
  · simp at h
  · simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl

mutual
theorem mapP_length :
    ∀ {n : Nat} {ls rest : List Line} {kvs : List (String × Node)},
      MapP n ls kvs rest → rest.length < ls.length
  | _, _, _, _, .mk hE hT => Nat.lt_of_le_of_lt (mapTailP_length hT) (entryP_length hE)
theorem mapTailP_length :
    ∀ {n : Nat} {ls rest : List Line} {kvs : List (String × Node)},
      MapTailP n ls kvs rest → rest.length ≤ ls.length
  | _, _, _, _, .stop _ => Nat.le_refl _
  | _, _, _, _, .more hE hT =>
    Nat.le_of_lt (Nat.lt_of_le_of_lt (mapTailP_length hT) (entryP_length hE))
theorem entryP_length :
    ∀ {n : Nat} {ls rest : List Line} {kv : String × Node},
      EntryP n ls kv rest → rest.length < ls.length
  | _, _, _, _, .implicit hsb _ hK => by
    have h1 := (skipB_cons hsb).2
    have h2 := keyedP_length hK
    omega
  | _, _, _, _, .explicit hsb _ _ _ hsb2 _ _ hA => by
    have h1 := (skipB_cons hsb).2
    have h2 := (skipB_cons hsb2).2
    have h3 := afterP_length hA
    omega
theorem keyedP_length :
    ∀ {c : Nat} {text : List Char} {ls rest : List Line} {kv : String × Node},
      KeyedP c text ls kv rest → rest.length ≤ ls.length
  | _, _, _, _, _, .child _ hC => Nat.le_of_lt (childP_length hC)
  | _, _, _, _, _, .value _ _ hV => valP_length hV
theorem childP_length :
    ∀ {c : Nat} {ls rest : List Line} {v : Node}, ChildP c ls v rest → rest.length < ls.length
  | _, _, _, _, .seq _ _ hS => seqP_length hS
  | _, _, _, _, .map _ _ hM => mapP_length hM
theorem seqP_length :
    ∀ {m : Nat} {ls rest : List Line} {vs : List Node}, SeqP m ls vs rest → rest.length < ls.length
  | _, _, _, _, .mk hI hT => Nat.lt_of_le_of_lt (seqTailP_length hT) (itemP_length hI)
theorem seqTailP_length :
    ∀ {m : Nat} {ls rest : List Line} {vs : List Node},
      SeqTailP m ls vs rest → rest.length ≤ ls.length
  | _, _, _, _, .stop _ => Nat.le_refl _
  | _, _, _, _, .more hI hT =>
    Nat.le_of_lt (Nat.lt_of_le_of_lt (seqTailP_length hT) (itemP_length hI))
theorem itemP_length :
    ∀ {m : Nat} {ls rest : List Line} {v : Node}, ItemP m ls v rest → rest.length < ls.length
  | _, _, _, _, .compact hsb _ _ hC => by
    have h1 := (skipB_cons hsb).2
    have h2 := compactP_length hC
    omega
  | _, _, _, _, .value hsb _ _ hV => by
    have h1 := (skipB_cons hsb).2
    have h2 := valP_length hV
    omega
theorem compactP_length :
    ∀ {c : Nat} {t : List Char} {ls rest : List Line} {kvs : List (String × Node)},
      CompactP c t ls kvs rest → rest.length ≤ ls.length
  | _, _, _, _, _, .mk hK hT => Nat.le_trans (mapTailP_length hT) (keyedP_length hK)
theorem afterP_length :
    ∀ {n : Nat} {vt : List Char} {ls rest : List Line} {v : Node},
      AfterP n vt ls v rest → rest.length ≤ ls.length
  | _, _, _, _, _, .compact hC => compactP_length hC
  | _, _, _, _, _, .value hV => valP_length hV
end

end FvdepAudit.Scan.Yaml.Proof

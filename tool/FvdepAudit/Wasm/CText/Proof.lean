import FvdepAudit.Wasm.CText.Spec
import Std.Data.HashSet.Lemmas

/-! The reader of the emitted C against its spec (contract `docs/contracts/U21-wasm.md` S1, S2 c, S2
e). -/

namespace FvdepAudit.Wasm.CText.Proof

open FvdepAudit.CLib.Spec (utf8S StartS)
open FvdepAudit.Wasm.CText.Spec FvdepCore.Wasm.CText

/-! ## Bytes -/

theorem word_iff (b : UInt8) : word b = true ↔ WordS b := by
  simp only [word, WordS, StartS, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    UInt8.le_iff_toNat_le, ← UInt8.toNat_inj]
  simp only [UInt8.reduceToNat]
  omega

theorem head_iff (b : UInt8) : headByte b = true ↔ HeadByteS b := by
  have e : utf8S " *" = [32, 42] := by decide
  simp only [headByte, HeadByteS, e, Bool.or_eq_true, word_iff, beq_iff_eq, List.mem_cons,
    List.not_mem_nil, or_false, or_assoc]

theorem param_iff (b : UInt8) : paramByte b = true ↔ ParamByteS b := by
  have e : utf8S "," = [44] := by decide
  simp only [paramByte, ParamByteS, e, Bool.or_eq_true, head_iff, beq_iff_eq, List.mem_cons,
    List.not_mem_nil, or_false]

theorem code_iff (b : UInt8) : codeByte b = true ↔ CodeByteS b := by
  have e : utf8S "\n!&()+.:;<=[]|" = [10, 33, 38, 40, 41, 43, 46, 58, 59, 60, 61, 91, 93, 124] := by
    decide
  simp only [codeByte, CodeByteS, e, Bool.or_eq_true, param_iff, beq_iff_eq, List.mem_cons,
    List.not_mem_nil, or_false, or_assoc]

theorem printable {b : UInt8} (h : ¬b < 32) : 32 ≤ b.toNat := by
  rw [UInt8.lt_iff_toNat_lt] at h
  simpa using Nat.le_of_not_lt h

/-! ## Blocks + literals -/

/-- What `block` reads with `d` more blocks open. -/
def OpenS : Nat → Bytes → Prop
  | 0, u => CodeS u
  | d + 1, u => ∃ s t, u = s ++ 125 :: t ∧ CodeS s ∧ OpenS d t

/-- The same from inside a string literal. -/
def QuotedS (d : Nat) (u : Bytes) : Prop := ∃ s t, u = s ++ 34 :: t ∧ LiteralS s ∧ OpenS d t

theorem open_byte {b : UInt8} {d : Nat} {u : Bytes} (hb : CodeByteS b) (hu : OpenS d u) :
    OpenS d (b :: u) := by
  cases d with
  | zero => exact .byte hb hu
  | succ d =>
    obtain ⟨s, t, rfl, h1, h2⟩ := hu
    exact ⟨b :: s, t, rfl, .byte hb h1, h2⟩

theorem open_literal {d : Nat} {s u : Bytes} (hs : LiteralS s) (hu : OpenS d u) :
    OpenS d (34 :: s ++ 34 :: u) := by
  cases d with
  | zero => exact .literal hs hu
  | succ d =>
    obtain ⟨a, t, rfl, h1, h2⟩ := hu
    exact ⟨34 :: s ++ 34 :: a, t, by simp, .literal hs h1, h2⟩

theorem open_block {d : Nat} {s u : Bytes} (hs : CodeS s) (hu : OpenS d u) :
    OpenS d (123 :: s ++ 125 :: u) := by
  cases d with
  | zero => exact .block hs hu
  | succ d =>
    obtain ⟨a, t, rfl, h1, h2⟩ := hu
    exact ⟨123 :: s ++ 125 :: a, t, by simp, .block hs h1, h2⟩

theorem block_exact (l : Bytes) :
    ∀ (d : Nat) (q : Bool) (seen v rest : Bytes),
      block d q l seen = some (v, rest) →
        ∃ u,
          v = seen.reverse ++ u ∧ l = u ++ 125 :: rest ∧ if q then QuotedS d u else OpenS d u := by
  intro d q seen
  fun_induction block d q l seen with
  | case1 => simp
  | case2 => simp
  | case3 d b t seen hb ih =>
    intro v rest h
    obtain ⟨u, rfl, rfl, s, t', rfl, h1, h2⟩ := ih v rest h
    exact
      ⟨92 :: b :: (s ++ 34 :: t'), by simp, by simp, 92 :: b :: s, t', by simp,
        .escape (printable hb) h1, h2⟩
  | case4 => simp
  | case5 d b t seen hn hb ih =>
    intro v rest h
    obtain ⟨u, rfl, rfl, hu⟩ := ih v rest h
    simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or] at hb
    refine ⟨b :: u, by simp, by simp, ?_⟩
    by_cases e : b = 34
    · subst e
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hu
      exact ⟨[], u, rfl, .nil, hu⟩
    · have : (b != 34) = true := by simpa using e
      simp only [this, ↓reduceIte] at hu
      obtain ⟨s, t', rfl, h1, h2⟩ := hu
      exact ⟨b :: s, t', by simp, .byte (printable hb.1) e hb.2 h1, h2⟩
  | case6 d b t seen hb ih =>
    intro v rest h
    simp only [beq_iff_eq] at hb
    subst hb
    obtain ⟨u, rfl, rfl, s, t', rfl, h1, h2⟩ := ih v rest h
    exact ⟨34 :: s ++ 34 :: t', by simp, by simp, open_literal h1 h2⟩
  | case7 d b t seen h1 hb ih =>
    intro v rest h
    simp only [beq_iff_eq] at hb
    subst hb
    obtain ⟨u, rfl, rfl, s, t', rfl, h2, h3⟩ := ih v rest h
    exact ⟨123 :: s ++ 125 :: t', by simp, by simp, open_block h2 h3⟩
  | case8 b t seen h1 h2 hb =>
    intro v rest h
    simp only [beq_iff_eq] at hb
    subst hb
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, by simp, .nil⟩
  | case9 b t seen h1 h2 hb d ih =>
    intro v rest h
    simp only [beq_iff_eq] at hb
    subst hb
    obtain ⟨u, rfl, rfl, hu⟩ := ih v rest h
    exact ⟨125 :: u, by simp, by simp, [], u, rfl, .nil, hu⟩
  | case10 d b t seen h1 h2 h3 hb ih =>
    intro v rest h
    obtain ⟨u, rfl, rfl, hu⟩ := ih v rest h
    exact ⟨b :: u, by simp, by simp, open_byte ((code_iff b).mp hb) hu⟩
  | case11 => simp

/-! ## Items -/

theorem split_while (p : UInt8 → Bool) (l : Bytes) : l = l.takeWhile p ++ l.dropWhile p :=
  List.takeWhile_append_dropWhile.symm

theorem of_takeWhile {p : UInt8 → Bool} {l : Bytes} : ∀ b ∈ l.takeWhile p, p b = true := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.takeWhile_cons]
    split
    · simp_all
    · simp

theorem ident_of {l : Bytes} (h : l.takeWhile word ≠ []) : IdentS (l.takeWhile word) :=
  ⟨h, fun b hb => (word_iff b).mp (of_takeWhile b hb)⟩

theorem name_exact {marks : List String} {head name : Bytes}
    (h : nameOf (leadsOf marks) head = some name) :
    ∃ lead, head = lead ++ name ∧ LeadS marks lead ∧ IdentS name := by
  unfold nameOf at h
  simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, Option.some.injEq] at h
  obtain ⟨⟨hn, hl⟩, rfl⟩ := h
  refine ⟨(head.reverse.dropWhile word).reverse, ?_, ?_, hn, fun b hb => ?_⟩
  · have := congrArg List.reverse (split_while word head.reverse)
    rwa [List.reverse_reverse, List.reverse_append] at this
  · rw [leadsOf, Std.HashSet.contains_ofList, List.contains_iff_mem] at hl
    simp only [List.mem_flatMap, List.mem_map] at hl
    obtain ⟨m, hm, t, ht, e⟩ := hl
    exact ⟨m, hm, t, ht, e.symm⟩
  · exact (word_iff b).mp (of_takeWhile b (by simpa using hb))

theorem value_exact {l v rest : Bytes} (h : value l = some (v, rest)) :
    l = v ++ 59 :: rest ∧ DataS v := by
  unfold value at h
  split at h
  next t =>
    split at h
    next s r hb =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨u, rfl, rfl, hu⟩ := block_exact t 0 false [] s _ hb
      exact ⟨by simp, .block hu⟩
    · simp at h
  · simp only at h
    have key :
      ∀ (t w r : Bytes) (b : UInt8),
        t.takeWhile word = b :: w →
          t.dropWhile word = 59 :: r → t = (b :: w) ++ 59 :: r ∧ IdentS (b :: w) := by
      intro t w r b e1 e2
      have hs := split_while word t
      have hi := ident_of (l := t) (by simp [e1])
      rw [e1] at hi
      rw [e1, e2] at hs
      exact ⟨hs, hi⟩
    by_cases hp : placeOf.isPrefixOf l = true
    · obtain ⟨t, rfl⟩ := List.isPrefixOf_iff_prefix.mp hp
      simp only [hp, ↓reduceIte, List.drop_left] at h
      split at h
      next b w r e1 e2 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨rfl, hi⟩ := key _ _ _ _ e1 e2
        exact ⟨by simp, .place hi⟩
      · simp at h
    · simp only [hp, Bool.false_eq_true, ↓reduceIte, List.length_nil, List.drop_zero,
        List.nil_append] at h
      split at h
      next b w r e1 e2 =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨e, hi⟩ := key _ _ _ _ e1 e2
        exact ⟨e, .word hi⟩
      · simp at h

theorem packed_list (l : Bytes) : (packed l).data.toList = l := rfl

theorem bodied_exact {name before t rest : Bytes} {i : Item}
    (h : bodied name before t = some (i, rest)) :
    ∃ s, CodeS s ∧ t = s ++ 125 :: rest ∧ i = ⟨.function, name, packed (before ++ s ++ [125])⟩ := by
  unfold bodied at h
  simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
  obtain ⟨v, r, hb, rfl, rfl⟩ := h
  obtain ⟨u, e, h, hu⟩ := block_exact t 0 false [] v r hb
  simp only [List.reverse_nil, List.nil_append] at e
  subst e
  exact ⟨v, hu, h, rfl⟩

theorem item_exact {l rest : Bytes} {i : Item} (h : item l = some (i, rest)) :
    l = i.text.data.toList ++ rest ∧ ItemS i := by
  have hl := split_while headByte l
  unfold item at h
  simp only at h
  generalize l.takeWhile headByte = head at *
  split at h
  next r e =>
    split at h
    next name hn =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨lead, rfl, h1, h2⟩ := name_exact hn
      exact
        ⟨by
          rw [hl, e]; simp [packed_list], .variable h1 h2 rfl⟩
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨name, hn, rfl, rfl⟩ := h
      obtain ⟨lead, rfl, h1, h2⟩ := name_exact hn
      exact
        ⟨by
          rw [hl, e]; simp [packed_list], .imported h1 h2 rfl⟩
  next t e =>
    have ht := split_while paramByte t
    have hp : ∀ b ∈ t.takeWhile paramByte, ParamByteS b := fun b hb =>
      (param_iff b).mp (of_takeWhile b hb)
    generalize t.takeWhile paramByte = params at *
    split at h
    next r e2 =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨name, hn, rfl, rfl⟩ := h
      obtain ⟨lead, rfl, h1, h2⟩ := name_exact hn
      exact
        ⟨by
          rw [hl, e, ht, e2]; simp [packed_list], .prototype h1 h2 hp (by simp [packed_list])⟩
    next r e2 =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨name, hn, h⟩ := h
      obtain ⟨lead, rfl, h1, h2⟩ := name_exact hn
      obtain ⟨s, hs, rfl, rfl⟩ := bodied_exact h
      exact
        ⟨by
          rw [hl, e, ht, e2]; simp [packed_list],
          .function (gap := []) h1 h2 hp (by simp) hs (by simp [packed_list])⟩
    next r e2 =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨name, hn, h⟩ := h
      obtain ⟨lead, rfl, h1, h2⟩ := name_exact hn
      obtain ⟨s, hs, rfl, rfl⟩ := bodied_exact h
      exact
        ⟨by
          rw [hl, e, ht, e2]; simp [packed_list],
          .function (gap := [32]) h1 h2 hp (by simp) hs (by simp [packed_list])⟩
    · simp at h
  next t
    e =>
    simp only [Option.ite_none_right_eq_some, beq_iff_eq, Option.bind_eq_some_iff,
      Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨hs, name, hn, v, r, hv, rfl, rfl⟩ := h
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hs
    rw [List.dropLast_concat] at hn
    obtain ⟨lead, rfl, h1, h2⟩ := name_exact hn
    obtain ⟨rfl, h3⟩ := value_exact hv
    have e3 : utf8S " = " = [32, 61, 32] := by decide
    exact
      ⟨by
        rw [hl, e]; simp [packed_list], .data h1 h2 h3 (by simp [packed_list, e3])⟩
  · simp at h

theorem items_exact :
    ∀ (n : Nat) (l : Bytes) (seen is : List Item),
      items n l seen = .ok is → ∃ mine, is = seen.reverse ++ mine ∧ ItemsS mine l := by
  intro n
  induction n with
  | zero =>
    intro l seen is h
    unfold items at h
    split at h
    next e =>
      simp only [Except.ok.injEq] at h
      refine ⟨[], by simp [← h], .nil fun b hb => ?_⟩
      have hs := split_while (· == 10) l
      rw [e, List.append_nil] at hs
      rw [hs] at hb
      simpa using of_takeWhile b hb
    · simp at h
    next e _ => simp at e
  | succ n ih =>
    intro l seen is h
    have hs := split_while (· == 10) l
    have hg : ∀ b ∈ l.takeWhile (· == 10), b = 10 := fun b hb => by simpa using of_takeWhile b hb
    unfold items at h
    split at h
    next e =>
      simp only [Except.ok.injEq] at h
      refine ⟨[], by simp [← h], .nil fun b hb => ?_⟩
      rw [e, List.append_nil] at hs
      rw [hs] at hb
      exact hg b hb
    next _ _ e _ => simp at e
    next _ m e _ =>
      have e : n = m := by simpa using e
      subst e
      split at h
      · simp at h
      next i r hi =>
        obtain ⟨mine, rfl, hm⟩ := ih r (i :: seen) is h
        obtain ⟨hl, hw⟩ := item_exact hi
        refine ⟨i :: mine, by simp, ?_⟩
        rw [hs, hl, ← List.append_assoc]
        exact .cons hg hw hm

/-! ## A file -/

theorem comment_line {l : Bytes} (h : comment l = true) : CommentS l := by
  simp only [comment, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  exact
    ⟨List.isPrefixOf_iff_prefix.mp h.1, fun b hb =>
      ⟨by simpa [UInt8.le_iff_toNat_le] using (h.2 b hb).1, (h.2 b hb).2⟩⟩

theorem opener_eq : opener = openS := rfl

theorem closer_eq : closer = closeS := rfl

theorem read_exact (file : ByteArray) (is : List Item)
    (h : FvdepCore.Wasm.CText.read file = .ok is) : FileS file is := by
  unfold FvdepCore.Wasm.CText.read at h
  split at h
  · simp at h
  next inner hb =>
    obtain ⟨mine, rfl, hm⟩ := items_exact _ _ _ _ h
    unfold body at hb
    simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at hb
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, rfl⟩ := hb
    exact ⟨_, _, _, _, comment_line h1, comment_line h2, comment_line h3, hm, h4⟩

/-! ## Names in a text -/

theorem occurs_words {n w : Bytes} (hw : ∀ b ∈ w, WordS b) : OccursS n w ↔ n = w ∧ w ≠ [] := by
  constructor
  · rintro ⟨⟨h0, -⟩, a, c, rfl, ha, hc⟩
    have ea : a = [] := by
      rcases List.eq_nil_or_concat a with rfl | ⟨a', x, rfl⟩
      · rfl
      · exact absurd (hw x (by simp)) (ha x (by simp))
    have ec : c = [] := by
      cases c with
      | nil => rfl
      | cons x c => exact absurd (hw x (by simp)) (hc x (by simp))
    subst ea ec
    simp_all
  · rintro ⟨rfl, h0⟩
    exact ⟨⟨h0, hw⟩, [], [], by simp, by simp, by simp⟩

theorem occurs_split {n w t : Bytes} {b : UInt8} (hw : ∀ x ∈ w, WordS x) (hb : ¬WordS b) :
    OccursS n (w ++ b :: t) ↔ (n = w ∧ w ≠ []) ∨ OccursS n t := by
  constructor
  · rintro ⟨⟨h0, hn⟩, a, c, e, ha, hc⟩
    rw [List.append_assoc] at e
    rcases List.append_eq_append_iff.mp e with ⟨a', rfl, e'⟩ | ⟨c', rfl, e'⟩
    · cases a' with
      | nil =>
        simp only [List.nil_append] at e'
        cases n with
        | nil => exact absurd rfl h0
        | cons x n =>
          simp only [List.cons_append, List.cons.injEq] at e'
          exact absurd (e'.1 ▸ hn x (by simp)) hb
      | cons x a' =>
        simp only [List.cons_append, List.cons.injEq] at e'
        refine .inr ⟨⟨h0, hn⟩, a', c, by simpa using e'.2, fun y hy => ha y ?_, hc⟩
        cases a' with
        | nil => simp at hy
        | cons z a' => simpa [List.getLast?_append, List.getLast?_cons_cons] using hy
    · have ea : a = [] := by
        rcases List.eq_nil_or_concat a with rfl | ⟨a', x, rfl⟩
        · rfl
        · exact absurd (hw x (by simp)) (ha x (by simp))
      subst ea
      rcases List.append_eq_append_iff.mp e' with ⟨c2, rfl, e2⟩ | ⟨n2, rfl, e2⟩
      · cases c2 with
        | nil => simp_all
        | cons x c2 =>
          have hx := hw x (by simp)
          simp only [List.cons_append] at e2
          exact absurd hx (hc x (by simp [e2]))
      · cases n2 with
        | nil => simp_all
        | cons x n2 =>
          simp only [List.cons_append, List.cons.injEq] at e2
          exact absurd (e2.1 ▸ hn x (by simp)) hb
  · rintro (⟨rfl, h0⟩ | ⟨⟨h0, hn⟩, a, c, rfl, ha, hc⟩)
    · exact ⟨⟨h0, hw⟩, [], b :: t, by simp, by simp, by simpa using hb⟩
    · refine ⟨⟨h0, hn⟩, w ++ b :: a, c, by simp, fun y hy => ?_, hc⟩
      rcases List.eq_nil_or_concat a with rfl | ⟨a', x, rfl⟩
      · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_def,
          Option.some.injEq] at hy
        exact hy ▸ hb
      · refine ha y ?_
        rw [List.concat_eq_append] at hy ⊢
        rw [← List.cons_append, ← List.append_assoc, List.getLast?_concat] at hy
        rw [List.getLast?_concat]
        exact hy

theorem runsFrom_iff (n : Bytes) :
    ∀ (l run : Bytes) (seen : List Bytes),
      (∀ b ∈ run, word b = true) →
        (n ∈ runsFrom l run seen ↔ n ∈ seen ∨ OccursS n (run.reverse ++ l)) := by
  intro l
  induction l with
  | nil =>
    intro run seen hr
    have hw : ∀ b ∈ run.reverse, WordS b := fun b hb => (word_iff b).mp (hr b (by simpa using hb))
    rw [List.append_nil, occurs_words hw]
    unfold runsFrom
    cases run with
    | nil => simp
    | cons a run => simp [or_comm]
  | cons b t ih =>
    intro run seen hr
    unfold runsFrom
    split
    next hb =>
      rw [ih (b :: run) seen (by simpa [hb] using hr)]
      simp
    next
      hb =>
      have hw : ∀ x ∈ run.reverse, WordS x := fun x hx => (word_iff x).mp (hr x (by simpa using hx))
      rw [ih [] _ (by simp), occurs_split hw (fun h => hb ((word_iff b).mpr h))]
      cases run with
      | nil => simp
      | cons a run => simp [or_assoc, or_left_comm]

theorem runs_iff (n l : Bytes) : n ∈ runs l ↔ OccursS n l := by
  simpa [runs] using runsFrom_iff n l [] [] (by simp)

/-! ## A module's initializer -/

theorem sets_ident : ∀ ls : List Bytes, ∀ c ∈ setsOf ls, IdentS c.1 := by
  intro ls
  induction ls with
  | nil => simp [setsOf]
  | cons l t ih =>
    intro c hc
    unfold setsOf at hc
    simp only at hc
    split at hc
    next h =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ident_of h.1
      · exact ih c hc
    · exact ih c hc

theorem ident_start {form l : Bytes} (hf : form ≠ []) (h : form <+: l.takeWhile word) :
    form <+: l.takeWhile word ∧ IdentS (l.takeWhile word) := by
  refine ⟨h, ident_of fun e => hf ?_⟩
  rw [e] at h
  simpa using h

theorem init_exact {text : Bytes} {i : Init} (h : readInit text = some i) :
    InitS text i.constants := by
  unfold readInit at h
  simp only [Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at h
  obtain ⟨⟨h1, h2⟩, e⟩ := h
  have wn : ∃ l : Bytes, i.name = l.takeWhile word := ⟨_, by rw [← e]⟩
  have wi : ∀ m ∈ i.imports, ∃ l : Bytes, m = l.takeWhile word := by
    intro m hm
    rw [← e] at hm
    simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq] at hm
    obtain ⟨l, -, -, rfl⟩ := hm
    exact ⟨_, rfl⟩
  have wc : ∀ c ∈ i.constants, IdentS c.1 := by
    rw [← e]
    exact sets_ident _
  rw [e] at h1 h2
  clear e
  simp only [Init.formed, Bool.and_eq_true, List.contains_iff_mem, List.any_eq_true, beq_iff_eq,
    List.all_eq_true, List.isPrefixOf_iff_prefix] at h2
  obtain ⟨hr, ⟨form, guard⟩, hf, ⟨hg, hn⟩, hi⟩ := h2
  simp only at hg hn hi
  have h0 : form ≠ [] := by
    simp only [initForms, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hf
    rcases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  refine ⟨form, guard, i.name, i.runtime, i.imports, hf, hr, fun m hm => ?_, wc, ?_⟩
  · have key : form <+: m ∧ ∃ l : Bytes, m = l.takeWhile word := by
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨hn, wn⟩
      · exact ⟨hi m hm, wi m hm⟩
    obtain ⟨hp, l, rfl⟩ := key
    exact ident_start h0 hp
  · rw [← hg]
    exact h1.symm

/-! ## The ledger's statement -/

theorem text_claim :
    (∀ (file : ByteArray) (is : List Item),
        FvdepCore.Wasm.CText.read file = .ok is → FileS file is) ∧
      (∀ n l : Bytes, n ∈ runs l ↔ OccursS n l) ∧
      ∀ (text : Bytes) (i : Init), readInit text = some i → InitS text i.constants :=
  ⟨read_exact, runs_iff, fun _ _ h => init_exact h⟩

end FvdepAudit.Wasm.CText.Proof

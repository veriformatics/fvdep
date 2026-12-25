import FvdepAudit.Judge.Kernel.Spec
import FvdepAudit.Judge.Kernel.Table
import FvdepCore.Judge.Profile

/-! Proofs: K2's status table (contract `docs/contracts/U7-judge.md` K2) — `tableStatus` reports
accept, reject, decline, infrastructure + timeout exactly in the spec's cases (crash = the rest) —
+ V2's bridge (U2's challenge profile from `verification`). -/

namespace FvdepAudit.Judge.Proof

open FvdepCore.Evidence FvdepCore.Phase FvdepCore.Sandbox FvdepCore.Judge
  FvdepAudit.Judge.Kernel.Spec FvdepAudit.Judge.Kernel.Table

theorem bytesAre_iff (s : String) (b : ByteArray) :
    bytesAre s b = true ↔ b.data.toList = utf8 s := by simp only [bytesAre, utf8, beq_iff_eq]

theorem utf8_empty : utf8 "" = [] := by simp [utf8]

theorem bytesStart_iff (p : String) (b : ByteArray) :
    bytesStart p b = true ↔ utf8 p <+: b.data.toList := by
  simp only [bytesStart, utf8, List.isPrefixOf_iff_prefix]

theorem utf8_append (a b : String) : utf8 (a ++ b) = utf8 a ++ utf8 b := by simp [utf8]

/-- A list split as head ++ a nonempty middle ++ tail, the middle's members all `P`. -/
theorem mid_iff {α : Type} (p q xs : List α) (P : α → Prop) :
    (p <+: xs ∧
        q <:+ xs ∧
        p.length + q.length < xs.length ∧
        ∀ d ∈ (xs.drop p.length).take (xs.length - p.length - q.length), P d) ↔
      ∃ ds, ds ≠ [] ∧ (∀ d ∈ ds, P d) ∧ xs = p ++ ds ++ q := by
  constructor
  · rintro ⟨⟨t, rfl⟩, hq, hl, hd⟩
    simp only [List.length_append] at hl
    have hq' : q = t.drop (t.length - q.length) := by
      have h1 := List.suffix_iff_eq_drop.1 hq
      rw [List.length_append] at h1
      have : p.length + t.length - q.length = p.length + (t.length - q.length) := by omega
      rw [this, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left] at h1
      exact h1
    refine ⟨t.take (t.length - q.length), ?_, ?_, ?_⟩
    · intro h
      have := congrArg List.length h
      simp only [List.length_take, List.length_nil] at this
      omega
    · intro d hd'
      apply hd
      have e : (p ++ t).length - p.length - q.length = t.length - q.length := by
        simp only [List.length_append]
        omega
      rw [e, List.drop_left]
      exact hd'
    · rw [List.append_assoc]
      congr 1
      conv =>
        lhs; rw [← List.take_append_drop (t.length - q.length) t]
      rw [← hq']
  · rintro ⟨ds, hne, hd, rfl⟩
    have hpos : 0 < ds.length := by
      cases ds with
      | nil => exact absurd rfl hne
      | cons _ _ => simp
    refine ⟨⟨ds ++ q, by simp⟩, ⟨p ++ ds, by simp⟩, ?_, ?_⟩
    · simp only [List.length_append]
      omega
    · intro d hd'
      apply hd
      have e : (p ++ ds ++ q).length - p.length - q.length = ds.length := by
        simp only [List.length_append]
        omega
      rw [e, List.append_assoc, List.drop_left, List.take_left] at hd'
      exact hd'

theorem isConAccept_iff (b : ByteArray) :
    isConAccept b = true ↔
      ∃ ds : List UInt8,
        ds ≠ [] ∧
          (∀ d ∈ ds, 48 ≤ d ∧ d ≤ 57) ∧
          b.data.toList = utf8 conAcceptHead ++ ds ++ utf8 conAcceptTail := by
  have hd : ∀ d : UInt8, isDigitByte d = true ↔ 48 ≤ d ∧ d ≤ 57 := fun d => by simp [isDigitByte]
  rw [← mid_iff]
  simp only [isConAccept, Bool.and_eq_true, List.isPrefixOf_iff_prefix, List.isSuffixOf_iff_suffix,
    decide_eq_true_eq, List.all_eq_true, hd, utf8, and_assoc]

/-! ## con-leche's statistics -/

theorem afterLf_some :
    ∀ {xs rest : List UInt8}, afterLf xs = some rest → ∃ l, 10 ∉ l ∧ xs = l ++ 10 :: rest
  | [], _, h => nomatch h
  | b :: xs, rest, h => by
    unfold afterLf at h
    split at h
    · next hb =>
        cases h
        exact ⟨[], by simp, by simpa using hb⟩
    · next hb =>
        obtain ⟨l, hl, rfl⟩ := afterLf_some h
        refine ⟨b :: l, ?_, rfl⟩
        simp only [List.mem_cons, not_or]
        exact ⟨fun e => hb (by simp [← e]), hl⟩

theorem afterLf_line :
    ∀ {l : List UInt8} (rest : List UInt8), 10 ∉ l → afterLf (l ++ 10 :: rest) = some rest
  | [], _, _ => by simp [afterLf]
  | b :: l, rest, h => by
    simp only [List.mem_cons, not_or] at h
    have hb : (b == 10) = false := by simpa using fun e : b = 10 => h.1 e.symm
    simp only [List.cons_append, afterLf, hb, Bool.false_eq_true, ↓reduceIte]
    exact afterLf_line rest h.2

/-- A text without an LF that begins a stream lies within the stream's first line. -/
theorem prefix_line :
    ∀ {p l : List UInt8} {rest : List UInt8}, 10 ∉ p → p <+: l ++ 10 :: rest → p <+: l
  | [], _, _, _, _ => List.nil_prefix
  | a :: p, [], _, hp, h => by
    simp only [List.nil_append, List.cons_prefix_cons] at h
    exact absurd (by simp [h.1]) hp
  | a :: p, b :: l, rest, hp, h => by
    simp only [List.cons_append, List.cons_prefix_cons] at h ⊢
    simp only [List.mem_cons, not_or] at hp
    exact ⟨h.1, prefix_line hp.2 h.2⟩

theorem conStats_line : 10 ∉ utf8 conStats := by decide +kernel

/-- `isReceipt` = the stream begins with `conHead`, one or more digits, `conHoist`. -/
theorem isReceipt_iff (xs : List UInt8) :
    isReceipt xs = true ↔
      ∃ ds rest : List UInt8,
        ds ≠ [] ∧
          (∀ d ∈ ds, isDigitByte d = true) ∧ xs = utf8 conHead ++ ds ++ utf8 conHoist ++ rest := by
  have hsp : ∃ t, utf8 conHoist = 32 :: t := ⟨(utf8 conHoist).drop 1, by decide +kernel⟩
  obtain ⟨t, ht⟩ := hsp
  unfold isReceipt
  simp only [Bool.and_eq_true, List.isPrefixOf_iff_prefix, Bool.not_eq_true',
    List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨⟨⟨r, rfl⟩, hne⟩, ⟨rest, hr⟩⟩
    simp only [List.drop_left] at hne hr
    refine ⟨r.takeWhile isDigitByte, rest, hne, List.all_eq_true.mp List.all_takeWhile, ?_⟩
    rw [List.append_assoc, List.append_assoc]
    show _ = _ ++ (_ ++ (conHoist.toUTF8.data.toList ++ rest))
    rw [hr, List.takeWhile_append_dropWhile]
    rfl
  · rintro ⟨ds, rest, hne, hds, rfl⟩
    have hd :
      (utf8 conHead ++ ds ++ utf8 conHoist ++ rest).drop conHead.toUTF8.data.toList.length =
        ds ++ (utf8 conHoist ++ rest) := by
      rw [List.append_assoc, List.append_assoc]
      exact List.drop_left
    have h32 : isDigitByte 32 = false := by decide
    rw [hd, List.takeWhile_append_of_pos hds, List.dropWhile_append_of_pos hds, ht]
    simp only [List.cons_append, List.takeWhile_cons, List.dropWhile_cons, h32, Bool.false_eq_true,
      ↓reduceIte, List.append_nil]
    refine ⟨⟨?_, hne⟩, ?_⟩
    · rw [List.append_assoc, List.append_assoc]
      exact List.prefix_append _ _
    · exact
        ⟨rest, by
          rw [show conHoist.toUTF8.data.toList = 32 :: t from ht]; rfl⟩

theorem digit_iff (d : UInt8) : isDigitByte d = true ↔ 48 ≤ d ∧ d ≤ 57 := by simp [isDigitByte]

/-- One line's note, read off the stream it begins. -/
theorem receipt_line {l rest : List UInt8} (hl : 10 ∉ l) :
    isReceipt (l ++ 10 :: rest) = true ↔ ReceiptLine l := by
  rw [isReceipt_iff]
  constructor
  · rintro ⟨ds, r, hne, hds, he⟩
    have hp : utf8 conHead ++ ds ++ utf8 conHoist <+: l ++ 10 :: rest := ⟨r, he.symm⟩
    have hn : 10 ∉ utf8 conHead ++ ds ++ utf8 conHoist := by
      simp only [List.mem_append, not_or]
      refine ⟨⟨by decide +kernel, fun h => ?_⟩, by decide +kernel⟩
      exact absurd (hds 10 h) (by decide)
    obtain ⟨names, hq⟩ := prefix_line hn hp
    exact ⟨ds, names, hne, fun d hd => (digit_iff d).mp (hds d hd), hq.symm⟩
  · rintro ⟨ds, names, hne, hds, rfl⟩
    exact
      ⟨ds, names ++ 10 :: rest, hne, fun d hd => (digit_iff d).mpr (hds d hd), by
        simp only [List.append_assoc]⟩

/-- A stream that begins with neither note. -/
theorem skipNotes_self {xs : List UInt8} (h : ¬utf8 conStats <+: xs) (hr : isReceipt xs = false) :
    skipNotes xs = xs := by
  rw [skipNotes]
  have hf : conStats.toUTF8.data.toList.isPrefixOf xs = false := by
    rw [← Bool.not_eq_true, List.isPrefixOf_iff_prefix]
    exact h
  simp only [hf, hr, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

theorem skipNotes_line {l : List UInt8} (rest : List UInt8)
    (hp : utf8 conStats <+: l ∨ ReceiptLine l) (hl : 10 ∉ l) :
    skipNotes (l ++ 10 :: rest) = skipNotes rest := by
  have ht :
    (conStats.toUTF8.data.toList.isPrefixOf (l ++ 10 :: rest) || isReceipt (l ++ 10 :: rest)) =
      true := by
    rw [Bool.or_eq_true]
    rcases hp with hp | hp
    · left
      rw [List.isPrefixOf_iff_prefix]
      exact hp.trans (List.prefix_append _ _)
    · exact .inr ((receipt_line hl).mpr hp)
  rw [skipNotes]
  simp only [ht, ↓reduceIte]
  split
  · next r hr =>
      rw [afterLf_line rest hl] at hr
      cases hr
      rfl
  · next hr =>
      rw [afterLf_line rest hl] at hr
      cases hr

theorem skipNotes_lines (rest : List UInt8) :
    ∀ ls : List (List UInt8),
      (∀ l ∈ ls, (utf8 conStats <+: l ∨ ReceiptLine l) ∧ 10 ∉ l) →
        skipNotes ((ls.map fun l => l ++ [10]).flatten ++ rest) = skipNotes rest
  | [], _ => rfl
  | l :: ls, h => by
    have hl := h l (by simp)
    have ih := skipNotes_lines rest ls fun x hx => h x (by simp [hx])
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.cons_append,
      List.nil_append]
    rw [skipNotes_line _ hl.1 hl.2, ih]

/-- A stream = its notes' lines, then what `skipNotes` leaves. -/
theorem skipNotes_split (xs : List UInt8) :
    ∃ notes, NoteLines notes ∧ xs = notes ++ skipNotes xs := by
  fun_induction skipNotes xs with
  | case1 xs hp rest hr _ ih =>
    obtain ⟨_, ⟨ls, hls, rfl⟩, he⟩ := ih
    obtain ⟨l, hl, rfl⟩ := afterLf_some hr
    rw [Bool.or_eq_true, List.isPrefixOf_iff_prefix, receipt_line hl] at hp
    refine ⟨_, ⟨l :: ls, ?_, rfl⟩, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨hp.imp_left (prefix_line conStats_line), hl⟩
      · exact hls x hx
    · simp only [List.map_cons, List.flatten_cons, List.append_assoc, List.cons_append,
        List.nil_append]
      rw [← he]
  | case2 xs _ _ => exact ⟨[], ⟨[], by simp, rfl⟩, rfl⟩
  | case3 xs _ => exact ⟨[], ⟨[], by simp, rfl⟩, rfl⟩

theorem skipNotes_empty (xs : List UInt8) : (skipNotes xs).isEmpty = true ↔ NoteLines xs := by
  rw [List.isEmpty_iff]
  constructor
  · intro h
    obtain ⟨notes, hs, he⟩ := skipNotes_split xs
    rw [h, List.append_nil] at he
    exact he ▸ hs
  · rintro ⟨ls, hls, rfl⟩
    have h := skipNotes_lines [] ls hls
    rw [List.append_nil] at h
    rw [h]
    exact skipNotes_self (by decide +kernel) (by decide +kernel)

/-- `p` begins what `skipNotes` leaves, for a `p` neither begun by `conStats` nor beginning it whose
text after `conHead` begins with no digit. -/
theorem skipNotes_prefix (p : String) (xs : List UInt8) (h1 : ¬utf8 conStats <+: utf8 p)
    (h2 : ¬utf8 p <+: utf8 conStats)
    (h3 : ∃ c t, utf8 p = utf8 conHead ++ c :: t ∧ isDigitByte c = false) :
    p.toUTF8.data.toList.isPrefixOf (skipNotes xs) = true ↔ AfterNotes p xs := by
  rw [List.isPrefixOf_iff_prefix]
  constructor
  · intro h
    obtain ⟨notes, hs, he⟩ := skipNotes_split xs
    exact ⟨notes, _, hs, h, he⟩
  · rintro ⟨_, rest, ⟨ls, hls, rfl⟩, hp, rfl⟩
    have hn : ¬utf8 conStats <+: rest := fun hc =>
      (List.prefix_or_prefix_of_prefix hc hp).elim h1 h2
    have hr : isReceipt rest = false := by
      rw [← Bool.not_eq_true, isReceipt_iff]
      rintro ⟨ds, r, hne, hds, he⟩
      obtain ⟨c, t, hc, hd⟩ := h3
      obtain ⟨u, rfl⟩ := hp
      rw [hc] at he
      simp only [List.append_assoc] at he
      have he := List.append_cancel_left he
      cases ds with
      | nil => exact hne rfl
      | cons d ds =>
        simp only [List.cons_append, List.cons.injEq] at he
        rw [he.1, hds d (by simp)] at hd
        cases hd
    rw [skipNotes_lines rest ls hls, skipNotes_self hn hr]
    exact hp

theorem conReject_notes (xs : List UInt8) :
    conReject.toUTF8.data.toList.isPrefixOf (skipNotes xs) = true ↔ AfterNotes conReject xs :=
  skipNotes_prefix conReject xs (by decide +kernel) (by decide +kernel)
    ⟨105, (utf8 conReject).drop 12, by decide +kernel, by decide⟩

theorem conDecline_notes (xs : List UInt8) :
    conDecline.toUTF8.data.toList.isPrefixOf (skipNotes xs) = true ↔ AfterNotes conDecline xs :=
  skipNotes_prefix conDecline xs (by decide +kernel) (by decide +kernel)
    ⟨110, (utf8 conDecline).drop 12, by decide +kernel, by decide⟩

theorem conDeclined_notes (xs : List UInt8) :
    conDeclined.toUTF8.data.toList.isPrefixOf (skipNotes xs) = true ↔ AfterNotes conDeclined xs :=
  skipNotes_prefix conDeclined xs (by decide +kernel) (by decide +kernel)
    ⟨100, (utf8 conDeclined).drop 12, by decide +kernel, by decide⟩

/-! ## The table -/

theorem acceptsB_iff (k : Kernel) (c : Nat) (out err : ByteArray) :
    acceptsB k c out err = true ↔ Accepts k c out err := by
  rcases k with _ | _ | _ <;> rcases c with _ | c <;>
    simp only [acceptsB, Accepts, bytesAre_iff, utf8_empty, isConAccept_iff, skipNotes_empty,
      Bool.and_eq_true, Bool.false_eq_true]

theorem rejectsB_iff (k : Kernel) (c : Nat) (out err : ByteArray) :
    rejectsB k c out err = true ↔ Rejects k c out err := by
  rcases k with _ | _ | _ <;> rcases c with _ | _ | c <;>
    simp only [rejectsB, Rejects, bytesStart_iff, utf8_append, conReject_notes, Bool.or_eq_true,
      Bool.false_eq_true]

theorem declinesB_iff (k : Kernel) (c : Nat) (err : ByteArray) :
    declinesB k c err = true ↔ Declines k c err := by
  rcases k with _ | _ | _ <;> rcases c with _ | _ | _ | c <;>
    simp only [declinesB, Declines, conDecline_notes, conDeclined_notes, Bool.or_eq_true,
      Bool.false_eq_true]

theorem accepts_code {k : Kernel} {c : Nat} {out err : ByteArray} (h : Accepts k c out err) :
    c = 0 := by rcases k with _ | _ | _ <;> rcases c with _ | c <;> simp_all [Accepts]

theorem rejects_code {k : Kernel} {c : Nat} {out err : ByteArray} (h : Rejects k c out err) :
    c = 1 := by rcases k with _ | _ | _ <;> rcases c with _ | _ | c <;> simp_all [Rejects]

theorem declines_code {k : Kernel} {c : Nat} {err : ByteArray} (h : Declines k c err) : c = 2 := by
  rcases k with _ | _ | _ <;> rcases c with _ | _ | _ | c <;> simp_all [Declines]

theorem table_accept (k : Kernel) (c : Nat) (out err : ByteArray) (whole : Bool) :
    kernelTable k c out err whole = .accept ↔ whole = true ∧ Accepts k c out err := by
  rw [← acceptsB_iff]
  unfold kernelTable
  by_cases ha : acceptsB k c out err = true <;> by_cases hr : rejectsB k c out err = true <;>
    by_cases hd : declinesB k c err = true <;>
    cases whole <;>
    simp [ha, hr, hd]

theorem table_reject (k : Kernel) (c : Nat) (out err : ByteArray) (whole : Bool) :
    kernelTable k c out err whole = .reject ↔ Rejects k c out err := by
  have hx : Rejects k c out err → acceptsB k c out err = false := fun h => by
    have := rejects_code h
    subst this
    rcases k with _ | _ | _ <;> rfl
  have hdc :
    ∀ (b : Bool) (d : String), (if b = true then KernelStatus.decline d else .crash) ≠ .reject :=
    fun b _ => by cases b <;> simp
  rw [← rejectsB_iff]
  unfold kernelTable
  by_cases hr : rejectsB k c out err = true
  · have ha := hx ((rejectsB_iff k c out err).1 hr)
    cases whole <;> simp [ha, hr]
  · by_cases ha : acceptsB k c out err = true <;> cases whole <;> simp [ha, hr, hdc]

theorem table_decline (k : Kernel) (c : Nat) (out err : ByteArray) (whole : Bool) :
    (∃ d, kernelTable k c out err whole = .decline d) ↔ Declines k c err := by
  have hx : Declines k c err → acceptsB k c out err = false ∧ rejectsB k c out err = false :=
    fun h => by
    have := declines_code h
    subst this
    rcases k with _ | _ | _ <;> exact ⟨rfl, rfl⟩
  rw [← declinesB_iff]
  unfold kernelTable
  by_cases hd : declinesB k c err = true
  · obtain ⟨ha, hr⟩ := hx ((declinesB_iff k c err).1 hd)
    cases whole <;> simp [ha, hr, hd]
  · by_cases ha : acceptsB k c out err = true <;> by_cases hr : rejectsB k c out err = true <;>
      cases whole <;>
      simp [ha, hr, hd]

theorem table_ne_timeout (k : Kernel) (c : Nat) (out err : ByteArray) (whole : Bool) (s : Nat) :
    kernelTable k c out err whole ≠ .timeout s := by
  unfold kernelTable
  split
  · exact fun h => nomatch h
  · split
    · exact fun h => nomatch h
    · split
      · exact fun h => nomatch h
      · exact fun h => nomatch h

theorem shape_status (s : KernelStatus) :
    ((KResult.status s).shape = .accept ↔ s = .accept) ∧
      ((KResult.status s).shape = .reject ↔ s = .reject) ∧
      ((KResult.status s).shape = .decline ↔ ∃ d, s = .decline d) ∧
      (∀ t, (KResult.status s).shape = .timeout t ↔ s = .timeout t) ∧
      ∀ c, (KResult.status s).shape ≠ .infra c := by
  cases s <;> simp [KResult.shape]

/-! ## K2 -/

/-- The previous K2 infrastructure predicate (any code), for `tableStatus_cases`. -/
def IsInfraAny (r : KernelRun) : Prop :=
  (∃ d, r.outcome = .setupFailed d) ∨
    r.outcome = .protocol ∨
    ∃ n,
      r.outcome = .exited n ∧
        (r.frame = .invalid ∨
          r.frame = .overflow ∨
          ∃ ch f full,
            r.frame = .ok ch f full ∧
              (ch.helperExit ≠ n ∨ f ≠ 0 ∨ full = true ∨ ∃ w, ch = .notStarted w))

theorem helperCode_eq (c : Child) : helperCode c = c.helperExit := by cases c <;> rfl

/-- K2's five categories (the infrastructure conjunct without its code). -/
theorem tableStatus_cases (k : Kernel) (r : KernelRun) :
    ((tableStatus k r).shape = .accept ↔
        ∃ c, Exited r c ∧ r.whole = true ∧ Accepts k c r.stdout r.stderr) ∧
      ((tableStatus k r).shape = .reject ↔ ∃ c, Exited r c ∧ Rejects k c r.stdout r.stderr) ∧
      ((tableStatus k r).shape = .decline ↔ ∃ c, Exited r c ∧ Declines k c r.stderr) ∧
      ((∃ code, (tableStatus k r).shape = .infra code) ↔ IsInfraAny r) ∧
      ∀ s, (tableStatus k r).shape = .timeout s ↔ r.outcome = .timedOut ∧ s = r.deadline := by
  rcases r with ⟨outcome, frame, out, err, whole, dl⟩
  cases outcome with
  | setupFailed d => simp [tableStatus, KResult.shape, Exited, IsInfraAny]
  | protocol => simp [tableStatus, KResult.shape, Exited, IsInfraAny]
  | timedOut =>
    simp [tableStatus, KResult.shape, Exited, IsInfraAny]
    exact fun _ => eq_comm
  | exited n =>
    cases frame with
    | invalid => simp [tableStatus, KResult.shape, Exited, IsInfraAny]
    | overflow => simp [tableStatus, KResult.shape, Exited, IsInfraAny]
    | ok child files full =>
      by_cases h1 : child.helperExit = n
      · by_cases h2 : files = 0
        · subst h2
          cases full
          · cases child with
            | notStarted w =>
              simp [tableStatus, KResult.shape, Exited, IsInfraAny, h1]
              exact ⟨_, _, ⟨rfl, rfl⟩, Or.inr (Or.inr ⟨w, rfl⟩)⟩
            | signaled sg =>
              simp only [Child.helperExit] at h1
              subst h1
              simp [tableStatus, KResult.shape, Exited, IsInfraAny, Child.helperExit]
            | exited c =>
              simp only [Child.helperExit] at h1
              subst h1
              obtain ⟨sa, sr, sd, st, si⟩ := shape_status (kernelTable k c out err whole)
              have hk :
                tableStatus k ⟨.exited c, .ok (.exited c) 0 false, out, err, whole, dl⟩ =
                  .status (kernelTable k c out err whole) := by
                simp [tableStatus, Child.helperExit]
              rw [hk, sa, sr, sd, table_accept, table_reject, table_decline]
              refine ⟨?_, ?_, ?_, ?_, ?_⟩
              · simp [Exited]
              · simp [Exited]
              · simp [Exited]
              · simp only [si, exists_false, false_iff]
                simp [IsInfraAny, Child.helperExit]
              · intro t
                rw [st]
                simp [table_ne_timeout]
          · simp [tableStatus, KResult.shape, Exited, IsInfraAny, h1]
        · simp [tableStatus, KResult.shape, Exited, IsInfraAny, h1, h2]
          refine ⟨child, files, ?_⟩
          cases full <;> simp [h2]
      · have hne : child ≠ .exited n := fun hc =>
          h1
            (by
              rw [hc]; rfl)
        simp [tableStatus, KResult.shape, Exited, IsInfraAny, h1, hne]
        refine ⟨child, files, ?_⟩
        cases full <;> simp [h1]

/-- K2's infrastructure with its code: `sandboxSetup` for a setup or protocol failure, `io` for the
step's frame faults. -/
theorem tableStatus_infra (k : Kernel) (r : KernelRun) (code : Infra) :
    (tableStatus k r).shape = .infra code ↔ IsInfra r code := by
  rcases r with ⟨outcome, frame, out, err, whole, dl⟩
  cases outcome with
  | setupFailed d => simp [tableStatus, KResult.shape, IsInfra, @eq_comm _ Infra.sandboxSetup]
  | protocol => simp [tableStatus, KResult.shape, IsInfra, @eq_comm _ Infra.sandboxSetup]
  | timedOut => simp [tableStatus, KResult.shape, IsInfra]
  | exited n =>
    cases frame with
    | invalid => simp [tableStatus, KResult.shape, IsInfra, @eq_comm _ Infra.io]
    | overflow => simp [tableStatus, KResult.shape, IsInfra, @eq_comm _ Infra.io]
    | ok child files
      full =>
      have hio :
        IsInfra ⟨.exited n, .ok child files full, out, err, whole, dl⟩ code ↔
          (child.helperExit ≠ n ∨ files ≠ 0 ∨ full = true ∨ ∃ w, child = .notStarted w) ∧
            code = .io := by
        simp only [IsInfra, helperCode_eq]
        constructor
        · rintro (⟨⟨d, hd⟩ | hd, _⟩ | ⟨⟨m, hm, hf⟩, hc⟩)
          · cases hd
          · cases hd
          · injection hm with hm
            subst hm
            refine ⟨?_, hc⟩
            rcases hf with hf | hf | ⟨ch, f, fl, hf, h⟩
            · cases hf
            · cases hf
            · injection hf with e1 e2 e3
              subst e1
              subst e2
              subst e3
              exact h
        · rintro ⟨h, hc⟩
          exact Or.inr ⟨⟨n, rfl, Or.inr (Or.inr ⟨child, files, full, rfl, h⟩)⟩, hc⟩
      rw [hio]
      by_cases h1 : child.helperExit = n
      · by_cases h2 : files = 0
        · subst h2
          cases full
          · cases child with
            | notStarted w => simp [tableStatus, KResult.shape, h1, @eq_comm _ Infra.io]
            | signaled sg => simp [tableStatus, KResult.shape, h1]
            | exited c =>
              simp only [Child.helperExit] at h1
              subst h1
              have hk :
                tableStatus k ⟨.exited c, .ok (.exited c) 0 false, out, err, whole, dl⟩ =
                  .status (kernelTable k c out err whole) := by
                simp [tableStatus, Child.helperExit]
              rw [hk]
              simp [(shape_status (kernelTable k c out err whole)).2.2.2.2 code, Child.helperExit]
          · simp [tableStatus, KResult.shape, h1, @eq_comm _ Infra.io]
        · simp [tableStatus, KResult.shape, h1, h2, @eq_comm _ Infra.io]
      · simp [tableStatus, KResult.shape, h1, @eq_comm _ Infra.io]

/-- U7 K2 `tableStatusExact`. -/
theorem tableStatus_exact (k : Kernel) (r : KernelRun) :
    ((tableStatus k r).shape = .accept ↔
        ∃ c, Exited r c ∧ r.whole = true ∧ Accepts k c r.stdout r.stderr) ∧
      ((tableStatus k r).shape = .reject ↔ ∃ c, Exited r c ∧ Rejects k c r.stdout r.stderr) ∧
      ((tableStatus k r).shape = .decline ↔ ∃ c, Exited r c ∧ Declines k c r.stderr) ∧
      (∀ code, (tableStatus k r).shape = .infra code ↔ IsInfra r code) ∧
      ∀ s, (tableStatus k r).shape = .timeout s ↔ r.outcome = .timedOut ∧ s = r.deadline := by
  have h := tableStatus_cases k r
  exact ⟨h.1, h.2.1, h.2.2.1, fun code => tableStatus_infra k r code, h.2.2.2.2⟩

/-! ## K4 -/

/-- U7 K4 `pinCheckExact`. -/
theorem pinCheck_exact (p : VProfile) (f : String) (d : Kernel → Option String) :
    pinCheck p f d = none ↔
      f = p.fingerprint ∧ ∀ k ∈ kernels, ∀ h, d k = some h → h = (p.kernel k).sha256 := by
  unfold pinCheck
  by_cases hf : f = p.fingerprint
  · subst hf
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and,
      List.findSome?_eq_none_iff]
    apply forall_congr'
    intro k
    apply forall_congr'
    intro _
    cases hd : d k with
    | none => simp
    | some h => by_cases e : h = (p.kernel k).sha256 <;> simp [e]
  · simp [hf]

/-! ## V2 -/

/-- U7 V2 `profileBridge`. -/
theorem profile_bridge :
    verification.evidence =
      ⟨"fvdep/verification/5", ["propext", "Classical.choice", "Quot.sound"]⟩ := rfl

end FvdepAudit.Judge.Proof

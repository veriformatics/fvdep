import FvdepAudit.Export.Proof
import FvdepAudit.Line.Proof
import FvdepAudit.Workflow.Differential.Spec

/-! Proofs of the pairing claims (contract `docs/contracts/U8-workflow.md` C10 + E7; statements =
`FvdepLedger.Rows.AdapterClaims`): the reply lines = `replyLinesS`; `pairedFrom` = `Pairs`'s one
derivation; `paired` ↔ `PairRun`; `compareOne`'s verdict; `render`'s typed choices. -/

namespace FvdepAudit.Workflow.Differential.Proof

open FvdepCore FvdepCore.Protocol FvdepCore.Workflow.Adapter FvdepCore.Workflow.Differential
open FvdepAudit.Workflow.Differential.Spec FvdepAudit.Protocol.Spec

/-! ## Reply lines -/

/-- From a line's start: its bytes hold no LF; an LF found = the bytes, the LF, the bytes after it;
none = the bytes up to the end. -/
theorem drop_split (b : ByteArray) (i : Nat) (hi : i < b.size) :
    0x0A ∉ (b.extract i (FvdepCore.Export.lineEnd b i)).data.toList ∧
      (FvdepCore.Export.lineEnd b i < b.size →
        b.data.toList.drop i =
          (b.extract i (FvdepCore.Export.lineEnd b i)).data.toList ++
            0x0A :: b.data.toList.drop (FvdepCore.Export.lineEnd b i + 1)) ∧
      (¬FvdepCore.Export.lineEnd b i < b.size →
        b.data.toList.drop i = (b.extract i (FvdepCore.Export.lineEnd b i)).data.toList) := by
  have he := FvdepAudit.Export.Proof.lineEnd_eq b i (Nat.le_of_lt hi)
  have hsplit :=
    List.takeWhile_append_dropWhile (p := fun x : UInt8 => x != 0x0A) (l := b.data.toList.drop i)
  generalize hl : b.data.toList.drop i = l at hsplit he
  generalize hs : l.takeWhile (fun x : UInt8 => x != 0x0A) = s at hsplit he
  generalize hr : l.dropWhile (fun x : UInt8 => x != 0x0A) = r at hsplit
  have hseg : (b.extract i (FvdepCore.Export.lineEnd b i)).data.toList = s := by
    rw [FvdepAudit.Export.Proof.extract_eq, he, Nat.add_sub_cancel_left, hl, ← hsplit]
    exact List.take_left' rfl
  have hnolf : 0x0A ∉ s := fun hm => by
    rw [← hs] at hm
    have := List.all_eq_true.1 (List.all_takeWhile (p := fun x : UInt8 => x != 0x0A) (l := l)) _ hm
    simp at this
  have hrest : b.data.toList.drop (FvdepCore.Export.lineEnd b i) = r := by
    rw [he, ← List.drop_drop, hl, ← hsplit]
    exact List.drop_left' rfl
  rw [hseg]
  refine ⟨hnolf, fun hlt => ?_, fun hge => ?_⟩
  · cases r with
    | nil =>
      have hne : b.data.toList.drop (FvdepCore.Export.lineEnd b i) ≠ [] := by simpa using hlt
      exact absurd hrest hne
    | cons c
      rest =>
      have hc : c = 0x0A := by
        have h1 :=
          List.head_dropWhile_not (fun x : UInt8 => x != 0x0A) (l := l)
            (by
              rw [hr]; exact List.cons_ne_nil _ _)
        simp only [hr, List.head_cons] at h1
        simpa using h1
      subst hc
      have hend : b.data.toList.drop (FvdepCore.Export.lineEnd b i + 1) = rest := by
        rw [← List.drop_drop, hrest]
        rfl
      rw [hend]
      exact hsplit.symm
  · cases r with
    | nil => rw [← hsplit, List.append_nil]
    | cons c
      rest =>
      have hne : b.data.toList.drop (FvdepCore.Export.lineEnd b i) ≠ [] := by
        rw [hrest]
        exact List.cons_ne_nil _ _
      exact absurd (by simpa using hne) hge

theorem dropLast_cons_ne {α : Type} (x : α) {l : List α} (h : l ≠ []) :
    (x :: l).dropLast = x :: l.dropLast := by
  cases l with
  | nil => exact absurd rfl h
  | cons y ys => exact List.dropLast_cons_cons

/-- C10's line walk from offset `i` = `replyLinesS` over the bytes from `i`. -/
theorem replyLinesFrom_eq (b : ByteArray) (whole : Bool) (i : Nat) :
    (replyLinesFrom b whole i).map (·.data.toList) = replyLinesS (b.data.toList.drop i) whole := by
  rw [replyLinesFrom.eq_def]
  by_cases h : i < b.size
  · simp only [h, ↓reduceDIte]
    have := FvdepCore.Export.le_lineEnd b i (Nat.le_of_lt h)
    obtain ⟨hnolf, hlt, hge⟩ := drop_split b i h
    by_cases he : FvdepCore.Export.lineEnd b i < b.size
    · simp only [he, ↓reduceIte, List.map_cons]
      rw [replyLinesFrom_eq b whole (FvdepCore.Export.lineEnd b i + 1), hlt he]
      cases whole with
      | true =>
        simp only [replyLinesS, ↓reduceIte, FvdepAudit.Export.Proof.linesSpec_append_lf _ hnolf]
      | false =>
        simp only [replyLinesS, Bool.false_eq_true, ↓reduceIte,
          FvdepAudit.Protocol.Proof.segments_append_lf hnolf]
        exact (dropLast_cons_ne _ (FvdepAudit.Protocol.Proof.segments_ne_nil _)).symm
    · simp only [he, ↓reduceIte]
      have hd := hge he
      have hx : (b.extract i b.size).data.toList = b.data.toList.drop i := by
        rw [FvdepAudit.Export.Proof.extract_eq]
        exact List.take_of_length_le (by simp)
      have hnolf' : 0x0A ∉ b.data.toList.drop i := hd ▸ hnolf
      have hne : b.data.toList.drop i ≠ [] := by simpa using h
      cases whole with
      | true =>
        show [(b.extract i b.size).data.toList] = linesSpec (b.data.toList.drop i)
        rw [hx, FvdepAudit.Export.Proof.linesSpec_single hnolf' hne]
      | false => simp [replyLinesS, FvdepAudit.Protocol.Proof.segments_of_no_lf hnolf']
  · simp only [h, ↓reduceDIte]
    have : b.data.toList.drop i = [] := List.drop_eq_nil_of_le (by simpa using h)
    rw [this]
    cases whole <;> rfl
termination_by b.size - i
decreasing_by
  have := FvdepCore.Export.le_lineEnd b i (Nat.le_of_lt h)
  omega

/-- C10's reply lines = `replyLinesS` over the whole output, as byte arrays. -/
theorem replyLines_eq (b : ByteArray) (whole : Bool) :
    replyLines b whole = (replyLinesS b.data.toList whole).map fun l => ⟨l.toArray⟩ := by
  have h := replyLinesFrom_eq b whole 0
  rw [List.drop_zero] at h
  rw [← h, List.map_map]
  conv =>
    lhs; rw [← List.map_id (replyLines b whole)]
  rfl

/-! ## Pairing -/

/-- `pairedFrom`'s observations = a derivation of `Pairs`. -/
theorem pairedFrom_pairs (sig : Sig) (clean : Bool) :
    ∀ (L : List ByteArray) (R : List (List Val)) (W : List Reply) (k : Nat),
      Pairs sig clean L R W k (pairedFrom sig clean L R W k)
  | l :: L, r :: R, w :: W, k => by
    simp only [pairedFrom]
    rcases hd : decodeReply sig l with e | a
    · exact .line l L r R w W k e hd
    · cases a with
      | invalid s => exact .invalid l L r R w W k s hd
      | ok v =>
        exact .cmp l L r R w W k _ _ hd (fun _ h => by cases h) (pairedFrom_pairs sig clean L R W _)
      | foreign v =>
        exact .cmp l L r R w W k _ _ hd (fun _ h => by cases h) (pairedFrom_pairs sig clean L R W _)
      | err =>
        exact .cmp l L r R w W k _ _ hd (fun _ h => by cases h) (pairedFrom_pairs sig clean L R W _)
      | unsupported =>
        exact .cmp l L r R w W k _ _ hd (fun _ h => by cases h) (pairedFrom_pairs sig clean L R W _)
  | l :: L, [], W, k => by
    simp only [pairedFrom]
    exact .extra l L W k
  | [], r :: R, W, k => by
    simp only [pairedFrom]
    exact .missing r R W k
  | l :: L, r :: R, [], k => by
    simp only [pairedFrom]
    exact .short l L r R k
  | [], [], W, k => by
    simp only [pairedFrom]
    exact .done W k

/-- `Pairs` derives `pairedFrom`'s observations alone. -/
theorem pairs_det {sig : Sig} {clean : Bool} {L : List ByteArray} {R : List (List Val)}
    {W : List Reply} {k : Nat} {ps : List Paired} (h : Pairs sig clean L R W k ps) :
    ps = pairedFrom sig clean L R W k := by
  induction h with
  | cmp l L r R w W k a os hd hv _ ih =>
    simp only [pairedFrom, hd]
    cases a with
    | invalid s => exact absurd rfl (hv s)
    | _ =>
      subst ih
      rfl
  | line l L r R w W k e hd => simp only [pairedFrom, hd]
  | invalid l L r R w W k s hd => simp only [pairedFrom, hd]
  | extra l L W k => simp only [pairedFrom]
  | missing r R W k => simp only [pairedFrom]
  | short l L r R k => simp only [pairedFrom]
  | done W k => simp only [pairedFrom]

theorem pairedFrom_iff (sig : Sig) (clean : Bool) (L : List ByteArray) (R : List (List Val))
    (W : List Reply) (k : Nat) (ps : List Paired) :
    pairedFrom sig clean L R W k = ps ↔ Pairs sig clean L R W k ps :=
  ⟨fun h => h ▸ pairedFrom_pairs sig clean L R W k, fun h => (pairs_det h).symm⟩

/-- C10 + E7 (consultant-19 Q2): the adapter's run → its typed observations = `PairRun` exactly. -/
theorem paired_exact (sig : Sig) (reqs : List (List Val)) (oracle : List Reply)
    (o : FvdepCore.Workflow.AdapterObs) (ps : List Paired) :
    paired sig reqs oracle o = ps ↔ PairRun sig reqs oracle o ps := by
  have hc : (o.ended == .exited 0) = decide (o.ended = .exited 0) := rfl
  unfold paired PairRun
  by_cases h1 : o.after = some o.frame
  · by_cases h2 : 8388608 < o.replies.size
    · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false,
        replyBytes, h2]
      exact eq_comm
    · simp only [h1, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ne_eq, not_true_eq_false,
        replyBytes, h2, hc, replyLines_eq]
      constructor
      · intro h
        exact ⟨_, pairedFrom_pairs _ _ _ _ _ _, h.symm⟩
      · rintro ⟨qs, hq, rfl⟩
        rw [pairs_det hq]
        rfl
  · simp only [bne_iff_ne, ne_eq, h1, not_false_eq_true, ↓reduceIte]
    exact eq_comm

/-- E7's comparison verdict: matched ↔ equal `ok` values, or the adapter's rejection beside the
oracle's refusal; unsupported ↔ the adapter's `unsupported` (or an `invalid` reply, which `Pairs`
never compares). -/
theorem compare_verdict (a : AdapterReply) (w : Reply) :
    (compareOne a w = .matched ↔ (∃ v, a = .ok v ∧ w = .ok v) ∨ (a = .err ∧ ∀ v, w ≠ .ok v)) ∧
      (compareOne a w = .unsupported ↔ a = .unsupported ∨ ∃ s, a = .invalid s) := by
  cases a with
  | ok v =>
    cases w with
    | ok x =>
      by_cases h : v = x
      · subst h
        simp [compareOne]
      · simp [compareOne, h, Ne.symm h]
    | err => simp [compareOne]
    | invalid r => simp [compareOne]
  | foreign j => cases w <;> simp [compareOne]
  | err => cases w <;> simp [compareOne]
  | unsupported => cases w <;> simp [compareOne]
  | invalid s => cases w <;> simp [compareOne]

/-- U8 C10 + E7: `pair`'s observations = `paired`'s, each as `render` prints it. -/
theorem pair_rendered (sig : Sig) (argv : List String) (reqs : List (List Val))
    (oracle : List Reply) (o : FvdepCore.Workflow.AdapterObs) :
    pair sig argv reqs oracle o = (paired sig reqs oracle o).map (render sig argv o) := rfl

/-- U8 C10 + E7: `render`'s typed choices (a comparison's fields exact; the fault texts aside). -/
theorem render_kind (sig : Sig) (argv : List String) (o : FvdepCore.Workflow.AdapterObs)
    (p : Paired) :
    (∀ r a w,
        p = .cmp r a w →
          render sig argv o p = .compare o.frame sig.op (inputTextS r) (compareOne a w)) ∧
      (∀ f, p = .fault f → ∃ d, render sig argv o p = .infra .adapter d) ∧
      (p = .oracleShort → ∃ d, render sig argv o p = .infra .io d) := by
  refine ⟨fun r a w h => ?_, fun f h => ?_, fun h => ?_⟩ <;> subst h
  · rw [inputTextS, ← FvdepAudit.Line.Proof.escape_exact, ← FvdepAudit.Line.Proof.cut_exact]
    rfl
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end FvdepAudit.Workflow.Differential.Proof

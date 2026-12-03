import FvdepAudit.Json.Proof.Decode
import FvdepAudit.Protocol.Proof.Val
import FvdepAudit.Workflow.Adapter.Spec

/-! Proofs: C10's reply reading (`decodeReplyExact`) + C9's requests (`requestsExact`). -/

namespace FvdepAudit.Workflow.Adapter.Proof

open FvdepCore.Json FvdepCore.Protocol FvdepAudit.Workflow.Adapter.Spec
open FvdepCore.Workflow.Adapter (AdapterReply ReplyFault)
open FvdepAudit.Json.Proof (text_iff_parse maxDepth_eq)

theorem decodeLoose_outcome (b : ByteArray) : LooseOutcome b.data.toList (decodeLoose b) := by
  unfold decodeLoose
  rw [maxDepth_eq, FvdepAudit.Json.Proof.scanDepth_eq]
  split
  · rename_i hd
    exact .deep hd
  · rename_i hd
    have hdepth :
      FvdepAudit.Json.Spec.lexicalDepth b.data.toList ≤ FvdepAudit.Json.Spec.maxDepth := by omega
    cases hp : parseValue b (2 * b.size + 2) (skipWs b 0) with
    | none =>
      apply LooseOutcome.malformed hdepth
      intro v ht
      rcases (text_iff_parse b v).mp ht with ⟨j, hq, _⟩
      simp [hp] at hq
    | some p =>
      rcases p with ⟨v, j⟩
      by_cases hend : skipWs b j = b.size
      · have ht := (text_iff_parse b v).mpr ⟨j, hp, hend⟩
        by_cases hdup : hasDupKey v = true
        · simpa [hend, hdup, FvdepAudit.Json.Proof.dupSite_site] using
            LooseOutcome.duplicate hdepth ht
              (by simpa only [FvdepAudit.Json.Proof.hasDupKey_eq] using hdup)
        · have hdup' : FvdepAudit.Json.Spec.hasDupKey v = false := by
            rw [← FvdepAudit.Json.Proof.hasDupKey_eq]
            exact Bool.eq_false_iff.mpr hdup
          simpa [hend, hdup, FvdepAudit.Json.Proof.canon_eq] using LooseOutcome.ok hdepth ht hdup'
      · have hn : ∀ w, ¬FvdepAudit.Json.Spec.Text b.data.toList w := by
          intro w ht
          rcases (text_iff_parse b w).mp ht with ⟨k, hq, hk⟩
          have he := Option.some.inj (hp.symm.trans hq)
          have hjk : j = k := congrArg Prod.snd he
          exact hend ((congrArg (skipWs b) hjk).trans hk)
        simpa [hend] using LooseOutcome.malformed hdepth hn

theorem looseOutcome_unique {b : FvdepAudit.Json.Spec.Bytes} {r s : Except DecodeError Value}
    (hr : LooseOutcome b r) (hs : LooseOutcome b s) : r = s := by
  cases hr with
  | deep hd =>
    cases hs with
    | deep _ => rfl
    | malformed hd' _ => omega
    | duplicate hd' _ _ => omega
    | ok hd' _ _ => omega
  | malformed hd hn =>
    cases hs with
    | deep hd' => omega
    | malformed _ _ => rfl
    | duplicate _ ht _ => exact absurd ht (hn _)
    | ok _ ht _ => exact absurd ht (hn _)
  | duplicate hd ht hdup =>
    cases hs with
    | deep hd' => omega
    | malformed _ hn => exact absurd ht (hn _)
    | duplicate _ ht' _ => rw [FvdepAudit.Json.Proof.text_unique _ _ _ ht ht']
    | ok _ ht' hdup' =>
      rw [FvdepAudit.Json.Proof.text_unique _ _ _ ht ht'] at hdup
      simp [hdup] at hdup'
  | ok hd ht hdup =>
    cases hs with
    | deep hd' => omega
    | malformed _ hn => exact absurd ht (hn _)
    | duplicate _ ht'
      hdup' =>
      rw [FvdepAudit.Json.Proof.text_unique _ _ _ ht ht'] at hdup
      simp [hdup] at hdup'
    | ok _ ht' _ => rw [FvdepAudit.Json.Proof.text_unique _ _ _ ht ht']

theorem decodeLoose_exact (b : ByteArray) (r : Except DecodeError Value) :
    decodeLoose b = r ↔ LooseOutcome b.data.toList r := by
  constructor
  · intro h
    rw [← h]
    exact decodeLoose_outcome b
  · intro h
    exact looseOutcome_unique (decodeLoose_outcome b) h

theorem okTy_eq (t : RTy) : FvdepCore.Workflow.Adapter.resultTy t = okTy t := by cases t <;> rfl

theorem formOf_ok (t : Ty) (v : Value) (r : AdapterReply) :
    FvdepCore.Workflow.Adapter.formOf t v = .ok r ↔ FormIs t v r := by
  constructor
  · intro h
    unfold FvdepCore.Workflow.Adapter.formOf at h
    split at h
    · rename_i w
      split at h
      · rename_i x hx
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨hty, hv⟩ := (FvdepAudit.Protocol.Proof.val_exact t w x).mp hx
        subst hv
        exact .ok x hty
      · rename_i hx
        simp only [Except.ok.injEq] at h
        subst h
        refine .foreign w fun x hty hv => ?_
        have := (FvdepAudit.Protocol.Proof.val_exact t w x).mpr ⟨hty, hv⟩
        rw [hx] at this
        cases this
    · simp only [Except.ok.injEq] at h
      subst h
      exact .err _
    · simp only [Except.ok.injEq] at h
      subst h
      exact .unsupported
    · simp only [Except.ok.injEq] at h
      subst h
      exact .invalid _
    · cases h
  · intro h
    cases h with
    | ok x
      hty =>
      have hd : decodeVal t (FvdepAudit.Protocol.Spec.valSpec x) = some x :=
        (FvdepAudit.Protocol.Proof.val_exact t _ x).mpr ⟨hty, rfl⟩
      simp [FvdepCore.Workflow.Adapter.formOf, hd]
    | foreign w
      hn =>
      have hd : decodeVal t w = none := by
        cases hx : decodeVal t w with
        | none => rfl
        | some x =>
          obtain ⟨hty, hv⟩ := (FvdepAudit.Protocol.Proof.val_exact t w x).mp hx
          exact absurd hv (hn x hty)
      simp [FvdepCore.Workflow.Adapter.formOf, hd]
    | err s => rfl
    | unsupported => rfl
    | invalid s => rfl

theorem formOf_error (t : Ty) (v : Value) (e : ReplyFault) :
    FvdepCore.Workflow.Adapter.formOf t v = .error e ↔ e = .notReply ∧ ∀ r, ¬FormIs t v r := by
  constructor
  · intro h
    have he : e = .notReply := by
      unfold FvdepCore.Workflow.Adapter.formOf at h
      split at h <;> (try split at h) <;> simp_all
    refine ⟨he, fun r hr => ?_⟩
    have := (formOf_ok t v r).mpr hr
    rw [h] at this
    cases this
  · rintro ⟨rfl, hn⟩
    cases hf : FvdepCore.Workflow.Adapter.formOf t v with
    | ok r => exact absurd ((formOf_ok t v r).mp hf) (hn r)
    | error
      e =>
      have : e = .notReply := by
        unfold FvdepCore.Workflow.Adapter.formOf at hf
        split at hf <;> (try split at hf) <;> simp_all
      rw [this]

/-- U8 C10: a reply line's reading = exactly `ReplyOf`. -/
theorem decodeReply_exact :
    ∀ (sig : Sig) (line : ByteArray) (r : Except ReplyFault AdapterReply),
      FvdepCore.Workflow.Adapter.decodeReply sig line = r ↔ ReplyOf sig line.data.toList r := by
  intro sig line r
  have hlen : line.data.toList.length = line.size := by
    rw [Array.length_toList]
    rfl
  unfold FvdepCore.Workflow.Adapter.decodeReply FvdepCore.Workflow.Adapter.replyLineBytes
  split
  · rename_i hc
    constructor
    · rintro rfl
      exact .overCap (by omega)
    · intro h
      cases h with
      | overCap _ => rfl
      | notJson hl _ => omega
      | form hl _ _ => omega
      | notReply hl _ _ => omega
  · rename_i hc
    have hle : line.data.toList.length ≤ 1048576 := by omega
    rw [okTy_eq]
    cases hd : decodeLoose line with
    | error e =>
      have ho := (decodeLoose_exact line _).mp hd
      constructor
      · rintro rfl
        exact .notJson hle ho
      · intro h
        cases h with
        | overCap h => omega
        | notJson _ _ => rfl
        | form _ hv _ => cases looseOutcome_unique ho hv
        | notReply _ hv _ => cases looseOutcome_unique ho hv
    | ok v =>
      have ho := (decodeLoose_exact line _).mp hd
      simp only
      constructor
      · intro h
        cases r with
        | ok q => exact .form hle ho ((formOf_ok _ v q).mp h)
        | error e =>
          obtain ⟨rfl, hn⟩ := (formOf_error _ v e).mp h
          exact .notReply hle ho hn
      · intro h
        cases h with
        | overCap h => omega
        | notJson _ hv => cases looseOutcome_unique ho hv
        | form _ hv hf =>
          have := looseOutcome_unique ho hv
          simp only [Except.ok.injEq] at this
          subst this
          exact (formOf_ok _ _ _).mpr hf
        | notReply _ hv hn =>
          have := looseOutcome_unique ho hv
          simp only [Except.ok.injEq] at this
          subst this
          exact (formOf_error _ _ _).mpr ⟨rfl, hn⟩

/-! ## C9 -/

theorem mem_keepNew {α : Type} [DecidableEq α] (acc : List α) (x y : α) :
    y ∈ FvdepCore.Evidence.keepNew acc x ↔ y ∈ acc ∨ y = x := by
  unfold FvdepCore.Evidence.keepNew
  split
  · rename_i h
    constructor
    · exact .inl
    · rintro (h' | rfl)
      · exact h'
      · simpa using h
  · simp

theorem nodup_keepNew {α : Type} [DecidableEq α] (acc : List α) (x : α) (h : acc.Nodup) :
    (FvdepCore.Evidence.keepNew acc x).Nodup := by
  unfold FvdepCore.Evidence.keepNew
  split
  · exact h
  · rename_i hx
    rw [List.nodup_append]
    refine ⟨h, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
    intro a ha b hb
    simp only [List.mem_singleton] at hb
    subst hb
    rintro rfl
    exact hx (by simpa using ha)

theorem fold_keepNew {α : Type} [DecidableEq α] :
    ∀ (xs acc : List α),
      acc.Nodup →
        (xs.foldl FvdepCore.Evidence.keepNew acc).Nodup ∧
          ∀ y, y ∈ xs.foldl FvdepCore.Evidence.keepNew acc → y ∈ acc ∨ y ∈ xs
  | [], acc, h => ⟨h, fun y hy => .inl hy⟩
  | x :: xs, acc, h => by
    obtain ⟨hn, hm⟩ := fold_keepNew xs (FvdepCore.Evidence.keepNew acc x) (nodup_keepNew acc x h)
    refine ⟨hn, fun y hy => ?_⟩
    rcases hm y hy with hy | hy
    · rcases (mem_keepNew acc x y).mp hy with hy | rfl
      · exact .inl hy
      · exact .inr (List.mem_cons_self ..)
    · exact .inr (List.mem_cons_of_mem _ hy)

theorem dedup_spec {α : Type} [DecidableEq α] (xs : List α) :
    (FvdepCore.Evidence.dedup xs).Nodup ∧ ∀ y, y ∈ FvdepCore.Evidence.dedup xs → y ∈ xs := by
  obtain ⟨hn, hm⟩ := fold_keepNew xs [] List.nodup_nil
  refine ⟨hn, fun y hy => ?_⟩
  rcases hm y hy with hy | hy
  · cases hy
  · exact hy

/-- U8 C9: every request of a differential check decodes back to its tuple; the requests are
distinct. -/
theorem requests_exact (sig : Sig) :
    (∀ xs ∈ FvdepCore.Workflow.Adapter.of sig,
        decodeRequest sig (FvdepCore.Workflow.Adapter.requestBytes sig xs) = .ok xs) ∧
      (FvdepCore.Workflow.Adapter.of sig).Nodup := by
  obtain ⟨hn, hm⟩ :=
    dedup_spec
      ((FvdepCore.Workflow.Adapter.edgeTuples sig.args ++
            FvdepCore.Workflow.Adapter.seededTuples sig.args
              (FvdepCore.Workflow.Adapter.seedOf sig)).filter
        (FvdepCore.Workflow.Adapter.decodesBack sig))
  refine ⟨fun xs hx => ?_, hn⟩
  have hf := (List.mem_filter.mp (hm xs hx)).2
  unfold FvdepCore.Workflow.Adapter.decodesBack at hf
  split at hf
  · rename_i ys hys
    simp only [beq_iff_eq] at hf
    rw [hys, hf]
  · cases hf

end FvdepAudit.Workflow.Adapter.Proof

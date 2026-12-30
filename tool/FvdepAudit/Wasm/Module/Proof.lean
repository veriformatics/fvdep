import FvdepAudit.Wasm.Module.Spec

/-! The module reader against its spec (contract `docs/contracts/U21-wasm.md` M1). -/

namespace FvdepAudit.Wasm.Module.Proof

open FvdepAudit.CLib.Spec (utf8S)
open FvdepAudit.Wasm.Module.Spec FvdepCore.Wasm.Module

/-- `one` reads what `R` writes + leaves the rest. -/
def Reads {α : Type} (one : Bytes → Option (α × Bytes)) (R : α → Bytes → Prop) : Prop :=
  ∀ l x t, one l = some (x, t) → ∃ e, l = e ++ t ∧ R x e

theorem unsigned_reads : ∀ bits, Reads (unsigned bits) (UnsignedS bits) := by
  intro bits l
  induction l generalizing bits with
  | nil =>
    intro x t h; simp [unsigned] at h
  | cons b l ih =>
    intro x t h
    unfold unsigned at h
    split at h
    next hb =>
      split at h
      next hp =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨[b], rfl, .last (by simpa [UInt8.lt_iff_toNat_lt] using hb) hp⟩
      · simp at h
    next hb =>
      split at h
      · simp at h
      next h7 =>
        simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
        obtain ⟨n, t', hu, rfl, rfl⟩ := h
        obtain ⟨e, rfl, he⟩ := ih (bits - 7) n t' hu
        refine ⟨b :: e, rfl, .more ?_ (by omega) he⟩
        simpa [UInt8.lt_iff_toNat_lt] using hb

theorem u32_reads : Reads u32 (UnsignedS 32) := unsigned_reads 32

theorem times_reads {α : Type} {one : Bytes → Option (α × Bytes)} {R : α → Bytes → Prop}
    (h1 : Reads one R) :
    ∀ n l xs t, times one n l = some (xs, t) → xs.length = n ∧ ∃ e, l = e ++ t ∧ EachS R xs e := by
  intro n
  induction n with
  | zero =>
    intro l xs t h
    simp only [times, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, [], rfl, .nil⟩
  | succ n ih =>
    intro l xs t h
    unfold times at h
    split at h
    · simp at h
    next a t' ha =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨as, t2, ht, rfl, rfl⟩ := h
      obtain ⟨hl, e, rfl, he⟩ := ih t' as t2 ht
      obtain ⟨e1, rfl, h2⟩ := h1 _ _ _ ha
      exact ⟨by simp [hl], e1 ++ e, by simp, .cons h2 he⟩

theorem vec_reads {α : Type} {one : Bytes → Option (α × Bytes)} {R : α → Bytes → Prop}
    (h1 : Reads one R) : Reads (vec one) (VecS R) := by
  intro l xs t h
  unfold vec at h
  split at h
  · simp at h
  next n t' hn =>
    obtain ⟨hl, e, rfl, he⟩ := times_reads h1 n t' xs t h
    obtain ⟨c, rfl, hc⟩ := u32_reads _ _ _ hn
    exact
      ⟨c ++ e, by simp, c, e, rfl, by
        rw [hl]; exact hc, he⟩

theorem whole_reads {α : Type} {one : Bytes → Option (α × Bytes)} {R : α → Bytes → Prop}
    (h1 : Reads one R) {l : Bytes} {x : α} (h : whole one l = some x) : R x l := by
  unfold whole at h
  split at h
  next a ha =>
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨e, rfl, he⟩ := h1 _ _ _ ha
    simpa using he
  · simp at h

theorem byte_reads : Reads byte ByteS := by
  intro l x t h
  cases l with
  | nil => simp [byte] at h
  | cons b l =>
    simp only [byte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[b], rfl, rfl⟩

theorem valueType_reads : Reads valueType ValueTypeS := by
  intro l x t h
  cases l with
  | nil => simp [valueType] at h
  | cons b
    l =>
    simp only [valueType, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq,
      List.contains_iff_mem] at h
    obtain ⟨hm, rfl, rfl⟩ := h
    exact ⟨[b], rfl, rfl, hm⟩

theorem funcType_reads : Reads funcType FuncTypeS := by
  intro l x t h
  unfold funcType at h
  split at h
  next t' =>
    split at h
    · simp at h
    next ps t2 hp =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨rs, t3, hr, rfl, rfl⟩ := h
      obtain ⟨a, rfl, ha⟩ := vec_reads valueType_reads _ _ _ hp
      obtain ⟨b, rfl, hb⟩ := vec_reads valueType_reads _ _ _ hr
      exact ⟨96 :: a ++ b, by simp, a, b, rfl, ha, hb⟩
  · simp at h

theorem bounds_reads : Reads bounds LimitsS := by
  intro l x t h
  unfold bounds at h
  split at h
  next t' =>
    split at h
    · simp at h
    next least t2
      hp =>
      simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
      obtain ⟨most, t3, hr, rfl, rfl⟩ := h
      obtain ⟨a, rfl, ha⟩ := u32_reads _ _ _ hp
      obtain ⟨b, rfl, hb⟩ := u32_reads _ _ _ hr
      exact ⟨1 :: a ++ b, by simp, a, b, rfl, ha, hb⟩
  · simp at h

theorem export_reads : Reads oneExport ExportS := by
  intro l x t h
  unfold oneExport at h
  split at h
  next name kind t'
    hv =>
    simp only [Option.map_eq_some_iff, Prod.mk.injEq, Prod.exists] at h
    obtain ⟨i, t2, hi, rfl, rfl⟩ := h
    obtain ⟨a, rfl, ha⟩ := vec_reads byte_reads _ _ _ hv
    obtain ⟨b, rfl, hb⟩ := u32_reads _ _ _ hi
    exact ⟨a ++ kind :: b, by simp, a, b, rfl, ha, hb⟩
  · simp at h

theorem sections_reads : ∀ n l ss, sections n l = some ss → EachS SectionS ss l := by
  intro n
  induction n with
  | zero =>
    intro l ss h
    cases l with
    | nil =>
      simp only [sections, Option.some.injEq] at h
      subst h
      exact .nil
    | cons b l => simp [sections] at h
  | succ n ih =>
    intro l ss h
    cases l with
    | nil =>
      simp only [sections, Option.some.injEq] at h
      subst h
      exact .nil
    | cons b l =>
      unfold sections at h
      split at h
      · simp at h
      next size t hs =>
        split at h
        next hle =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨ss', hr, rfl⟩ := h
          obtain ⟨e, rfl, he⟩ := u32_reads _ _ _ hs
          have hc := ih _ _ hr
          have : b :: (e ++ t) = (b :: e ++ t.take size) ++ t.drop size := by simp
          rw [this]
          exact .cons ⟨e, rfl, by simpa [Nat.min_eq_left hle] using he⟩ hc
        · simp at h

theorem held_reads {α : Type} {one : Bytes → Option (α × Bytes)} {R : α → Bytes → Prop}
    (h1 : Reads one R) {ss : List Section} {id : UInt8} {xs : List α}
    (h : held ss id one = some xs) : HoldsS ss id R xs := by
  unfold held at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨s, hs, hw⟩ := h
  exact
    ⟨s, List.mem_of_find?_eq_some hs, by simpa using List.find?_some hs,
      whole_reads (vec_reads h1) hw⟩

theorem right_exact {types : List FuncType} {functions : List Nat} {e : Export}
    (h : right types functions e = true) : RightS types functions e := by
  unfold right at h
  split at h
  next hn =>
    have hn : e.name = memoryName := by simpa using hn
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨fun _ => h, fun hx => absurd (show e.name = utf8S "memory" from hn) hx⟩
  next
    hn =>
    have hn : e.name ≠ utf8S "memory" := by
      intro hx
      exact hn (beq_iff_eq.mpr hx)
    simp only [Bool.and_eq_true, beq_iff_eq, Option.bind_eq_some_iff] at h
    obtain ⟨hk, t, ht, hty⟩ := h
    exact ⟨fun hx => absurd hx hn, fun _ => ⟨hk, t, ht, hty⟩⟩

theorem module_exact (calls : List String) (file : Bytes) (h : stop calls file = none) :
    ModuleS calls file := by
  unfold stop at h
  split at h
  · simp at h
  next hm =>
    have hm : file.take 8 = magic := by simpa using hm
    split at h
    · simp at h
    next ss hs =>
      split at h
      · simp at h
      next hsub =>
        have hsub : (ss.map (·.id)).Sublist allowed := by simpa using hsub
        split at h
        next least most types functions exports h5 h1 h3
          h7 =>
          split at h
          · simp at h
          next hb =>
            split at h
            · simp at h
            next hp =>
              split at h
              · simp at h
              next
                hr =>
                have hp :
                  (namesOf calls).Nodup ∧
                    (exports.map (·.name)).Perm ((namesOf calls).map FvdepCore.CLib.bytesOf) := by
                  simpa only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or,
                    Bool.not_eq_false, Classical.not_not, List.isPerm_iff] using hp
                have hr : ∀ e ∈ exports, right types functions e = true := by simpa using hr
                have hb : least ≤ most ∧ most ≤ mostPages := by
                  simpa only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] using hb
                refine
                  ⟨ss, file.drop 8, ?_, sections_reads _ _ _ hs, hsub,
                    ⟨least, most, held_reads bounds_reads h5, hb⟩, types, functions, exports,
                    held_reads funcType_reads h1, held_reads u32_reads h3,
                    held_reads export_reads h7, hp, fun e he => right_exact (hr e he)⟩
                have := (List.take_append_drop 8 file).symm
                rw [hm] at this
                exact this
        · simp at h

end FvdepAudit.Wasm.Module.Proof

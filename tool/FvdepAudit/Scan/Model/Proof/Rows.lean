import FvdepAudit.Json.Proof.Corollaries
import FvdepAudit.Scan.Model.Proof.Classify

/-! `rowsExact` + `budgetExact`: L8's rows + B4's budget — the shipped `rows` + `budget` against the
relations written apart (`Spec.RowsS`, `Spec.budgetS`). -/

namespace FvdepAudit.Scan.Model.Proof

open FvdepCore.Scan FvdepAudit.Scan.Model.Spec
open FvdepCore.Json (Value print)
open FvdepAudit.Json.Spec (Valid canonical canonicalList canonicalMembers strText)

/-! ## The row's object + key -/

theorem coverage_text (c : Coverage) : c.text = coverageS c := by cases c <;> rfl

theorem json_eq (r : Row) : r.json = rowJsonS r := by
  obtain ⟨e, p, s, d, ⟨c, o, a, g⟩, f⟩ := r
  rcases o with _ | ⟨k, n⟩ <;> rcases s with ⟨_ | x, cl⟩ | g' <;> cases c <;> rfl

theorem print_size (v : Value) : (print v).size = (canonical v).length := by
  rw [← FvdepAudit.Json.Proof.print_exact v, Array.length_toList]
  rfl

theorem map_lt_iff {α : Type} [LT α] (f : α → Nat) (hlt : ∀ a b, f a < f b ↔ a < b)
    (heq : ∀ a b, f a = f b ↔ a = b) : ∀ l₁ l₂ : List α, l₁.map f < l₂.map f ↔ l₁ < l₂
  | [], [] => by simp
  | [], _ :: _ => by simp
  | _ :: _, [] => by simp
  | a :: l₁, b :: l₂ => by
    simp only [List.map_cons, List.cons_lt_cons_iff, hlt, heq, map_lt_iff f hlt heq l₁ l₂]

theorem codes_lt (s t : String) : codesS s < codesS t ↔ s < t :=
  (map_lt_iff Char.toNat
        (fun a b => by
          rw [Char.lt_def]
          exact UInt32.lt_iff_toNat_lt.symm)
        (fun _ _ => Char.toNat_inj) s.toList t.toList).trans
    String.toList_lt_toList_iff

theorem codes_eq (s t : String) : codesS s = codesS t ↔ s = t := by
  simp only [codesS]
  rw [List.map_inj_right fun _ _ h => Char.toNat_inj.mp h, String.toList_inj]

theorem sing_lt {α : Type} [LT α] (x y : α) : [x] < [y] ↔ x < y := by simp [List.cons_lt_cons_iff]

theorem keyS_eq (r : Row) :
    keyS r =
      [[r.scopeRank], codesS r.package, [r.subject.kind], codesS r.subject.text,
        codesS r.subject.clsText, r.bytes] := by
  obtain ⟨e, p, s, d, v, f⟩ := r
  have hb :
    Row.bytes ⟨e, p, s, d, v, f⟩ = (canonical (rowJsonS ⟨e, p, s, d, v, f⟩)).map UInt8.toNat := by
    rw [Row.bytes, FvdepAudit.Json.Proof.print_exact, json_eq]
  rw [hb]
  rcases s with ⟨_ | x, c⟩ | g <;> rfl

theorem lex6 (x₁ y₁ x₃ y₃ : Nat) (x₂ y₂ x₄ y₄ x₅ y₅ x₆ y₆ : List Nat) :
    [[x₁], x₂, [x₃], x₄, x₅, x₆] < [[y₁], y₂, [y₃], y₄, y₅, y₆] ↔
      x₁ < y₁ ∨
        x₁ = y₁ ∧
          (x₂ < y₂ ∨
            x₂ = y₂ ∧
              (x₃ < y₃ ∨ x₃ = y₃ ∧ (x₄ < y₄ ∨ x₄ = y₄ ∧ (x₅ < y₅ ∨ x₅ = y₅ ∧ x₆ < y₆)))) := by
  simp only [List.cons_lt_cons_iff, List.cons.injEq, and_true]
  simp

theorem rowBefore_iff (a b : Row) : a.before b = true ↔ RowLtS a b := by
  by_cases hab : a = b
  · subst hab
    refine ⟨fun h => ?_, fun h => absurd h (List.lt_irrefl _)⟩
    simp [Row.before, Std.lt_irrefl] at h
  · have hne : (a != b) = true := bne_iff_ne.mpr hab
    rw [RowLtS, keyS_eq a, keyS_eq b, lex6, codes_lt, codes_eq, codes_lt, codes_eq, codes_lt,
      codes_eq]
    simp only [Row.before, hne, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq]

/-! ## L8's order -/

theorem rowLt_irrefl (a : Row) : ¬RowLtS a a := List.lt_irrefl _

theorem rowLt_trans {a b c : Row} (h₁ : RowLtS a b) (h₂ : RowLtS b c) : RowLtS a c :=
  List.lt_trans h₁ h₂

theorem rowLt_asymm {a b : Row} (h : RowLtS a b) : ¬RowLtS b a := List.lt_asymm h

theorem key_eq_of {a b : Row} (h₁ : ¬RowLtS a b) (h₂ : ¬RowLtS b a) : keyS a = keyS b :=
  Std.le_antisymm (List.not_lt.mp h₂) (List.not_lt.mp h₁)

theorem not_lt_trans {a b c : Row} (h₁ : ¬RowLtS b a) (h₂ : ¬RowLtS c b) : ¬RowLtS c a := by
  intro h
  by_cases hab : RowLtS a b
  · exact h₂ (rowLt_trans h hab)
  · have he := key_eq_of hab h₁
    exact
      h₂
        (by
          rw [RowLtS, ← he]; exact h)

/-! ## J objects -/

theorem coverage_inj {a b : Coverage} (h : coverageS a = coverageS b) : a = b := by
  cases a <;> cases b <;> simp_all [coverageS]

theorem eco_inj {a b : Eco} (h : a.text = b.text) : a = b := by
  cases a <;> cases b <;> simp_all [Eco.text]

theorem class_inj {a b : Class} (h : a.text = b.text) : a = b := by
  cases a <;> cases b <;> simp_all [Class.text]

theorem texts_exact :
    ((∀ a b : Eco, a.text = b.text → a = b) ∧ ∀ a b : Class, a.text = b.text → a = b) ∧
      [Eco.npm, .crates, .pypi, .lake].map Eco.text = ["npm", "crates", "pypi", "lake"] ∧
      [Class.registry, .url, .file, .git, .patched, .bundled, .runtime, .localTree].map Class.text =
        ["registry", "url", "file", "git", "patched", "bundled", "runtime", "local"] :=
  ⟨⟨fun _ _ => eco_inj, fun _ _ => class_inj⟩, rfl, rfl⟩

theorem json_inj {a b : Row} (hj : rowJsonS a = rowJsonS b) (hc : classS a = classS b) : a = b := by
  obtain ⟨ea, pa, sa, da, ⟨ca, oa, aa, ga⟩, fa⟩ := a
  obtain ⟨eb, pb, sb, db, ⟨cb, ob, ab, gb⟩, fb⟩ := b
  simp only [rowJsonS, Value.obj.injEq, List.cons.injEq, Prod.mk.injEq, Value.arr.injEq,
    Value.str.injEq, true_and, and_true] at hj
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hj
  have hA : aa = ab := (List.map_inj_right fun _ _ h => Value.str.inj h).mp h1
  have hG : ga = gb := (List.map_inj_right fun _ _ h => Value.str.inj h).mp h10
  have hC : ca = cb := coverage_inj h2
  have hE : ea = eb := eco_inj h3
  have hO : oa = ob := by
    rcases oa with _ | ⟨k, n⟩ <;> rcases ob with _ | ⟨k', n'⟩
    · rfl
    · simp at h5
    · simp at h5
    · simp at h5
      simp only [Option.some.injEq, Prod.mk.injEq]
      omega
  have hS : sa = sb := by
    simp only [classS] at hc
    rcases sa with ⟨_ | x, c⟩ | g <;> rcases sb with ⟨_ | x', c'⟩ | g' <;>
      simp only [Option.some.injEq, Value.str.injEq, reduceCtorEq] at hc h7 h8
    all_goals
      subst_vars
      rfl
  have hD : da = db := by
    cases da <;> cases db
    · rfl
    · simp at h9
    · simp at h9
    · rfl
  subst hA hG hC hE hO hS hD h4 h6
  rfl

theorem norm_norm (r : Row) : r.norm.norm = r.norm := rfl

theorem norm_of_direct {r : Row} (h : r.direct = true) : r.norm = r := by
  obtain ⟨e, p, s, d, v, f⟩ := r
  simp only at h
  subst h
  rfl

theorem norm_inj {a b : Row} (h : a.norm = b.norm) (hd : a.direct = b.direct) : a = b := by
  obtain ⟨ea, pa, sa, da, va, fa⟩ := a
  obtain ⟨eb, pb, sb, db, vb, fb⟩ := b
  simp only [Row.norm, Row.mk.injEq, true_and] at h hd
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  subst hd
  rfl

theorem same_iff (a b : Row) : SameS a b ↔ a.norm = b.norm := by
  refine ⟨fun h => json_inj h.2 h.1, fun h => ?_⟩
  have hc : classS a.norm = classS b.norm := congrArg classS h
  have hj : rowJsonS a.norm = rowJsonS b.norm := congrArg rowJsonS h
  exact ⟨hc, hj⟩

theorem key_inj {a b : Row} (ha : Valid (rowJsonS a)) (hb : Valid (rowJsonS b))
    (h : keyS a = keyS b) : a = b := by
  simp only [keyS, List.cons.injEq, and_true] at h
  obtain ⟨-, -, -, -, h5, h6⟩ := h
  have hj : canonical (rowJsonS a) = canonical (rowJsonS b) :=
    (List.map_inj_right fun _ _ h => UInt8.toNat_inj.mp h).mp h6
  have hj' := FvdepAudit.Json.Proof.canonical_injective _ _ ha hb hj
  refine json_inj hj' ?_
  have hc := (codes_eq _ _).mp h5
  revert hc
  generalize classS a = ca
  generalize classS b = cb
  intro hc
  rcases ca with _ | c <;> rcases cb with _ | c' <;> simp only at hc
  · rfl
  · cases c' <;> simp [Class.text] at hc
  · cases c <;> simp [Class.text] at hc
  · rw [class_inj hc]

/-! ## Validity under either scope -/

theorem scope_fits (b : Bool) :
    (if b = true then "direct" else "indirect").utf8ByteSize ≤
      FvdepAudit.Json.Spec.maxStringBytes := by
  cases b <;> decide

theorem valid_scope (r : Row) (d : Bool) :
    Valid (rowJsonS { r with direct := d }) ↔ Valid (rowJsonS r) := by
  simp only [Valid, rowJsonS, FvdepAudit.Json.Spec.intsFit, FvdepAudit.Json.Spec.intsFitMembers,
    FvdepAudit.Json.Spec.stringsFit, FvdepAudit.Json.Spec.stringsFitMembers,
    FvdepAudit.Json.Spec.depth, FvdepAudit.Json.Spec.depthMembers, FvdepAudit.Json.Spec.keysAscend,
    FvdepAudit.Json.Spec.keysAscendMembers, scope_fits, List.map_cons, List.map_nil]

/-! ## Lists -/

theorem sorted_unique_gen {α : Type} (R : α → α → Prop) (irr : ∀ a, ¬R a a)
    (asymm : ∀ a b, R a b → ¬R b a) :
    ∀ l₁ l₂ : List α, l₁.Pairwise R → l₂.Pairwise R → (∀ t, t ∈ l₁ ↔ t ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => by simpa using (h b).mpr List.mem_cons_self
  | a :: _, [], _, _, h => by simpa using (h a).mp List.mem_cons_self
  | a :: l₁, b :: l₂, h₁, h₂, h => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      rcases List.mem_cons.mp ((h a).mp List.mem_cons_self) with e | ha
      · exact e
      · rcases List.mem_cons.mp ((h b).mpr List.mem_cons_self) with e | hb
        · exact e.symm
        · exact absurd (h₁.1 b hb) (asymm _ _ (h₂.1 a ha))
    subst hab
    have ih := sorted_unique_gen R irr asymm l₁ l₂ h₁.2 h₂.2 fun t => ⟨fun ht => ?_, fun ht => ?_⟩
    · rw [ih]
    · rcases List.mem_cons.mp ((h t).mp (List.mem_cons_of_mem _ ht)) with rfl | ht'
      · exact absurd (h₁.1 _ ht) (irr _)
      · exact ht'
    · rcases List.mem_cons.mp ((h t).mpr (List.mem_cons_of_mem _ ht)) with rfl | ht'
      · exact absurd (h₂.1 _ ht) (irr _)
      · exact ht'

/-- A fold that drops an element equal to the one after it, over a list sorted by `¬R b a` on which
two elements neither `R`-before the other are equal. -/
theorem dedup_sorted {α : Type} [DecidableEq α] (R : α → α → Prop)
    (htr : ∀ a b c, R a b → R b c → R a c) (F : α → List α → List α) (hnil : ∀ x, F x [] = [x])
    (hcons : ∀ x y ys, F x (y :: ys) = if x = y then y :: ys else x :: y :: ys) :
    ∀ l : List α,
      l.Pairwise (fun a b => ¬R b a) →
        (∀ a ∈ l, ∀ b ∈ l, ¬R a b → ¬R b a → a = b) →
        (l.foldr F []).Pairwise R ∧ ∀ t, t ∈ l.foldr F [] ↔ t ∈ l
  | [], _, _ => by simp
  | x :: l, h, ht => by
    rw [List.pairwise_cons] at h
    obtain ⟨ih1, ih2⟩ :=
      dedup_sorted R htr F hnil hcons l h.2 fun a ha b hb =>
        ht a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    rw [List.foldr_cons]
    generalize l.foldr F [] = r at ih1 ih2 ⊢
    cases r with
    | nil =>
      rw [hnil]
      have hl : l = [] :=
        List.eq_nil_iff_forall_not_mem.mpr fun t ht' => by simpa using (ih2 t).mpr ht'
      subst hl
      exact ⟨List.pairwise_singleton _ _, fun t => Iff.rfl⟩
    | cons y ys =>
      rw [hcons]
      have hy : y ∈ l := (ih2 y).mp List.mem_cons_self
      by_cases he : x = y
      · subst he
        simp only [↓reduceIte]
        refine ⟨ih1, fun t => ⟨fun ht' => List.mem_cons_of_mem _ ((ih2 t).mp ht'), fun ht' => ?_⟩⟩
        rcases List.mem_cons.mp ht' with rfl | ht'
        · exact List.mem_cons_self
        · exact (ih2 t).mpr ht'
      · simp only [he, ↓reduceIte]
        have hxy : R x y :=
          Classical.byContradiction fun hn =>
            he (ht x List.mem_cons_self y (List.mem_cons_of_mem _ hy) hn (h.1 y hy))
        refine ⟨List.Pairwise.cons (fun z hz => ?_) ih1, fun t => ?_⟩
        · rcases List.mem_cons.mp hz with rfl | hz'
          · exact hxy
          · exact htr x y z hxy ((List.pairwise_cons.mp ih1).1 z hz')
        · rw [List.mem_cons, ih2 t, List.mem_cons]

/-! ## L8: rows -/

theorem rowOf_eq (v : Occurrence → Verdict) (file : String) (o : Occurrence) :
    rowOf v file o = rowOfS v file o := by cases o <;> rfl

theorem twins_iff (all : List Row) (x : Row) :
    (Std.HashSet.ofList ((all.filter (·.direct)).map Row.norm)).contains x = true ↔
      ∃ y ∈ all, y.direct = true ∧ y.norm = x := by
  rw [Std.HashSet.contains_ofList, List.contains_iff_mem, List.mem_map]
  simp only [List.mem_filter]
  constructor
  · rintro ⟨y, ⟨hy, hd⟩, rfl⟩
    exact ⟨y, hy, hd, rfl⟩
  · rintro ⟨y, hy, hd, rfl⟩
    exact ⟨y, ⟨hy, hd⟩, rfl⟩

theorem mem_ups (all : List Row) (r : Row) :
    r ∈
        all.map
          (fun x =>
            if (Std.HashSet.ofList ((all.filter (·.direct)).map Row.norm)).contains x.norm then
              x.norm
            else x) ↔
      (∃ x ∈ all, x.norm = r.norm) ∧
        (r.direct = true ↔ ∃ x ∈ all, x.norm = r.norm ∧ x.direct = true) := by
  constructor
  · intro hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    by_cases hc : (Std.HashSet.ofList ((all.filter (·.direct)).map Row.norm)).contains x.norm = true
    · obtain ⟨y, hy, hd, he⟩ := (twins_iff all x.norm).mp hc
      simp only [hc, ↓reduceIte, norm_norm]
      exact ⟨⟨x, hx, rfl⟩, ⟨fun _ => ⟨y, hy, he, hd⟩, fun _ => rfl⟩⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      refine ⟨⟨x, hx, rfl⟩, ⟨fun hd => ⟨x, hx, rfl, hd⟩, fun ⟨y, hy, he, hd⟩ => ?_⟩⟩
      exact absurd ((twins_iff all x.norm).mpr ⟨y, hy, hd, he⟩) hc
  · rintro ⟨⟨x, hx, hxr⟩, hd⟩
    cases hr : r.direct with
    | true =>
      obtain ⟨y, hy, hyr, hyd⟩ := hd.mp hr
      refine List.mem_map.mpr ⟨y, hy, ?_⟩
      have hc := (twins_iff all y.norm).mpr ⟨y, hy, hyd, rfl⟩
      simp only [hc, ↓reduceIte]
      rw [hyr, norm_of_direct hr]
    | false =>
      refine List.mem_map.mpr ⟨x, hx, ?_⟩
      have hc :
        (Std.HashSet.ofList ((all.filter (·.direct)).map Row.norm)).contains x.norm = false := by
        cases hc : (Std.HashSet.ofList ((all.filter (·.direct)).map Row.norm)).contains x.norm with
        | false => rfl
        | true =>
          obtain ⟨y, hy, hyd, he⟩ := (twins_iff all x.norm).mp hc
          have := hd.mpr ⟨y, hy, he.trans hxr, hyd⟩
          simp [hr] at this
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      have hxd : x.direct = false := by
        cases hxd : x.direct with
        | false => rfl
        | true =>
          have := hd.mpr ⟨x, hx, hxr, hxd⟩
          simp [hr] at this
      exact norm_inj hxr (hxd.trans hr.symm)

theorem merged_iff (v : Occurrence → Verdict) (file : String) (occs : List Occurrence) (r : Row) :
    MergedS v file occs r ↔
      (∃ x ∈ occs.map (rowOf v file), x.norm = r.norm) ∧
        (r.direct = true ↔ ∃ x ∈ occs.map (rowOf v file), x.norm = r.norm ∧ x.direct = true) := by
  simp only [MergedS, same_iff, List.mem_map, rowOf_eq]
  constructor
  · rintro ⟨⟨o, ho, he⟩, hd⟩
    refine ⟨⟨_, ⟨o, ho, rfl⟩, he⟩, ?_⟩
    rw [hd]
    constructor
    · rintro ⟨o', ho', he', hd'⟩
      exact ⟨_, ⟨o', ho', rfl⟩, he', hd'⟩
    · rintro ⟨_, ⟨o', ho', rfl⟩, he', hd'⟩
      exact ⟨o', ho', he', hd'⟩
  · rintro ⟨⟨_, ⟨o, ho, rfl⟩, he⟩, hd⟩
    refine ⟨⟨o, ho, he⟩, ?_⟩
    rw [hd]
    constructor
    · rintro ⟨_, ⟨o', ho', rfl⟩, he', hd'⟩
      exact ⟨o', ho', he', hd'⟩
    · rintro ⟨o', ho', he', hd'⟩
      exact ⟨_, ⟨o', ho', rfl⟩, he', hd'⟩

theorem rows_spec (v : Occurrence → Verdict) (file : String) (occs : List Occurrence)
    (hv : ∀ o ∈ occs, Valid (rowJsonS (rowOfS v file o))) :
    RowsS v file occs (rows v file occs) := by
  simp only [rows]
  generalize hall : occs.map (rowOf v file) = all
  generalize hups :
    all.map
      (fun x =>
        if (Std.HashSet.ofList ((all.filter (·.direct)).map Row.norm)).contains x.norm then x.norm
        else x) =
    ups
  have hvu : ∀ r ∈ ups, Valid (rowJsonS r) := by
    intro r hr
    rw [← hups] at hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    rw [← hall] at hx
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hx
    have h := hv o ho
    rw [← rowOf_eq] at h
    split
    · exact (valid_scope _ true).mpr h
    · exact h
  have hsort :=
    List.pairwise_mergeSort (le := fun a b : Row => !b.before a)
      (fun a b c h₁ h₂ => by
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at h₁ h₂ ⊢
        have h₁' : ¬RowLtS b a := fun h => by simp [(rowBefore_iff b a).mpr h] at h₁
        have h₂' : ¬RowLtS c b := fun h => by simp [(rowBefore_iff c b).mpr h] at h₂
        cases hb : c.before a with
        | false => rfl
        | true => exact absurd ((rowBefore_iff c a).mp hb) (not_lt_trans h₁' h₂'))
      (fun a b => by
        cases hb : b.before a with
        | false => rfl
        | true =>
          have := rowLt_asymm ((rowBefore_iff b a).mp hb)
          cases ha : a.before b with
          | false => rfl
          | true => exact absurd ((rowBefore_iff a b).mp ha) this)
      ups
  have hsort' : (ups.mergeSort fun a b => !b.before a).Pairwise fun a b => ¬RowLtS b a :=
    hsort.imp fun {a b} h hlt => by simp [(rowBefore_iff b a).mpr hlt] at h
  have hmem : ∀ t, t ∈ ups.mergeSort (fun a b => !b.before a) ↔ t ∈ ups := fun _ =>
    List.mem_mergeSort
  obtain ⟨hp, hm⟩ :=
    dedup_sorted RowLtS (fun _ _ _ => rowLt_trans) dedupStep (fun _ => rfl)
      (fun x y ys => by simp only [dedupStep, beq_iff_eq]) (ups.mergeSort fun a b => !b.before a)
      hsort'
      (fun a ha b hb h₁ h₂ =>
        key_inj (hvu a ((hmem a).mp ha)) (hvu b ((hmem b).mp hb)) (key_eq_of h₁ h₂))
  refine ⟨hp, fun r => ?_⟩
  rw [show
      dedupAdj (ups.mergeSort fun a b => !b.before a) =
        (ups.mergeSort fun a b => !b.before a).foldr dedupStep []
      from rfl,
    hm, hmem, ← hups, mem_ups, merged_iff, hall]

theorem rows_exact (v : Occurrence → Verdict) (file : String) (occs : List Occurrence)
    (rs : List Row) (hv : ∀ o ∈ occs, Valid (rowJsonS (rowOfS v file o))) :
    rows v file occs = rs ↔ RowsS v file occs rs := by
  constructor
  · rintro rfl
    exact rows_spec v file occs hv
  · intro h
    have hs := rows_spec v file occs hv
    exact
      sorted_unique_gen RowLtS rowLt_irrefl (fun _ _ => rowLt_asymm) _ _ hs.1 h.1 fun t =>
        (hs.2 t).trans (h.2 t).symm

/-! ## U12-C's bridge: membership without the premise, validity from B4's checks -/

theorem mem_dedupAdj {α : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List α) (t : α), t ∈ dedupAdj l ↔ t ∈ l
  | [], _ => Iff.rfl
  | x :: l, t => by
    have ih := mem_dedupAdj l
    show t ∈ dedupStep x (dedupAdj l) ↔ t ∈ x :: l
    generalize dedupAdj l = r at ih ⊢
    cases r with
    | nil =>
      have hl : t ∉ l := fun hs => by simpa using (ih t).mpr hs
      simp only [dedupStep, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun h => .inl h, fun h => h.resolve_right hl⟩
    | cons y ys =>
      by_cases hxy : x = y
      · subst hxy
        simp only [dedupStep, beq_self_eq_true, ↓reduceIte]
        constructor
        · intro h
          exact List.mem_cons_of_mem _ ((ih t).mp h)
        · intro h
          rcases List.mem_cons.mp h with rfl | h
          · exact List.mem_cons_self
          · exact (ih t).mpr h
      · have hb : (x == y) = false := by simpa using hxy
        simp only [dedupStep, hb, Bool.false_eq_true, ↓reduceIte]
        rw [List.mem_cons, ih t, List.mem_cons]

/-- L8's merged rows, each a member of `rows`, on every input (no validity premise). -/
theorem mem_rows (v : Occurrence → Verdict) (file : String) (occs : List Occurrence) (r : Row) :
    r ∈ rows v file occs ↔ MergedS v file occs r := by
  simp only [rows]
  rw [mem_dedupAdj, List.mem_mergeSort, mem_ups, merged_iff]

/-- Each occurrence's row has a row of `rows` equal to it but for the scope. -/
theorem twin_mem (v : Occurrence → Verdict) (file : String) (occs : List Occurrence) :
    ∀ o ∈ occs, ∃ r ∈ rows v file occs, r.norm = (rowOfS v file o).norm := by
  intro o ho
  by_cases hd :
    ∃ o' ∈ occs, SameS (rowOfS v file o') (rowOfS v file o) ∧ (rowOfS v file o').direct = true
  · refine ⟨(rowOfS v file o).norm, (mem_rows v file occs _).mpr ⟨⟨o, ho, ?_⟩, ?_⟩, rfl⟩
    · exact (same_iff _ _).mpr rfl
    · refine ⟨fun _ => ?_, fun _ => rfl⟩
      obtain ⟨o', ho', hs, hdd⟩ := hd
      exact ⟨o', ho', (same_iff _ _).mpr ((same_iff _ _).mp hs), hdd⟩
  · refine
      ⟨rowOfS v file o, (mem_rows v file occs _).mpr ⟨⟨o, ho, (same_iff _ _).mpr rfl⟩, ?_⟩, rfl⟩
    exact ⟨fun h => ⟨o, ho, (same_iff _ _).mpr rfl, h⟩, fun h => absurd h hd⟩

theorem depthList_strs (l : List String) :
    FvdepAudit.Json.Spec.depthList (l.map Value.str) = 0 := by
  induction l with
  | nil => rfl
  | cons s l ih => simp [FvdepAudit.Json.Spec.depthList, FvdepAudit.Json.Spec.depth, ih]

theorem keysList_strs (l : List String) :
    FvdepAudit.Json.Spec.keysAscendList (l.map Value.str) = true := by
  induction l with
  | nil => rfl
  | cons s l ih => simp [FvdepAudit.Json.Spec.keysAscendList, FvdepAudit.Json.Spec.keysAscend, ih]

/-- A row's object is J-valid exactly when its strings + integers fit (its depth + key order are
the shape's). -/
theorem valid_row_iff (r : Row) :
    Valid (rowJsonS r) ↔
      FvdepAudit.Json.Spec.stringsFit (rowJsonS r) = true ∧
        FvdepAudit.Json.Spec.intsFit (rowJsonS r) = true := by
  have hkeys :
    (["assumes", "coverage", "ecosystem", "lockfile", "operations", "package", "range", "resolved",
            "scope", "suggestions"] :
          List String).Pairwise
      (· < ·) := by
    decide
  have hops : (["proven", "total"] : List String).Pairwise (· < ·) := by decide
  have hshape :
    FvdepAudit.Json.Spec.depth (rowJsonS r) ≤ FvdepAudit.Json.Spec.maxDepth ∧
      FvdepAudit.Json.Spec.keysAscend (rowJsonS r) = true := by
    obtain ⟨e, p, s, d, ⟨c, o, a, g⟩, f⟩ := r
    rcases o with _ | ⟨k, n⟩ <;> rcases s with ⟨_ | x, cl⟩ | g' <;>
      simp [rowJsonS, FvdepAudit.Json.Spec.depth, FvdepAudit.Json.Spec.depthMembers,
        FvdepAudit.Json.Spec.keysAscend, FvdepAudit.Json.Spec.keysAscendMembers, depthList_strs,
        keysList_strs, FvdepAudit.Json.Spec.maxDepth, hkeys, hops]
  simp only [Valid, hshape, and_true]
  exact And.comm

/-! ## B4 -/

theorem stringsFitList_map (rs : List Row) :
    FvdepAudit.Json.Spec.stringsFitList (rs.map rowJsonS) =
      rs.all fun r => FvdepAudit.Json.Spec.stringsFit (rowJsonS r) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [FvdepAudit.Json.Spec.stringsFitList, ih]

theorem intsFitList_map (rs : List Row) :
    FvdepAudit.Json.Spec.intsFitList (rs.map rowJsonS) =
      rs.all fun r => FvdepAudit.Json.Spec.intsFit (rowJsonS r) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [FvdepAudit.Json.Spec.intsFitList, ih]

theorem intsFit_strs (l : List String) :
    FvdepAudit.Json.Spec.intsFitList (l.map Value.str) = true := by
  induction l with
  | nil => rfl
  | cons s l ih => simp [FvdepAudit.Json.Spec.intsFitList, FvdepAudit.Json.Spec.intsFit, ih]

theorem intsFit_row (r : Row) :
    FvdepAudit.Json.Spec.intsFit (rowJsonS r) =
      r.verdict.operations.all fun p =>
        p.1 ≤ FvdepCore.Json.maxInt && p.2 ≤ FvdepCore.Json.maxInt := by
  obtain ⟨e, p, s, d, ⟨c, o, a, g⟩, f⟩ := r
  have hm : FvdepCore.Json.maxInt = FvdepAudit.Json.Spec.maxInt := rfl
  rcases o with _ | ⟨k, n⟩ <;> rcases s with ⟨_ | x, cl⟩ | g' <;>
    simp [rowJsonS, FvdepAudit.Json.Spec.intsFit, FvdepAudit.Json.Spec.intsFitMembers, intsFit_strs,
      hm]

theorem passesCap_eq (acc : Nat) (rs : List Row) :
    passesCap acc rs =
      decide (reportCap < acc + (rs.map fun r => 1 + (print r.json).size).sum) := by
  induction rs generalizing acc with
  | nil => simp [passesCap]
  | cons r rs ih =>
    simp only [passesCap, ih, List.map_cons, List.sum_cons]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega

theorem canonicalList_len :
    ∀ xs : List Value,
      xs ≠ [] → (canonicalList xs).length + 1 = (xs.map fun x => 1 + (canonical x).length).sum
  | [], h => absurd rfl h
  | [x], _ => by
    simp [canonicalList]
    omega
  | x :: y :: ys, _ => by
    have ih := canonicalList_len (y :: ys) (List.cons_ne_nil _ _)
    simp only [canonicalList, List.length_append, List.length_cons, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

theorem result_len (rs : List Row) :
    (canonical (resultS rs)).length = 19 + (canonicalList (rs.map rowJsonS)).length := by
  have hd : (strText "dependencies").length = 14 := by decide
  simp only [resultS, canonical, canonicalMembers, List.length_cons, List.length_append,
    List.length_nil, hd]
  omega

theorem budget_exact (rs : List Row) : budget rs = budgetS rs := by
  have hs :
    (rs.all fun r => FvdepCore.Json.stringsFit r.json) =
      FvdepAudit.Json.Spec.stringsFit (resultS rs) := by
    simp only [resultS, FvdepAudit.Json.Spec.stringsFit, FvdepAudit.Json.Spec.stringsFitMembers,
      FvdepAudit.Json.Proof.stringsFit_eq_spec, json_eq, stringsFitList_map]
    have hk : ("dependencies".utf8ByteSize ≤ FvdepAudit.Json.Spec.maxStringBytes) = True := by
      simp only [eq_iff_iff, iff_true]
      decide
    simp [hk]
  have hi :
    (rs.all fun r =>
        r.verdict.operations.all fun p =>
          p.1 ≤ FvdepCore.Json.maxInt && p.2 ≤ FvdepCore.Json.maxInt) =
      FvdepAudit.Json.Spec.intsFit (resultS rs) := by
    simp only [resultS, FvdepAudit.Json.Spec.intsFit, FvdepAudit.Json.Spec.intsFitMembers,
      intsFitList_map, intsFit_row, Bool.and_true]
  have hz : passesCap 18 rs = decide (67108864 < (canonical (resultS rs)).length) := by
    rw [passesCap_eq, result_len]
    cases rs with
    | nil => rfl
    | cons r rs' =>
      have hl := canonicalList_len ((r :: rs').map rowJsonS) (by simp)
      have hsum :
        ((r :: rs').map fun r => 1 + (print r.json).size).sum =
          (canonicalList ((r :: rs').map rowJsonS)).length + 1 := by
        rw [hl, List.map_map]
        congr 1
        apply List.map_congr_left
        intro x _
        simp only [Function.comp_apply, print_size, json_eq]
      rw [hsum, Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      unfold reportCap
      omega
  simp only [budget, budgetS, hs, hi, hz]
  cases FvdepAudit.Json.Spec.stringsFit (resultS rs) <;>
    cases FvdepAudit.Json.Spec.intsFit (resultS rs) <;>
    simp

end FvdepAudit.Scan.Model.Proof

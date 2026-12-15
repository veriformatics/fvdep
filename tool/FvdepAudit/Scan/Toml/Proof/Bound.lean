import FvdepAudit.Scan.Toml.Proof.Doc

/-! B2's bounds on M's trees (`tomlBound`): an accepted file's tree has at most one node per input
byte + 1 (each node but an empty file's root table takes ≥ 1 character: a lemma per syntax relation,
summed over the statements through the table store) + at most 127 nested collections (= 2·64 − 1:
B2 counts an array of tables' path component once, the tree twice — its array + its element). -/

namespace FvdepAudit.Scan.Toml.Proof

open FvdepCore.Scan.Toml
open FvdepAudit.Scan.Toml.Spec

/-! ## Sums -/

theorem sum_map_add {α : Type} (a b : α → Nat) :
    ∀ l : List α, (l.map fun x => a x + b x).sum = (l.map a).sum + (l.map b).sum
  | [] => rfl
  | x :: l => by
    simp only [List.map_cons, List.sum_cons, sum_map_add a b l]
    omega

theorem sum_flatMap {α : Type} (L : α → List Nat) (g : Nat → Nat) :
    ∀ l : List α, ((l.flatMap L).map g).sum = (l.map fun x => ((L x).map g).sum).sum
  | [] => rfl
  | x :: l => by
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
      sum_flatMap L g l]

theorem sum_le_sum {α : Type} {a b : α → Nat} :
    ∀ {l : List α}, (∀ x ∈ l, a x ≤ b x) → (l.map a).sum ≤ (l.map b).sum
  | [], _ => Nat.le_refl _
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    have h1 := h x (List.mem_cons_self)
    have h2 := sum_le_sum (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

/-! ## Syntax: each node takes ≥ 1 character -/

mutual
theorem valP_nodes :
    ∀ {ml : Bool} {cs rest : List Char} {v : Value},
      ValP ml cs v rest → nodes v + rest.length ≤ cs.length
  | _, _, _, _, .str hs => by
    have := strP_length hs
    simp only [nodes]
    omega
  | _, _, _, _, .int hi => by
    have := intP_length hi
    simp only [nodes]
    omega
  | _, _, _, _, .true' => by
    simp only [nodes, List.length_cons]
    omega
  | _, _, _, _, .false' => by
    simp only [nodes, List.length_cons]
    omega
  | _, _, _, _, .arr hg he => by
    have h1 := gapP_length hg
    have h2 := elemsP_nodes he
    simp only [nodes, List.length_cons]
    omega
  | _, _, _, _, .tblEmpty hw => by
    have := wsP_length hw
    simp only [nodes, nodesMembers, List.length_cons] at *
    omega
  | _, _, _, _, .tbl hw hm _ => by
    have h1 := wsP_length hw
    have h2 := membersP_nodes hm
    simp only [nodes, List.length_cons]
    omega
theorem elemsP_nodes :
    ∀ {ml : Bool} {cs rest : List Char} {xs : List Value},
      ElemsP ml cs xs rest → nodesList xs + rest.length ≤ cs.length
  | _, _, _, _, .close => by
    simp only [nodesList, List.length_cons]
    omega
  | _, _, _, _, .last hv hg => by
    have h1 := valP_nodes hv
    have h2 := gapP_length hg
    simp only [nodesList, List.length_cons] at *
    omega
  | _, _, _, _, .cons hv hg hg' he => by
    have h1 := valP_nodes hv
    have h2 := gapP_length hg
    have h3 := gapP_length hg'
    have h4 := elemsP_nodes he
    simp only [nodesList, List.length_cons] at *
    omega
theorem membersP_nodes :
    ∀ {cs rest : List Char} {kvs : List (String × Value)},
      MembersP cs kvs rest → nodesMembers kvs + rest.length ≤ cs.length
  | _, _, _, .last hk hw => by
    have h1 := keyvalP_nodes hk
    have h2 := wsP_length hw
    simp only [nodesMembers, List.length_cons] at *
    omega
  | _, _, _, .cons hk hw hw' hm => by
    have h1 := keyvalP_nodes hk
    have h2 := wsP_length hw
    have h3 := wsP_length hw'
    have h4 := membersP_nodes hm
    simp only [nodesMembers, List.length_cons] at *
    omega
theorem keyvalP_nodes :
    ∀ {ml : Bool} {cs rest : List Char} {k : String} {v : Value},
      KeyvalP ml cs k v rest → nodes v + rest.length ≤ cs.length
  | _, _, _, _, _, .mk hk hw hw' hv => by
    have h1 := keyP_length hk
    have h2 := wsP_length hw
    have h3 := wsP_length hw'
    have h4 := valP_nodes hv
    simp only [List.length_cons] at h2
    omega
end

/-- A statement's new nodes, at most: a pair's value's; a header's one table per key, + an array
of tables' array. -/
def sw : Stmt → Nat
  | .kv _ v => nodes v
  | .table p => p.length
  | .aot p => p.length + 1

theorem exprP_weight {cs rest : List Char} {o : Option Stmt} (h : ExprP cs o rest) :
    (o.toList.map sw).sum + rest.length ≤ cs.length := by
  cases h with
  | blank hw ho =>
    have := wsP_length hw
    have := optCommentP_length ho
    simp only [Option.toList, List.map_nil, List.sum_nil]
    omega
  | kv hw hkv hw2 ho =>
    have := wsP_length hw
    have := keyvalP_nodes hkv
    have := wsP_length hw2
    have := optCommentP_length ho
    simp only [Option.toList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sw]
    omega
  | table hw hw1 hkp hw3 ho =>
    have := wsP_length hw
    have := wsP_length hw1
    have := keyPathP_length hkp
    have := wsP_length hw3
    have := optCommentP_length ho
    simp only [Option.toList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sw,
      List.length_cons] at *
    omega
  | aot hw hw1 hkp hw3 ho =>
    have := wsP_length hw
    have := wsP_length hw1
    have := keyPathP_length hkp
    have := wsP_length hw3
    have := optCommentP_length ho
    simp only [Option.toList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sw,
      List.length_cons] at *
    omega

theorem tomlP_weight {cs : List Char} {stmts : List Stmt} (h : TomlP cs stmts) :
    (stmts.map sw).sum ≤ cs.length := by
  induction h with
  | last he =>
    have := exprP_weight he
    simp only [List.length_nil] at this
    omega
  | more he hn _ ih =>
    have h1 := exprP_weight he
    have h2 := newlineP_length hn
    rw [List.map_append, List.sum_append]
    omega

theorem length_le_size : ∀ cs : List Char, cs.length ≤ cs.utf8Encode.size
  | [] => Nat.zero_le _
  | c :: cs => by
    have ih := length_le_size cs
    have hc := Char.utf8Size_pos c
    rw [List.utf8Encode_cons, ByteArray.size_append, List.utf8Encode_singleton,
      List.size_toByteArray, String.length_utf8EncodeChar, List.length_cons]
    omega

/-! ## The table store's weight + shape -/

/-- An entry's own nodes beside its target tables: an array of tables' array, a value's nodes. -/
def entryW : Spec.Entry → Nat
  | .tab _ => 0
  | .aot _ => 1
  | .val v => nodes v

/-- An entry's target tables. -/
def targets : Spec.Entry → List Nat
  | .tab id => [id]
  | .aot ids => ids
  | .val _ => []

/-- A table's own nodes: itself + its entries'. -/
def tableW (x : Spec.Table) : Nat := 1 + (x.entries.map fun e => entryW e.2).sum

/-- A table's target tables, in entry order. -/
def tableTargets (x : Spec.Table) : List Nat := x.entries.flatMap fun e => targets e.2

/-- The tables' own nodes. -/
def storeW (ts : List Spec.Table) : Nat := (ts.map tableW).sum

/-- Every table's targets. -/
def allTargets (ts : List Spec.Table) : List Nat := ts.flatMap tableTargets

/-- The store's shape: unique keys per table; the root + the entries' targets name every table
exactly once (no sharing, nothing out of range). -/
structure Base (ts : List Spec.Table) : Prop where
  keys : ∀ (i : Nat), ((tableAt ts i).entries.map Prod.fst).Nodup
  perm : List.Perm (0 :: allTargets ts) (List.range ts.length)

/-- Depth labels: the root 0, each target one more than its table, an array of tables nonempty, a
value within B2's budget at its table's label. -/
structure Labeled (ts : List Spec.Table) (sd : Nat → Nat) : Prop where
  le : ∀ (i : Nat), sd i ≤ 63
  root : sd 0 = 0
  tgt :
    ∀ (i : Nat) (e : String × Spec.Entry),
      e ∈ (tableAt ts i).entries → ∀ (j : Nat), j ∈ targets e.2 → sd j = sd i + 1
  aotNe :
    ∀ (i : Nat) (k : String) (ids : List Nat),
      (k, Spec.Entry.aot ids) ∈ (tableAt ts i).entries → ids ≠ []
  val :
    ∀ (i : Nat) (k : String) (v : Value),
      (k, Spec.Entry.val v) ∈ (tableAt ts i).entries → 1 + sd i + vdepth v ≤ 64

/-- The fold's invariant at `DepthOK`'s current depth `d`. -/
def Good (s : State) (d : Nat) : Prop :=
  Base s.tables ∧ s.cur < s.tables.length ∧ ∃ sd, Labeled s.tables sd ∧ sd s.cur = d

/-! ## Tables by index -/

theorem tableAt_ge {ts : List Spec.Table} {i : Nat} (h : ts.length ≤ i) :
    tableAt ts i = ⟨[], false⟩ := by
  unfold tableAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
  rfl

theorem tableAt_mem {ts : List Spec.Table} {i : Nat} (h : i < ts.length) : tableAt ts i ∈ ts := by
  unfold tableAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  exact List.getElem_mem h

theorem tableAt_mod {ts : List Spec.Table} {t : Nat} {f : Spec.Table → Spec.Table}
    (ht : t < ts.length) (i : Nat) :
    tableAt (ts.modify t f) i = if i = t then f (tableAt ts t) else tableAt ts i := by
  simp only [tableAt, List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases hi : i = t
  · subst hi
    simp [List.getElem?_eq_getElem ht]
  · have hti : ¬t = i := Ne.symm hi
    simp only [hi, hti, ↓reduceIte]
    cases ts[i]? <;> rfl

theorem tableAt_push {ts : List Spec.Table} {x : Spec.Table} (i : Nat) :
    tableAt (ts ++ [x]) i =
      if i < ts.length then tableAt ts i else if i = ts.length then x else ⟨[], false⟩ := by
  by_cases h1 : i < ts.length
  · simp only [tableAt, List.getD_eq_getElem?_getD, List.getElem?_append_left h1, h1, ↓reduceIte]
  · by_cases h2 : i = ts.length
    · subst h2
      simp [tableAt, List.getD_eq_getElem?_getD]
    · simp only [h1, h2, ↓reduceIte]
      exact
        tableAt_ge
          (by
            simp only [List.length_append, List.length_cons, List.length_nil]; omega)

theorem tableAt_new {ts : List Spec.Table} {t : Nat} {f : Spec.Table → Spec.Table} {x : Spec.Table}
    (ht : t < ts.length) (i : Nat) :
    tableAt (ts.modify t f ++ [x]) i =
      if i = t then f (tableAt ts t) else if i = ts.length then x else tableAt ts i := by
  rw [tableAt_push, List.length_modify, tableAt_mod ht]
  by_cases hi : i = t
  · subst hi
    simp [ht]
  · by_cases hn : i = ts.length
    · subst hn
      simp [hi]
    · by_cases hl : i < ts.length
      · simp [hi, hn, hl]
      · simp only [hi, hn, hl, ↓reduceIte]
        exact (tableAt_ge (Nat.le_of_not_lt hl)).symm

theorem lookup_mem {β : Type} {k : String} {b : β} :
    ∀ {l : List (String × β)}, l.lookup k = some b → (k, b) ∈ l
  | [], h => by simp at h
  | (a, c) :: l, h => by
    simp only [List.lookup_cons] at h
    cases hka : k == a with
    | true =>
      simp only [hka, Option.some.injEq] at h
      have e : k = a := by simpa using hka
      subst e
      subst h
      exact List.mem_cons_self
    | false =>
      simp only [hka] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

theorem lookup_none_mem {β : Type} {k : String} :
    ∀ {l : List (String × β)}, l.lookup k = none → k ∉ l.map Prod.fst
  | [], _ => by simp
  | (a, c) :: l, h => by
    simp only [List.lookup_cons] at h
    cases hka : k == a with
    | true => simp [hka] at h
    | false =>
      simp only [hka] at h
      have hne : k ≠ a := by simpa using hka
      simp only [List.map_cons, List.mem_cons, not_or]
      exact ⟨hne, lookup_none_mem h⟩

theorem target_lt {ts : List Spec.Table} (hb : Base ts) {i : Nat} {e : String × Spec.Entry}
    (he : e ∈ (tableAt ts i).entries) {j : Nat} (hj : j ∈ targets e.2) : j < ts.length := by
  by_cases hi : i < ts.length
  · have hm : j ∈ 0 :: allTargets ts :=
      List.mem_cons_of_mem _
        (List.mem_flatMap.2 ⟨_, tableAt_mem hi, List.mem_flatMap.2 ⟨e, he, hj⟩⟩)
    exact List.mem_range.1 (hb.perm.mem_iff.1 hm)
  · rw [tableAt_ge (Nat.le_of_not_lt hi)] at he
    simp at he

theorem tableTargets_mem {x : Spec.Table} {e : String × Spec.Entry} (he : e ∈ x.entries) {j : Nat}
    (hj : j ∈ targets e.2) : j ∈ tableTargets x := List.mem_flatMap.2 ⟨e, he, hj⟩

/-! ## The store under a change of one table -/

theorem allTargets_modify {f : Spec.Table → Spec.Table} {E : List Nat} :
    ∀ {ts : List Spec.Table} {t : Nat},
      t < ts.length →
        List.Perm (tableTargets (f (tableAt ts t))) (tableTargets (tableAt ts t) ++ E) →
        List.Perm (allTargets (ts.modify t f)) (allTargets ts ++ E)
  | [], _, h, _ => by simp at h
  | a :: ts, 0, _, hf => by
    simp only [List.modify_zero_cons, allTargets, List.flatMap_cons]
    have ha : tableAt (a :: ts) 0 = a := rfl
    rw [ha] at hf
    refine (hf.append_right _).trans ?_
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  | a :: ts, t + 1, h, hf => by
    simp only [List.modify_succ_cons, allTargets, List.flatMap_cons]
    have ha : tableAt (a :: ts) (t + 1) = tableAt ts t := by simp [tableAt]
    rw [ha] at hf
    have ih :=
      allTargets_modify (ts := ts) (t := t)
        (by
          simp at h; omega)
        hf
    unfold allTargets at ih
    rw [List.append_assoc]
    exact List.Perm.append_left _ ih

theorem storeW_modify {f : Spec.Table → Spec.Table} :
    ∀ {ts : List Spec.Table} {t : Nat},
      t < ts.length →
        storeW (ts.modify t f) + tableW (tableAt ts t) = storeW ts + tableW (f (tableAt ts t))
  | [], _, h => by simp at h
  | a :: ts, 0, _ => by
    simp only [List.modify_zero_cons, storeW, List.map_cons, List.sum_cons]
    have ha : tableAt (a :: ts) 0 = a := rfl
    rw [ha]
    omega
  | a :: ts, t + 1, h => by
    simp only [List.modify_succ_cons, storeW, List.map_cons, List.sum_cons]
    have ha : tableAt (a :: ts) (t + 1) = tableAt ts t := by simp [tableAt]
    rw [ha]
    have ih :=
      storeW_modify (f := f) (ts := ts) (t := t)
        (by
          simp at h; omega)
    unfold storeW at ih
    omega

/-- A change of table `t`'s entries + one new empty table (`n` = the old count) that adds
exactly target `n` to `t` + `w` own nodes keeps the shape; labels extend by `n` ↦ `sd t + 1`. -/
theorem newTable {ts : List Spec.Table} {sd : Nat → Nat} {t w : Nat} {f : Spec.Table → Spec.Table}
    (b : Bool) (hb : Base ts) (hl : Labeled ts sd) (ht : t < ts.length) (hs : sd t + 1 ≤ 63)
    (hK : ((f (tableAt ts t)).entries.map Prod.fst).Nodup)
    (hT : List.Perm (tableTargets (f (tableAt ts t))) (tableTargets (tableAt ts t) ++ [ts.length]))
    (hW : tableW (f (tableAt ts t)) = tableW (tableAt ts t) + w)
    (hJ :
      ∀ e ∈ (f (tableAt ts t)).entries,
        ∀ j ∈ targets e.2, j ∈ tableTargets (tableAt ts t) ∨ j = ts.length)
    (hV :
      ∀ k v,
        (k, Spec.Entry.val v) ∈ (f (tableAt ts t)).entries →
          (k, Spec.Entry.val v) ∈ (tableAt ts t).entries)
    (hA :
      ∀ k ids,
        (k, Spec.Entry.aot ids) ∈ (f (tableAt ts t)).entries →
          ids ≠ [] ∨ (k, Spec.Entry.aot ids) ∈ (tableAt ts t).entries) :
    Base (ts.modify t f ++ [⟨[], b⟩]) ∧
      storeW (ts.modify t f ++ [⟨[], b⟩]) = storeW ts + w + 1 ∧
      (ts.modify t f ++ [(⟨[], b⟩ : Spec.Table)]).length = ts.length + 1 ∧
      Labeled (ts.modify t f ++ [⟨[], b⟩]) (fun i => if i = ts.length then sd t + 1 else sd i) := by
  have hne : t ≠ ts.length := Nat.ne_of_lt ht
  have hold :
    ∀ i (e : String × Spec.Entry), e ∈ (tableAt ts i).entries → ∀ j ∈ targets e.2, j ≠ ts.length :=
    fun i e he j hj => Nat.ne_of_lt (target_lt hb he hj)
  refine
    ⟨⟨?_, ?_⟩, ?_,
      (by
        rw [List.length_append, List.length_modify]; rfl),
      ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i
    rw [tableAt_new ht]
    split
    · exact hK
    · split
      · exact List.nodup_nil
      · exact hb.keys i
  · have h1 : allTargets (ts.modify t f ++ [⟨[], b⟩]) = allTargets (ts.modify t f) := by
      simp [allTargets, tableTargets]
    rw [h1, List.length_append, List.length_modify, List.length_singleton, List.range_succ]
    have h2 := allTargets_modify ht hT
    have h3 :
      List.Perm (0 :: (allTargets ts ++ [ts.length])) (List.range ts.length ++ [ts.length]) := by
      rw [← List.cons_append]
      exact hb.perm.append_right _
    exact (h2.cons 0).trans h3
  · have h1 := storeW_modify (f := f) ht
    have h2 : storeW (ts.modify t f ++ [⟨[], b⟩]) = storeW (ts.modify t f) + 1 := by
      simp [storeW, tableW]
    rw [h2]
    omega
  · intro i
    show (if i = ts.length then sd t + 1 else sd i) ≤ 63
    split
    · exact hs
    · exact hl.le i
  · have h0 : ¬(0 : Nat) = ts.length := by omega
    show (if (0 : Nat) = ts.length then sd t + 1 else sd 0) = 0
    simp only [h0, ↓reduceIte]
    exact hl.root
  · intro i e he j hj
    show (if j = ts.length then sd t + 1 else sd j) = (if i = ts.length then sd t + 1 else sd i) + 1
    rw [tableAt_new ht] at he
    by_cases hit : i = t
    · rw [hit] at he ⊢
      simp only [↓reduceIte] at he
      simp only [hne, ↓reduceIte]
      rcases hJ e he j hj with hj' | hj'
      · obtain ⟨e0, he0, hj0⟩ := List.mem_flatMap.1 hj'
        simp only [hold t e0 he0 j hj0, ↓reduceIte]
        exact hl.tgt t e0 he0 j hj0
      · subst hj'
        simp only [↓reduceIte]
    · simp only [hit, ↓reduceIte] at he
      by_cases hin : i = ts.length
      · simp only [hin, ↓reduceIte] at he
        simp at he
      · simp only [hin, ↓reduceIte] at he ⊢
        simp only [hold i e he j hj, ↓reduceIte]
        exact hl.tgt i e he j hj
  · intro i k ids he
    rw [tableAt_new ht] at he
    by_cases hit : i = t
    · rw [hit] at he
      simp only [↓reduceIte] at he
      rcases hA k ids he with h | h
      · exact h
      · exact hl.aotNe t k ids h
    · simp only [hit, ↓reduceIte] at he
      by_cases hin : i = ts.length
      · simp only [hin, ↓reduceIte] at he
        simp at he
      · simp only [hin, ↓reduceIte] at he
        exact hl.aotNe i k ids he
  · intro i k v he
    show 1 + (if i = ts.length then sd t + 1 else sd i) + vdepth v ≤ 64
    rw [tableAt_new ht] at he
    by_cases hit : i = t
    · rw [hit] at he ⊢
      simp only [↓reduceIte] at he
      simp only [hne, ↓reduceIte]
      exact hl.val t k v (hV k v he)
    · simp only [hit, ↓reduceIte] at he
      by_cases hin : i = ts.length
      · simp only [hin, ↓reduceIte] at he
        simp at he
      · simp only [hin, ↓reduceIte] at he ⊢
        exact hl.val i k v he

theorem addNew {ts : List Spec.Table} {sd : Nat → Nat} {t : Nat} {k : String} {e : Spec.Entry}
    (b : Bool) (hb : Base ts) (hl : Labeled ts sd) (ht : t < ts.length) (hs : sd t + 1 ≤ 63)
    (hn : entryAt ts t k = none) (hT : targets e = [ts.length]) (hV : ∀ v, e ≠ .val v)
    (hA : ∀ ids, e = .aot ids → ids ≠ []) :
    Base (addEntry ts t k e ++ [⟨[], b⟩]) ∧
      storeW (addEntry ts t k e ++ [⟨[], b⟩]) = storeW ts + entryW e + 1 ∧
      (addEntry ts t k e ++ [(⟨[], b⟩ : Spec.Table)]).length = ts.length + 1 ∧
      Labeled (addEntry ts t k e ++ [⟨[], b⟩])
        (fun i => if i = ts.length then sd t + 1 else sd i) := by
  unfold addEntry
  apply newTable b hb hl ht hs
  · simp only [List.map_append, List.map_cons, List.map_nil]
    exact
      (List.perm_append_singleton _ _).nodup_iff.2
        (List.nodup_cons.2 ⟨lookup_none_mem hn, hb.keys t⟩)
  · simp only [tableTargets, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, hT]
    exact List.Perm.refl _
  · simp only [tableW, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil]
    omega
  · intro e' he' j hj
    simp only [List.mem_append, List.mem_singleton] at he'
    rcases he' with he' | rfl
    · exact .inl (tableTargets_mem he' hj)
    · rw [hT] at hj
      exact .inr (List.mem_singleton.1 hj)
  · intro k' v he'
    simp only [List.mem_append, List.mem_singleton] at he'
    rcases he' with he' | he'
    · exact he'
    · simp only [Prod.mk.injEq] at he'
      exact absurd he'.2.symm (hV v)
  · intro k' ids he'
    simp only [List.mem_append, List.mem_singleton] at he'
    rcases he' with he' | he'
    · exact .inr he'
    · simp only [Prod.mk.injEq] at he'
      exact .inl (hA ids he'.2.symm)

theorem kvAdd {ts : List Spec.Table} {sd : Nat → Nat} {t : Nat} {k : String} {v : Value}
    (hb : Base ts) (hl : Labeled ts sd) (ht : t < ts.length) (hn : entryAt ts t k = none)
    (hv : 1 + sd t + vdepth v ≤ 64) :
    Base (addEntry ts t k (.val v)) ∧
      storeW (addEntry ts t k (.val v)) = storeW ts + nodes v ∧
      (addEntry ts t k (.val v)).length = ts.length ∧ Labeled (addEntry ts t k (.val v)) sd := by
  unfold addEntry
  refine ⟨⟨?_, ?_⟩, ?_, List.length_modify _ _ _, ⟨hl.le, hl.root, ?_, ?_, ?_⟩⟩
  · intro i
    rw [tableAt_mod ht]
    split
    · simp only [List.map_append, List.map_cons, List.map_nil]
      exact
        (List.perm_append_singleton _ _).nodup_iff.2
          (List.nodup_cons.2 ⟨lookup_none_mem hn, hb.keys t⟩)
    · exact hb.keys i
  · have h2 :=
      allTargets_modify (E := []) (f := fun x =>
        { x with entries := x.entries ++ [(k, Spec.Entry.val v)] }) ht
        (by simp [tableTargets, targets])
    rw [List.append_nil] at h2
    rw [List.length_modify]
    exact (h2.cons 0).trans hb.perm
  · have h1 :=
      storeW_modify (f := fun x => { x with entries := x.entries ++ [(k, Spec.Entry.val v)] }) ht
    simp only [tableW, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, entryW] at h1
    omega
  · intro i e he j hj
    rw [tableAt_mod ht] at he
    by_cases hit : i = t
    · rw [hit] at he ⊢
      simp only [↓reduceIte, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hl.tgt t e he j hj
      · simp [targets] at hj
    · simp only [hit, ↓reduceIte] at he
      exact hl.tgt i e he j hj
  · intro i k' ids he
    rw [tableAt_mod ht] at he
    by_cases hit : i = t
    · rw [hit] at he
      simp only [↓reduceIte, List.mem_append, List.mem_singleton, Prod.mk.injEq] at he
      rcases he with he | he
      · exact hl.aotNe t k' ids he
      · cases he.2
    · simp only [hit, ↓reduceIte] at he
      exact hl.aotNe i k' ids he
  · intro i k' v' he
    rw [tableAt_mod ht] at he
    by_cases hit : i = t
    · rw [hit] at he ⊢
      simp only [↓reduceIte, List.mem_append, List.mem_singleton, Prod.mk.injEq] at he
      rcases he with he | he
      · exact hl.val t k' v' he
      · have e2 : v' = v := Spec.Entry.val.inj he.2
        rw [e2]
        exact hv
    · simp only [hit, ↓reduceIte] at he
      exact hl.val i k' v' he

theorem explicitSet {ts : List Spec.Table} {sd : Nat → Nat} {id : Nat} (hb : Base ts)
    (hl : Labeled ts sd) (hid : id < ts.length) :
    Base (ts.modify id fun x => { x with explicit := true }) ∧
      storeW (ts.modify id fun x => { x with explicit := true }) = storeW ts ∧
      (ts.modify id fun x => { x with explicit := true }).length = ts.length ∧
      Labeled (ts.modify id fun x => { x with explicit := true }) sd := by
  have he :
    ∀ i,
      (tableAt (ts.modify id fun x => { x with explicit := true }) i).entries =
        (tableAt ts i).entries := by
    intro i
    rw [tableAt_mod hid]
    by_cases h : i = id
    · rw [h]
      simp
    · simp [h]
  refine
    ⟨⟨fun i => by
        rw [he]; exact hb.keys i, ?_⟩,
      ?_, List.length_modify _ _ _,
      ⟨hl.le, hl.root, fun i e h => hl.tgt i e (he i ▸ h), fun i k ids h =>
        hl.aotNe i k ids (he i ▸ h), fun i k v h => hl.val i k v (he i ▸ h)⟩⟩
  · have h2 :=
      allTargets_modify (E := []) (f := fun x => { x with explicit := true }) hid
        (by simp [tableTargets])
    rw [List.append_nil] at h2
    rw [List.length_modify]
    exact (h2.cons 0).trans hb.perm
  · have h1 := storeW_modify (f := fun x => { x with explicit := true }) hid
    simp only [tableW] at h1
    omega

/-- `[[p]]`'s update of an existing array of tables, on a table's entries: the one entry of key
`k` gains target `n`; keys, own nodes + every other entry stay. -/
theorem aot_map {k : String} {ids : List Nat} {n : Nat} :
    ∀ {l : List (String × Spec.Entry)},
      (l.map Prod.fst).Nodup →
        l.lookup k = some (.aot ids) →
        (l.map fun e => if e.1 = k then (k, Spec.Entry.aot (ids ++ [n])) else e).map Prod.fst =
            l.map Prod.fst ∧
          List.Perm
            ((l.map fun e => if e.1 = k then (k, Spec.Entry.aot (ids ++ [n])) else e).flatMap
              fun e => targets e.2)
            ((l.flatMap fun e => targets e.2) ++ [n]) ∧
          ((l.map fun e => if e.1 = k then (k, Spec.Entry.aot (ids ++ [n])) else e).map fun e =>
                entryW e.2).sum =
            (l.map fun e => entryW e.2).sum ∧
          ∀ e ∈ (l.map fun e => if e.1 = k then (k, Spec.Entry.aot (ids ++ [n])) else e),
            e ∈ l ∨ e = (k, Spec.Entry.aot (ids ++ [n]))
  | [], _, h => by simp at h
  | (a, b) :: l, hn, h => by
    simp only [List.lookup_cons] at h
    simp only [List.map_cons, List.nodup_cons] at hn
    by_cases hak : a = k
    · subst hak
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst h
      have hmap := map_ite_none (Y := Spec.Entry.aot (ids ++ [n])) hn.1
      simp only [List.map_cons, ↓reduceIte, hmap]
      refine ⟨trivial, ?_, ?_, ?_⟩
      · simp only [List.flatMap_cons, targets]
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm
      · simp [entryW]
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact .inr rfl
        · exact .inl (List.mem_cons_of_mem _ he)
    · have hka : (k == a) = false := beq_eq_false_iff_ne.2 (Ne.symm hak)
      simp only [hka] at h
      obtain ⟨h1, h2, h3, h4⟩ := aot_map hn.2 h
      simp only [List.map_cons, hak, ↓reduceIte]
      refine ⟨by rw [h1], ?_, by simp only [List.sum_cons, h3], ?_⟩
      · simp only [List.flatMap_cons]
        rw [List.append_assoc]
        exact List.Perm.append_left _ h2
      · intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact .inl List.mem_cons_self
        · rcases h4 e he with h | h
          · exact .inl (List.mem_cons_of_mem _ h)
          · exact .inr h

/-! ## Header steps -/

theorem stepS_bound {ts : List Spec.Table} {sd : Nat → Nat} {t : Nat} {k : String}
    {r : List Spec.Table × Nat} (hb : Base ts) (hl : Labeled ts sd) (ht : t < ts.length)
    (hs : sd t + 1 ≤ 63) (h : stepS ts t k = some r) :
    Base r.1 ∧
      r.2 < r.1.length ∧
      (∃ sd', Labeled r.1 sd' ∧ sd' r.2 = sd t + 1) ∧ storeW r.1 ≤ storeW ts + 1 := by
  unfold stepS at h
  cases he : entryAt ts t k with
  | none =>
    simp only [he, Option.some.injEq] at h
    subst h
    obtain ⟨hb1, hw1, hn1, hl1⟩ :=
      addNew (e := .tab ts.length) false hb hl ht hs he rfl (by simp) (by simp)
    refine ⟨hb1, ?_, ⟨_, hl1, by simp⟩, ?_⟩
    · dsimp only
      rw [hn1]
      omega
    · dsimp only
      rw [hw1]
      simp [entryW]
  | some en =>
    cases en with
    | tab id =>
      simp only [he, Option.some.injEq] at h
      subst h
      have hmem := lookup_mem he
      exact
        ⟨hb, target_lt hb hmem (by simp [targets]),
          ⟨sd, hl, hl.tgt t _ hmem id (by simp [targets])⟩, Nat.le_succ _⟩
    | aot ids =>
      simp only [he, Option.map_eq_some_iff] at h
      obtain ⟨id, hid, rfl⟩ := h
      have hmem := lookup_mem he
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 hid
      have hj : id ∈ targets (Spec.Entry.aot (ys ++ [id])) := by simp [targets]
      exact ⟨hb, target_lt hb hmem hj, ⟨sd, hl, hl.tgt t _ hmem id hj⟩, Nat.le_succ _⟩
    | val v => simp [he] at h

theorem defineS_bound {ts : List Spec.Table} {sd : Nat → Nat} {t : Nat} {k : String}
    {r : List Spec.Table × Nat} (hb : Base ts) (hl : Labeled ts sd) (ht : t < ts.length)
    (hs : sd t + 1 ≤ 63) (h : defineS ts t k = some r) :
    Base r.1 ∧
      r.2 < r.1.length ∧
      (∃ sd', Labeled r.1 sd' ∧ sd' r.2 = sd t + 1) ∧ storeW r.1 ≤ storeW ts + 1 := by
  unfold defineS at h
  cases he : entryAt ts t k with
  | none =>
    simp only [he, Option.some.injEq] at h
    subst h
    obtain ⟨hb1, hw1, hn1, hl1⟩ :=
      addNew (e := .tab ts.length) true hb hl ht hs he rfl (by simp) (by simp)
    refine ⟨hb1, ?_, ⟨_, hl1, by simp⟩, ?_⟩
    · dsimp only
      rw [hn1]
      omega
    · dsimp only
      rw [hw1]
      simp [entryW]
  | some en =>
    cases en with
    | tab id =>
      simp only [he] at h
      split at h
      · cases h
      · simp only [Option.some.injEq] at h
        subst h
        have hmem := lookup_mem he
        have hj : id ∈ targets (Spec.Entry.tab id) := by simp [targets]
        have hid := target_lt hb hmem hj
        obtain ⟨hb1, hw1, hn1, hl1⟩ := explicitSet hb hl hid
        refine ⟨hb1, ?_, ⟨sd, hl1, hl.tgt t _ hmem id hj⟩, ?_⟩
        · dsimp only
          rw [hn1]
          exact hid
        · dsimp only
          rw [hw1]
          omega
    | aot ids => simp [he] at h
    | val v => simp [he] at h

theorem appendS_bound {ts : List Spec.Table} {sd : Nat → Nat} {t : Nat} {k : String}
    {r : List Spec.Table × Nat} (hb : Base ts) (hl : Labeled ts sd) (ht : t < ts.length)
    (hs : sd t + 1 ≤ 63) (h : appendS ts t k = some r) :
    Base r.1 ∧
      r.2 < r.1.length ∧
      (∃ sd', Labeled r.1 sd' ∧ sd' r.2 = sd t + 1) ∧ storeW r.1 ≤ storeW ts + 2 := by
  unfold appendS at h
  cases he : entryAt ts t k with
  | none =>
    simp only [he, Option.some.injEq] at h
    subst h
    obtain ⟨hb1, hw1, hn1, hl1⟩ :=
      addNew (e := .aot [ts.length]) true hb hl ht hs he rfl (by simp) (by simp)
    refine ⟨hb1, ?_, ⟨_, hl1, by simp⟩, ?_⟩
    · dsimp only
      rw [hn1]
      omega
    · dsimp only
      rw [hw1]
      simp [entryW]
  | some en =>
    cases en with
    | aot ids =>
      simp only [he, Option.some.injEq] at h
      subst h
      have hmem := lookup_mem he
      obtain ⟨h1, h2, h3, h4⟩ := aot_map (n := ts.length) (hb.keys t) he
      obtain ⟨hb1, hw1, hn1, hl1⟩ :=
        newTable (w := 0) (f := fun x =>
          { x with
            entries :=
              x.entries.map fun e =>
                if e.1 = k then (k, Spec.Entry.aot (ids ++ [ts.length])) else e })
          true hb hl ht hs
          (by
            simp only [h1]; exact hb.keys t)
          h2 (by simp only [tableW, h3, Nat.add_zero])
          (by
            intro e' he' j hj
            rcases h4 e' he' with he' | rfl
            · exact .inl (tableTargets_mem he' hj)
            · simp only [targets, List.mem_append, List.mem_singleton] at hj
              rcases hj with hj | hj
              · exact .inl (tableTargets_mem hmem (by simpa [targets] using hj))
              · exact .inr hj)
          (by
            intro k' v he'
            rcases h4 _ he' with he' | he'
            · exact he'
            · simp only [Prod.mk.injEq] at he'
              cases he'.2)
          (by
            intro k' ids' he'
            rcases h4 _ he' with he' | he'
            · exact .inr he'
            · simp only [Prod.mk.injEq, Spec.Entry.aot.injEq] at he'
              rw [he'.2]
              exact .inl (by simp))
      refine ⟨hb1, ?_, ⟨_, hl1, by simp⟩, ?_⟩
      · dsimp only
        rw [hn1]
        omega
      · dsimp only
        rw [hw1]
        omega
    | tab id => simp [he] at h
    | val v => simp [he] at h

theorem walkS_bound :
    ∀ (ks : List String) {ts : List Spec.Table} {sd : Nat → Nat} {t : Nat}
      {r : List Spec.Table × Nat},
      Base ts →
        Labeled ts sd →
        t < ts.length →
        sd t + ks.length ≤ 63 →
        walkS ts t ks = some r →
        Base r.1 ∧
          r.2 < r.1.length ∧
          (∃ sd', Labeled r.1 sd' ∧ sd' r.2 = sd t + ks.length) ∧ storeW r.1 ≤ storeW ts + ks.length
  | [], ts, sd, t, r, hb, hl, ht, _, h => by
    simp only [walkS, Option.some.injEq] at h
    subst h
    exact ⟨hb, ht, ⟨sd, hl, rfl⟩, Nat.le_refl _⟩
  | k :: ks, ts, sd, t, r, hb, hl, ht, hs, h => by
    simp only [walkS, Option.bind_eq_some_iff] at h
    obtain ⟨q, hq, hw⟩ := h
    simp only [List.length_cons] at hs
    obtain ⟨hb1, ht1, ⟨sd1, hl1, hsd1⟩, hw1⟩ := stepS_bound hb hl ht (by omega) hq
    obtain ⟨hb2, ht2, ⟨sd2, hl2, hsd2⟩, hw2⟩ := walkS_bound ks hb1 hl1 ht1 (by omega) hw
    refine ⟨hb2, ht2, ⟨sd2, hl2, ?_⟩, ?_⟩
    · simp only [List.length_cons]
      omega
    · simp only [List.length_cons]
      omega

theorem headerS_bound {ts : List Spec.Table} {sd : Nat → Nat} {p : List String} {c : Nat}
    {last : List Spec.Table → Nat → String → Option (List Spec.Table × Nat)}
    {r : List Spec.Table × Nat} (hb : Base ts) (hl : Labeled ts sd) (h0 : 0 < ts.length)
    (hp : p.length ≤ 63)
    (hlast :
      ∀ {ts : List Spec.Table} {sd : Nat → Nat} {t : Nat} {k : String} {r : List Spec.Table × Nat},
        Base ts →
          Labeled ts sd →
          t < ts.length →
          sd t + 1 ≤ 63 →
          last ts t k = some r →
          Base r.1 ∧
            r.2 < r.1.length ∧
            (∃ sd', Labeled r.1 sd' ∧ sd' r.2 = sd t + 1) ∧ storeW r.1 ≤ storeW ts + c)
    (h : headerS ts p last = some r) :
    Base r.1 ∧
      r.2 < r.1.length ∧
      (∃ sd', Labeled r.1 sd' ∧ sd' r.2 = p.length) ∧
      storeW r.1 + 1 ≤ storeW ts + p.length + c := by
  unfold headerS at h
  have hlen : p.reverse.length = p.length := List.length_reverse
  cases hr : p.reverse with
  | nil => simp [hr] at h
  | cons k pre =>
    simp only [hr, Option.bind_eq_some_iff] at h
    obtain ⟨q, hq, hlq⟩ := h
    rw [hr, List.length_cons] at hlen
    obtain ⟨hb1, ht1, ⟨sd1, hl1, hsd1⟩, hw1⟩ :=
      walkS_bound pre.reverse hb hl h0
        (by
          rw [hl.root, List.length_reverse]; omega)
        hq
    rw [hl.root, List.length_reverse] at hsd1
    rw [List.length_reverse] at hw1
    obtain ⟨hb2, ht2, ⟨sd2, hl2, hsd2⟩, hw2⟩ := hlast hb1 hl1 ht1 (by omega) hlq
    exact ⟨hb2, ht2, ⟨sd2, hl2, by omega⟩, by omega⟩

/-! ## Statements -/

theorem kv_good {s s1 : State} {d : Nat} {k : String} {v : Value} (hg : Good s d)
    (hd : 1 + d + vdepth v ≤ 64) (h : applyS s (.kv k v) = some s1) :
    Good s1 d ∧ storeW s1.tables ≤ storeW s.tables + nodes v := by
  obtain ⟨hb, ht, sd, hl, hsd⟩ := hg
  simp only [applyS] at h
  cases he : entryAt s.tables s.cur k with
  | some _ => simp [he] at h
  | none =>
    simp only [he, Option.some.injEq] at h
    subst h
    obtain ⟨hb1, hw1, hn1, hl1⟩ :=
      kvAdd hb hl ht he
        (by
          rw [hsd]; exact hd)
    refine ⟨⟨hb1, ?_, sd, hl1, hsd⟩, ?_⟩
    · simp only [hn1]
      exact ht
    · simp only [hw1, Nat.le_refl]

theorem table_good {s s1 : State} {d : Nat} {p : List String} (hg : Good s d)
    (hd : 1 + p.length ≤ 64) (h : applyS s (.table p) = some s1) :
    Good s1 p.length ∧ storeW s1.tables ≤ storeW s.tables + p.length := by
  obtain ⟨hb, ht, sd, hl, _⟩ := hg
  simp only [applyS, Option.map_eq_some_iff] at h
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨hb1, ht1, ⟨sd1, hl1, hsd1⟩, hw1⟩ :=
    headerS_bound (c := 1) hb hl (by omega) (by omega)
      (fun hb hl ht hs h => defineS_bound hb hl ht hs h) hq
  exact
    ⟨⟨hb1, ht1, sd1, hl1, hsd1⟩, by
      dsimp only; omega⟩

theorem aot_good {s s1 : State} {d : Nat} {p : List String} (hg : Good s d) (hd : 1 + p.length ≤ 64)
    (h : applyS s (.aot p) = some s1) :
    Good s1 p.length ∧ storeW s1.tables ≤ storeW s.tables + (p.length + 1) := by
  obtain ⟨hb, ht, sd, hl, _⟩ := hg
  simp only [applyS, Option.map_eq_some_iff] at h
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨hb1, ht1, ⟨sd1, hl1, hsd1⟩, hw1⟩ :=
    headerS_bound (c := 2) hb hl (by omega) (by omega)
      (fun hb hl ht hs h => appendS_bound hb hl ht hs h) hq
  exact
    ⟨⟨hb1, ht1, sd1, hl1, hsd1⟩, by
      dsimp only; omega⟩

theorem fold_bound :
    ∀ (stmts : List Stmt) {s s' : State} {d : Nat},
      Good s d →
        DepthOK d stmts →
        stmts.foldlM applyS s = some s' →
        (∃ d', Good s' d') ∧ storeW s'.tables ≤ storeW s.tables + (stmts.map sw).sum
  | [], s, s', d, hg, _, h => by
    have e : s' = s := (Option.some.inj h).symm
    subst e
    exact ⟨⟨d, hg⟩, by simp⟩
  | x :: rest, s, s', d, hg, hd, h => by
    obtain ⟨s1, h1, h2⟩ := foldlM_cons_some h
    cases x with
    | kv k v =>
      obtain ⟨hd1, hd2⟩ := hd
      obtain ⟨hg1, hw1⟩ := kv_good hg hd1 h1
      obtain ⟨hg2, hw2⟩ := fold_bound rest hg1 hd2 h2
      refine ⟨hg2, ?_⟩
      simp only [List.map_cons, List.sum_cons, sw]
      omega
    | table p =>
      obtain ⟨hd1, hd2⟩ := hd
      obtain ⟨hg1, hw1⟩ := table_good hg hd1 h1
      obtain ⟨hg2, hw2⟩ := fold_bound rest hg1 hd2 h2
      refine ⟨hg2, ?_⟩
      simp only [List.map_cons, List.sum_cons, sw]
      omega
    | aot p =>
      obtain ⟨hd1, hd2⟩ := hd
      obtain ⟨hg1, hw1⟩ := aot_good hg hd1 h1
      obtain ⟨hg2, hw2⟩ := fold_bound rest hg1 hd2 h2
      refine ⟨hg2, ?_⟩
      simp only [List.map_cons, List.sum_cons, sw]
      omega

/-! ## The tree -/

theorem nodesList_map {α : Type} (g : α → Value) :
    ∀ l : List α, nodesList (l.map g) = (l.map fun x => nodes (g x)).sum
  | [] => rfl
  | x :: l => by simp only [List.map_cons, nodesList, List.sum_cons, nodesList_map g l]

theorem treeOf_nodes (ts : List Spec.Table) (f i : Nat) :
    nodes (treeOf ts (f + 1) i) =
      tableW (tableAt ts i) +
        ((tableTargets (tableAt ts i)).map fun j => nodes (treeOf ts f j)).sum := by
  simp only [treeOf, nodes, tableW, tableTargets]
  generalize (tableAt ts i).entries = l
  induction l with
  | nil => simp [nodesMembers]
  | cons a l ih =>
    obtain ⟨key, en⟩ := a
    cases en with
    | tab
      id =>
      simp only [List.map_cons, nodesMembers, List.sum_cons, List.flatMap_cons, targets, entryW,
        List.map_append, List.sum_append, List.map_nil, List.sum_nil] at ih ⊢
      omega
    | aot
      ids =>
      simp only [List.map_cons, nodesMembers, List.sum_cons, List.flatMap_cons, targets, entryW,
        List.map_append, List.sum_append, nodes, nodesList_map] at ih ⊢
      omega
    | val
      v =>
      simp only [List.map_cons, nodesMembers, List.sum_cons, List.flatMap_cons, targets, entryW,
        List.nil_append] at ih ⊢
      omega

theorem nodes_mono (ts : List Spec.Table) :
    ∀ f i, nodes (treeOf ts f i) ≤ nodes (treeOf ts (f + 1) i)
  | 0, i => by
    rw [treeOf_nodes]
    simp only [treeOf, nodes, nodesMembers, tableW]
    omega
  | f + 1, i => by
    rw [treeOf_nodes, treeOf_nodes]
    have := sum_le_sum (l := tableTargets (tableAt ts i)) fun j _ => nodes_mono ts f j
    omega

theorem map_range_tableAt {γ : Type} (g : Spec.Table → γ) :
    ∀ ts : List Spec.Table, (List.range ts.length).map (fun i => g (tableAt ts i)) = ts.map g
  | [] => rfl
  | x :: ts => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.map_cons]
    congr 1
    rw [← map_range_tableAt g ts]
    apply List.map_congr_left
    intro i _
    simp [tableAt]

theorem tree_nodes {ts : List Spec.Table} (hb : Base ts) (f : Nat) :
    nodes (treeOf ts (f + 1) 0) ≤ storeW ts := by
  have hsum :
    ((List.range ts.length).map fun i => nodes (treeOf ts (f + 1) i)).sum =
      storeW ts + ((allTargets ts).map fun j => nodes (treeOf ts f j)).sum := by
    rw [List.map_congr_left (fun i _ => treeOf_nodes ts f i), sum_map_add, map_range_tableAt tableW,
      map_range_tableAt (fun x => ((tableTargets x).map fun j => nodes (treeOf ts f j)).sum)]
    unfold allTargets
    rw [sum_flatMap]
    rfl
  have h1 := (hb.perm.map fun j => nodes (treeOf ts (f + 1) j)).sum_nat
  simp only [List.map_cons, List.sum_cons] at h1
  have h2 := sum_le_sum (l := allTargets ts) fun j _ => nodes_mono ts f j
  omega

theorem vdepthMembers_le {B : Nat} :
    ∀ {kvs : List (String × Value)}, (∀ e ∈ kvs, vdepth e.2 ≤ B) → vdepthMembers kvs ≤ B
  | [], _ => Nat.zero_le _
  | (k, v) :: kvs, h => by
    simp only [vdepthMembers]
    exact
      Nat.max_le.2
        ⟨h (k, v) List.mem_cons_self, vdepthMembers_le fun e he => h e (List.mem_cons_of_mem _ he)⟩

theorem vdepthList_le {B : Nat} : ∀ {xs : List Value}, (∀ x ∈ xs, vdepth x ≤ B) → vdepthList xs ≤ B
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
    simp only [vdepthList]
    exact
      Nat.max_le.2
        ⟨h x List.mem_cons_self, vdepthList_le fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

/-- A table's tree: one member per entry, its table's tree, its array of tables' trees or its
value. -/
theorem treeOf_members (ts : List Spec.Table) (f i : Nat) :
    ∃ kvs,
      treeOf ts (f + 1) i = .tbl kvs ∧
        ∀ kv ∈ kvs,
          ∃ e ∈ (tableAt ts i).entries,
            (∃ j, e.2 = .tab j ∧ kv.2 = treeOf ts f j) ∨
              (∃ ids, e.2 = .aot ids ∧ kv.2 = .arr (ids.map (treeOf ts f))) ∨
              (∃ v, e.2 = .val v ∧ kv.2 = v) := by
  refine ⟨_, rfl, ?_⟩
  intro kv hkv
  obtain ⟨⟨key, en⟩, he, rfl⟩ := List.mem_map.1 hkv
  refine ⟨_, he, ?_⟩
  cases en with
  | tab j => exact .inl ⟨j, rfl, rfl⟩
  | aot ids => exact .inr (.inl ⟨ids, rfl, rfl⟩)
  | val v => exact .inr (.inr ⟨v, rfl, rfl⟩)

theorem tree_depth {ts : List Spec.Table} {sd : Nat → Nat} (hl : Labeled ts sd) :
    ∀ (f i : Nat), vdepth (treeOf ts f i) + 1 ≤ 2 * (64 - sd i)
  | 0, i => by
    have := hl.le i
    simp only [treeOf, vdepth, vdepthMembers]
    omega
  | f + 1, i => by
    have hi := hl.le i
    obtain ⟨kvs, hkvs, hmem⟩ := treeOf_members ts f i
    rw [hkvs]
    simp only [vdepth]
    have hm : vdepthMembers kvs ≤ 2 * (64 - sd i) - 2 :=
      vdepthMembers_le fun kv hkv => by
        obtain ⟨e, he, hcase⟩ := hmem kv hkv
        rcases hcase with ⟨j, hej, hv⟩ | ⟨ids, hei, hv⟩ | ⟨v, hev, hv⟩
        · rw [hv]
          have hj :=
            hl.tgt i e he j
              (by
                rw [hej]; simp [targets])
          have h1 := tree_depth hl f j
          have h2 := hl.le j
          omega
        · rw [hv]
          simp only [vdepth]
          have hne :=
            hl.aotNe i e.1 ids
              (by
                rw [← hei]; exact he)
          obtain ⟨j0, hj0⟩ := List.exists_mem_of_ne_nil ids hne
          have h0 :=
            hl.tgt i e he j0
              (by
                rw [hei]; exact hj0)
          have h0' := hl.le j0
          have hlist : vdepthList (ids.map (treeOf ts f)) ≤ 2 * (64 - sd i) - 3 :=
            vdepthList_le fun x hx => by
              obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
              have h1 := tree_depth hl f j
              have h2 :=
                hl.tgt i e he j
                  (by
                    rw [hei]; exact hj)
              have h3 := hl.le j
              omega
          omega
        · rw [hv]
          have :=
            hl.val i e.1 v
              (by
                rw [← hev]; exact he)
          omega
    omega

/-! ## The claim -/

theorem good_init : Good ⟨[⟨[], true⟩], 0⟩ 0 := by
  have he : ∀ i, (tableAt [(⟨[], true⟩ : Spec.Table)] i).entries = [] := by
    intro i
    cases i <;> rfl
  refine
    ⟨⟨fun i => by
        rw [he]; exact List.nodup_nil, List.Perm.refl _⟩,
      by decide, fun _ => 0,
      ⟨fun _ => by decide, rfl, fun i e h => by
        rw [he] at h; simp at h, fun i k ids h => by
        rw [he] at h; simp at h, fun i k v h => by
        rw [he] at h; simp at h⟩,
      rfl⟩

theorem doc_bound {b : ByteArray} {t : Value} (h : Spec.Doc b t) :
    nodes t ≤ b.size + 1 ∧ vdepth t ≤ 127 := by
  obtain ⟨cs, stmts, rfl, _, ht, hdk, hr⟩ := h
  simp only [run, Option.map_eq_some_iff] at hr
  obtain ⟨s', hs, rfl⟩ := hr
  obtain ⟨⟨_, hb, _, sd, hl, _⟩, hw⟩ := fold_bound stmts good_init hdk hs
  have h1 := tomlP_weight ht
  have h2 := length_le_size cs
  have h3 := tree_nodes hb s'.tables.length
  have h4 := tree_depth hl (s'.tables.length + 1) 0
  rw [hl.root] at h4
  have h5 : storeW [(⟨[], true⟩ : Spec.Table)] = 1 := rfl
  simp only [h5] at hw
  exact ⟨by omega, by omega⟩

/-- B2 (`tomlBound`): an accepted file's tree has at most one node per input byte + 1 + at most
127 nested collections. -/
theorem tomlBound :
    ∀ (b : ByteArray) (t : Value), FvdepCore.Scan.Toml.read b = .ok t →
      nodes t ≤ b.size + 1 ∧ vdepth t ≤ 127 :=
  fun b t h => doc_bound ((tomlExact b t).1 h)

end FvdepAudit.Scan.Toml.Proof

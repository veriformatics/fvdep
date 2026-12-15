import FvdepAudit.Scan.Toml.Proof.Lex

/-! The value reader (`value`, `elems`, `members`) against `ValP`, `ElemsP`, `MembersP` (M3, B2):
sound (an accepted value has a derivation within its depth budget, an inline table's keys unique)
and complete (a derivation followed by a delimiter, within the budget, is read given fuel twice the
input's length). -/

namespace FvdepAudit.Scan.Toml.Proof

open FvdepCore.Scan.Toml
open FvdepAudit.Scan.Toml.Spec

/-! ## Lengths + heads -/

theorem digitsP_length {cs ds rest : List Char} (h : DigitsP cs ds rest) :
    rest.length ≤ cs.length := by
  induction h with
  | stop _ => exact Nat.le_refl _
  | more _ _ ih =>
    simp only [List.length_cons]
    omega

theorem unsignedP_length {cs ds rest : List Char} (h : UnsignedP cs ds rest) :
    rest.length < cs.length := by
  cases h with
  | zero => simp
  | nonzero _ _ hd =>
    have h1 := digitsP_length hd
    simp only [List.length_cons]
    omega

theorem intP_length {cs rest : List Char} {n : Int} (h : IntP cs n rest) :
    rest.length < cs.length := by
  cases h with
  | plain hu _ => exact unsignedP_length hu
  | plus hu _ =>
    have h1 := unsignedP_length hu
    simp only [List.length_cons]
    omega
  | minus hu _ =>
    have h1 := unsignedP_length hu
    simp only [List.length_cons]
    omega

mutual
theorem valP_length :
    ∀ {ml : Bool} {cs rest : List Char} {v : Value}, ValP ml cs v rest → rest.length < cs.length
  | _, _, _, _, .str hs => strP_length hs
  | _, _, _, _, .int hi => intP_length hi
  | _, _, _, _, .true' => by
    simp only [List.length_cons]
    omega
  | _, _, _, _, .false' => by
    simp only [List.length_cons]
    omega
  | _, _, _, _, .arr hg he => by
    have h1 := gapP_length hg
    have h2 := elemsP_length he
    simp only [List.length_cons]
    omega
  | _, _, _, _, .tblEmpty hw => by
    have h1 := wsP_length hw
    simp only [List.length_cons] at h1 ⊢
    omega
  | _, _, _, _, .tbl hw hm _ => by
    have h1 := wsP_length hw
    have h2 := membersP_length hm
    simp only [List.length_cons]
    omega
theorem elemsP_length :
    ∀ {ml : Bool} {cs rest : List Char} {xs : List Value},
      ElemsP ml cs xs rest → rest.length < cs.length
  | _, _, _, _, .close => by
    simp only [List.length_cons]
    omega
  | _, _, _, _, .last hv hg => by
    have h1 := valP_length hv
    have h2 := gapP_length hg
    simp only [List.length_cons] at h2
    omega
  | _, _, _, _, .cons hv hg hg' he => by
    have h1 := valP_length hv
    have h2 := gapP_length hg
    have h3 := gapP_length hg'
    have h4 := elemsP_length he
    simp only [List.length_cons] at h2
    omega
theorem membersP_length :
    ∀ {cs rest : List Char} {kvs : List (String × Value)},
      MembersP cs kvs rest → rest.length < cs.length
  | _, _, _, .last hk hw => by
    have h1 := keyvalP_length hk
    have h2 := wsP_length hw
    simp only [List.length_cons] at h2
    omega
  | _, _, _, .cons hk hw hw' hm => by
    have h1 := keyvalP_length hk
    have h2 := wsP_length hw
    have h3 := wsP_length hw'
    have h4 := membersP_length hm
    simp only [List.length_cons] at h2
    omega
theorem keyvalP_length :
    ∀ {ml : Bool} {cs rest : List Char} {k : String} {v : Value},
      KeyvalP ml cs k v rest → rest.length < cs.length
  | _, _, _, _, _, .mk hk hw hw' hv => by
    have h1 := keyP_length hk
    have h2 := wsP_length hw
    have h3 := wsP_length hw'
    have h4 := valP_length hv
    simp only [List.length_cons] at h2
    omega
end

theorem cons_of_head {l : List Char} {c : Char} (h : l.head? = some c) : l = c :: l.tail := by
  cases l with
  | nil => simp at h
  | cons x t =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    rfl

theorem valP_head {ml : Bool} {cs rest : List Char} {v : Value} (h : ValP ml cs v rest) :
    ∃ c r, cs = c :: r ∧ c ≠ ']' := by
  cases h with
  | str hs =>
    rcases strP_head hs with e | e
    · exact ⟨_, _, cons_of_head e, by decide⟩
    · exact ⟨_, _, cons_of_head e, by decide⟩
  | int hi =>
    obtain ⟨c, r, rfl, _, h2⟩ := intP_head hi
    exact
      ⟨c, r, rfl,
        ne_of_toNat
          (by
            rw [show (']' : Char).toNat = 93 from rfl]; omega)⟩
  | true' => exact ⟨_, _, rfl, by decide⟩
  | false' => exact ⟨_, _, rfl, by decide⟩
  | arr _ _ => exact ⟨_, _, rfl, by decide⟩
  | tblEmpty _ => exact ⟨_, _, rfl, by decide⟩
  | tbl _ _ _ => exact ⟨_, _, rfl, by decide⟩

theorem keyStart {c : Char} (h : IsBare c ∨ c = '"' ∨ c = '\'') :
    c ≠ '}' ∧ c ≠ '\n' ∧ c ≠ '\r' ∧ c ≠ '#' := by
  rcases h with h | rfl | rfl
  · have hb := (isBare_iff c).2 h
    simp only [isBare, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e <;> exact absurd hb (by decide)
  · decide
  · decide

theorem keyvalP_head {ml : Bool} {cs rest : List Char} {k : String} {v : Value}
    (h : KeyvalP ml cs k v rest) : ∃ c r, cs = c :: r ∧ (IsBare c ∨ c = '"' ∨ c = '\'') := by
  cases h with
  | mk hk _ _ _ =>
    cases hk with
    | bare hb hs _ =>
      cases hb with
      | stop _ => exact absurd rfl hs
      | more hc _ => exact ⟨_, _, rfl, .inl hc⟩
    | str hs =>
      rcases strP_head hs with e | e
      · exact ⟨_, _, cons_of_head e, .inr (.inl rfl)⟩
      · exact ⟨_, _, cons_of_head e, .inr (.inr rfl)⟩

theorem membersP_head {cs rest : List Char} {kvs : List (String × Value)}
    (h : MembersP cs kvs rest) : ∃ c r, cs = c :: r ∧ (IsBare c ∨ c = '"' ∨ c = '\'') := by
  cases h with
  | last hk _ => exact keyvalP_head hk
  | cons hk _ _ _ => exact keyvalP_head hk

theorem breaks_false {c : Char} {r : List Char} (h : c ≠ '\n' ∧ c ≠ '\r' ∧ c ≠ '#') :
    breaks (c :: r) = false := by simp [breaks, h.1, h.2.1, h.2.2]

/-! ## The seen-key set -/

theorem seen_insert {seen : Std.HashSet String} {acc : List (String × Value)} {k : String}
    {v : Value} (hs : ∀ x, seen.contains x = true ↔ x ∈ acc.map Prod.fst) :
    ∀ x, (seen.insert k).contains x = true ↔ x ∈ ((k, v) :: acc).map Prod.fst := by
  intro x
  rw [Std.HashSet.contains_insert, Bool.or_eq_true, hs x, beq_iff_eq]
  simp [eq_comm]

theorem seen_empty :
    ∀ x,
      ({} : Std.HashSet String).contains x = true ↔
        x ∈ ([] : List (String × Value)).map Prod.fst := by
  intro x
  simp

/-! ## Soundness -/

mutual
theorem value_sound {fuel n : Nat} {ml : Bool} {cs rest : List Char} {v : Value}
    (h : value fuel n ml cs = .ok (v, rest)) : ValP ml cs v rest ∧ vdepth v ≤ n := by
  cases fuel with
  | zero => simp [value, stop] at h
  | succ fuel =>
    cases cs with
    | nil => simp [value, unsupported, stop] at h
    | cons c r =>
      by_cases hq : (c == '"' || c == '\'') = true
      · simp only [value, hq, ↓reduceIte] at h
        cases hs : str (c :: r) with
        | error e => simp [hs, Except.map] at h
        | ok p =>
          obtain ⟨s, r'⟩ := p
          simp only [hs, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨.str (str_sound hs), by simp [vdepth]⟩
      · simp only [Bool.not_eq_true] at hq
        by_cases hb : c = '['
        · subst hb
          cases n with
          | zero => simp [value, stop] at h
          | succ
            n =>
            simp only [value, hq, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h
            cases hg : gap ml r with
            | error e => simp [hg] at h
            | ok r1 =>
              simp only [hg] at h
              obtain ⟨xs, rfl, he, hd⟩ := elems_sound h
              simp only [List.reverse_nil, List.nil_append]
              refine ⟨.arr (gap_iff.1 hg) he, ?_⟩
              simp only [vdepth]
              omega
        · by_cases hc : c = '{'
          · subst hc
            cases n with
            | zero => simp [value, stop] at h
            | succ n =>
              have hb' : ('{' == '[') = false := by decide
              simp only [value, hq, hb', Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at h
              by_cases he : ((skipWs r).head? == some '}') = true
              · simp only [he, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                have e := cons_of_head (beq_iff_eq.1 he)
                have hw := skipWs_sound r
                rw [e] at hw
                exact ⟨.tblEmpty hw, by simp [vdepth, vdepthMembers]⟩
              · simp only [Bool.not_eq_true] at he
                simp only [he, Bool.false_eq_true, ↓reduceIte] at h
                obtain ⟨kvs, rfl, hm, hd, hn⟩ := members_sound (by simp) seen_empty h
                simp only [List.reverse_nil, List.nil_append] at hn ⊢
                refine ⟨.tbl (skipWs_sound r) hm hn, ?_⟩
                simp only [vdepth]
                omega
          · have hb' : (c == '[') = false := beq_eq_false_iff_ne.2 hb
            have hc' : (c == '{') = false := beq_eq_false_iff_ne.2 hc
            simp only [value, hq, hb', hc', Bool.false_eq_true, ↓reduceIte] at h
            by_cases hk : (!ml && breaks (c :: r)) = true
            · simp [hk, stop] at h
            · simp only [Bool.not_eq_true] at hk
              simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨_, hz, hv⟩ := scalar_sound h
              exact ⟨hv ml, by omega⟩
termination_by fuel
theorem elems_sound {fuel n : Nat} {ml : Bool} {cs rest : List Char} {acc : List Value} {v : Value}
    (h : elems fuel n ml cs acc = .ok (v, rest)) :
    ∃ xs, v = .arr (acc.reverse ++ xs) ∧ ElemsP ml cs xs rest ∧ vdepthList xs ≤ n := by
  cases fuel with
  | zero => simp [elems, stop] at h
  | succ fuel =>
    by_cases hc : (cs.head? == some ']') = true
    · simp only [elems, hc, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have e := cons_of_head (beq_iff_eq.1 hc)
      refine ⟨[], by simp, ?_, by simp [vdepthList]⟩
      rw [e]
      exact .close
    · simp only [Bool.not_eq_true] at hc
      simp only [elems, hc, Bool.false_eq_true, ↓reduceIte] at h
      cases hv : value fuel n ml cs with
      | error e => simp [hv] at h
      | ok p =>
        obtain ⟨w, r1⟩ := p
        obtain ⟨hw, hwd⟩ := value_sound hv
        simp only [hv] at h
        cases hg : gap ml r1 with
        | error e => simp [hg] at h
        | ok r2 =>
          simp only [hg] at h
          by_cases hcomma : (r2.head? == some ',') = true
          · simp only [hcomma, ↓reduceIte] at h
            have e2 := cons_of_head (beq_iff_eq.1 hcomma)
            cases hg' : gap ml r2.tail with
            | error e => simp [hg'] at h
            | ok r3 =>
              simp only [hg'] at h
              obtain ⟨xs, rfl, he, hd⟩ := elems_sound h
              refine ⟨w :: xs, by simp, ?_, ?_⟩
              · have hg1 := gap_iff.1 hg
                rw [e2] at hg1
                exact .cons hw hg1 (gap_iff.1 hg') he
              · simp only [vdepthList]
                omega
          · simp only [Bool.not_eq_true] at hcomma
            simp only [hcomma, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hclose : (r2.head? == some ']') = true
            · simp only [hclose, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have e2 := cons_of_head (beq_iff_eq.1 hclose)
              refine ⟨[w], by simp, ?_, ?_⟩
              · have hg1 := gap_iff.1 hg
                rw [e2] at hg1
                exact .last hw hg1
              · simp only [vdepthList]
                omega
            · simp only [Bool.not_eq_true] at hclose
              simp only [hclose, Bool.false_eq_true, ↓reduceIte] at h
              unfold expected at h
              split at h <;> simp [stop] at h
termination_by fuel
theorem members_sound {fuel n : Nat} {cs rest : List Char} {acc : List (String × Value)}
    {seen : Std.HashSet String} {v : Value} (hn : (acc.map Prod.fst).Nodup)
    (hs : ∀ x, seen.contains x = true ↔ x ∈ acc.map Prod.fst)
    (h : members fuel n cs acc seen = .ok (v, rest)) :
    ∃ kvs,
      v = .tbl (acc.reverse ++ kvs) ∧
        MembersP cs kvs rest ∧
        vdepthMembers kvs ≤ n ∧ ((acc.reverse ++ kvs).map Prod.fst).Nodup := by
  cases fuel with
  | zero => simp [members, stop] at h
  | succ fuel =>
    by_cases hbr : breaks cs = true
    · simp [members, hbr, stop] at h
    · simp only [Bool.not_eq_true] at hbr
      simp only [members, hbr, Bool.false_eq_true, ↓reduceIte] at h
      cases hk : key cs with
      | error e => simp [hk] at h
      | ok p =>
        obtain ⟨k, r1⟩ := p
        have hkp := key_sound hk
        simp only [hk] at h
        by_cases heq : ((skipWs r1).head? == some '=') = true
        · simp only [heq, ↓reduceIte] at h
          have e1 := cons_of_head (beq_iff_eq.1 heq)
          by_cases hdup : seen.contains k = true
          · simp [hdup, stop] at h
          · simp only [Bool.not_eq_true] at hdup
            simp only [hdup, Bool.false_eq_true, ↓reduceIte] at h
            have hnot : k ∉ acc.map Prod.fst := fun m => by
              rw [← hs k] at m
              rw [hdup] at m
              exact Bool.false_ne_true m
            cases hv : value fuel n false (skipWs (skipWs r1).tail) with
            | error e => simp [hv] at h
            | ok p =>
              obtain ⟨w, r3⟩ := p
              obtain ⟨hw, hwd⟩ := value_sound hv
              simp only [hv] at h
              have hw1 := skipWs_sound r1
              rw [e1] at hw1
              have hkv : KeyvalP false cs k w r3 := .mk hkp hw1 (skipWs_sound (skipWs r1).tail) hw
              by_cases hclose : ((skipWs r3).head? == some '}') = true
              · simp only [hclose, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                have e3 := cons_of_head (beq_iff_eq.1 hclose)
                have hw3 := skipWs_sound r3
                rw [e3] at hw3
                refine ⟨[(k, w)], by simp, .last hkv hw3, ?_, ?_⟩
                · simp only [vdepthMembers]
                  omega
                · simp only [List.map_append, List.map_reverse, List.map_cons, List.map_nil]
                  rw [List.nodup_append]
                  refine
                    ⟨List.pairwise_reverse.2 (List.Pairwise.imp (fun h => Ne.symm h) hn),
                      List.nodup_cons.2 ⟨by simp, List.nodup_nil⟩, ?_⟩
                  · intro a ha b hb
                    simp only [List.mem_reverse] at ha
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
                    subst hb
                    intro e
                    subst e
                    exact hnot ha
              · simp only [Bool.not_eq_true] at hclose
                simp only [hclose, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hcomma : ((skipWs r3).head? == some ',') = true
                · simp only [hcomma, ↓reduceIte] at h
                  have e3 := cons_of_head (beq_iff_eq.1 hcomma)
                  by_cases htrail : ((skipWs (skipWs r3).tail).head? == some '}') = true
                  · simp [htrail, stop] at h
                  · simp only [Bool.not_eq_true] at htrail
                    simp only [htrail, Bool.false_eq_true, ↓reduceIte] at h
                    have hn' : (((k, w) :: acc).map Prod.fst).Nodup := by
                      simp only [List.map_cons]
                      exact List.nodup_cons.2 ⟨hnot, hn⟩
                    obtain ⟨kvs, rfl, hm, hd, hnd⟩ := members_sound hn' (seen_insert hs) h
                    have hw3 := skipWs_sound r3
                    rw [e3] at hw3
                    refine ⟨(k, w) :: kvs, by simp, .cons hkv hw3 (skipWs_sound _) hm, ?_, ?_⟩
                    · simp only [vdepthMembers]
                      omega
                    · simpa using hnd
                · simp only [Bool.not_eq_true] at hcomma
                  simp only [hcomma, Bool.false_eq_true, ↓reduceIte] at h
                  unfold expected at h
                  split at h <;> simp [stop] at h
        · simp only [Bool.not_eq_true] at heq
          simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
          split at h <;> simp [stop] at h
termination_by fuel
end

/-! ## Completeness -/

theorem not_mem_of_nodup {acc kvs : List (String × Value)} {k : String} {v : Value}
    (h : ((acc.reverse ++ (k, v) :: kvs).map Prod.fst).Nodup) : k ∉ acc.map Prod.fst := by
  intro hk
  rw [List.map_append, List.nodup_append] at h
  exact h.2.2 k (by simpa using hk) k (by simp) rfl

theorem intHead_ne {c : Char} (h1 : 43 ≤ c.toNat) (h2 : c.toNat ≤ 57) :
    c ≠ '"' ∧ c ≠ '\'' ∧ c ≠ '[' ∧ c ≠ '{' ∧ c ≠ '\n' ∧ c ≠ '\r' ∧ c ≠ '#' := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    exact
      ne_of_toNat
        (by
          simp; omega)

mutual
theorem value_complete {fuel n : Nat} {ml : Bool} {cs rest : List Char} {v : Value}
    (h : ValP ml cs v rest) (hd : delim rest = true) (hv : vdepth v ≤ n)
    (hf : 2 * cs.length + 1 ≤ fuel) : value fuel n ml cs = .ok (v, rest) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases h with
    | str hs =>
      have hs' := str_complete hs (noQuote_of_delim hd)
      rcases strP_head hs with e | e
      · obtain ⟨t, rfl⟩ : ∃ t, cs = '"' :: t := ⟨_, cons_of_head e⟩
        simp only [value, beq_self_eq_true, Bool.true_or, ↓reduceIte, hs']
        rfl
      · obtain ⟨t, rfl⟩ : ∃ t, cs = '\'' :: t := ⟨_, cons_of_head e⟩
        simp only [value, beq_self_eq_true, Bool.or_true, ↓reduceIte, hs']
        rfl
    | int hi =>
      obtain ⟨c, r, rfl, h1, h2⟩ := intP_head hi
      obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := intHead_ne h1 h2
      simp [value, n1, n2, n3, n4, breaks_false ⟨n5, n6, n7⟩, scalar_int hi hd]
    | true' =>
      simp [value, breaks_false (c := 't') ⟨by decide, by decide, by decide⟩, scalar_true hd]
    | false' =>
      simp [value, breaks_false (c := 'f') ⟨by decide, by decide, by decide⟩, scalar_false hd]
    | arr hg he =>
      simp only [vdepth] at hv
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have hl := gapP_length hg
      simp only [List.length_cons] at hf
      have he' := elems_complete (fuel := fuel) (n := n') he (by omega) [] (by omega)
      simp only [List.reverse_nil, List.nil_append] at he'
      simp [value, gap_iff.2 hg, he']
    | tblEmpty hw =>
      simp only [vdepth, vdepthMembers] at hv
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      simp [value, skipWs_complete hw]
    | tbl hw hm hn =>
      simp only [vdepth] at hv
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      obtain ⟨c, r, rfl, hk⟩ := membersP_head hm
      have hc := (keyStart hk).1
      have hl := wsP_length hw
      simp only [List.length_cons] at hf hl
      have hm' :=
        members_complete (fuel := fuel) (n := n') hm (by omega) [] {} seen_empty (by simpa using hn)
          (by
            simp; omega)
      simp [value, skipWs_complete hw, hc, hm']
termination_by fuel
theorem elems_complete {fuel n : Nat} {ml : Bool} {cs rest : List Char} {xs : List Value}
    (h : ElemsP ml cs xs rest) (hv : vdepthList xs ≤ n) (acc : List Value)
    (hf : 2 * cs.length + 2 ≤ fuel) :
    elems fuel n ml cs acc = .ok (.arr (acc.reverse ++ xs), rest) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases h with
    | close => simp [elems]
    | @last _ _ r _ v hv' hg =>
      obtain ⟨c, t, rfl, hc⟩ := valP_head hv'
      simp only [vdepthList] at hv
      simp only [List.length_cons] at hf
      have hval :=
        value_complete (fuel := fuel) (n := n) hv' (delim_of_gap hg (.inr rfl)) (by omega)
          (by
            simp only [List.length_cons]; omega)
      simp [elems, hc, hval, gap_iff.2 hg]
    | @cons _ _ r r' r'' _ v vs hv' hg hg'
      he =>
      obtain ⟨c, t, rfl, hc⟩ := valP_head hv'
      simp only [vdepthList] at hv
      have hl1 := valP_length hv'
      have hl2 := gapP_length hg
      have hl3 := gapP_length hg'
      simp only [List.length_cons] at hf hl1 hl2
      have hval :=
        value_complete (fuel := fuel) (n := n) hv' (delim_of_gap hg (.inl rfl)) (by omega)
          (by
            simp only [List.length_cons]; omega)
      have hrec := elems_complete (fuel := fuel) (n := n) he (by omega) (v :: acc) (by omega)
      simp [elems, hc, hval, gap_iff.2 hg, gap_iff.2 hg', hrec]
termination_by fuel
theorem members_complete {fuel n : Nat} {cs rest : List Char} {kvs : List (String × Value)}
    (h : MembersP cs kvs rest) (hv : vdepthMembers kvs ≤ n) (acc : List (String × Value))
    (seen : Std.HashSet String) (hs : ∀ x, seen.contains x = true ↔ x ∈ acc.map Prod.fst)
    (hn : ((acc.reverse ++ kvs).map Prod.fst).Nodup) (hf : 2 * cs.length + 2 ≤ fuel) :
    members fuel n cs acc seen = .ok (.tbl (acc.reverse ++ kvs), rest) := by
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases h with
    | @last _ r _ k v hkv hw =>
      obtain ⟨c, t, rfl, hk⟩ := keyvalP_head hkv
      obtain ⟨_, nn, nr, nh⟩ := keyStart hk
      simp only [vdepthMembers] at hv
      have hnot := not_mem_of_nodup hn
      have hdup : seen.contains k = false := Bool.eq_false_iff.mpr fun e => hnot ((hs k).1 e)
      cases hkv with
      | @mk _ _ r1 r2 r3 _ _ _ hkey hw1 hw2
        hval =>
        have hkey' := key_complete hkey (noQuote_of_ws hw1 (by decide) (by decide))
        have hl1 := keyP_length hkey
        have hl2 := wsP_length hw1
        have hl3 := wsP_length hw2
        simp only [List.length_cons] at hf hl1 hl2
        have hval' :=
          value_complete (fuel := fuel) (n := n) hval (delim_of_ws hw (.inr (.inl rfl))) (by omega)
            (by omega)
        simp [members, breaks_false ⟨nn, nr, nh⟩, hkey', skipWs_complete hw1, hdup,
          skipWs_complete hw2, hval', skipWs_complete hw]
    | @cons _ r r' r'' _ k v kvs' hkv hw hw'
      hm =>
      obtain ⟨c, t, rfl, hk⟩ := keyvalP_head hkv
      obtain ⟨_, nn, nr, nh⟩ := keyStart hk
      obtain ⟨c2, t2, rfl, hk2⟩ := membersP_head hm
      have hc2 := (keyStart hk2).1
      simp only [vdepthMembers] at hv
      have hnot := not_mem_of_nodup hn
      have hdup : seen.contains k = false := Bool.eq_false_iff.mpr fun e => hnot ((hs k).1 e)
      have hl0 := keyvalP_length hkv
      have hl4 := wsP_length hw
      have hl5 := wsP_length hw'
      cases hkv with
      | @mk _ _ r1 r2 r3 _ _ _ hkey hw1 hw2
        hval =>
        have hkey' := key_complete hkey (noQuote_of_ws hw1 (by decide) (by decide))
        have hl1 := keyP_length hkey
        have hl2 := wsP_length hw1
        have hl3 := wsP_length hw2
        simp only [List.length_cons] at hf hl0 hl1 hl2 hl4
        have hval' :=
          value_complete (fuel := fuel) (n := n) hval (delim_of_ws hw (.inl rfl)) (by omega)
            (by omega)
        have hn' : ((((k, v) :: acc).reverse ++ kvs').map Prod.fst).Nodup := by simpa using hn
        have hrec :=
          members_complete (fuel := fuel) (n := n) hm (by omega) ((k, v) :: acc) (seen.insert k)
            (seen_insert hs) hn'
            (by
              simp only [List.length_cons] at hl5 ⊢; omega)
        simp [members, breaks_false ⟨nn, nr, nh⟩, hkey', skipWs_complete hw1, hdup,
          skipWs_complete hw2, hval', skipWs_complete hw, skipWs_complete hw', hc2, hrec]
termination_by fuel
end

end FvdepAudit.Scan.Toml.Proof

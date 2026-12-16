import FvdepAudit.Scan.Yaml.Proof.Sound

/-! Y3's block collections, completeness: the shipped readers accept every derivation of the spec's
relation within B2's depth + with Y4's unique keys, on fuel `5 · (lines) + k` (`k` per reader: the
longest call chain per line is `seqRest → item → compact → keyed → child`). -/

namespace FvdepAudit.Scan.Yaml.Proof

open FvdepCore.Scan.Yaml hiding u16 hexValue hexNumber indent chomp Chomp digit sign hexd exponent
  infs nans coreInt coreFloat jsInt jsFloat digits12 blankC date timestamp literals
open FvdepAudit.Scan.Yaml.Spec

mutual
theorem mapRest_complete {f dep n : Nat} {ls rest : List Line} {kvs : List (String × Node)}
    (h : MapTailP n ls kvs rest) (hd : vdepthMembers kvs + dep ≤ 64) (hk : KeysOKMembers kvs)
    (seen : Std.HashSet String) (acc : List (String × Node))
    (hs : ∀ x, seen.contains x = true ↔ x ∈ acc.map Prod.fst)
    (hn : ((acc.reverse ++ kvs).map Prod.fst).Nodup) (hf : 5 * ls.length + 1 ≤ f) :
    mapRest f dep n seen acc ls = .ok (acc.reverse ++ kvs, rest) := by
  cases f with
  | zero => omega
  | succ f =>
    cases h with
    | stop he =>
      cases hsb : skipB ls with
      | nil => simp [mapRest, skip_eq, hsb]
      | cons l
        ls' =>
        have hlt : FvdepCore.Scan.Yaml.indent l < n := by
          rw [indent_eq]
          exact (ends_cons hsb).mp he
        simp [mapRest, skip_eq, hsb, hlt]
    | @more _ _ r _ kv kvs' hE hT =>
      obtain ⟨k, w⟩ := kv
      obtain ⟨l, ls', ch, t, hsb, hst, -⟩ := entryP_head hE
      obtain ⟨-, hck, hi, -⟩ := struct_iff.mp hst
      have hsk : skip ls = l :: ls' := by
        rw [skip_eq]; exact hsb
      have hlt : ¬FvdepCore.Scan.Yaml.indent l < n := by omega
      have heq : (FvdepCore.Scan.Yaml.indent l == n) = true := by simp [hi]
      simp only [vdepthMembers] at hd
      simp only [KeysOKMembers] at hk
      have hnot := not_mem_of_nodup hn
      have hdup : seen.contains k = false := Bool.eq_false_iff.mpr fun e => hnot ((hs k).1 e)
      have hl1 := (skipB_cons hsb).2
      have hl2 := entryP_length hE
      have hec :=
        entry_complete (f := f) (dep := dep) hE hsb (show vdepth w + dep ≤ 64 by omega) hk.1 seen
          hdup (by omega)
      have hn' : ((((k, w) :: acc).reverse ++ kvs').map Prod.fst).Nodup := by simpa using hn
      have hrec :=
        mapRest_complete (f := f) (dep := dep) hT (by omega) hk.2 (seen.insert k) ((k, w) :: acc)
          (seen_insert hs) hn' (by omega)
      simp only [mapRest, hsk, hlt, ↓reduceIte, hck, heq, hec, hrec]
      simp
termination_by f
theorem entry_complete {f dep n : Nat} {ls0 ls r : List Line} {l : Line} {kv : String × Node}
    (h : EntryP n ls0 kv r) (hl : skipB ls0 = l :: ls) (hd : vdepth kv.2 + dep ≤ 64)
    (hk : KeysOK kv.2) (seen : Std.HashSet String) (hs : seen.contains kv.1 = false)
    (hf : 5 * ls.length + 4 ≤ f) : entry f dep n seen l ls = .ok (kv, r) := by
  cases f with
  | zero => omega
  | succ f =>
    cases h with
    | @implicit _ _ ls' _ l' st _ hsb hst hK =>
      rw [hl] at hsb
      simp only [List.cons.injEq] at hsb
      obtain ⟨rfl, rfl⟩ := hsb
      obtain ⟨-, -, -, rfl⟩ := struct_iff.mp hst
      obtain ⟨_, _, hkey⟩ := keyedP_key hK
      obtain ⟨ch, t, hct, hc⟩ := implicitKey_headOK hkey
      have hq : ((content l).take 2 == ['?', ' ']) = false := by
        rw [hct]
        simp [(headOK_ne hc).2.1]
      have hkc := keyed_complete (f := f) (dep := dep) hK hd hk l seen hs (by omega)
      simp only [entry, hq, Bool.false_eq_true, ↓reduceIte, hkc]
    | @explicit _ _ ls' ls'' _ l' l2 kt vt k v hsb hst hsp hek hsb2 hst2 hsp2
      hA =>
      rw [hl] at hsb
      simp only [List.cons.injEq] at hsb
      obtain ⟨rfl, rfl⟩ := hsb
      obtain ⟨-, -, -, hct⟩ := struct_iff.mp hst
      obtain ⟨-, hck2, hi2, hct2⟩ := struct_iff.mp hst2
      obtain ⟨ch, t, rfl, hcd⟩ := afterP_head hA
      have hq : ((content l).take 2 == ['?', ' ']) = true := by
        rw [hct]
        simp
      have hsp' : (((content l).drop 2).head? == some ' ') = false := by
        rw [hct]
        simpa using hsp
      have hek' : explicitKey ((content l).drop 2) = .ok k := by
        rw [hct]
        exact explicitKey_iff.mpr hek
      have hdup : seen.contains k = false := hs
      have hsk : skip ls = l2 :: ls'' := by
        rw [skip_eq]; exact hsb2
      have hc2 :
        (FvdepCore.Scan.Yaml.indent l2 != n || (content l2).take 2 != [':', ' ']) = false := by
        rw [hct2, hi2]
        simp
      have hsp2' : (((content l2).drop 2).head? == some ' ') = false := by
        rw [hct2]
        simpa using hsp2
      have hdash :
        ((content l2).drop 2 == ['-'] || ((content l2).drop 2).take 2 == ['-', ' ']) = false := by
        rw [hct2]
        simp [hcd]
      have hl1 := (skipB_cons hsb2).2
      have hev := explicitValue_complete (f := f) (dep := dep) hA hd hk l2 (by omega)
      have hev' : explicitValue f dep n l2 ((content l2).drop 2) ls'' = .ok (v, r) := by
        rw [hct2]
        exact hev
      simp only [entry, hq, ↓reduceIte, hsp', Bool.false_eq_true, hek', onLine, hdup, hsk, hck2,
        hc2, hsp2', hdash, hev']
termination_by f
theorem keyed_complete {f dep c : Nat} {text : List Char} {ls r : List Line} {kv : String × Node}
    (h : KeyedP c text ls kv r) (hd : vdepth kv.2 + dep ≤ 64) (hk : KeysOK kv.2) (l : Line)
    (seen : Std.HashSet String) (hs : seen.contains kv.1 = false) (hf : 5 * ls.length + 3 ≤ f) :
    keyed f dep c seen l text ls = .ok (kv, r) := by
  cases f with
  | zero => omega
  | succ f =>
    cases h with
    | @child _ _ _ _ k v hkey
      hC =>
      have hkc : key text = .ok (k, []) := key_complete hkey
      have hdup : seen.contains k = false := hs
      have hch := child_complete (f := f) (dep := dep) hC hd hk l (by omega)
      simp only [keyed, hkc, onLine, hdup, Bool.false_eq_true, ↓reduceIte, hch]
    | @value _ _ vt _ _ k v hkey hsp
      hV =>
      have hkc : key text = .ok (k, ' ' :: vt) := key_complete hkey
      have hdup : seen.contains k = false := hs
      have hd' : vdepth v + dep ≤ 64 := hd
      have ha : (' ' != ' ') = false := by decide
      have hsp' : (vt.head? == some ' ') = false := by simpa using hsp
      have hv := value_complete (dep := dep + 1) hV (by omega) hk l
      simp only [keyed, hkc, onLine, hdup, Bool.false_eq_true, ↓reduceIte, ha, hsp', hv]
termination_by f
theorem child_complete {f dep c : Nat} {ls r : List Line} {v : Node} (h : ChildP c ls v r)
    (hd : vdepth v + dep ≤ 64) (hk : KeysOK v) (kl : Line) (hf : 5 * ls.length + 2 ≤ f) :
    child f dep c kl ls = .ok (v, r) := by
  cases f with
  | zero => omega
  | succ f =>
    cases h with
    | @seq _ _ ls' _ l items hsb hlt
      hS =>
      obtain ⟨l1, ls1, t, hsb1, hst1⟩ := seqP_line hS
      rw [hsb] at hsb1
      simp only [List.cons.injEq] at hsb1
      obtain ⟨rfl, rfl⟩ := hsb1
      obtain ⟨-, hck, -, hct⟩ := struct_iff.mp hst1
      have hsk : skip ls = l :: ls' := by
        rw [skip_eq]; exact hsb
      have hle : ¬FvdepCore.Scan.Yaml.indent l ≤ c := by
        rw [indent_eq]
        omega
      simp only [vdepth] at hd
      simp only [KeysOK] at hk
      have hdp : ¬maxDepth < dep + 1 := by
        show ¬64 < dep + 1
        omega
      have hs : (content l == ['-'] || (content l).take 2 == ['-', ' ']) = true := by
        rw [hct]
        simp
      have hT := seqP_tail hS
      rw [← indent_eq] at hT
      have hq := seqRest_complete (f := f) (dep := dep + 1) hT (by omega) hk [] (by omega)
      simp only [List.reverse_nil, List.nil_append] at hq
      simp only [child, hsk, hck, hle, ↓reduceIte, hdp, hs, hq]
    | @map _ _ ls' _ l kvs hsb hlt
      hM =>
      obtain ⟨l1, ls1, ch, t, hsb1, hst1, hc1⟩ := mapP_head hM
      rw [hsb] at hsb1
      simp only [List.cons.injEq] at hsb1
      obtain ⟨rfl, rfl⟩ := hsb1
      obtain ⟨-, hck, -, hct⟩ := struct_iff.mp hst1
      have hsk : skip ls = l :: ls' := by
        rw [skip_eq]; exact hsb
      have hle : ¬FvdepCore.Scan.Yaml.indent l ≤ c := by
        rw [indent_eq]
        omega
      simp only [vdepth] at hd
      simp only [KeysOK] at hk
      have hdp : ¬maxDepth < dep + 1 := by
        show ¬64 < dep + 1
        omega
      have hs : (content l == ['-'] || (content l).take 2 == ['-', ' ']) = false := by
        rw [hct]
        simp [hc1]
      have hT := mapP_tail hM
      rw [← indent_eq] at hT
      have hq :=
        mapRest_complete (f := f) (dep := dep + 1) hT (by omega) hk.2 {} [] seen_empty
          (by
            rw [List.reverse_nil, List.nil_append]; exact hk.1)
          (by omega)
      simp only [List.reverse_nil, List.nil_append] at hq
      simp only [child, hsk, hck, hle, ↓reduceIte, hdp, hs, Bool.false_eq_true, hq]
termination_by f
theorem seqRest_complete {f dep m : Nat} {ls rest : List Line} {vs : List Node}
    (h : SeqTailP m ls vs rest) (hd : vdepthList vs + dep ≤ 64) (hk : KeysOKList vs)
    (acc : List Node) (hf : 5 * ls.length + 1 ≤ f) :
    seqRest f dep m acc ls = .ok (acc.reverse ++ vs, rest) := by
  cases f with
  | zero => omega
  | succ f =>
    cases h with
    | stop he =>
      cases hsb : skipB ls with
      | nil => simp [seqRest, skip_eq, hsb]
      | cons l
        ls' =>
        have hlt : FvdepCore.Scan.Yaml.indent l < m := by
          rw [indent_eq]
          exact (ends_cons hsb).mp he
        simp [seqRest, skip_eq, hsb, hlt]
    | @more _ _ r _ v vs' hI
      hT =>
      obtain ⟨l, ls', t, hsb, hst⟩ := itemP_line hI
      obtain ⟨-, hck, hi, hct⟩ := struct_iff.mp hst
      have hsk : skip ls = l :: ls' := by
        rw [skip_eq]; exact hsb
      have hlt : ¬FvdepCore.Scan.Yaml.indent l < m := by omega
      have hne : (FvdepCore.Scan.Yaml.indent l != m) = false := by simp [hi]
      have h1 : (content l == ['-']) = false := by
        rw [hct]
        simp
      have h2 : ((content l).take 2 != ['-', ' ']) = false := by
        rw [hct]
        simp
      simp only [vdepthList] at hd
      simp only [KeysOKList] at hk
      have hl1 := (skipB_cons hsb).2
      have hl2 := itemP_length hI
      have hit := item_complete (f := f) (dep := dep) hI hsb hct (by omega) hk.1 (by omega)
      have hit' : item f dep m l ((content l).drop 2) ls' = .ok (v, r) := by
        rw [hct]
        exact hit
      have hrec := seqRest_complete (f := f) (dep := dep) hT (by omega) hk.2 (v :: acc) (by omega)
      simp only [seqRest, hsk, hlt, ↓reduceIte, hck, hne, Bool.false_eq_true, h1, h2, hit', hrec]
      simp
termination_by f
theorem item_complete {f dep m : Nat} {ls0 ls r : List Line} {l : Line} {t : List Char} {v : Node}
    (h : ItemP m ls0 v r) (hl : skipB ls0 = l :: ls) (ht : content l = '-' :: ' ' :: t)
    (hd : vdepth v + dep ≤ 64) (hk : KeysOK v) (hf : 5 * ls.length + 5 ≤ f) :
    item f dep m l t ls = .ok (v, r) := by
  cases f with
  | zero => omega
  | succ f =>
    cases h with
    | @compact _ _ ls' _ l' t' kvs hsb hst hsp
      hC =>
      rw [hl] at hsb
      simp only [List.cons.injEq] at hsb
      obtain ⟨rfl, rfl⟩ := hsb
      obtain ⟨-, -, -, hct⟩ := struct_iff.mp hst
      rw [ht] at hct
      simp at hct
      subst hct
      obtain ⟨hse, -⟩ := compactP_text hC
      have hsp' : (t.head? == some ' ') = false := by simpa using hsp
      simp only [vdepth] at hd
      simp only [KeysOK] at hk
      have hdp : ¬maxDepth < dep + 1 := by
        show ¬64 < dep + 1
        omega
      have hc := compact_complete (f := f) (dep := dep + 1) hC (by omega) hk.2 hk.1 l (by omega)
      simp only [item, hsp', Bool.false_eq_true, ↓reduceIte, hse, hdp, hc]
    | @value _ _ ls' _ l' t' _ hsb hst hsp hV =>
      rw [hl] at hsb
      simp only [List.cons.injEq] at hsb
      obtain ⟨rfl, rfl⟩ := hsb
      obtain ⟨-, -, -, hct⟩ := struct_iff.mp hst
      rw [ht] at hct
      simp at hct
      subst hct
      have hse : startsEntry t = false := valP_startsEntry hV
      have hsp' : (t.head? == some ' ') = false := by simpa using hsp
      have hv := value_complete (dep := dep + 1) hV (by omega) hk l
      simp only [item, hsp', Bool.false_eq_true, ↓reduceIte, hse, hv]
termination_by f
theorem compact_complete {f dep c : Nat} {t : List Char} {ls r : List Line}
    {kvs : List (String × Node)} (h : CompactP c t ls kvs r) (hd : vdepthMembers kvs + dep ≤ 64)
    (hk : KeysOKMembers kvs) (hn : (kvs.map Prod.fst).Nodup) (l : Line)
    (hf : 5 * ls.length + 4 ≤ f) : compact f dep c l t ls = .ok (kvs, r) := by
  cases f with
  | zero => omega
  | succ f =>
    cases h with
    | @mk _ _ _ r2 _ kv kvs' hK hT =>
      obtain ⟨k, w⟩ := kv
      simp only [vdepthMembers] at hd
      simp only [KeysOKMembers] at hk
      have hl := keyedP_length hK
      have hs0 : ({} : Std.HashSet String).contains k = false :=
        Bool.eq_false_iff.mpr fun e => by simpa using (seen_empty (α := Node) k).1 e
      have hkc :=
        keyed_complete (f := f) (dep := dep) hK (show vdepth w + dep ≤ 64 by omega) hk.1 l {} hs0
          (by omega)
      have hn' : ((([(k, w)] : List (String × Node)).reverse ++ kvs').map Prod.fst).Nodup := by
        simpa using hn
      have hrec :=
        mapRest_complete (f := f) (dep := dep) hT (by omega) hk.2
          (({} : Std.HashSet String).insert k) [(k, w)] (seen_insert seen_empty) hn' (by omega)
      simp only [compact, hkc, hrec]
      simp
termination_by f
theorem explicitValue_complete {f dep n : Nat} {vt : List Char} {ls r : List Line} {v : Node}
    (h : AfterP n vt ls v r) (hd : vdepth v + dep ≤ 64) (hk : KeysOK v) (l : Line)
    (hf : 5 * ls.length + 5 ≤ f) : explicitValue f dep n l vt ls = .ok (v, r) := by
  cases f with
  | zero => omega
  | succ f =>
    cases h with
    | @compact _ _ _ _ kvs hC =>
      obtain ⟨hse, -⟩ := compactP_text hC
      simp only [vdepth] at hd
      simp only [KeysOK] at hk
      have hdp : ¬maxDepth < dep + 1 := by
        show ¬64 < dep + 1
        omega
      have hc := compact_complete (f := f) (dep := dep + 1) hC (by omega) hk.2 hk.1 l (by omega)
      simp only [explicitValue, hse, ↓reduceIte, hdp, hc]
    | value hV =>
      have hse : startsEntry vt = false := valP_startsEntry hV
      have hv := value_complete (dep := dep + 1) hV (by omega) hk l
      simp only [explicitValue, hse, Bool.false_eq_true, ↓reduceIte, hv]
termination_by f
end

end FvdepAudit.Scan.Yaml.Proof

import FvdepAudit.Scan.Yaml.Proof.Block

/-! Y3's block collections, soundness: what the shipped readers (`mapRest`, `entry`, `keyed`,
`child`, `seqRest`, `item`, `compact`, `explicitValue`) accept is the spec's relation, within B2's
depth + with Y4's unique keys. -/

namespace FvdepAudit.Scan.Yaml.Proof

open FvdepCore.Scan.Yaml hiding u16 hexValue hexNumber indent chomp Chomp digit sign hexd exponent
  infs nans coreInt coreFloat jsInt jsFloat digits12 blankC date timestamp literals
open FvdepAudit.Scan.Yaml.Spec

theorem nodup_rev {α : Type} {l : List α} (h : l.Nodup) : l.reverse.Nodup :=
  List.pairwise_reverse.2 (List.Pairwise.imp (fun h => Ne.symm h) h)

mutual
theorem mapRest_sound {f dep n : Nat} {seen : Std.HashSet String} {acc : List (String × Node)}
    {ls rest : List Line} {out : List (String × Node)} (hd : dep ≤ 64)
    (hn : (acc.map Prod.fst).Nodup) (hs : ∀ x, seen.contains x = true ↔ x ∈ acc.map Prod.fst)
    (h : mapRest f dep n seen acc ls = .ok (out, rest)) :
    ∃ kvs,
      out = acc.reverse ++ kvs ∧
        MapTailP n ls kvs rest ∧
        vdepthMembers kvs + dep ≤ 64 ∧
        KeysOKMembers kvs ∧ ((acc.reverse ++ kvs).map Prod.fst).Nodup := by
  cases f with
  | zero => simp [mapRest] at h
  | succ f =>
    cases hsk : skip ls with
    | nil =>
      simp only [mapRest, hsk, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine
        ⟨[], by simp,
          .stop
            (ends_nil
              (by
                rw [← skip_eq]; exact hsk)),
          ?_, ?_, by simpa using nodup_rev hn⟩
      · simp only [vdepthMembers]
        omega
      · simp only [KeysOKMembers]
    | cons l
      ls' =>
      have hsb : skipB ls = l :: ls' := by
        rw [← skip_eq]; exact hsk
      by_cases hlt : FvdepCore.Scan.Yaml.indent l < n
      · simp only [mapRest, hsk, hlt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine
          ⟨[], by simp,
            .stop
              ((ends_cons hsb).mpr
                (by
                  rw [← indent_eq]; exact hlt)),
            ?_, ?_, by simpa using nodup_rev hn⟩
        · simp only [vdepthMembers]
          omega
        · simp only [KeysOKMembers]
      · cases hk : checkLine l with
        | error x => simp only [mapRest, hsk, hlt, ↓reduceIte, hk, reduceCtorEq] at h
        | ok u =>
          cases u
          by_cases heq : (FvdepCore.Scan.Yaml.indent l == n) = true
          · have hi : FvdepCore.Scan.Yaml.indent l = n := by simpa using heq
            cases he : entry f dep n seen l ls' with
            | error x => simp only [mapRest, hsk, hlt, ↓reduceIte, hk, heq, he, reduceCtorEq] at h
            | ok p =>
              obtain ⟨⟨k, w⟩, r⟩ := p
              simp only [mapRest, hsk, hlt, ↓reduceIte, hk, heq, he] at h
              obtain ⟨hE, hnew, hvd, hkk⟩ := entry_sound hd (skipB_cons hsb).1 hk hi he
              have hnew' : seen.contains k = false := hnew
              have hvd' : vdepth w + dep ≤ 64 := hvd
              have hkk' : KeysOK w := hkk
              have hnot : k ∉ acc.map Prod.fst := fun m => by
                rw [← hs k, hnew'] at m
                exact Bool.false_ne_true m
              have hn' : (((k, w) :: acc).map Prod.fst).Nodup := by
                simp only [List.map_cons]
                exact List.nodup_cons.2 ⟨hnot, hn⟩
              obtain ⟨kvs, rfl, hM, hvd2, hk2, hnd⟩ := mapRest_sound hd hn' (seen_insert hs) h
              refine ⟨(k, w) :: kvs, by simp, .more (hE ls hsb) hM, ?_, ?_, by simpa using hnd⟩
              · simp only [vdepthMembers]
                omega
              · simp only [KeysOKMembers]
                exact ⟨hkk', hk2⟩
          · simp only [Bool.not_eq_true] at heq
            simp only [mapRest, hsk, hlt, ↓reduceIte, hk, heq, Bool.false_eq_true,
              reduceCtorEq] at h
termination_by f
theorem entry_sound {f dep n : Nat} {seen : Std.HashSet String} {l : Line} {ls r : List Line}
    {kv : String × Node} (hd : dep ≤ 64) (hb : blank l = false) (hk : checkLine l = .ok ())
    (hi : FvdepCore.Scan.Yaml.indent l = n) (h : entry f dep n seen l ls = .ok (kv, r)) :
    (∀ ls0, skipB ls0 = l :: ls → EntryP n ls0 kv r) ∧
      seen.contains kv.1 = false ∧ vdepth kv.2 + dep ≤ 64 ∧ KeysOK kv.2 := by
  cases f with
  | zero => simp [entry] at h
  | succ f =>
    by_cases hq : ((content l).take 2 == ['?', ' ']) = true
    · have hst : content l = '?' :: ' ' :: (content l).drop 2 := take2_eq (by simpa using hq)
      by_cases hsp : (((content l).drop 2).head? == some ' ') = true
      · simp only [entry, hq, ↓reduceIte, hsp, reduceCtorEq] at h
      · simp only [Bool.not_eq_true] at hsp
        cases hek : explicitKey ((content l).drop 2) with
        | error x =>
          obtain ⟨rem, cause⟩ := x
          simp only [entry, hq, ↓reduceIte, hsp, Bool.false_eq_true, hek, onLine, reduceCtorEq] at h
        | ok k =>
          by_cases hdup : seen.contains k = true
          · simp only [entry, hq, ↓reduceIte, hsp, Bool.false_eq_true, hek, onLine, hdup,
              reduceCtorEq] at h
          · simp only [Bool.not_eq_true] at hdup
            cases hsk : skip ls with
            | nil =>
              simp only [entry, hq, ↓reduceIte, hsp, Bool.false_eq_true, hek, onLine, hdup, hsk,
                reduceCtorEq] at h
            | cons l2
              ls2 =>
              have hsb2 : skipB ls = l2 :: ls2 := by
                rw [← skip_eq]; exact hsk
              cases hk2 : checkLine l2 with
              | error x =>
                simp only [entry, hq, ↓reduceIte, hsp, Bool.false_eq_true, hek, onLine, hdup, hsk,
                  hk2, reduceCtorEq] at h
              | ok u =>
                cases u
                by_cases hc2 :
                  (FvdepCore.Scan.Yaml.indent l2 != n || (content l2).take 2 != [':', ' ']) = true
                · simp only [entry, hq, ↓reduceIte, hsp, Bool.false_eq_true, hek, onLine, hdup, hsk,
                    hk2, hc2, reduceCtorEq] at h
                · simp only [Bool.not_eq_true] at hc2
                  have ⟨hi2, ht2⟩ :
                    FvdepCore.Scan.Yaml.indent l2 = n ∧ (content l2).take 2 = [':', ' '] := by
                    simpa using hc2
                  have hst2 : content l2 = ':' :: ' ' :: (content l2).drop 2 := take2_eq ht2
                  by_cases hsp2 : (((content l2).drop 2).head? == some ' ') = true
                  · simp only [entry, hq, ↓reduceIte, hsp, Bool.false_eq_true, hek, onLine, hdup,
                      hsk, hk2, hc2, hsp2, reduceCtorEq] at h
                  · simp only [Bool.not_eq_true] at hsp2
                    by_cases hdash :
                      ((content l2).drop 2 == ['-'] || ((content l2).drop 2).take 2 == ['-', ' ']) =
                        true
                    · simp only [entry, hq, ↓reduceIte, hsp, Bool.false_eq_true, hek, onLine, hdup,
                        hsk, hk2, hc2, hsp2, hdash, reduceCtorEq] at h
                    · simp only [Bool.not_eq_true] at hdash
                      cases hev : explicitValue f dep n l2 ((content l2).drop 2) ls2 with
                      | error x =>
                        simp only [entry, hq, ↓reduceIte, hsp, Bool.false_eq_true, hek, onLine,
                          hdup, hsk, hk2, hc2, hsp2, hdash, hev, reduceCtorEq] at h
                      | ok p =>
                        obtain ⟨w, r2⟩ := p
                        simp only [entry, hq, ↓reduceIte, hsp, Bool.false_eq_true, hek, onLine,
                          hdup, hsk, hk2, hc2, hsp2, hdash, hev, Except.ok.injEq,
                          Prod.mk.injEq] at h
                        obtain ⟨rfl, rfl⟩ := h
                        obtain ⟨hA, hvd, hkk⟩ := explicitValue_sound hd hev
                        refine ⟨fun ls0 hsb0 => ?_, hdup, hvd, hkk⟩
                        exact
                          .explicit hsb0 (struct_iff.mpr ⟨hb, hk, hi, hst⟩) (by simpa using hsp)
                            (explicitKey_iff.mp hek) hsb2
                            (struct_iff.mpr ⟨(skipB_cons hsb2).1, hk2, hi2, hst2⟩)
                            (by simpa using hsp2) hA
    · simp only [Bool.not_eq_true] at hq
      simp only [entry, hq, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hK, hnew, hvd, hkk⟩ := keyed_sound hd h
      exact ⟨fun ls0 hsb0 => .implicit hsb0 (struct_iff.mpr ⟨hb, hk, hi, rfl⟩) hK, hnew, hvd, hkk⟩
termination_by f
theorem keyed_sound {f dep c : Nat} {seen : Std.HashSet String} {l : Line} {text : List Char}
    {ls r : List Line} {kv : String × Node} (hd : dep ≤ 64)
    (h : keyed f dep c seen l text ls = .ok (kv, r)) :
    KeyedP c text ls kv r ∧ seen.contains kv.1 = false ∧ vdepth kv.2 + dep ≤ 64 ∧ KeysOK kv.2 := by
  cases f with
  | zero => simp [keyed] at h
  | succ f =>
    cases hkey : key text with
    | error x =>
      obtain ⟨rem, cause⟩ := x
      simp only [keyed, hkey, onLine, reduceCtorEq] at h
    | ok p =>
      obtain ⟨k, aft⟩ := p
      by_cases hdup : seen.contains k = true
      · simp only [keyed, hkey, onLine, hdup, ↓reduceIte, reduceCtorEq] at h
      · simp only [Bool.not_eq_true] at hdup
        cases aft with
        | nil =>
          cases hch : child f dep c l ls with
          | error x =>
            simp only [keyed, hkey, onLine, hdup, Bool.false_eq_true, ↓reduceIte, hch,
              reduceCtorEq] at h
          | ok q =>
            obtain ⟨w, r2⟩ := q
            simp only [keyed, hkey, onLine, hdup, Bool.false_eq_true, ↓reduceIte, hch,
              Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hC, hvd, hkk⟩ := child_sound hd hch
            exact ⟨.child (key_sound hkey (.inl rfl)) hC, hdup, hvd, hkk⟩
        | cons a vt =>
          by_cases ha : (a != ' ') = true
          · simp only [keyed, hkey, onLine, hdup, Bool.false_eq_true, ↓reduceIte, ha,
              reduceCtorEq] at h
          · simp only [Bool.not_eq_true] at ha
            have ha' : a = ' ' := by simpa using ha
            subst ha'
            by_cases hsp : (vt.head? == some ' ') = true
            · simp only [keyed, hkey, onLine, hdup, Bool.false_eq_true, ↓reduceIte, ha, hsp,
                reduceCtorEq] at h
            · simp only [Bool.not_eq_true] at hsp
              cases hv : value (dep + 1) c l vt ls with
              | error x =>
                simp only [keyed, hkey, onLine, hdup, Bool.false_eq_true, ↓reduceIte, ha, hsp, hv,
                  reduceCtorEq] at h
              | ok q =>
                obtain ⟨w, r2⟩ := q
                simp only [keyed, hkey, onLine, hdup, Bool.false_eq_true, ↓reduceIte, ha, hsp, hv,
                  Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨hV, hvd, hkk⟩ := value_sound (by omega) hv
                exact
                  ⟨.value (key_sound hkey (.inr rfl)) (by simpa using hsp) hV, hdup,
                    (show vdepth w + dep ≤ 64 by omega), hkk⟩
termination_by f
theorem child_sound {f dep c : Nat} {kl : Line} {ls r : List Line} {v : Node} (hd : dep ≤ 64)
    (h : child f dep c kl ls = .ok (v, r)) : ChildP c ls v r ∧ vdepth v + dep ≤ 64 ∧ KeysOK v := by
  cases f with
  | zero => simp [child] at h
  | succ f =>
    cases hsk : skip ls with
    | nil => simp only [child, hsk, reduceCtorEq] at h
    | cons l
      ls' =>
      have hsb : skipB ls = l :: ls' := by
        rw [← skip_eq]; exact hsk
      cases hk : checkLine l with
      | error x => simp only [child, hsk, hk, reduceCtorEq] at h
      | ok u =>
        cases u
        by_cases hle : FvdepCore.Scan.Yaml.indent l ≤ c
        · simp only [child, hsk, hk, hle, ↓reduceIte, reduceCtorEq] at h
        · by_cases hdp : maxDepth < dep + 1
          · simp only [child, hsk, hk, hle, ↓reduceIte, hdp, reduceCtorEq] at h
          · have hd1 : dep + 1 ≤ 64 := by
              simp only [maxDepth] at hdp
              omega
            have hlt : c < indent l := by
              rw [← indent_eq]
              omega
            by_cases hs : (content l == ['-'] || (content l).take 2 == ['-', ' ']) = true
            · cases hq : seqRest f (dep + 1) (FvdepCore.Scan.Yaml.indent l) [] ls with
              | error x =>
                simp only [child, hsk, hk, hle, ↓reduceIte, hdp, hs, hq, reduceCtorEq] at h
              | ok p =>
                obtain ⟨items, r2⟩ := p
                simp only [child, hsk, hk, hle, ↓reduceIte, hdp, hs, hq, Except.ok.injEq,
                  Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨vs, hvs, hT, hvd, hkk⟩ := seqRest_sound hd1 hq
                simp only [List.reverse_nil, List.nil_append] at hvs
                subst hvs
                rw [indent_eq] at hT
                refine ⟨.seq hsb hlt (seqTail_seq hsb rfl hT), ?_, ?_⟩
                · simp only [vdepth]
                  omega
                · simp only [KeysOK]
                  exact hkk
            · simp only [Bool.not_eq_true] at hs
              cases hq : mapRest f (dep + 1) (FvdepCore.Scan.Yaml.indent l) {} [] ls with
              | error x =>
                simp only [child, hsk, hk, hle, ↓reduceIte, hdp, hs, Bool.false_eq_true, hq,
                  reduceCtorEq] at h
              | ok p =>
                obtain ⟨kvs, r2⟩ := p
                simp only [child, hsk, hk, hle, ↓reduceIte, hdp, hs, Bool.false_eq_true, hq,
                  Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨kvs', hkv, hT, hvd, hkk, hnd⟩ := mapRest_sound hd1 (by simp) seen_empty hq
                simp only [List.reverse_nil, List.nil_append] at hkv hnd
                subst hkv
                rw [indent_eq] at hT
                refine ⟨.map hsb hlt (mapTail_map hsb rfl hT), ?_, ?_⟩
                · simp only [vdepth]
                  omega
                · simp only [KeysOK]
                  exact ⟨hnd, hkk⟩
termination_by f
theorem seqRest_sound {f dep m : Nat} {acc : List Node} {ls rest : List Line} {out : List Node}
    (hd : dep ≤ 64) (h : seqRest f dep m acc ls = .ok (out, rest)) :
    ∃ vs,
      out = acc.reverse ++ vs ∧
        SeqTailP m ls vs rest ∧ vdepthList vs + dep ≤ 64 ∧ KeysOKList vs := by
  cases f with
  | zero => simp [seqRest] at h
  | succ f =>
    cases hsk : skip ls with
    | nil =>
      simp only [seqRest, hsk, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine
        ⟨[], by simp,
          .stop
            (ends_nil
              (by
                rw [← skip_eq]; exact hsk)),
          ?_, ?_⟩
      · simp only [vdepthList]
        omega
      · simp only [KeysOKList]
    | cons l
      ls' =>
      have hsb : skipB ls = l :: ls' := by
        rw [← skip_eq]; exact hsk
      by_cases hlt : FvdepCore.Scan.Yaml.indent l < m
      · simp only [seqRest, hsk, hlt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine
          ⟨[], by simp,
            .stop
              ((ends_cons hsb).mpr
                (by
                  rw [← indent_eq]; exact hlt)),
            ?_, ?_⟩
        · simp only [vdepthList]
          omega
        · simp only [KeysOKList]
      · cases hk : checkLine l with
        | error x => simp only [seqRest, hsk, hlt, ↓reduceIte, hk, reduceCtorEq] at h
        | ok u =>
          cases u
          by_cases hne : (FvdepCore.Scan.Yaml.indent l != m) = true
          · simp only [seqRest, hsk, hlt, ↓reduceIte, hk, hne, reduceCtorEq] at h
          · simp only [Bool.not_eq_true] at hne
            have hi : FvdepCore.Scan.Yaml.indent l = m := by simpa using hne
            by_cases h1 : (content l == ['-']) = true
            · simp only [seqRest, hsk, hlt, ↓reduceIte, hk, hne, Bool.false_eq_true, h1,
                reduceCtorEq] at h
            · simp only [Bool.not_eq_true] at h1
              by_cases h2 : ((content l).take 2 != ['-', ' ']) = true
              · simp only [seqRest, hsk, hlt, ↓reduceIte, hk, hne, Bool.false_eq_true, h1, h2,
                  reduceCtorEq] at h
              · simp only [Bool.not_eq_true] at h2
                have hst : content l = '-' :: ' ' :: (content l).drop 2 :=
                  take2_eq (by simpa using h2)
                cases hit : item f dep m l ((content l).drop 2) ls' with
                | error x =>
                  simp only [seqRest, hsk, hlt, ↓reduceIte, hk, hne, Bool.false_eq_true, h1, h2,
                    hit, reduceCtorEq] at h
                | ok p =>
                  obtain ⟨w, r⟩ := p
                  simp only [seqRest, hsk, hlt, ↓reduceIte, hk, hne, Bool.false_eq_true, h1, h2,
                    hit] at h
                  obtain ⟨hI, hvd, hkk⟩ := item_sound hd hit
                  obtain ⟨vs, rfl, hT, hvd2, hk2⟩ := seqRest_sound hd h
                  refine
                    ⟨w :: vs, by simp,
                      .more (hI ls hsb (struct_iff.mpr ⟨(skipB_cons hsb).1, hk, hi, hst⟩)) hT, ?_,
                      ?_⟩
                  · simp only [vdepthList]
                    omega
                  · simp only [KeysOKList]
                    exact ⟨hkk, hk2⟩
termination_by f
theorem item_sound {f dep m : Nat} {l : Line} {t : List Char} {ls r : List Line} {v : Node}
    (hd : dep ≤ 64) (h : item f dep m l t ls = .ok (v, r)) :
    (∀ ls0, skipB ls0 = l :: ls → Struct l m ('-' :: ' ' :: t) → ItemP m ls0 v r) ∧
      vdepth v + dep ≤ 64 ∧ KeysOK v := by
  cases f with
  | zero => simp [item] at h
  | succ f =>
    by_cases hsp : (t.head? == some ' ') = true
    · simp only [item, hsp, ↓reduceIte, reduceCtorEq] at h
    · simp only [Bool.not_eq_true] at hsp
      have hsp' : t.head? ≠ some ' ' := by simpa using hsp
      by_cases hse : startsEntry t = true
      · by_cases hdp : maxDepth < dep + 1
        · simp only [item, hsp, Bool.false_eq_true, ↓reduceIte, hse, hdp, reduceCtorEq] at h
        · have hd1 : dep + 1 ≤ 64 := by
            simp only [maxDepth] at hdp
            omega
          cases hc : compact f (dep + 1) (m + 2) l t ls with
          | error x =>
            simp only [item, hsp, Bool.false_eq_true, ↓reduceIte, hse, hdp, hc, reduceCtorEq] at h
          | ok p =>
            obtain ⟨kvs, r2⟩ := p
            simp only [item, hsp, Bool.false_eq_true, ↓reduceIte, hse, hdp, hc, Except.ok.injEq,
              Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hC, hvd, hkk, hnd⟩ := compact_sound hd1 hc
            refine ⟨fun ls0 hsb0 hst => .compact hsb0 hst hsp' hC, ?_, ?_⟩
            · simp only [vdepth]
              omega
            · simp only [KeysOK]
              exact ⟨hnd, hkk⟩
      · simp only [Bool.not_eq_true] at hse
        simp only [item, hsp, Bool.false_eq_true, ↓reduceIte, hse] at h
        obtain ⟨hV, hvd, hkk⟩ := value_sound (by omega) h
        exact ⟨fun ls0 hsb0 hst => .value hsb0 hst hsp' hV, by omega, hkk⟩
termination_by f
theorem compact_sound {f dep c : Nat} {l : Line} {t : List Char} {ls r : List Line}
    {kvs : List (String × Node)} (hd : dep ≤ 64) (h : compact f dep c l t ls = .ok (kvs, r)) :
    CompactP c t ls kvs r ∧
      vdepthMembers kvs + dep ≤ 64 ∧ KeysOKMembers kvs ∧ (kvs.map Prod.fst).Nodup := by
  cases f with
  | zero => simp [compact] at h
  | succ f =>
    cases hk : keyed f dep c {} l t ls with
    | error x => simp only [compact, hk, reduceCtorEq] at h
    | ok p =>
      obtain ⟨⟨k, w⟩, r2⟩ := p
      simp only [compact, hk] at h
      obtain ⟨hK, -, hvd, hkk⟩ := keyed_sound hd hk
      have hvd' : vdepth w + dep ≤ 64 := hvd
      have hkk' : KeysOK w := hkk
      obtain ⟨kvs', hout, hT, hvd2, hk2, hnd⟩ :=
        mapRest_sound (acc := [(k, w)]) hd (by simp) (seen_insert seen_empty) h
      have e : kvs = (k, w) :: kvs' := by simpa using hout
      subst e
      refine ⟨.mk hK hT, ?_, ?_, by simpa using hnd⟩
      · simp only [vdepthMembers]
        omega
      · simp only [KeysOKMembers]
        exact ⟨hkk', hk2⟩
termination_by f
theorem explicitValue_sound {f dep n : Nat} {l : Line} {vt : List Char} {ls r : List Line}
    {v : Node} (hd : dep ≤ 64) (h : explicitValue f dep n l vt ls = .ok (v, r)) :
    AfterP n vt ls v r ∧ vdepth v + dep ≤ 64 ∧ KeysOK v := by
  cases f with
  | zero => simp [explicitValue] at h
  | succ f =>
    by_cases hse : startsEntry vt = true
    · by_cases hdp : maxDepth < dep + 1
      · simp only [explicitValue, hse, ↓reduceIte, hdp, reduceCtorEq] at h
      · have hd1 : dep + 1 ≤ 64 := by
          simp only [maxDepth] at hdp
          omega
        cases hc : compact f (dep + 1) (n + 2) l vt ls with
        | error x => simp only [explicitValue, hse, ↓reduceIte, hdp, hc, reduceCtorEq] at h
        | ok p =>
          obtain ⟨kvs, r2⟩ := p
          simp only [explicitValue, hse, ↓reduceIte, hdp, hc, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hC, hvd, hkk, hnd⟩ := compact_sound hd1 hc
          refine ⟨.compact hC, ?_, ?_⟩
          · simp only [vdepth]
            omega
          · simp only [KeysOK]
            exact ⟨hnd, hkk⟩
    · simp only [Bool.not_eq_true] at hse
      simp only [explicitValue, hse, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hV, hvd, hkk⟩ := value_sound (by omega) h
      exact ⟨.value hV, by omega, hkk⟩
termination_by f
end

end FvdepAudit.Scan.Yaml.Proof

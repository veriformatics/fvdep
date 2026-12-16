import FvdepAudit.Package.Grammar.Proof
import FvdepAudit.Scan.Layout.Proof
import FvdepAudit.Scan.Uv.Spec

/-! F4's layout (U1–U5, L1): the shipped checks + records (`FvdepCore.Scan.Uv`) decide
`FvdepAudit.Scan.Uv.Spec`'s forms. -/

namespace FvdepAudit.Scan.Uv.Proof

open FvdepCore.Scan FvdepCore.Scan.Layout FvdepCore.Scan.Uv
open FvdepAudit.Scan.Layout.Spec FvdepAudit.Scan.Layout.Proof FvdepAudit.Scan.Uv.Spec
open FvdepAudit.Package.Grammar.Proof (brk_append brk_free brk_some brk_none)
open FvdepCore.Scan.Toml (Value)

/-! ## Lists -/

theorem mapError_ok {α : Type} (g : String → String) (r : Except String α) (a : α) :
    r.mapError g = .ok a ↔ r = .ok a := by cases r <;> simp [Except.mapError]

theorem map_ok {α β : Type} (g : α → β) (r : Except String α) (b : β) :
    r.map g = .ok b ↔ ∃ a, r = .ok a ∧ g a = b := by cases r <;> simp [Except.map]

/-! ## U4: sources -/

theorem kindName_iff (k : String) (c : SrcKind) : (k, c) ∈ kindNamesS ↔ k = c.text := by
  cases c <;> simp [kindNamesS, SrcKind.text, eq_comm]

theorem kindOf_some {k : String} {c : SrcKind} (h : kindOf k = some c) : k = c.text := by
  have := List.find?_some h
  simp only [beq_iff_eq] at this
  exact this.symm

theorem kindOf_text (c : SrcKind) : kindOf c.text = some c := by cases c <;> rfl

theorem kindOf_isSome (k : String) : (kindOf k).isSome = decide (k ∈ kindNamesS.map Prod.fst) := by
  cases h : kindOf k with
  | some c =>
    rw [kindOf_some h]
    simp only [Option.isSome_some, List.mem_map, Prod.exists, exists_and_right, exists_eq_right]
    cases c <;> simp [kindNamesS, SrcKind.text]
  | none =>
    simp only [Option.isSome_none, Bool.false_eq, decide_eq_false_iff_not, List.mem_map,
      Prod.exists, exists_and_right, exists_eq_right, not_exists]
    intro c hc
    rw [(kindName_iff k c).mp hc, kindOf_text] at h
    cases h

theorem filter_single_lookup {p : String → Bool} :
    ∀ {kvs : List (String × Value)} {k : String} {w : Value},
      kvs.filter (fun kv => p kv.1) = [(k, w)] → kvs.lookup k = some w
  | [], _, _, h => by simp at h
  | (k', w') :: rest, k, w, h => by
    by_cases hp : p k' = true
    · simp only [List.filter_cons, hp, ↓reduceIte, List.cons.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, -⟩ := h
      simp
    · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte] at h
      have hk : p k = true := by
        have : (k, w) ∈ rest.filter (fun kv => p kv.1) := by
          rw [h]; exact List.mem_cons_self
        exact (List.mem_filter.mp this).2
      have hne : (k == k') = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro e
        subst e
        exact hp hk
      rw [List.lookup_cons, hne]
      exact filter_single_lookup h

theorem optStr_of_strs {kvs : List (String × Value)} (h : ∀ kv ∈ kvs, IsStr kv.2) (k : String) :
    OptStrAt kvs k (getStr? kvs k) := by
  cases hl : kvs.lookup k with
  | none => simp [getStr?, hl, OptStrAt]
  | some w =>
    obtain ⟨s, rfl⟩ := h (k, w) (FvdepAudit.Scan.Layout.Proof.mem_of_lookup hl)
    simp [getStr?, hl, OptStrAt]

theorem single_of_length {α : Type} : ∀ {l : List α}, l.length = 1 → ∃ a, l = [a]
  | [], h => by simp at h
  | [a], _ => ⟨a, rfl⟩
  | _ :: _ :: _, h => by simp at h

theorem kinds_filter (kvs : List (String × Value)) :
    kvs.filter (fun kv => (kindOf kv.1).isSome) =
      kvs.filter fun kv => decide (kv.1 ∈ kindNamesS.map Prod.fst) := by
  apply List.filter_congr
  intro kv _
  exact kindOf_isSome kv.1

theorem strs_all (kvs : List (String × Value)) :
    allOk (fun kv => under kv.1 (unit (str kv.2))) kvs = .ok () ↔ ∀ kv ∈ kvs, IsStr kv.2 := by
  rw [allOk_iff]
  exact forall₂_congr fun kv _ => by rw [under_ok, unit_str]

theorem member_chk (c : SrcKind) (k : String) :
    (k == c.text || ((c == .url || c == .git) && k == "subdirectory")) = true ↔
      k = c.text ∨ k = "subdirectory" ∧ (c = .url ∨ c = .git) := by
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true]
  exact or_congr_right and_comm

theorem source_ok (v : Value) (s : Source) : source v = .ok s ↔ SourceS v s := by
  constructor
  · intro h
    cases v with
    | tbl kvs =>
      simp only [source, tbl, bind, Except.bind] at h
      cases hs : allOk (fun kv => under kv.1 (unit (str kv.2))) kvs with
      | error e =>
        rw [hs] at h; cases h
      | ok u =>
        simp only [hs] at h
        have hstr :=
          (strs_all kvs).mp
            (by
              cases u; exact hs)
        rcases hf : kvs.filter (fun kv => (kindOf kv.1).isSome) with _ | ⟨⟨k, w⟩, _ | ⟨_, _⟩⟩
        · simp only [hf] at h; cases h
        · simp only [hf] at h
          cases hk : kindOf k with
          | none =>
            simp only [hk] at h; cases h
          | some c =>
            simp only [hk] at h
            cases hm :
              allOk
                (fun kv =>
                  if
                      (kv.1 == c.text || ((c == .url || c == .git) && kv.1 == "subdirectory")) =
                        true then
                    Except.ok ()
                  else Except.error ("/" ++ kv.1 ++ ": an unknown member"))
                kvs with
            | error e =>
              simp only [hm] at h; cases h
            | ok u' =>
              simp only [hm, pure, Except.pure, Except.ok.injEq] at h
              subst h
              have hlk := filter_single_lookup (p := fun k => (kindOf k).isSome) hf
              obtain ⟨sv, rfl⟩ := hstr (k, w) (FvdepAudit.Scan.Layout.Proof.mem_of_lookup hlk)
              have hall :=
                (allOk_iff _ kvs).mp
                  (by
                    cases u'; exact hm)
              refine ⟨kvs, rfl, hstr, ?_, k, ?_, ?_, ?_, optStr_of_strs hstr _⟩
              · rw [← kinds_filter, hf]
                rfl
              · rw [kindName_iff]
                exact kindOf_some hk
              · exact hlk
              · intro kv hkv
                have := hall kv hkv
                split at this
                · rename_i hc
                  rw [member_chk] at hc
                  rcases hc with hc | hc
                  · exact Or.inl (hc.trans (kindOf_some hk).symm)
                  · exact Or.inr hc
                · cases this
        · simp only [hf] at h; cases h
    | _ => simp [source, tbl, bind, Except.bind] at h
  · rintro ⟨kvs, rfl, hstr, hlen, name, hname, hlk, hmem, hsub⟩
    have hname' := (kindName_iff name s.kind).mp hname
    subst hname'
    have hs : allOk (fun kv => under kv.1 (unit (str kv.2))) kvs = .ok () := (strs_all kvs).mpr hstr
    have hin : (s.kind.text, Value.str s.value) ∈ kvs.filter (fun kv => (kindOf kv.1).isSome) := by
      rw [List.mem_filter]
      exact
        ⟨FvdepAudit.Scan.Layout.Proof.mem_of_lookup hlk, by
          rw [kindOf_text]; rfl⟩
    have hf : kvs.filter (fun kv => (kindOf kv.1).isSome) = [(s.kind.text, .str s.value)] := by
      rw [kinds_filter] at hin ⊢
      obtain ⟨x, hx⟩ := single_of_length hlen
      rw [hx] at hin ⊢
      simp only [List.mem_singleton] at hin
      rw [hin]
    have hm :
      allOk
          (fun kv =>
            if
                (kv.1 == s.kind.text ||
                    ((s.kind == .url || s.kind == .git) && kv.1 == "subdirectory")) =
                  true then
              Except.ok ()
            else Except.error ("/" ++ kv.1 ++ ": an unknown member"))
          kvs =
        .ok () := by
      rw [allOk_iff]
      intro kv hkv
      have hc :
        (kv.1 == s.kind.text || ((s.kind == .url || s.kind == .git) && kv.1 == "subdirectory")) =
          true :=
        (member_chk s.kind kv.1).mpr (hmem kv hkv)
      simp only [hc, ↓reduceIte]
    simp only [source, tbl, bind, Except.bind, hs, hf, kindOf_text, hm, pure, Except.pure,
      Except.ok.injEq]
    rw [getStr?_eq hsub]

/-! ## U4: hashes + archives -/

theorem hashLen_iff (a : List Char) (n : Nat) :
    hashLen a = some n ↔ (String.ofList a, n) ∈ hashAlgsS := by
  constructor
  · intro h
    unfold hashLen at h
    split at h
    all_goals
      first
      | (simp only [Option.some.injEq] at h; subst h; decide)
      | simp at h
  · intro h
    simp only [hashAlgsS, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩ | ⟨ha, rfl⟩ <;>
      · have := congrArg String.toList ha
        simp only [String.toList_ofList] at this
        subst this
        rfl

theorem colon_free {alg : String} {n : Nat} (h : (alg, n) ∈ hashAlgsS) : ':' ∉ alg.toList := by
  simp only [hashAlgsS, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide

theorem sha256_iff (a : List Char) :
    (a == ['s', 'h', 'a', '2', '5', '6']) = true ↔ String.ofList a = "sha256" := by
  constructor
  · intro h
    rw [beq_iff_eq.mp h]
  · intro h
    have := congrArg String.toList h
    simp only [String.toList_ofList] at this
    subst this
    rfl

theorem hash_ok (s : String) (f : Option String) : hashFact s = some f ↔ HashS s f := by
  constructor
  · intro h
    unfold hashFact at h
    rcases hb : FvdepCore.Package.Grammar.brk ':' s.toList with ⟨a, _ | hx⟩
    · simp [hb] at h
    · simp only [hb] at h
      obtain ⟨hs, ha⟩ := brk_some hb
      cases hl : hashLen a with
      | none => simp [hl] at h
      | some n =>
        simp only [hl] at h
        by_cases hc : (hx.length == n && hx.all FvdepCore.Package.Grammar.hexChar) = true
        · simp only [hc, ↓reduceIte, Option.some.injEq] at h
          subst h
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
            FvdepAudit.Package.Grammar.Proof.hexChar_iff] at hc
          refine
            ⟨String.ofList a, String.ofList hx, n, ?_, (hashLen_iff a n).mp hl, by simpa using hc.1,
              by simpa using hc.2, ?_⟩
          · apply String.toList_inj.mp
            simp [String.toList_append, hs]
          · by_cases h6 : (a == ['s', 'h', 'a', '2', '5', '6']) = true
            · exact Or.inl ⟨(sha256_iff a).mp h6, by simp [h6]⟩
            · refine Or.inr ⟨fun e => h6 ((sha256_iff a).mpr e), by simp [h6]⟩
        · simp [hc] at h
  · rintro ⟨alg, hx, n, rfl, hmem, hlen, hhex, hf⟩
    have hb :
      FvdepCore.Package.Grammar.brk ':' (alg ++ ":" ++ hx).toList =
        (alg.toList, some hx.toList) := by
      have : (alg ++ ":" ++ hx).toList = alg.toList ++ ':' :: hx.toList := by
        simp [String.toList_append]
      rw [this]
      exact brk_append ':' _ _ (colon_free hmem)
    have hl : hashLen alg.toList = some n := (hashLen_iff _ n).mpr (by simpa using hmem)
    have hc :
      (hx.toList.length == n && hx.toList.all FvdepCore.Package.Grammar.hexChar) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
        FvdepAudit.Package.Grammar.Proof.hexChar_iff]
      exact ⟨hlen, hhex⟩
    unfold hashFact
    simp only [hb, hl, hc, ↓reduceIte, Option.some.injEq]
    rcases hf with ⟨rfl, rfl⟩ | ⟨hne, rfl⟩
    · simp only [String.ofList_toList]
      rfl
    · have : (alg.toList == ['s', 'h', 'a', '2', '5', '6']) = false := by
        cases h : (alg.toList == ['s', 'h', 'a', '2', '5', '6'])
        · rfl
        · exact absurd (by simpa using (sha256_iff _).mp h) hne
      simp [this]

theorem hashS_unique {s : String} {f f' : Option String} (h : HashS s f) (h' : HashS s f') :
    f = f' := by
  have a := (hash_ok s f).mpr h
  have b := (hash_ok s f').mpr h'
  rw [a] at b
  exact Option.some.inj b

theorem hashChk_ok (v : Value) : hashChk v = .ok () ↔ ∃ s f, v = .str s ∧ HashS s f := by
  cases v with
  | str
    s =>
    simp only [hashChk, str, bind, Except.bind, Value.str.injEq, exists_and_left, exists_eq_left']
    cases h : hashFact s with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff,
        not_exists]
      intro f hf
      rw [(hash_ok s f).mpr hf] at h
      cases h
    | some f =>
      simp only [Option.isSome_some, ↓reduceIte, true_iff]
      exact ⟨f, (hash_ok s f).mp h⟩
  | _ => simp [hashChk, str, bind, Except.bind]

theorem sizeChk_ok (v : Value) : sizeChk v = .ok () ↔ ∃ n : Int, v = .int n ∧ 0 ≤ n := by
  cases v with
  | int n =>
    simp only [sizeChk, Value.int.injEq, exists_eq_left']
    by_cases h : 0 ≤ n <;> simp [h]
  | _ => simp [sizeChk]

theorem archive_corr (wheel : Bool) : Corr (archiveRules wheel) (archiveRulesS wheel) := by
  cases wheel
  · exact
      ⟨⟨rfl, unit_str, rfl, unit_str, rfl, hashChk_ok, rfl, sizeChk_ok, rfl, unit_str, trivial⟩,
        rfl⟩
  · exact
      ⟨⟨rfl, unit_str, rfl, unit_str, rfl, hashChk_ok, rfl, sizeChk_ok, rfl, unit_str, rfl,
          unit_str, trivial⟩,
        rfl⟩

theorem archive_ok (wheel : Bool) (v : Value) (f : Option String) :
    archive wheel v = .ok f ↔ ArchiveS wheel v f := by
  constructor
  · intro h
    cases v with
    | tbl kvs =>
      simp only [archive, tbl, bind, Except.bind] at h
      cases hp : pass (archiveRules wheel) kvs with
      | error e =>
        simp only [hp] at h; cases h
      | ok u =>
        simp only [hp, pure, Except.pure, Except.ok.injEq] at h
        subst h
        have hps :=
          (pass_iff (archive_corr wheel) kvs).mp
            (by
              cases u; exact hp)
        refine ⟨kvs, rfl, hps, ?_⟩
        cases hl : kvs.lookup "hash" with
        | none => simp [getStr?, hl]
        | some
          w =>
          obtain ⟨s, f', rfl, hf'⟩ : ∃ s f, w = .str s ∧ HashS s f := by
            have := pass_lookup hps (by cases wheel <;> rfl) hl
            exact this
          simp only [getStr?, hl, (hash_ok s f').mpr hf']
          exact hf'
    | _ => simp [archive, tbl, bind, Except.bind] at h
  · rintro ⟨kvs, rfl, hps, hf⟩
    have hp := (pass_iff (archive_corr wheel) kvs).mpr hps
    simp only [archive, tbl, bind, Except.bind, hp, pure, Except.pure, Except.ok.injEq]
    cases hl : kvs.lookup "hash" with
    | none =>
      simp only [hl] at hf; simp [getStr?, hl, hf]
    | some w =>
      cases w with
      | str s =>
        simp only [hl] at hf
        simp [getStr?, hl, (hash_ok s f).mpr hf]
      | _ =>
        obtain ⟨s, f', h1, -⟩ : ∃ s f, _ = Value.str s ∧ HashS s f := by
          have := pass_lookup hps (by cases wheel <;> rfl) hl
          exact this
        cases h1

/-! ## U5: edges -/

theorem optStr_of_lookup {kvs : List (String × Value)} {k : String}
    (h : ∀ w, kvs.lookup k = some w → IsStr w) : OptStrAt kvs k (getStr? kvs k) := by
  cases hl : kvs.lookup k with
  | none => simp [getStr?, hl, OptStrAt]
  | some w =>
    obtain ⟨s, rfl⟩ := h w hl
    simp [getStr?, hl, OptStrAt]

theorem unit_source (v : Value) : unit (source v) = .ok () ↔ ∃ s, SourceS v s := by
  rw [unit_ok]
  exact exists_congr fun s => source_ok v s

theorem edge_corr : Corr edgeRules edgeRulesS :=
  ⟨⟨rfl, unit_str, rfl, unit_str, rfl, unit_source, rfl, unit_str, rfl, strsChk_ok, trivial⟩, rfl⟩

theorem edge_ok (v : Value) (e : Edge) : edge v = .ok e ↔ EdgeS v e := by
  constructor
  · intro h
    cases v with
    | tbl kvs =>
      simp only [edge, tbl, bind, Except.bind] at h
      cases hp : pass edgeRules kvs with
      | error err =>
        simp only [hp] at h; cases h
      | ok u =>
        simp only [hp] at h
        have hps :=
          (pass_iff edge_corr kvs).mp
            (by
              cases u; exact hp)
        cases hn : need kvs "name" with
        | error err =>
          simp only [hn] at h; cases h
        | ok u1 =>
          simp only [hn] at h
          have hn' :=
            (need_ok kvs "name").mp
              (by
                cases u1; exact hn)
          obtain ⟨wn, hwn⟩ := Option.isSome_iff_exists.mp hn'
          obtain ⟨sn, rfl⟩ : IsStr wn := pass_lookup hps rfl hwn
          by_cases hv : (getStr? kvs "version" == some "") = true
          · simp [hv] at h
          · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h
            have hver := optStr_of_lookup (k := "version") fun w hw => pass_lookup hps rfl hw
            cases hs : kvs.lookup "source" with
            | none =>
              simp only [hs, pure, Except.pure, Except.ok.injEq] at h
              subst h
              refine
                ⟨kvs, rfl, hps, by simp [StrAt, getStr, hwn], hver, by simpa using hv, by simp [hs],
                  ?_⟩
              cases hx : kvs.lookup "extra" with
              | none => exact Or.inl ⟨hx, by simp [getArr, hx, strs]⟩
              | some w =>
                obtain ⟨xs, rfl, hxs⟩ : IsStrs w := pass_lookup hps rfl hx
                refine Or.inr ?_
                simp only [getArr, hx]
                rw [← strs_arr hxs]
            | some w =>
              simp only [hs] at h
              cases hsrc : source w with
              | error err => simp [hsrc, Except.map] at h
              | ok src =>
                simp only [hsrc, Except.map, pure, Except.pure, Except.ok.injEq] at h
                subst h
                refine
                  ⟨kvs, rfl, hps, by simp [StrAt, getStr, hwn], hver, by simpa using hv, by
                    simp only [hs]; exact ⟨src, (source_ok w src).mp hsrc, rfl⟩, ?_⟩
                cases hx : kvs.lookup "extra" with
                | none => exact Or.inl ⟨hx, by simp [getArr, hx, strs]⟩
                | some w' =>
                  obtain ⟨xs, rfl, hxs⟩ : IsStrs w' := pass_lookup hps rfl hx
                  refine Or.inr ?_
                  simp only [getArr, hx]
                  rw [← strs_arr hxs]
    | _ => simp [edge, tbl, bind, Except.bind] at h
  · rintro ⟨kvs, rfl, hps, hn, hver, hne, hsrc, hx⟩
    have hp := (pass_iff edge_corr kvs).mpr hps
    have hn' : need kvs "name" = .ok () :=
      (need_ok kvs "name").mpr
        (by
          simp [StrAt] at hn; simp [hn])
    have hv : (getStr? kvs "version" == some "") = false := by
      rw [getStr?_eq hver]
      simpa using hne
    simp only [edge, tbl, bind, Except.bind, hp, hn', hv, Bool.false_eq_true, ↓reduceIte]
    cases hs : kvs.lookup "source" with
    | none =>
      simp only [hs] at hsrc
      simp only [pure, Except.pure, Except.ok.injEq]
      rw [getStr_eq hn, getStr?_eq hver, getArr_strs hx, ← hsrc]
    | some w =>
      simp only [hs] at hsrc
      obtain ⟨src, hw, hes⟩ := hsrc
      simp only [(source_ok w src).mpr hw, Except.map, pure, Except.pure, Except.ok.injEq]
      rw [getStr_eq hn, getStr?_eq hver, getArr_strs hx, ← hes]

theorem edgesOf_ok (v : Value) (es : List Edge) : edgesOf v = .ok es ↔ EdgesS v es := by
  cases v with
  | arr
    xs =>
    simp only [edgesOf, arr, bind, Except.bind, EdgesS, Value.arr.injEq, exists_eq_left']
    rw [mapAt_ok]
    exact and_congr_right fun _ => forall₂_congr fun q _ => edge_ok q.1 q.2
  | _ => simp [edgesOf, arr, bind, Except.bind, EdgesS]

theorem groups_ok (v : Value) (gs : List (String × List Edge)) :
    groups v = .ok gs ↔ GroupsS v gs := by
  cases v with
  | tbl
    kvs =>
    simp only [groups, tbl, bind, Except.bind, GroupsS, Value.tbl.injEq, exists_eq_left']
    rw [mapAll_ok]
    refine and_congr_right fun _ => forall₂_congr fun q _ => ?_
    rw [map_ok]
    constructor
    · rintro ⟨es, hes, he⟩
      rw [under_ok] at hes
      rw [← he]
      exact ⟨rfl, (edgesOf_ok _ _).mp hes⟩
    · rintro ⟨h1, h2⟩
      exact
        ⟨q.2.2, by
          rw [under_ok]; exact (edgesOf_ok _ _).mpr h2, by rw [h1]⟩
  | _ => simp [groups, tbl, bind, Except.bind, GroupsS]

/-! ## U3: names -/

theorem noDoubleDash_iff :
    ∀ l : List Char, noDoubleDash l = true ↔ ∀ i, ¬(l[i]? = some '-' ∧ l[i + 1]? = some '-')
  | [] => by simp [noDoubleDash]
  | [a] => by
    simp only [noDoubleDash, true_iff]
    intro i ⟨_, h⟩
    simp at h
  | a :: b :: r => by
    have ih := noDoubleDash_iff (b :: r)
    simp only [noDoubleDash, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne, ne_eq, ih]
    constructor
    · rintro ⟨h0, hr⟩ i ⟨hi, hi'⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_cons_succ] at hi hi'
        rcases h0 with h0 | h0
        · exact h0 hi
        · exact h0 hi'
      | succ k => exact hr k ⟨by simpa using hi, by simpa using hi'⟩
    · intro h
      refine ⟨?_, fun k hk => h (k + 1) ⟨by simpa using hk.1, by simpa using hk.2⟩⟩
      by_cases ha : a = '-'
      · refine Or.inr fun hb => h 0 ⟨by simp [ha], by simp [hb]⟩
      · exact Or.inl ha

theorem normalized_iff (s : String) : normalized s = true ↔ NormS s := by
  simp only [normalized, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, bne_iff_ne,
    ne_eq, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, noDoubleDash_iff, NormS,
    FvdepAudit.Package.Grammar.Proof.lowerAlnum_iff]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨h1, h4, h2, h3, h5⟩
  · rintro ⟨h1, h4, h2, h3, h5⟩
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩

/-! ## U3: records -/

theorem bind_ok {ε α β : Type} (a : Except ε α) (f : α → Except ε β) (r : β) :
    (a >>= f) = .ok r ↔ ∃ x, a = .ok x ∧ f x = .ok r := by cases a <;> simp [bind, Except.bind]

theorem check_ok (c : Bool) (e : String) (u : Unit) : check c e = .ok u ↔ c = true := by
  cases c <;> simp [check]

theorem isLocal_iff (k : SrcKind) : k.isLocal = true ↔ LocalKindS k := by
  cases k <;> simp [SrcKind.isLocal, LocalKindS]

theorem wheels_ok (v : Value) (fs : List (Option String)) :
    wheels v = .ok fs ↔
      ∃ xs, v = .arr xs ∧ xs.length = fs.length ∧ ∀ q ∈ xs.zip fs, ArchiveS true q.1 q.2 := by
  cases v with
  | arr xs =>
    simp only [wheels, arr, bind, Except.bind, Value.arr.injEq, exists_eq_left']
    rw [mapAt_ok]
    exact and_congr_right fun _ => forall₂_congr fun q _ => archive_ok true q.1 q.2
  | _ => simp [wheels, arr, bind, Except.bind]

theorem sdistOf_ok (kvs : List (String × Value)) (sd : List (Option String)) :
    sdistOf kvs = .ok sd ↔
      match kvs.lookup "sdist" with
      | none => sd = []
      | some w => ∃ f, ArchiveS false w f ∧ sd = [f] := by
  unfold sdistOf
  cases kvs.lookup "sdist" with
  | none => simp [eq_comm]
  | some w =>
    simp only
    rw [map_ok]
    constructor
    · rintro ⟨f, hf, rfl⟩
      rw [under_ok] at hf
      exact ⟨f, (archive_ok false w f).mp hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact
        ⟨f, by
          rw [under_ok]; exact (archive_ok false w f).mpr hf, rfl⟩

theorem wheelsOf_ok (kvs : List (String × Value)) (wh : List (Option String)) :
    wheelsOf kvs = .ok wh ↔
      match kvs.lookup "wheels" with
      | none => wh = []
      | some w =>
        ∃ xs, w = .arr xs ∧ xs.length = wh.length ∧ ∀ q ∈ xs.zip wh, ArchiveS true q.1 q.2 := by
  unfold wheelsOf
  cases kvs.lookup "wheels" with
  | none => simp [eq_comm]
  | some w =>
    simp only
    rw [under_ok]
    exact wheels_ok w wh

theorem archivesOf_ok (kvs : List (String × Value)) (as : List (Option String)) :
    archivesOf kvs = .ok as ↔ ArchivesS kvs as := by
  simp only [archivesOf, bind_ok, pure, Except.pure, Except.ok.injEq, ArchivesS]
  constructor
  · rintro ⟨sd, hsd, wh, hwh, rfl⟩
    exact ⟨sd, wh, rfl, (sdistOf_ok kvs sd).mp hsd, (wheelsOf_ok kvs wh).mp hwh⟩
  · rintro ⟨sd, wh, rfl, hsd, hwh⟩
    exact ⟨sd, (sdistOf_ok kvs sd).mpr hsd, wh, (wheelsOf_ok kvs wh).mpr hwh, rfl⟩

theorem srcOf_ok (kvs : List (String × Value)) (s : Source) :
    srcOf kvs = .ok s ↔ ∃ w, kvs.lookup "source" = some w ∧ SourceS w s := by
  unfold srcOf
  cases kvs.lookup "source" with
  | none => simp
  | some w =>
    simp only [Option.some.injEq, exists_eq_left']
    rw [under_ok]
    exact source_ok w s

theorem baseOf_ok (kvs : List (String × Value)) (es : List Edge) :
    baseOf kvs = .ok es ↔
      match kvs.lookup "dependencies" with
      | none => es = []
      | some w => EdgesS w es := by
  unfold baseOf
  cases kvs.lookup "dependencies" with
  | none => simp [eq_comm]
  | some w =>
    simp only
    rw [under_ok]
    exact edgesOf_ok w es

theorem groupsAt_ok (kvs : List (String × Value)) (k : String) (gs : List (String × List Edge)) :
    groupsAt kvs k = .ok gs ↔ GroupsAt kvs k gs := by
  unfold groupsAt GroupsAt
  cases kvs.lookup k with
  | none => simp [eq_comm]
  | some w =>
    simp only
    rw [under_ok]
    exact groups_ok w gs

theorem unit_wheels (v : Value) :
    unit (wheels v) = .ok () ↔
      ∃ (xs : List Value) (fs : List (Option String)),
        v = .arr xs ∧ xs.length = fs.length ∧ ∀ q ∈ xs.zip fs, ArchiveS true q.1 q.2 := by
  rw [unit_ok]
  constructor
  · rintro ⟨fs, h⟩
    obtain ⟨xs, h1, h2, h3⟩ := (wheels_ok v fs).mp h
    exact ⟨xs, fs, h1, h2, h3⟩
  · rintro ⟨xs, fs, h1, h2, h3⟩
    exact ⟨fs, (wheels_ok v fs).mpr ⟨xs, h1, h2, h3⟩⟩

theorem pkg_corr : Corr pkgRules pkgRulesS :=
  ⟨⟨rfl, unit_str, rfl, unit_str, rfl, unit_source, rfl, fun v => by
      rw [unit_ok]; exact exists_congr fun es => edgesOf_ok v es, rfl, fun v => by
      rw [unit_ok]; exact exists_congr fun gs => groups_ok v gs, rfl, fun v => by
      rw [unit_ok]; exact exists_congr fun gs => groups_ok v gs, rfl, fun v => by
      rw [unit_ok]; exact exists_congr fun f => archive_ok false v f, rfl, unit_wheels, trivial⟩,
    rfl⟩

theorem pkg_ok (v : Value) (p : Pkg) : pkg v = .ok p ↔ PkgS v p := by
  constructor
  · intro h
    simp only [pkg, bind_ok, check_ok, pure, Except.pure, Except.ok.injEq] at h
    obtain
      ⟨kvs, ht, u0, hp, u1, hn, u2, hs, u3, hnorm, u4, hver, src, hsrc, u5, hloc, base, hb, opt, ho,
        dev, hd, as, has, rfl⟩ :=
      h
    rw [tbl_ok] at ht
    subst ht
    have hps :=
      (pass_iff pkg_corr kvs).mp
        (by
          cases u0; exact hp)
    have hn' :=
      (need_ok kvs "name").mp
        (by
          cases u1; exact hn)
    obtain ⟨wn, hwn⟩ := Option.isSome_iff_exists.mp hn'
    obtain ⟨sn, rfl⟩ : IsStr wn := pass_lookup hps rfl hwn
    have hname : getStr kvs "name" = sn := by simp [getStr, hwn]
    have hvopt := optStr_of_lookup (k := "version") fun w hw => pass_lookup hps rfl hw
    refine
      ⟨kvs, rfl, hps, by simp [StrAt, hname, hwn], (normalized_iff _).mp hnorm, hvopt, by
        simpa using hver, (srcOf_ok kvs src).mp hsrc, ?_, (baseOf_ok kvs base).mp hb,
        (groupsAt_ok _ _ _).mp ho, (groupsAt_ok _ _ _).mp hd, (archivesOf_ok kvs as).mp has⟩
    intro hnone
    simp only at hnone
    rw [hnone] at hloc
    simp only [Option.isNone_none, Bool.not_true, Bool.false_or] at hloc
    exact (isLocal_iff _).mp hloc
  · rintro ⟨kvs, rfl, hps, hn, hnorm, hver, hne, hsrc, hloc, hb, ho, hd, has⟩
    have hp := (pass_iff pkg_corr kvs).mpr hps
    have hn' : need kvs "name" = .ok () :=
      (need_ok kvs "name").mpr
        (by
          simp [StrAt] at hn; simp [hn])
    obtain ⟨w, hw, hsw⟩ := hsrc
    have hs' : need kvs "source" = .ok () := (need_ok kvs "source").mpr (by simp [hw])
    have hloc' : (!(getStr? kvs "version").isNone || p.source.kind.isLocal) = true := by
      rw [getStr?_eq hver]
      cases hv : p.version with
      | none => simp [(isLocal_iff _).mpr (hloc hv)]
      | some s => simp
    simp only [pkg, bind_ok, check_ok, pure, Except.pure, Except.ok.injEq]
    refine
      ⟨kvs, rfl, (), hp, (), hn', (), hs', (), ?_, (), ?_, p.source,
        (srcOf_ok kvs p.source).mpr ⟨w, hw, hsw⟩, (), hloc', p.base, (baseOf_ok kvs p.base).mpr hb,
        p.opt, (groupsAt_ok _ _ _).mpr ho, p.dev, (groupsAt_ok _ _ _).mpr hd, p.archives,
        (archivesOf_ok kvs p.archives).mpr has, ?_⟩
    · rw [getStr_eq hn]
      exact (normalized_iff _).mpr hnorm
    · rw [getStr?_eq hver]
      simpa using hne
    · rw [getStr_eq hn, getStr?_eq hver]

/-! ## U1 + U2: the manifest, the version, the members -/

theorem entries_iff (o : Option Value) :
    (!(entries o).isEmpty) = true ↔ ∃ xs, o = some (.arr xs) ∧ xs ≠ [] := by
  rcases o with _ | ⟨_ | _ | _ | xs | _⟩ <;> simp [entries]

theorem groupDeclared_iff (o : Option Value) :
    groupDeclared o = true ↔
      ∃ gs, o = some (.tbl gs) ∧ ∃ g ∈ gs, ∃ ys, g.2 = .arr ys ∧ ys ≠ [] := by
  rcases o with _ | ⟨_ | _ | _ | _ | gs⟩ <;>
    simp only [groupDeclared, reduceCtorEq, false_and, exists_false, Bool.false_eq_true,
      Option.some.injEq, Value.tbl.injEq, exists_eq_left']
  rw [List.any_eq_true]
  exact
    exists_congr fun g =>
      and_congr_right fun _ => by
        rw [entries_iff]; simp

theorem declared_iff (kvs : List (String × Value)) :
    declared kvs = true ↔
      (∃ xs, kvs.lookup "requirements" = some (.arr xs) ∧ xs ≠ []) ∨
        ∃ gs,
          kvs.lookup "dependency-groups" = some (.tbl gs) ∧
            ∃ g ∈ gs, ∃ ys, g.2 = .arr ys ∧ ys ≠ [] := by
  simp only [declared, Bool.or_eq_true, entries_iff, groupDeclared_iff]

theorem groupsChk_ok (v : Value) :
    unit
          (do
            let kvs ← tbl v
            allOk (fun kv => under kv.1 (unit (arr kv.2))) kvs) =
        .ok () ↔
      ∃ kvs, v = .tbl kvs ∧ ∀ kv ∈ kvs, IsArr kv.2 := by
  cases v with
  | tbl kvs =>
    simp only [tbl, bind, Except.bind, Value.tbl.injEq, exists_eq_left']
    rw [unit_ok]
    constructor
    · rintro ⟨u, h⟩
      intro kv hkv
      have :=
        (allOk_iff _ kvs).mp
          (by
            cases u; exact h)
          kv hkv
      rw [under_ok] at this
      exact (unit_arr kv.2).mp this
    · intro h
      refine ⟨(), (allOk_iff _ kvs).mpr fun kv hkv => ?_⟩
      rw [under_ok]
      exact (unit_arr kv.2).mpr (h kv hkv)
  | _ => simp [tbl, bind, Except.bind, unit, Except.map]

theorem manifest_corr : Corr manifestRules manifestRulesS :=
  ⟨⟨rfl, strsChk_ok, rfl, unit_arr, rfl, groupsChk_ok, trivial⟩, rfl⟩

theorem manifest_ok (v : Option Value) (m : Manifest) : manifest v = .ok m ↔ ManifestS v m := by
  cases v with
  | none => simp [manifest, ManifestS, eq_comm]
  | some w =>
    simp only [manifest, ManifestS, bind_ok, pure, Except.pure, Except.ok.injEq]
    constructor
    · rintro ⟨kvs, hk, u, hp, rfl⟩
      rw [under_ok, tbl_ok] at hk
      rw [under_ok] at hp
      have hps :=
        (pass_iff manifest_corr kvs).mp
          (by
            cases u; exact hp)
      refine ⟨kvs, hk, hps, ?_, declared_iff kvs⟩
      cases hl : kvs.lookup "members" with
      | none => exact Or.inl ⟨hl, by simp [getArr, hl, strs]⟩
      | some w' =>
        obtain ⟨xs, rfl, hxs⟩ : IsStrs w' := pass_lookup hps rfl hl
        refine Or.inr ?_
        simp only [getArr, hl]
        rw [← strs_arr hxs]
    · rintro ⟨kvs, hk, hps, hmem, hdecl⟩
      refine
        ⟨kvs, by
          rw [under_ok, tbl_ok]; exact hk, (), by
          rw [under_ok]; exact (pass_iff manifest_corr kvs).mpr hps, ?_⟩
      rw [getArr_strs hmem]
      cases m with
      | mk members dec =>
        simp only [Manifest.mk.injEq, true_and]
        cases hd : declared kvs with
        | true => exact (hdecl.mpr ((declared_iff kvs).mp hd)).symm
        | false =>
          cases dec with
          | false => rfl
          | true =>
            have := (declared_iff kvs).mpr (hdecl.mp rfl)
            rw [hd] at this
            cases this

theorem version_ok (kvs : List (String × Value)) : version kvs = .ok () ↔ VersionS kvs := by
  simp only [version, bind_ok, VersionS]
  constructor
  · rintro ⟨u, hf, hr⟩
    refine ⟨?_, ?_⟩
    · unfold formatChk at hf
      rcases hl : kvs.lookup "version" with _ | ⟨_ | n | _ | _ | _⟩ <;> simp only [hl] at hf <;>
        try cases hf
      by_cases h1 : n = 1
      · rw [h1]
      · simp [h1] at hf
    · unfold revisionChk at hr
      rcases hl : kvs.lookup "revision" with _ | ⟨_ | n | _ | _ | _⟩ <;> simp only [hl] at hr <;>
        try cases hr
      by_cases h3 : n = 3
      · exact Or.inl (by rw [h3])
      · by_cases h5 : n = 5
        · exact Or.inr (by rw [h5])
        · simp [h3, h5] at hr
  · rintro ⟨hv, hr⟩
    refine ⟨(), by simp [formatChk, hv], ?_⟩
    rcases hr with hr | hr <;> simp [revisionChk, hr]

theorem records_ok (v : Option Value) (ps : List Pkg) : records v = .ok ps ↔ RecordsS v ps := by
  match v with
  | some (.arr xs) =>
    simp only [records, RecordsS]
    rw [mapError_ok, mapAt_ok]
    exact and_congr_right fun _ => forall₂_congr fun q _ => pkg_ok q.1 q.2
  | some (.str _) => simp [records, RecordsS, eq_comm]
  | some (.int _) => simp [records, RecordsS, eq_comm]
  | some (.bool _) => simp [records, RecordsS, eq_comm]
  | some (.tbl _) => simp [records, RecordsS, eq_comm]
  | none => simp [records, RecordsS, eq_comm]

theorem unit_tbl (v : Value) : unit (tbl v) = .ok () ↔ ∃ kvs, v = .tbl kvs := by
  rw [unit_ok]
  simp [tbl_ok]

theorem top_corr : Corr topRules topRulesS :=
  ⟨⟨rfl, fun _ => by simp, rfl, fun _ => by simp, rfl, unit_str, rfl, unit_tbl, rfl, unit_arr, rfl,
      fun _ => by simp, trivial⟩,
    rfl⟩

end FvdepAudit.Scan.Uv.Proof

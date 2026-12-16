import FvdepAudit.Scan.Layout.Spec

/-! The shipped layout helpers (`FvdepCore.Scan.Layout`) decide the spec's member forms
(`FvdepAudit.Scan.Layout.Spec`): `allOk` + `mapAt` = their pointwise relations, `pass` =
`PassS` under corresponding rules (`Corr`), the getters = the fields' values, `cands` = each key's
candidate indices. -/

namespace FvdepAudit.Scan.Layout.Proof

open FvdepCore.Scan.Layout FvdepAudit.Scan.Layout.Spec
open FvdepCore.Scan.Toml (Value)

/-! ## Results -/

theorem bind_ok {ε α β : Type} (a : Except ε α) (f : α → Except ε β) (r : β) :
    (a >>= f) = .ok r ↔ ∃ x, a = .ok x ∧ f x = .ok r := by cases a <;> simp [bind, Except.bind]

theorem mapError_ok {α : Type} (g : String → String) (r : Except String α) (a : α) :
    r.mapError g = .ok a ↔ r = .ok a := by cases r <;> simp [Except.mapError]

theorem map_ok {α β : Type} (g : α → β) (r : Except String α) (b : β) :
    r.map g = .ok b ↔ ∃ a, r = .ok a ∧ g a = b := by cases r <;> simp [Except.map]

theorem check_ok (c : Bool) (e : String) (u : Unit) : check c e = .ok u ↔ c = true := by
  cases c <;> simp [check]

theorem zip_mem {α β : Type} {xs : List α} {ys : List β} (hl : xs.length = ys.length) {k : Nat}
    (hk : k < xs.length) : (xs[k], ys[k]'(hl ▸ hk)) ∈ xs.zip ys :=
  List.mem_iff_getElem.mpr ⟨k, by simp [List.length_zip, ← hl, hk], by simp⟩

/-! ## Lists of checks -/

theorem allOk_iff {α : Type} (f : α → Except String Unit) :
    ∀ xs : List α, allOk f xs = .ok () ↔ ∀ x ∈ xs, f x = .ok ()
  | [] => by simp [allOk]
  | x :: xs => by
    have ih := allOk_iff f xs
    cases h : f x with
    | error e => simp [allOk, h]
    | ok u =>
      cases u
      simp [allOk, h, ih]

theorem mapAt_ok {α β : Type} (f : α → Except String β) :
    ∀ (i : Nat) (xs : List α) (ys : List β),
      mapAt f i xs = .ok ys ↔ xs.length = ys.length ∧ ∀ q ∈ xs.zip ys, f q.1 = .ok q.2
  | _, [], ys => by cases ys <;> simp [mapAt]
  | i, x :: xs, ys => by
    have ih := mapAt_ok f (i + 1) xs
    cases h : f x with
    | error e =>
      cases ys with
      | nil => simp [mapAt, h]
      | cons y ys => simp [mapAt, h]
    | ok y =>
      cases hr : mapAt f (i + 1) xs with
      | error e =>
        cases ys with
        | nil => simp [mapAt, h, hr]
        | cons y'
          ys' =>
          have hn : ¬(xs.length = ys'.length ∧ ∀ q ∈ xs.zip ys', f q.1 = .ok q.2) := fun hh => by
            have e := (ih ys').mpr hh
            rw [hr] at e
            cases e
          simp only [mapAt, h, hr, reduceCtorEq, List.length_cons, Nat.add_right_cancel_iff,
            List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, false_iff, not_and]
          intro hl _ hall
          exact hn ⟨hl, hall⟩
      | ok zs =>
        have hz := (ih zs).mp hr
        cases ys with
        | nil => simp [mapAt, h, hr]
        | cons y'
          ys' =>
          simp only [mapAt, h, hr, Except.ok.injEq, List.cons.injEq, List.length_cons,
            Nat.add_right_cancel_iff, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
          constructor
          · rintro ⟨rfl, rfl⟩
            exact ⟨hz.1, rfl, hz.2⟩
          · rintro ⟨hl, hy, hall⟩
            have e := (ih ys').mpr ⟨hl, hall⟩
            rw [hr] at e
            simp only [Except.ok.injEq] at hy e
            exact ⟨hy, e⟩

theorem mapAll_ok {α β : Type} (f : α → Except String β) :
    ∀ (xs : List α) (ys : List β),
      mapAll f xs = .ok ys ↔ xs.length = ys.length ∧ ∀ q ∈ xs.zip ys, f q.1 = .ok q.2
  | [], ys => by cases ys <;> simp [mapAll]
  | x :: xs, ys => by
    have ih := mapAll_ok f xs
    cases h : f x with
    | error e =>
      cases ys with
      | nil => simp [mapAll, h]
      | cons y ys => simp [mapAll, h]
    | ok y =>
      cases hr : mapAll f xs with
      | error e =>
        cases ys with
        | nil => simp [mapAll, h, hr]
        | cons y'
          ys' =>
          have hn : ¬(xs.length = ys'.length ∧ ∀ q ∈ xs.zip ys', f q.1 = .ok q.2) := fun hh => by
            have e' := (ih ys').mpr hh
            rw [hr] at e'
            cases e'
          simp only [mapAll, h, hr, reduceCtorEq, List.length_cons, Nat.add_right_cancel_iff,
            List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, false_iff, not_and]
          intro hl _ hall
          exact hn ⟨hl, hall⟩
      | ok zs =>
        have hz := (ih zs).mp hr
        cases ys with
        | nil => simp [mapAll, h, hr]
        | cons y'
          ys' =>
          simp only [mapAll, h, hr, Except.ok.injEq, List.cons.injEq, List.length_cons,
            Nat.add_right_cancel_iff, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp]
          constructor
          · rintro ⟨rfl, rfl⟩
            exact ⟨hz.1, rfl, hz.2⟩
          · rintro ⟨hl, hy, hall⟩
            have e := (ih ys').mpr ⟨hl, hall⟩
            rw [hr] at e
            simp only [Except.ok.injEq] at hy e
            exact ⟨hy, e⟩

theorem mapAll_exists {α β : Type} (f : α → Except String β) :
    ∀ xs : List α, (∃ ys, mapAll f xs = .ok ys) ↔ ∀ x ∈ xs, ∃ y, f x = .ok y
  | [] => by simp [mapAll]
  | x :: xs => by
    have ih := mapAll_exists f xs
    constructor
    · rintro ⟨ys, hys⟩
      cases h : f x with
      | error e => simp [mapAll, h] at hys
      | ok y =>
        cases hr : mapAll f xs with
        | error e => simp [mapAll, h, hr] at hys
        | ok zs =>
          intro x' hx'
          rcases List.mem_cons.mp hx' with rfl | hx'
          · exact ⟨y, h⟩
          · exact ih.mp ⟨zs, hr⟩ x' hx'
    · intro hall
      obtain ⟨y, hy⟩ := hall x List.mem_cons_self
      obtain ⟨zs, hzs⟩ := ih.mpr fun x' hx' => hall x' (List.mem_cons_of_mem _ hx')
      exact ⟨y :: zs, by simp [mapAll, hy, hzs]⟩

theorem mapAt_exists {α β : Type} (f : α → Except String β) :
    ∀ (i : Nat) (xs : List α), (∃ ys, mapAt f i xs = .ok ys) ↔ ∀ x ∈ xs, ∃ y, f x = .ok y
  | _, [] => by simp [mapAt]
  | i, x :: xs => by
    have ih := mapAt_exists f (i + 1) xs
    constructor
    · rintro ⟨ys, hys⟩
      cases h : f x with
      | error e => simp [mapAt, h] at hys
      | ok y =>
        cases hr : mapAt f (i + 1) xs with
        | error e => simp [mapAt, h, hr] at hys
        | ok zs =>
          intro x' hx'
          rcases List.mem_cons.mp hx' with rfl | hx'
          · exact ⟨y, h⟩
          · exact ih.mp ⟨zs, hr⟩ x' hx'
    · intro hall
      obtain ⟨y, hy⟩ := hall x List.mem_cons_self
      obtain ⟨zs, hzs⟩ := ih.mpr fun x' hx' => hall x' (List.mem_cons_of_mem _ hx')
      exact ⟨y :: zs, by simp [mapAt, hy, hzs]⟩

theorem under_ok {α : Type} (k : String) (r : Except String α) (a : α) :
    under k r = .ok a ↔ r = .ok a := by cases r <;> simp [under, Except.mapError]

theorem unit_ok {α : Type} (r : Except String α) : unit r = .ok () ↔ ∃ a, r = .ok a := by
  cases r <;> simp [unit, Except.map]

theorem str_ok (v : Value) (s : String) : str v = .ok s ↔ v = .str s := by cases v <;> simp [str]

theorem tbl_ok (v : Value) (kvs : List (String × Value)) : tbl v = .ok kvs ↔ v = .tbl kvs := by
  cases v <;> simp [tbl]

theorem arr_ok (v : Value) (xs : List Value) : arr v = .ok xs ↔ v = .arr xs := by
  cases v <;> simp [arr]

theorem unit_str (v : Value) : unit (str v) = .ok () ↔ IsStr v := by
  rw [unit_ok]
  simp [str_ok, IsStr]

theorem unit_arr (v : Value) : unit (arr v) = .ok () ↔ IsArr v := by
  rw [unit_ok]
  simp [arr_ok, IsArr]

/-- An array of strings = the strings' array. -/
theorem strs_arr {xs : List Value} (h : ∀ x ∈ xs, IsStr x) : xs = (strs xs).map .str := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨s, rfl⟩ := h x List.mem_cons_self
    simp only [strs, List.map_cons]
    exact congrArg (Value.str s :: ·) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem mapAt_str :
    ∀ (i : Nat) (xs : List Value) (ys : List String), mapAt str i xs = .ok ys ↔ xs = ys.map .str
  | _, [], ys => by cases ys <;> simp [mapAt]
  | i, x :: xs, ys => by
    have ih := mapAt_str (i + 1) xs
    cases x with
    | str s =>
      cases hr : mapAt str (i + 1) xs with
      | error e =>
        cases ys with
        | nil => simp [mapAt, str, hr]
        | cons y
          ys' =>
          have hn : xs ≠ ys'.map .str := fun hh => by
            have e' := (ih ys').mpr hh
            rw [hr] at e'
            cases e'
          simp [mapAt, str, hr, hn]
      | ok zs =>
        have hz := (ih zs).mp hr
        cases ys with
        | nil => simp [mapAt, str, hr]
        | cons y
          ys' =>
          simp only [mapAt, str, hr, Except.ok.injEq, List.cons.injEq, List.map_cons,
            Value.str.injEq]
          constructor
          · rintro ⟨rfl, rfl⟩
            exact ⟨rfl, hz⟩
          · rintro ⟨rfl, rfl⟩
            exact
              ⟨rfl,
                ((ih ys').mpr rfl).symm.trans hr |> fun e => by
                  cases e; rfl⟩
    | _ => cases ys <;> simp [mapAt, str]

theorem strsChk_ok (v : Value) : strsChk v = .ok () ↔ IsStrs v := by
  cases v with
  | arr
    xs =>
    simp only [strsChk, arr, bind, Except.bind, IsStrs, Value.arr.injEq, exists_eq_left']
    rw [unit_ok]
    constructor
    · rintro ⟨ys, h⟩
      rw [(mapAt_str 0 xs ys).mp h]
      intro x hx
      obtain ⟨s, -, rfl⟩ := List.mem_map.mp hx
      exact ⟨s, rfl⟩
    · intro h
      exact ⟨strs xs, (mapAt_str 0 xs (strs xs)).mpr (strs_arr h)⟩
  | _ => simp [strsChk, arr, bind, Except.bind, IsStrs]

/-! ## Rules -/

theorem lookup_none_iff {V : Type} :
    ∀ (r : List (String × (V → Except String Unit))) (rs : List (String × (V → Prop))),
      CorrRead r rs → ∀ k, r.lookup k = none ↔ rs.lookup k = none
  | [], [], _, _ => by simp
  | a :: r, b :: rs, ⟨hk, _, hr⟩, k => by
    have ih := lookup_none_iff r rs hr k
    rw [List.lookup_cons, List.lookup_cons, hk]
    cases k == b.1 <;> simp [ih]

theorem lookup_some {V : Type} :
    ∀ (r : List (String × (V → Except String Unit))) (rs : List (String × (V → Prop))),
      CorrRead r rs →
        ∀ k f, r.lookup k = some f → ∃ P, rs.lookup k = some P ∧ ∀ v, f v = .ok () ↔ P v
  | [], [], _, _, _, h => by simp at h
  | a :: r, b :: rs, ⟨hk, hf, hr⟩, k, f, h => by
    rw [List.lookup_cons] at h
    rw [List.lookup_cons, ← hk]
    cases hb : k == a.1 with
    | true =>
      rw [hb] at h
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨b.2, rfl, hf⟩
    | false =>
      rw [hb] at h
      exact lookup_some r rs hr k f h

theorem member_iff {V : Type} {r : Rules V} {rs : RulesS V} (hc : Corr r rs) (kv : String × V) :
    member r kv = .ok () ↔
      match rs.read.lookup kv.1 with
      | some P => P kv.2
      | none => kv.1 ∈ rs.ignored := by
  cases h : r.read.lookup kv.1 with
  | none =>
    have hn := (lookup_none_iff r.read rs.read hc.1 kv.1).mp h
    rw [hn]
    simp only [member, h, ← hc.2]
    by_cases hm : kv.1 ∈ r.ignored
    · simp [hm]
    · simp [hm]
  | some f =>
    obtain ⟨P, hP, hfP⟩ := lookup_some r.read rs.read hc.1 kv.1 f h
    rw [hP]
    simp only [member, h]
    rw [under_ok]
    exact hfP kv.2

theorem pass_iff {V : Type} {r : Rules V} {rs : RulesS V} (hc : Corr r rs)
    (kvs : List (String × V)) : pass r kvs = .ok () ↔ PassS rs kvs := by
  rw [pass, allOk_iff]
  exact forall₂_congr fun kv _ => member_iff hc kv

/-- `pass` decides `PassS` under corresponding rules (the readers' layout checks). -/
theorem pass_exact :
    ∀ {V : Type} (r : Rules V) (rs : RulesS V),
      Corr r rs → ∀ (kvs : List (String × V)), pass r kvs = .ok () ↔ PassS rs kvs :=
  fun _ _ hc kvs => pass_iff hc kvs

/-! ## Members -/

theorem need_ok {V : Type} (kvs : List (String × V)) (k : String) :
    need kvs k = .ok () ↔ (kvs.lookup k).isSome := by
  unfold need
  split <;> simp_all

theorem mem_of_lookup {V : Type} :
    ∀ {kvs : List (String × V)} {k : String} {v : V}, kvs.lookup k = some v → (k, v) ∈ kvs
  | [], _, _, h => by simp at h
  | a :: kvs, k, v, h => by
    rw [List.lookup_cons] at h
    cases hb : k == a.1 with
    | true =>
      rw [hb] at h
      simp only [Option.some.injEq] at h
      have : k = a.1 := by simpa using hb
      subst h
      rw [this]
      exact List.mem_cons_self
    | false =>
      rw [hb] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup h)

/-- A present read member holds its form. -/
theorem pass_lookup {V : Type} {rs : RulesS V} {kvs : List (String × V)} (hp : PassS rs kvs)
    {k : String} {P : V → Prop} (hr : rs.read.lookup k = some P) {v : V}
    (hv : kvs.lookup k = some v) : P v := by
  have := hp (k, v) (mem_of_lookup hv)
  simp only [hr] at this
  exact this

theorem getStr_eq {kvs : List (String × Value)} {k s : String} (h : StrAt kvs k s) :
    getStr kvs k = s := by
  simp [getStr, StrAt] at h ⊢
  simp [h]

theorem getStr?_eq {kvs : List (String × Value)} {k : String} {o : Option String}
    (h : OptStrAt kvs k o) : getStr? kvs k = o := by
  cases o with
  | none =>
    simp only [OptStrAt] at h
    simp [getStr?, h]
  | some s =>
    simp only [OptStrAt] at h
    simp [getStr?, h]

theorem strs_map (ss : List String) : strs (ss.map .str) = ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [strs, ih]

theorem getArr_strs {kvs : List (String × Value)} {k : String} {ss : List String}
    (h : StrsAt kvs k ss) : strs (getArr kvs k) = ss := by
  rcases h with ⟨h, rfl⟩ | h
  · simp [getArr, h, strs]
  · simp [getArr, h, strs_map]

/-! ## J values -/

theorem jstr_ok (v : FvdepCore.Json.Value) (s : String) : jstr v = .ok s ↔ v = .str s := by
  cases v <;> simp [jstr]

theorem jobj_ok (v : FvdepCore.Json.Value) (ms : List (String × FvdepCore.Json.Value)) :
    jobj v = .ok ms ↔ v = .obj ms := by cases v <;> simp [jobj]

theorem jarr_ok (v : FvdepCore.Json.Value) (xs : List FvdepCore.Json.Value) :
    jarr v = .ok xs ↔ v = .arr xs := by cases v <;> simp [jarr]

theorem jbool_ok (v : FvdepCore.Json.Value) (b : Bool) : jbool v = .ok b ↔ v = .bool b := by
  cases v <;> simp [jbool]

theorem jstrChk_ok (v : FvdepCore.Json.Value) : jstrChk v = .ok () ↔ IsJStr v := by
  rw [jstrChk, unit_ok]
  simp [jstr_ok, IsJStr]

theorem jboolChk_ok (v : FvdepCore.Json.Value) : jboolChk v = .ok () ↔ IsJBool v := by
  rw [jboolChk, unit_ok]
  simp [jbool_ok, IsJBool]

theorem unit_jarr (v : FvdepCore.Json.Value) : unit (jarr v) = .ok () ↔ IsJArr v := by
  rw [unit_ok]
  simp [jarr_ok, IsJArr]

theorem jstrOrNull_ok (v : FvdepCore.Json.Value) : jstrOrNull v = .ok () ↔ IsJStrOrNull v := by
  cases v <;> simp [jstrOrNull, IsJStrOrNull, IsJStr]

theorem jgetStr_eq {ms : List (String × FvdepCore.Json.Value)} {k s : String}
    (h : ms.lookup k = some (.str s)) : jgetStr ms k = s := by simp [jgetStr, h]

theorem jgetBool_eq {ms : List (String × FvdepCore.Json.Value)} {k : String} {b : Bool}
    (h : ms.lookup k = some (.bool b)) : jgetBool ms k = b := by simp [jgetBool, h]

theorem jgetArr_eq {ms : List (String × FvdepCore.Json.Value)} {k : String}
    {xs : List FvdepCore.Json.Value} (h : ms.lookup k = some (.arr xs)) : jgetArr ms k = xs := by
  simp [jgetArr, h]

/-- Corresponding read rules append. -/
theorem corrRead_append {V : Type} :
    ∀ {a : List (String × (V → Except String Unit))} {b : List (String × (V → Prop))}
      {c : List (String × (V → Except String Unit))} {d : List (String × (V → Prop))},
      CorrRead a b → CorrRead c d → CorrRead (a ++ c) (b ++ d)
  | [], [], _, _, _, h => h
  | _ :: _, _ :: _, _, _, ⟨hk, hf, hr⟩, h => ⟨hk, hf, corrRead_append hr h⟩

/-! ## Candidate maps -/

/-- `Hits.add` folded over indices. -/
def addAll : Option Hits → List Nat → Option Hits
  | o, [] => o
  | o, j :: js => addAll (some (Hits.add j o)) js

theorem cands_fold {K : Type} [BEq K] [Hashable K] [LawfulBEq K] [LawfulHashable K] :
    ∀ (kjs : List (K × Nat)) (m : Std.HashMap K Hits) (k : K),
      (kjs.foldl (fun m kj => m.insert kj.1 (Hits.add kj.2 m[kj.1]?)) m)[k]? =
        addAll m[k]? ((kjs.filter (·.1 == k)).map (·.2))
  | [], m, k => by simp [addAll]
  | kj :: kjs, m, k => by
    rw [List.foldl_cons, cands_fold kjs _ k, Std.HashMap.getElem?_insert]
    by_cases h : kj.1 = k
    · subst h
      simp [addAll]
    · have hb : (kj.1 == k) = false := by simpa using h
      simp [hb]

theorem addAll_many : ∀ js : List Nat, addAll (some .many) js = some .many
  | [] => rfl
  | _ :: js => by simp [addAll, Hits.add, addAll_many js]

theorem addAll_nil (o : Option Hits) : addAll o [] = o := rfl

theorem addAll_none (js : List Nat) :
    addAll none js =
      match js with
      | [] => none
      | [j] => some (.one j)
      | _ :: _ :: _ => some .many := by
  match js with
  | [] => rfl
  | [j] => rfl
  | j :: j' :: js => simp [addAll, Hits.add, addAll_many]

theorem cands_get {K : Type} [BEq K] [Hashable K] [LawfulBEq K] [LawfulHashable K]
    (kjs : List (K × Nat)) (k : K) :
    (cands kjs)[k]? = addAll none ((kjs.filter (·.1 == k)).map (·.2)) := by
  rw [cands, cands_fold]
  simp

/-- A key's indices among `keyed`'s pairs. -/
def keys {α K : Type} [BEq K] (key : α → Option K) (i : Nat) (xs : List α) (k : K) : List Nat :=
  ((keyed key i xs).filter (·.1 == k)).map (·.2)

theorem mem_keys {α K : Type} [BEq K] [LawfulBEq K] (key : α → Option K) (k : K) :
    ∀ (i : Nat) (xs : List α) (j : Nat),
      j ∈ keys key i xs k ↔ ∃ x, i ≤ j ∧ xs[j - i]? = some x ∧ key x = some k
  | _, [], j => by simp [keys, keyed]
  | i, x :: xs, j => by
    have ih := mem_keys key k (i + 1) xs j
    simp only [keys] at ih ⊢
    cases hx : key x with
    | none =>
      simp only [keyed, hx]
      rw [ih]
      constructor
      · rintro ⟨y, hij, hy, hk⟩
        refine ⟨y, by omega, ?_, hk⟩
        have : j - i = (j - (i + 1)) + 1 := by omega
        rw [this]
        simpa using hy
      · rintro ⟨y, hij, hy, hk⟩
        by_cases he : j = i
        · subst he
          simp at hy
          subst hy
          rw [hx] at hk
          cases hk
        · refine ⟨y, by omega, ?_, hk⟩
          have : j - i = (j - (i + 1)) + 1 := by omega
          rw [this] at hy
          simpa using hy
    | some k' =>
      simp only [keyed, hx, List.filter_cons]
      by_cases hk' : k' = k
      · subst hk'
        simp only [beq_self_eq_true, ↓reduceIte, List.map_cons, List.mem_cons]
        rw [ih]
        constructor
        · rintro (rfl | ⟨y, hij, hy, hk⟩)
          · exact ⟨x, Nat.le_refl _, by simp, hx⟩
          · refine ⟨y, by omega, ?_, hk⟩
            have : j - i = (j - (i + 1)) + 1 := by omega
            rw [this]
            simpa using hy
        · rintro ⟨y, hij, hy, hk⟩
          by_cases he : j = i
          · exact Or.inl he
          · refine Or.inr ⟨y, by omega, ?_, hk⟩
            have : j - i = (j - (i + 1)) + 1 := by omega
            rw [this] at hy
            simpa using hy
      · have hb : (k' == k) = false := by simpa using hk'
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        rw [ih]
        constructor
        · rintro ⟨y, hij, hy, hk⟩
          refine ⟨y, by omega, ?_, hk⟩
          have : j - i = (j - (i + 1)) + 1 := by omega
          rw [this]
          simpa using hy
        · rintro ⟨y, hij, hy, hk⟩
          by_cases he : j = i
          · subst he
            simp at hy
            subst hy
            rw [hx] at hk
            exact absurd (Option.some.inj hk) hk'
          · refine ⟨y, by omega, ?_, hk⟩
            have : j - i = (j - (i + 1)) + 1 := by omega
            rw [this] at hy
            simpa using hy

theorem keys_ge {α K : Type} [BEq K] (key : α → Option K) (k : K) :
    ∀ (i : Nat) (xs : List α), ∀ j ∈ keys key i xs k, i ≤ j
  | _, [] => by simp [keys, keyed]
  | i, x :: xs => by
    have ih := keys_ge key k (i + 1) xs
    simp only [keys] at ih ⊢
    intro j hj
    cases hx : key x with
    | none =>
      simp only [keyed, hx] at hj
      exact Nat.le_of_succ_le (ih j hj)
    | some k' =>
      simp only [keyed, hx, List.filter_cons] at hj
      split at hj
      · simp only [List.map_cons, List.mem_cons] at hj
        rcases hj with rfl | hj
        · exact Nat.le_refl _
        · exact Nat.le_of_succ_le (ih j hj)
      · exact Nat.le_of_succ_le (ih j hj)

theorem keys_nodup {α K : Type} [BEq K] (key : α → Option K) (k : K) :
    ∀ (i : Nat) (xs : List α), (keys key i xs k).Nodup
  | _, [] => by simp [keys, keyed]
  | i, x :: xs => by
    have ih := keys_nodup key k (i + 1) xs
    have hge := keys_ge key k (i + 1) xs
    simp only [keys] at ih hge ⊢
    cases hx : key x with
    | none =>
      simp only [keyed, hx]
      exact ih
    | some k' =>
      simp only [keyed, hx, List.filter_cons]
      split
      · simp only [List.map_cons, List.nodup_cons]
        exact
          ⟨fun hm => by
            have := hge i hm; omega, ih⟩
      · exact ih

/-- A duplicate-free list = `[j]` exactly when `j` is its one member. -/
theorem nodup_single {l : List Nat} (hl : l.Nodup) (j : Nat) : l = [j] ↔ ∀ k, k ∈ l ↔ k = j := by
  constructor
  · rintro rfl
    simp
  · intro h
    match l, hl with
    | [], _ => exact absurd ((h j).mpr rfl) (by simp)
    | a :: rest, hl =>
      have ha : a = j := (h a).mp List.mem_cons_self
      subst ha
      cases rest with
      | nil => rfl
      | cons b rest =>
        have hb : b = a := (h b).mp (by simp)
        subst hb
        simp at hl

theorem addAll_none_none (L : List Nat) : addAll none L = none ↔ L = [] := by
  rw [addAll_none]
  match L with
  | [] => simp
  | [_] => simp
  | _ :: _ :: _ => simp

theorem addAll_none_one (L : List Nat) (j : Nat) : addAll none L = some (.one j) ↔ L = [j] := by
  rw [addAll_none]
  match L with
  | [] => simp
  | [_] => simp
  | _ :: _ :: _ => simp

theorem addAll_none_many (L : List Nat) :
    addAll none L = some .many ↔ ∃ (a b : Nat) (r : List Nat), L = a :: b :: r := by
  rw [addAll_none]
  match L with
  | [] => simp
  | [_] => simp
  | a :: b :: r => simp

/-- A duplicate-free list with two members holds two distinct ones. -/
theorem nodup_two {l : List Nat} (hl : l.Nodup) :
    (∃ (a b : Nat) (r : List Nat), l = a :: b :: r) ↔ ∃ i i', i ≠ i' ∧ i ∈ l ∧ i' ∈ l := by
  constructor
  · rintro ⟨a, b, r, rfl⟩
    refine ⟨a, b, ?_, by simp, by simp⟩
    intro e
    subst e
    simp at hl
  · rintro ⟨i, i', hne, hi, hi'⟩
    match l, hl, hi, hi' with
    | [], _, hi, _ => simp at hi
    | [a], _, hi, hi' =>
      simp at hi hi'
      exact absurd (hi.trans hi'.symm) hne
    | a :: b :: r, _, _, _ => exact ⟨a, b, r, rfl⟩

theorem mem_keys0 {α K : Type} [BEq K] [LawfulBEq K] (key : α → Option K) (xs : List α) (k : K)
    (j : Nat) : j ∈ keys key 0 xs k ↔ ∃ x, xs[j]? = some x ∧ key x = some k := by
  rw [mem_keys]
  simp

theorem cands_keyed {α K : Type} [BEq K] [Hashable K] [LawfulBEq K] [LawfulHashable K]
    (key : α → Option K) (xs : List α) (k : K) :
    (cands (keyed key 0 xs))[k]? = addAll none (keys key 0 xs k) := cands_get _ _

/-- A keyed map's key holds no index. -/
theorem cands_none {α K : Type} [BEq K] [Hashable K] [LawfulBEq K] [LawfulHashable K]
    (key : α → Option K) (xs : List α) (k : K) :
    (cands (keyed key 0 xs))[k]? = none ↔
      ∀ (j : Nat) (x : α), xs[j]? = some x → key x ≠ some k := by
  rw [cands_keyed, addAll_none_none]
  constructor
  · intro h j x hx hk
    have := (mem_keys0 key xs k j).mpr ⟨x, hx, hk⟩
    rw [h] at this
    simp at this
  · intro h
    match hL : keys key 0 xs k with
    | [] => rfl
    |
    a :: _ =>
      obtain ⟨x, hx, hk⟩ :=
        (mem_keys0 key xs k a).mp
          (by
            rw [hL]; exact List.mem_cons_self)
      exact absurd hk (h a x hx)

/-- A keyed map's key holds exactly `j`. -/
theorem cands_one {α K : Type} [BEq K] [Hashable K] [LawfulBEq K] [LawfulHashable K]
    (key : α → Option K) (xs : List α) (k : K) (j : Nat) :
    (cands (keyed key 0 xs))[k]? = some (.one j) ↔
      ∀ i, (∃ x, xs[i]? = some x ∧ key x = some k) ↔ i = j := by
  rw [cands_keyed, addAll_none_one, nodup_single (keys_nodup key k 0 xs)]
  exact forall_congr' fun i => by rw [mem_keys0]

/-- A keyed map's key holds two distinct indices. -/
theorem cands_many {α K : Type} [BEq K] [Hashable K] [LawfulBEq K] [LawfulHashable K]
    (key : α → Option K) (xs : List α) (k : K) :
    (cands (keyed key 0 xs))[k]? = some .many ↔
      ∃ (i i' : Nat),
        i ≠ i' ∧
          (∃ x, xs[i]? = some x ∧ key x = some k) ∧ ∃ x, xs[i']? = some x ∧ key x = some k := by
  rw [cands_keyed, addAll_none_many, nodup_two (keys_nodup key k 0 xs)]
  simp only [mem_keys0]

end FvdepAudit.Scan.Layout.Proof

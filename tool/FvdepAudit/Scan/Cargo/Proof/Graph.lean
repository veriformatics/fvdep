import FvdepAudit.Scan.Cargo.Proof.Layout
import FvdepAudit.Scan.Model.Proof.Graph

/-! F3's graph (C4, C5, B3) + occurrences (C6, L3–L5, L7): the shipped edge parse, source
comparison, lookup tables + resolution (`FvdepCore.Scan.Cargo`) decide
`FvdepAudit.Scan.Cargo.Spec`'s relations. -/

namespace FvdepAudit.Scan.Cargo.Proof

open FvdepCore.Scan FvdepCore.Scan.Layout FvdepCore.Scan.Cargo
open FvdepAudit.Scan.Layout.Spec FvdepAudit.Scan.Layout.Proof FvdepAudit.Scan.Cargo.Spec
open FvdepAudit.Package.Grammar.Proof (brk_append brk_free brk_some brk_none)
open FvdepCore.Scan.Toml (Value)

/-! ## C5's edge texts -/

/-- An edge text's parts. -/
def refParts : Ref → String × Option String × Option String
  | .name n => (n, none, none)
  | .nv n v => (n, some v, none)
  | .nvs n v s => (n, some v, some s)

theorem ofList_ne {l : List Char} (h : l.isEmpty = false) : String.ofList l ≠ "" := by
  intro e
  have := congrArg String.toList e
  simp only [String.toList_ofList] at this
  subst this
  simp at h

theorem toList_ne {s : String} (h : s ≠ "") : s.toList.isEmpty = false := by
  cases hs : s.toList with
  | nil => exact absurd (String.toList_inj.mp (by simp [hs])) h
  | cons _ _ => rfl

theorem getLast?_split : ∀ {l : List Char} {a : Char}, l.getLast? = some a → l = l.dropLast ++ [a]
  | [], _, h => by simp at h
  | [x], a, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    simp [h]
  | x :: y :: r, a, h => by
    have ih := getLast?_split (l := y :: r) (a := a) (by simpa [List.getLast?_cons_cons] using h)
    rw [List.dropLast_cons_cons]
    exact congrArg (x :: ·) ih

theorem parseRef_sound {e : String} {r : Ref} (h : parseRef e = some r) :
    RefS e (refParts r).1 (refParts r).2.1 (refParts r).2.2 := by
  unfold parseRef at h
  rcases h1 : FvdepCore.Package.Grammar.brk ' ' e.toList with ⟨n, _ | rest⟩
  · rw [h1] at h
    obtain ⟨he, hn⟩ := brk_none h1
    by_cases hne : n.isEmpty = true
    · simp [hne] at h
    · simp only [Bool.not_eq_true] at hne
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      have : e = String.ofList n := String.toList_inj.mp (by simp [he])
      subst this
      exact RefS.name (ofList_ne hne) (by simpa [NoSpace] using hn)
  · rw [h1] at h
    obtain ⟨he, hn⟩ := brk_some h1
    by_cases hne : n.isEmpty = true
    · simp [hne] at h
    · simp only [Bool.not_eq_true] at hne
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      rcases h2 : FvdepCore.Package.Grammar.brk ' ' rest with ⟨v, _ | s⟩
      · rw [h2] at h
        obtain ⟨hr, hv⟩ := brk_none h2
        by_cases hve : v.isEmpty = true
        · simp [hve] at h
        · simp only [Bool.not_eq_true] at hve
          simp only [hve, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h
          have : e = String.ofList n ++ " " ++ String.ofList v :=
            String.toList_inj.mp (by simp [String.toList_append, he, hr])
          subst this
          exact
            RefS.nv (ofList_ne hne) (by simpa [NoSpace] using hn) (ofList_ne hve)
              (by simpa [NoSpace] using hv)
      · rw [h2] at h
        obtain ⟨hr, hv⟩ := brk_some h2
        by_cases hve : v.isEmpty = true
        · simp [hve] at h
        · simp only [Bool.not_eq_true] at hve
          simp only [hve, Bool.false_eq_true, ↓reduceIte] at h
          cases s with
          | nil => simp at h
          | cons c inner =>
            by_cases hc : c = '('
            · subst hc
              simp only [beq_iff_eq] at h
              by_cases hl : inner.getLast? = some ')'
              · simp only [hl, ↓reduceIte, Option.some.injEq] at h
                subst h
                have hin : inner = inner.dropLast ++ [')'] := getLast?_split hl
                have :
                  e =
                    String.ofList n ++ " " ++ String.ofList v ++ " (" ++
                      String.ofList inner.dropLast ++
                      ")" := by
                  apply String.toList_inj.mp
                  rw [he, hr, hin]
                  simp [String.toList_append]
                subst this
                exact
                  RefS.nvs (ofList_ne hne) (by simpa [NoSpace] using hn) (ofList_ne hve)
                    (by simpa [NoSpace] using hv)
              · simp [hl] at h
            · simp [hc] at h

theorem parseRef_complete {e n : String} {ov os : Option String} (h : RefS e n ov os) :
    ∃ r, parseRef e = some r ∧ refParts r = (n, ov, os) := by
  match h with
  | .name hne hn =>
    refine ⟨.name e, ?_, rfl⟩
    simp only [parseRef, brk_free ' ' e.toList hn, toList_ne hne, Bool.false_eq_true, ↓reduceIte,
      String.ofList_toList]
  | @RefS.nv _ v hne hn hve hv =>
    refine ⟨.nv n v, ?_, rfl⟩
    have he : (n ++ " " ++ v).toList = n.toList ++ ' ' :: v.toList := by simp [String.toList_append]
    simp only [parseRef, he, brk_append ' ' _ _ hn, toList_ne hne, Bool.false_eq_true, ↓reduceIte,
      brk_free ' ' v.toList hv, toList_ne hve, String.ofList_toList]
  | @RefS.nvs _ v s hne hn hve hv =>
    refine ⟨.nvs n v s, ?_, rfl⟩
    have he :
      (n ++ " " ++ v ++ " (" ++ s ++ ")").toList =
        n.toList ++ ' ' :: (v.toList ++ ' ' :: ('(' :: (s.toList ++ [')']))) := by
      simp [String.toList_append]
    simp only [parseRef, he, brk_append ' ' _ _ hn, toList_ne hne, Bool.false_eq_true, ↓reduceIte,
      brk_append ' ' _ _ hv, toList_ne hve, List.getLast?_concat, beq_self_eq_true,
      List.dropLast_concat, String.ofList_toList]

theorem refS_unique {e n n' : String} {ov ov' os os' : Option String} (h : RefS e n ov os)
    (h' : RefS e n' ov' os') : n = n' ∧ ov = ov' ∧ os = os' := by
  obtain ⟨r, hr, hp⟩ := parseRef_complete h
  obtain ⟨r', hr', hp'⟩ := parseRef_complete h'
  rw [hr] at hr'
  cases hr'
  rw [hp] at hp'
  simp only [Prod.mk.injEq] at hp'
  exact hp'

/-! ## C5's source comparison -/

theorem takeWhile_free : ∀ a : List Char, '#' ∉ a → a.takeWhile (· != '#') = a
  | [], _ => rfl
  | c :: a, h => by
    have hc : c ≠ '#' := fun e => h (e ▸ List.mem_cons_self)
    have ih := takeWhile_free a fun hm => h (List.mem_cons_of_mem _ hm)
    simp [hc, ih]

theorem takeWhile_sep : ∀ (a b : List Char), '#' ∉ a → (a ++ '#' :: b).takeWhile (· != '#') = a
  | [], b, _ => by simp
  | c :: a, b, h => by
    have hc : c ≠ '#' := fun e => h (e ▸ List.mem_cons_self)
    have ih := takeWhile_sep a b fun hm => h (List.mem_cons_of_mem _ hm)
    simp [hc, ih]

theorem git_toList (w : String) : ("git+" ++ w).toList = ['g', 'i', 't', '+'] ++ w.toList := by
  simp [String.toList_append]

theorem strip_spec (s : String) : StripS s (strip s) := by
  unfold strip
  by_cases hp : "git+".toList.isPrefixOf s.toList = true
  · simp only [hp, ↓reduceIte]
    obtain ⟨w, rfl⟩ := (prefix_iff "git+" s).mp hp
    rcases hb : FvdepCore.Package.Grammar.brk '#' w.toList with ⟨a, _ | b⟩
    · obtain ⟨hw, ha⟩ := brk_none hb
      left
      refine ⟨?_, ?_⟩
      · apply String.toList_inj.mp
        rw [String.toList_ofList, git_toList, hw]
        simp [takeWhile_free a ha]
      · rintro ⟨u, c, he⟩
        have := congrArg String.toList he
        rw [git_toList, hw] at this
        simp only [String.toList_append, List.append_assoc, List.cons_append] at this
        have hm : '#' ∈ a := by
          have := congrArg (fun l => '#' ∈ l) this
          simp at this
          simp [this]
        exact ha hm
    · obtain ⟨hw, ha⟩ := brk_some hb
      right
      refine ⟨String.ofList a, String.ofList b, ?_, by simpa using ha, ?_⟩
      · apply String.toList_inj.mp
        simp [String.toList_append, hw]
      · apply String.toList_inj.mp
        rw [String.toList_ofList, git_toList, hw]
        simp [takeWhile_sep a b ha, String.toList_append]
  · simp only [Bool.not_eq_true] at hp
    simp only [hp, Bool.false_eq_true, ↓reduceIte]
    left
    refine ⟨rfl, ?_⟩
    rintro ⟨u, c, rfl⟩
    have : "git+".toList.isPrefixOf ("git+" ++ u ++ "#" ++ c).toList = true :=
      (prefix_iff "git+" _).mpr ⟨u ++ "#" ++ c, by simp [String.append_assoc]⟩
    rw [hp] at this
    cases this

theorem stripS_unique {s t t' : String} (h : StripS s t) (h' : StripS s t') : t = t' := by
  rcases h with ⟨rfl, hn⟩ | ⟨u, c, rfl, hu, rfl⟩
  · rcases h' with ⟨rfl, _⟩ | ⟨u, c, he, _, _⟩
    · rfl
    · exact absurd ⟨u, c, he⟩ hn
  · rcases h' with ⟨_, hn⟩ | ⟨u', c', he, hu', rfl⟩
    · exact absurd ⟨u, c, rfl⟩ hn
    · have hl : u.toList ++ '#' :: c.toList = u'.toList ++ '#' :: c'.toList := by
        have := congrArg String.toList he
        simpa [String.toList_append] using this
      have hb := brk_append '#' u.toList c.toList hu
      rw [hl, brk_append '#' u'.toList c'.toList hu'] at hb
      simp only [Prod.mk.injEq] at hb
      rw [String.toList_inj.mp hb.1]

theorem strip_iff (s t : String) : strip s = t ↔ StripS s t := by
  constructor
  · rintro rfl
    exact strip_spec s
  · intro h
    exact stripS_unique (strip_spec s) h

theorem sameSource_iff (a b : String) : SameSourceS a b ↔ strip a = strip b := by
  constructor
  · rintro ⟨t, ha, hb⟩
    rw [(strip_iff a t).mpr ha, (strip_iff b t).mpr hb]
  · intro h
    exact ⟨strip a, strip_spec a, h ▸ strip_spec b⟩

/-! ## C5's lookup tables -/

/-- `addVersion` folded over versions. -/
def vAll : Option (Option String) → List String → Option (Option String)
  | o, [] => o
  | o, v :: vs => vAll (some (addVersion v o)) vs

theorem vfold :
    ∀ (ps : List Pkg) (m : Std.HashMap String (Option String)) (n : String),
      (ps.foldl (fun m p => m.insert p.name (addVersion p.version m[p.name]?)) m)[n]? =
        vAll m[n]? ((ps.filter (·.name == n)).map (·.version))
  | [], m, n => by simp [vAll]
  | p :: ps, m, n => by
    rw [List.foldl_cons, vfold ps _ n, Std.HashMap.getElem?_insert]
    by_cases h : p.name = n
    · subst h
      simp [vAll]
    · have hb : (p.name == n) = false := by simpa using h
      simp [hb]

theorem vAll_many : ∀ vs : List String, vAll (some none) vs = some none
  | [] => rfl
  | _ :: vs => by simp [vAll, addVersion, vAll_many vs]

theorem vAll_ne : ∀ (o : Option String) (vs : List String), vAll (some o) vs ≠ none
  | _, [] => by simp [vAll]
  | o, v :: vs => by simpa [vAll] using vAll_ne (addVersion v (some o)) vs

theorem vAll_one :
    ∀ (v : String) (vs : List String),
      vAll (some (some v)) vs = if vs.all (· == v) then some (some v) else some none
  | v, [] => by simp [vAll]
  | v, w :: vs => by
    by_cases h : v = w
    · subst h
      simp only [vAll, addVersion, beq_self_eq_true, ↓reduceIte]
      rw [vAll_one v vs]
      simp [List.all_cons]
    · have hb : (v == w) = false := by simpa using h
      have hb' : (w == v) = false := by
        simp only [beq_eq_false_iff_ne, ne_eq]
        exact fun e => h e.symm
      simp only [vAll, addVersion, hb, Bool.false_eq_true, ↓reduceIte]
      rw [vAll_many]
      simp [List.all_cons, hb']

/-- The version table at a name: none named, one version shared by all, or two versions. -/
theorem version_get (ps : List Pkg) (n : String) :
    (maps ps).version[n]? = vAll none ((ps.filter (·.name == n)).map (·.version)) := by
  simp only [maps]
  rw [vfold]
  simp

theorem mem_versions {ps : List Pkg} {n w : String} :
    w ∈ (ps.filter (·.name == n)).map (·.version) ↔
      ∃ (k : Nat) (q : Pkg), ps[k]? = some q ∧ q.name = n ∧ q.version = w := by
  simp only [List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨q, ⟨hq, hn⟩, rfl⟩
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hq
    exact ⟨k, q, hk, hn, rfl⟩
  · rintro ⟨k, q, hk, hn, rfl⟩
    exact ⟨q, ⟨List.mem_iff_getElem?.mpr ⟨k, hk⟩, hn⟩, rfl⟩

theorem version_none (ps : List Pkg) (n : String) :
    (maps ps).version[n]? = none ↔ ∀ (k : Nat) (q : Pkg), ps[k]? = some q → q.name ≠ n := by
  rw [version_get]
  generalize hL : (ps.filter (·.name == n)).map (·.version) = L
  have hmem : ∀ w, w ∈ L ↔ ∃ (k : Nat) (q : Pkg), ps[k]? = some q ∧ q.name = n ∧ q.version = w := by
    intro w
    rw [← hL]
    exact mem_versions
  cases L with
  | nil =>
    simp only [vAll, true_iff]
    intro k q hk hn
    have := (hmem q.version).mpr ⟨k, q, hk, hn, rfl⟩
    simp at this
  | cons v vs =>
    constructor
    · intro h
      exact absurd h (vAll_ne _ vs)
    · intro h
      exfalso
      obtain ⟨k, q, hk, hn, -⟩ := (hmem v).mp List.mem_cons_self
      exact h k q hk hn

theorem version_some (ps : List Pkg) (n v : String) :
    (maps ps).version[n]? = some (some v) ↔
      (∃ (k : Nat) (q : Pkg), ps[k]? = some q ∧ q.name = n) ∧
        ∀ (k : Nat) (q : Pkg), ps[k]? = some q → q.name = n → q.version = v := by
  rw [version_get]
  generalize hL : (ps.filter (·.name == n)).map (·.version) = L
  have hmem : ∀ w, w ∈ L ↔ ∃ (k : Nat) (q : Pkg), ps[k]? = some q ∧ q.name = n ∧ q.version = w := by
    intro w
    rw [← hL]
    exact mem_versions
  cases L with
  | nil =>
    constructor
    · intro h
      simp [vAll] at h
    · rintro ⟨⟨k, q, hk, hn⟩, -⟩
      have := (hmem q.version).mpr ⟨k, q, hk, hn, rfl⟩
      simp at this
  | cons w vs =>
    simp only [vAll, addVersion]
    rw [vAll_one]
    constructor
    · intro h
      split at h
      · rename_i hall
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨k, q, hk, hn, -⟩ := (hmem w).mp List.mem_cons_self
        refine ⟨⟨k, q, hk, hn⟩, fun k' q' hk' hn' => ?_⟩
        have hm := (hmem q'.version).mpr ⟨k', q', hk', hn', rfl⟩
        rcases List.mem_cons.mp hm with he | he
        · exact he
        · exact (beq_iff_eq.mp (List.all_eq_true.mp hall _ he))
      · simp at h
    · rintro ⟨-, hall⟩
      have hw : w = v := by
        obtain ⟨k, q, hk, hn, hq⟩ := (hmem w).mp List.mem_cons_self
        rw [← hq]
        exact hall k q hk hn
      subst hw
      have : vs.all (· == w) = true := by
        rw [List.all_eq_true]
        intro x hx
        obtain ⟨k, q, hk, hn, hq⟩ := (hmem x).mp (List.mem_cons_of_mem _ hx)
        rw [← hq, hall k q hk hn]
        simp
      simp [this]

/-- Package `k` = name `n`, version `v`. -/
def Cnd (ps : List Pkg) (n v : String) (k : Nat) : Prop :=
  ∃ q, ps[k]? = some q ∧ q.name = n ∧ q.version = v

/-- Package `k` = name `n`, version `v`, no source (a path package). -/
def Pth (ps : List Pkg) (n v : String) (k : Nat) : Prop :=
  ∃ q, ps[k]? = some q ∧ q.name = n ∧ q.version = v ∧ q.source = none

theorem nv_one (ps : List Pkg) (n v : String) (j : Nat) :
    (maps ps).nv[(n, v)]? = some (.one j) ↔ ∀ k, Cnd ps n v k ↔ k = j := by
  rw [show (maps ps).nv = cands (keyed (fun p => some (p.name, p.version)) 0 ps) from rfl,
    cands_one]
  simp [Cnd]

theorem nv_many (ps : List Pkg) (n v : String) :
    (maps ps).nv[(n, v)]? = some .many ↔ ∃ i i', i ≠ i' ∧ Cnd ps n v i ∧ Cnd ps n v i' := by
  rw [show (maps ps).nv = cands (keyed (fun p => some (p.name, p.version)) 0 ps) from rfl,
    cands_many]
  simp [Cnd]

theorem nv_none (ps : List Pkg) (n v : String) :
    (maps ps).nv[(n, v)]? = none ↔ ∀ k, ¬Cnd ps n v k := by
  rw [show (maps ps).nv = cands (keyed (fun p => some (p.name, p.version)) 0 ps) from rfl,
    cands_none]
  simp [Cnd]

theorem path_key (x : Pkg) (n v : String) :
    (if x.source.isNone = true then some (x.name, x.version) else none) = some (n, v) ↔
      x.name = n ∧ x.version = v ∧ x.source = none := by
  cases hs : x.source <;> simp

theorem path_one (ps : List Pkg) (n v : String) (j : Nat) :
    (maps ps).path[(n, v)]? = some (.one j) ↔ ∀ k, Pth ps n v k ↔ k = j := by
  rw [show
      (maps ps).path =
        cands (keyed (fun p => if p.source.isNone then some (p.name, p.version) else none) 0 ps)
      from rfl,
    cands_one]
  simp only [path_key, Pth]

theorem byVersion_ok (ps : List Pkg) (n v : String) (dg am : Except String Nat)
    (hdg : ∀ j, dg ≠ .ok j) (ham : ∀ j, am ≠ .ok j) (j : Nat) :
    byVersion (maps ps) n v dg am = .ok j ↔
      (∀ k, Cnd ps n v k ↔ k = j) ∨ (∃ k, Cnd ps n v k ∧ k ≠ j) ∧ ∀ k, Pth ps n v k ↔ k = j := by
  have hpc : ∀ k, Pth ps n v k → Cnd ps n v k := by
    rintro k ⟨q, hk, hn, hv, -⟩
    exact ⟨q, hk, hn, hv⟩
  unfold byVersion
  rcases hnv : (maps ps).nv[(n, v)]? with _ | c
  · have hno := (nv_none ps n v).mp hnv
    simp only
    constructor
    · intro h
      exact absurd h (hdg j)
    · rintro (h | ⟨-, h⟩)
      · exact absurd ((h j).mpr rfl) (hno j)
      · exact absurd (hpc j ((h j).mpr rfl)) (hno j)
  · cases c with
    | one j' =>
      have h1 := (nv_one ps n v j').mp hnv
      simp only [Except.ok.injEq]
      constructor
      · rintro rfl
        exact Or.inl h1
      · rintro (h | ⟨⟨k, hk, hkj⟩, h⟩)
        · exact ((h j').mp ((h1 j').mpr rfl)).symm ▸ rfl
        · have e1 := (h1 k).mp hk
          have e2 := (h1 j).mp (hpc j ((h j).mpr rfl))
          exact absurd (e1.trans e2.symm) hkj
    | many =>
      obtain ⟨i, i', hne, hi, hi'⟩ := (nv_many ps n v).mp hnv
      simp only
      rcases hpt : (maps ps).path[(n, v)]? with _ | c'
      · simp only
        constructor
        · intro h
          exact absurd h (ham j)
        · rintro (h | ⟨-, h⟩)
          · exact absurd (((h i).mp hi).trans ((h i').mp hi').symm) hne
          · exact
              absurd ((path_one ps n v j).mpr h)
                (by
                  rw [hpt]; simp)
      · cases c' with
        | one j' =>
          have h2 := (path_one ps n v j').mp hpt
          simp only [Except.ok.injEq]
          constructor
          · rintro rfl
            refine Or.inr ⟨?_, h2⟩
            by_cases hij : i = j'
            · exact ⟨i', hi', fun e => hne (hij.trans e.symm)⟩
            · exact ⟨i, hi, hij⟩
          · rintro (h | ⟨-, h⟩)
            · exact absurd (((h i).mp hi).trans ((h i').mp hi').symm) hne
            · exact ((h j').mp ((h2 j').mpr rfl)).symm ▸ rfl
        | many =>
          simp only
          constructor
          · intro h
            exact absurd h (ham j)
          · rintro (h | ⟨-, h⟩)
            · exact absurd (((h i).mp hi).trans ((h i').mp hi').symm) hne
            · exact
                absurd ((path_one ps n v j).mpr h)
                  (by
                    rw [hpt]; simp)

/-- C5's no-source pick among `(n, v)`'s packages. -/
def PickS (ps : List Pkg) (n v : String) (j : Nat) : Prop :=
  (∀ k, Cnd ps n v k ↔ k = j) ∨ (∃ k, Cnd ps n v k ∧ k ≠ j) ∧ ∀ k, Pth ps n v k ↔ k = j

theorem pick_cnd {ps : List Pkg} {n v : String} {j : Nat} (h : PickS ps n v j) : Cnd ps n v j := by
  rcases h with h | ⟨-, h⟩
  · exact (h j).mpr rfl
  · obtain ⟨q, hk, hn, hv, -⟩ := (h j).mpr rfl
    exact ⟨q, hk, hn, hv⟩

theorem pick_iff (ps : List Pkg) (n : String) (p : Pkg) (j : Nat) :
    ((∀ k, (∃ q, ps[k]? = some q ∧ q.name = n ∧ q.version = p.version) ↔ k = j) ∨
        (∃ (k : Nat) (q : Pkg), ps[k]? = some q ∧ q.name = n ∧ q.version = p.version ∧ k ≠ j) ∧
          ∀ k,
            (∃ q, ps[k]? = some q ∧ q.name = n ∧ q.version = p.version ∧ q.source = none) ↔ k = j) ↔
      PickS ps n p.version j := by
  unfold PickS Cnd Pth
  constructor
  · rintro (h | ⟨⟨k, q, hk, hn, hv, hkj⟩, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨k, ⟨q, hk, hn, hv⟩, hkj⟩, h⟩
  · rintro (h | ⟨⟨k, ⟨q, hk, hn, hv⟩, hkj⟩, h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨⟨k, q, hk, hn, hv, hkj⟩, h⟩

theorem src_one (ps : List Pkg) (n v s : String) (j : Nat) :
    (maps ps).src[(n, v, strip s)]? = some (.one j) ↔
      ∀ k,
        (∃ q c,
            ps[k]? = some q ∧ q.name = n ∧ q.version = v ∧ q.source = some c ∧ SameSourceS c s) ↔
          k = j := by
  rw [show
      (maps ps).src =
        cands (keyed (fun p => p.source.map fun c => (p.name, p.version, strip c)) 0 ps)
      from rfl,
    cands_one]
  apply forall_congr'
  intro k
  apply iff_congr _ Iff.rfl
  constructor
  · rintro ⟨x, hx, hm⟩
    cases hs : x.source with
    | none => simp [hs] at hm
    | some c =>
      simp only [hs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hm
      exact ⟨x, c, hx, hm.1, hm.2.1, hs, (sameSource_iff c s).mpr hm.2.2⟩
  · rintro ⟨q, c, hk, hn, hv, hs, hc⟩
    refine ⟨q, hk, ?_⟩
    simp [hs, hn, hv, (sameSource_iff c s).mp hc]

theorem resolve_ok (ps : List Pkg) (owner e : String) (j : Nat) :
    resolve (maps ps) owner e = .ok j ↔ TargetS ps e j := by
  unfold resolve
  cases hp : parseRef e with
  | none =>
    simp only [reduceCtorEq, false_iff]
    rintro ⟨n, ov, os, p, hr, -⟩
    obtain ⟨r, hr', -⟩ := parseRef_complete hr
    rw [hp] at hr'
    cases hr'
  | some r =>
    have hs := parseRef_sound hp
    cases r with
    | name n =>
      simp only [refParts] at hs
      simp only
      have ht :
        TargetS ps e j ↔
          ∃ p,
            ps[j]? = some p ∧
              p.name = n ∧
              (∀ (k : Nat) (q : Pkg), ps[k]? = some q → q.name = n → q.version = p.version) ∧
              PickS ps n p.version j := by
        constructor
        · rintro ⟨n', ov, os, p, hr, hj, hn, hv, hm⟩
          obtain ⟨rfl, rfl, rfl⟩ := refS_unique hr hs
          rcases hv with hv | ⟨-, hv⟩
          · cases hv
          · exact ⟨p, hj, hn, hv, (pick_iff ps n' p j).mp hm⟩
        · rintro ⟨p, hj, hn, hv, hm⟩
          exact ⟨n, none, none, p, hs, hj, hn, Or.inr ⟨rfl, hv⟩, (pick_iff ps n p j).mpr hm⟩
      rw [ht]
      rcases hver : (maps ps).version[n]? with _ | _ | v
      · have hno := (version_none ps n).mp hver
        simp only [reduceCtorEq, false_iff, not_exists, not_and]
        intro p hj hn
        exact absurd hn (hno j p hj)
      · simp only [reduceCtorEq, false_iff, not_exists, not_and]
        intro p hj hn hall _
        have h1 : (maps ps).version[n]? = some (some p.version) :=
          (version_some ps n p.version).mpr ⟨⟨j, p, hj, hn⟩, hall⟩
        rw [hver] at h1
        simp at h1
      · obtain ⟨-, hall⟩ := (version_some ps n v).mp hver
        rw [byVersion_ok ps n v _ _ (by simp) (by simp) j]
        constructor
        · intro h
          obtain ⟨q, hq, hn, hv⟩ := pick_cnd h
          refine ⟨q, hq, hn, fun k q' hk hn' => ?_, ?_⟩
          · rw [hall k q' hk hn', hv]
          · rw [hv]
            exact h
        · rintro ⟨p, hj, hn, -, hm⟩
          rw [hall j p hj hn] at hm
          exact hm
    | nv n v =>
      simp only [refParts] at hs
      simp only
      rw [byVersion_ok ps n v _ _ (by simp) (by simp) j]
      constructor
      · intro h
        obtain ⟨q, hq, hn, hv⟩ := pick_cnd h
        refine ⟨n, some v, none, q, hs, hq, hn, Or.inl (by rw [hv]), ?_⟩
        rw [← hv] at h
        exact (pick_iff ps n q j).mpr h
      · rintro ⟨n', ov, os, p, hr, hj, hn, hv, hm⟩
        obtain ⟨rfl, rfl, rfl⟩ := refS_unique hr hs
        rcases hv with hv | ⟨hv, -⟩
        · simp only [Option.some.injEq] at hv
          have := (pick_iff ps n' p j).mp hm
          rw [← hv] at this
          exact this
        · cases hv
    | nvs n v s =>
      simp only [refParts] at hs
      simp only
      have key : TargetS ps e j ↔ (maps ps).src[(n, v, strip s)]? = some (.one j) := by
        rw [src_one]
        constructor
        · rintro ⟨n', ov, os, p, hr, hj, hn, hv, hm⟩
          obtain ⟨rfl, rfl, rfl⟩ := refS_unique hr hs
          rcases hv with hv | ⟨hv, -⟩
          · simp only [Option.some.injEq] at hv
            rw [hv]
            exact hm
          · cases hv
        · intro h
          obtain ⟨q, c, hq, hn, hv, hc, hsc⟩ := (h j).mpr rfl
          refine ⟨n, some v, some s, q, hs, hq, hn, Or.inl (by rw [hv]), ?_⟩
          rw [hv]
          exact h
      rw [key]
      rcases (maps ps).src[(n, v, strip s)]? with _ | _ | j' <;> simp

theorem targetS_unique {ps : List Pkg} {e : String} {j j' : Nat} (h : TargetS ps e j)
    (h' : TargetS ps e j') : j = j' := by
  have a := (resolve_ok ps "" e j).mpr h
  have b := (resolve_ok ps "" e j').mpr h'
  rw [a] at b
  cases b
  rfl

theorem targetS_lt {ps : List Pkg} {e : String} {j : Nat} (h : TargetS ps e j) : j < ps.length := by
  obtain ⟨_, _, _, p, -, hj, -⟩ := h
  exact (List.getElem?_eq_some_iff.mp hj).1

/-! ## C4: repeated identities -/

theorem repeated_ok :
    ∀ (seen : Std.HashSet (String × String × Option String)) (i : Nat) (ps : List Pkg),
      repeated seen i ps = .ok () ↔ (ps.map keyOf).Nodup ∧ ∀ p ∈ ps, seen.contains (keyOf p) = false
  | _, _, [] => by simp [repeated]
  | seen, i, p :: ps => by
    have ih := repeated_ok (seen.insert (keyOf p)) (i + 1) ps
    unfold repeated
    by_cases hc : seen.contains (p.name, p.version, p.source) = true
    · simp only [hc, ↓reduceIte, reduceCtorEq, false_iff, not_and]
      intro _ hall
      have := hall p List.mem_cons_self
      simp only [keyOf] at this
      rw [hc] at this
      cases this
    · simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rw [show (p.name, p.version, p.source) = keyOf p from rfl, ih]
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and,
        List.forall_mem_cons, Std.HashSet.contains_insert, Bool.or_eq_false_iff,
        beq_eq_false_iff_ne]
      constructor
      · rintro ⟨hnd, hall⟩
        refine ⟨⟨fun q hq he => (hall q hq).1 he.symm, hnd⟩, ?_, fun q hq => (hall q hq).2⟩
        exact hc
      · rintro ⟨⟨hnot, hnd⟩, -, hall⟩
        exact ⟨hnd, fun q hq => ⟨fun he => hnot q hq he.symm, hall q hq⟩⟩

/-! ## B3 + C4 + the lock graph -/

theorem edgeCount_eq (ps : List Pkg) : edgeCount ps = edgesS ps := rfl

theorem register_ok (ps us : List Pkg) :
    register ps us = .ok () ↔
      ps.length + us.length ≤ 2 ^ 18 ∧ (ps.map keyOf).Nodup ∧ edgesS ps + edgesS us ≤ 2 ^ 20 := by
  have h1 : maxIds = 2 ^ 18 := rfl
  have h2 : maxEdges = 2 ^ 20 := rfl
  unfold register
  rw [h1, h2, ← edgeCount_eq, ← edgeCount_eq]
  by_cases c1 : 2 ^ 18 < ps.length + us.length
  · simp only [c1, ↓reduceIte, bind, Except.bind, reduceCtorEq, false_iff, not_and]
    intro h
    omega
  · simp only [c1, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    have hr := repeated_ok {} 0 ps
    cases hrep : repeated {} 0 ps with
    | error e =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro _ hnd
      have := hr.mpr ⟨hnd, fun _ _ => by simp⟩
      rw [hrep] at this
      cases this
    | ok
      u =>
      have hnd :=
        (hr.mp
            (by
              cases u; exact hrep)).1
      by_cases c2 : 2 ^ 20 < edgeCount ps + edgeCount us
      · simp only [c2, ↓reduceIte, reduceCtorEq, false_iff, not_and]
        intro _ _ h
        omega
      · simp only [c2, ↓reduceIte, true_iff]
        exact ⟨by omega, hnd, by omega⟩

theorem zip_mem {α β : Type} {xs : List α} {ys : List β} (hl : xs.length = ys.length) {k : Nat}
    (hk : k < xs.length) : (xs[k], ys[k]'(hl ▸ hk)) ∈ xs.zip ys :=
  List.mem_iff_getElem.mpr ⟨k, by simp [List.length_zip, ← hl, hk], by simp⟩

theorem deps_ok {ps : List Pkg} {p : Pkg} {d : List Nat}
    (h : mapAt (resolve (maps ps) p.name) 0 p.deps = .ok d) :
    ∀ j, j ∈ d ↔ ∃ e ∈ p.deps, TargetS ps e j := by
  obtain ⟨hl, hq⟩ := (mapAt_ok _ 0 p.deps d).mp h
  intro j
  constructor
  · intro hj
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
    have hk' : k < p.deps.length := hl ▸ hk
    exact ⟨p.deps[k], List.getElem_mem hk', (resolve_ok ps p.name _ _).mp (hq _ (zip_mem hl hk'))⟩
  · rintro ⟨e, he, ht⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    have := (resolve_ok ps p.name _ _).mp (hq _ (zip_mem hl hk))
    rw [targetS_unique ht this]
    exact List.getElem_mem _

/-- The lock graph over `ps`: each package's identity, its edges = its edge texts' targets. -/
def Built (ps : List Pkg) (g : Lock) : Prop :=
  g.eco = .crates ∧
    g.ids.size = ps.length ∧
    ∀ (i : Nat) (p : Pkg),
      ps[i]? = some p →
        ∃ d, g.ids[i]? = some (ident p d) ∧ ∀ j, j ∈ d ↔ ∃ e ∈ p.deps, TargetS ps e j

theorem edges_built {ps : List Pkg} {ds : List (List Nat)} (h : edges ps = .ok ds) :
    Built ps (lockOf ps ds) := by
  simp only [edges] at h
  rw [mapError_ok, mapAt_ok] at h
  obtain ⟨hl, hq⟩ := h
  refine ⟨rfl, by simp [lockOf, List.length_zip, hl], fun i p hp => ?_⟩
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hp
  have hi' : i < ds.length := hl ▸ hi
  have hz : (ps.zip ds)[i]? = some (ps[i], ds[i]) := by
    rw [List.getElem?_eq_getElem
        (by
          rw [List.length_zip]; omega)]
    simp
  refine ⟨ds[i], by simp [lockOf, hz], ?_⟩
  have := hq _ (zip_mem hl hi)
  rw [mapError_ok] at this
  exact deps_ok this

theorem edges_some (ps : List Pkg) :
    (∃ ds, edges ps = .ok ds) ↔
      ∀ (i : Nat) (p : Pkg), ps[i]? = some p → ∀ e ∈ p.deps, ∃ j, TargetS ps e j := by
  simp only [edges]
  constructor
  · rintro ⟨ds, h⟩ i p hp e he
    rw [mapError_ok] at h
    have hall := (mapAt_exists _ 0 ps).mp ⟨ds, h⟩ p (List.mem_of_getElem? hp)
    obtain ⟨d, hd⟩ := hall
    rw [mapError_ok] at hd
    obtain ⟨j, hj⟩ := (mapAt_exists _ 0 p.deps).mp ⟨d, hd⟩ e he
    exact ⟨j, (resolve_ok ps p.name e j).mp hj⟩
  · intro h
    have :
      ∃ ds,
        mapAt (fun p => (mapAt (resolve (maps ps) p.name) 0 p.deps).mapError ("/dependencies" ++ ·))
            0 ps =
          .ok ds := by
      apply (mapAt_exists _ 0 ps).mpr
      intro p hp
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
      have : ∃ d, mapAt (resolve (maps ps) p.name) 0 p.deps = .ok d := by
        apply (mapAt_exists _ 0 p.deps).mpr
        intro e he
        obtain ⟨j, hj⟩ := h i p hi e he
        exact ⟨j, (resolve_ok ps p.name e j).mpr hj⟩
      obtain ⟨d, hd⟩ := this
      exact
        ⟨d, by
          rw [mapError_ok]; exact hd⟩
    obtain ⟨ds, hds⟩ := this
    exact
      ⟨ds, by
        rw [mapError_ok]; exact hds⟩

theorem graph_ok {ps us : List Pkg} {g : Lock} (h : graph ps us = .ok g) :
    GraphS ps us ∧ Built ps g := by
  simp only [graph, bind, Except.bind] at h
  cases hb : register ps us with
  | error e =>
    rw [hb] at h; cases h
  | ok u =>
    rw [hb] at h
    cases he : edges ps with
    | error e =>
      rw [he] at h; cases h
    | ok ds =>
      rw [he] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨b1, b2, b3⟩ :=
        (register_ok ps us).mp
          (by
            cases u; exact hb)
      exact ⟨⟨b1, b2, b3, (edges_some ps).mp ⟨ds, he⟩⟩, edges_built he⟩

theorem graph_some {ps us : List Pkg} (h : GraphS ps us) : ∃ g, graph ps us = .ok g := by
  obtain ⟨b1, b2, b3, b4⟩ := h
  have hb := (register_ok ps us).mpr ⟨b1, b2, b3⟩
  obtain ⟨ds, hds⟩ := (edges_some ps).mpr b4
  exact ⟨lockOf ps ds, by simp [graph, bind, Except.bind, hb, hds, pure, Except.pure]⟩

/-! ## L3–L5 + L7: scope + occurrences -/

/-- Every package's source is a supported one (C3: the layout's check). -/
def ValidSrc (ps : List Pkg) : Prop :=
  ∀ (i : Nat) (p : Pkg) (s : String), ps[i]? = some p → p.source = some s → SourceS s

theorem ids_none {ps : List Pkg} {g : Lock} (hb : Built ps g) {i : Nat} (hp : ps[i]? = none) :
    g.ids[i]? = none := by
  have : ps.length ≤ i := List.getElem?_eq_none_iff.mp hp
  rw [Array.getElem?_eq_none]
  rw [hb.2.1]
  exact this

theorem cls_local {ps : List Pkg} (hv : ValidSrc ps) {i : Nat} {p : Pkg} (hp : ps[i]? = some p) :
    clsOf p.source = .localTree ↔ p.source = none := by
  cases hs : p.source with
  | none => simp [clsOf]
  | some s =>
    simp only [clsOf_some (hv i p s hp hs), reduceCtorEq, iff_false]
    exact classS_ne

theorem root_iff_s {ps : List Pkg} {g : Lock} (hb : Built ps g) (hv : ValidSrc ps) (i : Nat) :
    FvdepAudit.Scan.Model.Spec.Root g i ↔ RootS ps i := by
  unfold FvdepAudit.Scan.Model.Spec.Root RootS
  cases hp : ps[i]? with
  | none => simp [ids_none hb hp]
  | some p =>
    obtain ⟨d, hd, -⟩ := hb.2.2 i p hp
    simp only [hd, Option.some.injEq, exists_eq_left', ident]
    exact cls_local hv hp

theorem edge_iff_s {ps : List Pkg} {g : Lock} (hb : Built ps g) (a b : Nat) :
    FvdepAudit.Scan.Model.Spec.Edge g a b ↔ EdgeS ps a b := by
  unfold FvdepAudit.Scan.Model.Spec.Edge EdgeS
  cases hp : ps[a]? with
  | none => simp [ids_none hb hp]
  | some p =>
    obtain ⟨d, hd, hdeps⟩ := hb.2.2 a p hp
    simp only [hd, Option.some.injEq, exists_eq_left', ident, hdeps, hb.2.1]
    constructor
    · rintro ⟨h, -⟩
      exact h
    · intro h
      obtain ⟨e, -, ht⟩ := id h
      exact ⟨h, targetS_lt ht⟩

theorem reach_iff_s {ps : List Pkg} {g : Lock} (hb : Built ps g) (hv : ValidSrc ps) (i : Nat) :
    FvdepAudit.Scan.Model.Spec.Reach g i ↔ ReachS ps i := by
  constructor
  · intro h
    induction h with
    | root hr => exact ReachS.root ((root_iff_s hb hv _).mp hr)
    | step _ he ih => exact ReachS.step ih ((edge_iff_s hb _ _).mp he)
  · intro h
    induction h with
    | root hr => exact FvdepAudit.Scan.Model.Spec.Reach.root ((root_iff_s hb hv _).mpr hr)
    | step _ he ih => exact FvdepAudit.Scan.Model.Spec.Reach.step ih ((edge_iff_s hb _ _).mpr he)

theorem direct_iff_s {ps : List Pkg} {g : Lock} (hb : Built ps g) (hv : ValidSrc ps) (i : Nat) :
    FvdepAudit.Scan.Model.Spec.Direct g i ↔ DirectS ps i := by
  unfold FvdepAudit.Scan.Model.Spec.Direct DirectS
  simp only [root_iff_s hb hv, edge_iff_s hb]

open Classical in
theorem occurrences_eq {ps : List Pkg} {g : Lock} (hb : Built ps g) (hv : ValidSrc ps) :
    g.occurrences = OccsS ps := by
  simp only [Lock.occurrences, OccsS]
  rw [hb.2.1]
  congr 1
  funext i
  cases hp : ps[i]? with
  | none => simp [ids_none hb hp]
  | some p =>
    obtain ⟨d, hd, -⟩ := hb.2.2 i p hp
    simp only [hd]
    cases hs : p.source with
    | none => simp [ident, clsOf, hs]
    | some
      s =>
      have hcls : clsOf p.source = classS s := by
        rw [hs]; exact clsOf_some (hv i p s hp hs)
      have hne : (classS s != Class.localTree) = true := by simpa using classS_ne
      have hr : FvdepAudit.Scan.Model.Proof.bit g.reach i = true ↔ ReachS ps i := by
        rw [FvdepAudit.Scan.Model.Proof.reach_iff, reach_iff_s hb hv]
      have hd' : FvdepAudit.Scan.Model.Proof.bit g.directs i = true ↔ DirectS ps i := by
        rw [FvdepAudit.Scan.Model.Proof.directs_iff, direct_iff_s hb hv]
      simp only [FvdepAudit.Scan.Model.Proof.bit] at hr hd'
      simp only [ident, hcls, hne, Bool.true_and, hb.1]
      by_cases hR : ReachS ps i
      · have h1 : g.reach[i]?.getD false = true := hr.mpr hR
        simp only [h1, ↓reduceIte, hR, Option.some.injEq, Occurrence.resolved.injEq, true_and]
        cases hD : g.directs[i]?.getD false with
        | true => simp [hd'.mp hD]
        | false =>
          have : ¬DirectS ps i := fun h => by
            rw [hd'.mpr h] at hD; cases hD
          simp [this]
      · have h1 : g.reach[i]?.getD false = false := by
          cases h : g.reach[i]?.getD false
          · rfl
          · exact absurd (hr.mp h) hR
        simp [h1, hR]

end FvdepAudit.Scan.Cargo.Proof

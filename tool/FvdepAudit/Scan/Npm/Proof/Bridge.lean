import FvdepAudit.Scan.Npm.Proof.Graph
import FvdepAudit.Scan.Npm.Proof.Index

/-! F2's shipped edges = the reference's: `edgesAll` (the location trie's answers, `seen` by hash,
the optional names as a set) = `mapAll (edgesOf (tgtOf …))` (Ref.lean) on every laid-out lock
(`edgesAll_eq`), so the reference's proofs carry `npmExact`. -/

namespace FvdepAudit.Scan.Npm.Proof

open FvdepCore.Scan FvdepCore.Scan.Layout FvdepCore.Scan.Npm
open FvdepAudit.Scan.Layout.Proof FvdepAudit.Scan.Layout.Spec FvdepAudit.Scan.Npm.Spec

/-! ## L6's seen + a group -/

theorem seenOf_get (ms : List (String × String)) (k : String) : (seenOf ms)[k]? = ms.lookup k := by
  unfold seenOf
  rw [List.foldl_reverse]
  induction ms with
  | nil => simp
  | cons d ds ih =>
    simp only [List.foldr_cons, Std.HashMap.getElem?_insert, ih]
    by_cases h : d.1 = k
    · subst h
      simp [List.lookup]
    · have h' : (k == d.1) = false := by simpa using Ne.symm h
      simp [List.lookup, h, h']

theorem groupOf_eq (tgt tgt' : String → Option String) (key : String) (miss : Miss) :
    ∀ (ds : List (String × String)) (m : Std.HashMap String String) (seen : List (String × String)),
      (∀ d ∈ ds, tgt d.1 = tgt' d.1) →
        (∀ k, m[k]? = seen.lookup k) → groupOf tgt key miss m ds = group tgt' key miss seen ds
  | [], _, _, _, _ => rfl
  | d :: ds, m, seen, ht, hm => by
    have ht' : ∀ d' ∈ ds, tgt d'.1 = tgt' d'.1 := fun d' hd => ht d' (List.mem_cons_of_mem _ hd)
    have ih := groupOf_eq tgt tgt' key miss ds
    simp only [groupOf, group, ht d List.mem_cons_self]
    cases tgt' d.1 with
    | some t => rw [ih m seen ht' hm]
    | none =>
      cases miss with
      | skip => exact ih m seen ht' hm
      | refuse => rfl
      | root =>
        simp only [hm d.1]
        by_cases hr : registrySpec d.2 = true
        · simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hl : seen.lookup d.1 with
          | some s =>
            simp only
            by_cases hs : (s == d.2) = true
            · simp only [hs, ↓reduceIte]
              exact ih m seen ht' hm
            · simp only [hs, Bool.false_eq_true, ↓reduceIte]
          | none =>
            simp only
            rw [ih (m.insert d.1 d.2) ((d.1, d.2) :: seen) ht' (fun k => ?_)]
            rw [Std.HashMap.getElem?_insert, hm k]
            by_cases h : d.1 = k
            · subst h
              simp [List.lookup]
            · have h' : (k == d.1) = false := by simpa using Ne.symm h
              simp [List.lookup, h, h']
        · simp [hr]

/-! ## An entry's edges -/

theorem edges_eq (t : String → Option String) (tgt : List (List Char) → String → Option String)
    (e : Entry) (h : ∀ d ∈ e.deps ++ e.opt ++ e.peer ++ e.dev, t d.1 = tgt (locOf e.key) d.1) :
    edges t e = edgesOf tgt e := by
  have hd : ∀ d ∈ e.deps, t d.1 = tgt (locOf e.key) d.1 := fun d hm => h d (by simp [hm])
  have ho : ∀ d ∈ e.opt, t d.1 = tgt (locOf e.key) d.1 := fun d hm => h d (by simp [hm])
  have hp : ∀ d ∈ e.peer, t d.1 = tgt (locOf e.key) d.1 := fun d hm => h d (by simp [hm])
  have hv : ∀ d ∈ e.dev, t d.1 = tgt (locOf e.key) d.1 := fun d hm => h d (by simp [hm])
  have hprod :
    (e.deps.filter fun d => !(Std.HashSet.ofList (e.opt.map (·.1))).contains d.1) =
      e.deps.filter fun d => !(e.opt.map (·.1)).contains d.1 := by
    simp only [Std.HashSet.contains_ofList]
  have g1 :
    ∀ miss,
      groupOf t e.key miss {} (e.deps.filter fun d => !(e.opt.map (·.1)).contains d.1) =
        group (tgt (locOf e.key)) e.key miss []
          (e.deps.filter fun d => !(e.opt.map (·.1)).contains d.1) :=
    fun miss =>
    groupOf_eq _ _ _ _ _ _ _ (fun d hm => hd d (List.mem_filter.mp hm).1) (fun k => by simp)
  have g2 : groupOf t e.key .skip {} e.opt = group (tgt (locOf e.key)) e.key .skip [] e.opt :=
    groupOf_eq _ _ _ _ _ _ _ ho (fun k => by simp)
  have g3 : groupOf t e.key .skip {} e.peer = group (tgt (locOf e.key)) e.key .skip [] e.peer :=
    groupOf_eq _ _ _ _ _ _ _ hp (fun k => by simp)
  have g4 :
    ∀ ms,
      groupOf t e.key .root (seenOf ms) e.dev = group (tgt (locOf e.key)) e.key .root ms e.dev :=
    fun ms => groupOf_eq _ _ _ _ _ _ _ hv (seenOf_get ms)
  unfold edges edgesOf
  simp only [hprod, g1, g2, g3, g4]

/-! ## Each entry's resolver -/

theorem laid_kinds {pk : List (String × FvdepCore.Json.Value)} {es : List Entry} (hl : Laid pk es) :
    ∀ e ∈ es, KindS e.key e.kind := by
  intro e he
  obtain ⟨v, ms, -, hk, -⟩ := laid_entry hl he
  exact hk

theorem laid_names {pk : List (String × FvdepCore.Json.Value)} {es : List Entry} (hl : Laid pk es)
    {e : Entry} (he : e ∈ es) : ∀ d ∈ e.deps ++ e.opt ++ e.peer ++ e.dev, NameS d.1 := by
  obtain ⟨v, ms, -, -, -, hp, -, -, hd, ho, hpe, hdv, -⟩ := laid_entry hl he
  have key :
    ∀ (k : String) (ds : List (String × String)),
      entryRulesS.read.lookup k = some MapV → SpecsS ms k ds → ∀ d ∈ ds, NameS d.1 := by
    intro k ds hr hs d hdm
    rcases hs with ⟨-, rfl⟩ | hs
    · simp at hdm
    · obtain ⟨ms', he', hall⟩ := pass_lookup hp hr hs
      cases he'
      exact (hall (d.1, .str d.2) (List.mem_map_of_mem hdm)).1
  intro d hdm
  simp only [List.mem_append] at hdm
  rcases hdm with ((h | h) | h) | h
  · exact key "dependencies" _ rfl hd d h
  · exact key "optionalDependencies" _ rfl ho d h
  · exact key "peerDependencies" _ rfl hpe d h
  · exact key "devDependencies" _ rfl hdv d h

theorem target_eq {pk : List (String × FvdepCore.Json.Value)} {es : List Entry} (hl : Laid pk es)
    {j : Nat} {e : Entry} {c : Nat} (hj : es[j]? = some e) (hc : (nodesOf es).2[j]? = some c)
    {n : String} (hnm : NameS n) :
    target
        (answers (nodesOf es).1 (keysOf (nodesOf es).1 es (nodesOf es).2).1
          (keysOf (nodesOf es).1 es (nodesOf es).2).2)
        (linksOf es) c n =
      tgtOf (kindsOf pk) (linksOf es) (locOf e.key) n := by
  have hk := laid_kinds hl
  have hn := nodesOf_inv es hk
  obtain ⟨c', hc1, hc2, hc3⟩ := hn.2.2.2 j e hj
  rw [hc] at hc1
  cases hc1
  unfold target tgtOf
  rw [answers_eq hk (present := (kindsOf pk).contains) (fun s => kinds_contains hl s) hc2 hnm, hc3,
    flat_labels (hk e (List.mem_of_getElem? hj)), locOf_eq']

theorem mapAll_zip {α β γ : Type} (f : α × γ → Except String β) (g : α → Except String β) :
    ∀ (xs : List α) (ys : List γ),
      xs.length = ys.length →
        (∀ (j : Nat) (x : α) (y : γ), xs[j]? = some x → ys[j]? = some y → f (x, y) = g x) →
        mapAll f (xs.zip ys) = mapAll g xs
  | [], _, _, _ => by simp [mapAll]
  | _ :: _, [], hl, _ => by simp at hl
  | x :: xs, y :: ys, hl, h => by
    simp only [List.zip_cons_cons, mapAll]
    rw [h 0 x y rfl rfl,
      mapAll_zip f g xs ys (by simpa using hl) (fun j x' y' hx hy => h (j + 1) x' y' hx hy)]

/-- The shipped edges = the reference's on a laid-out lock. -/
theorem edgesAll_eq {pk : List (String × FvdepCore.Json.Value)} {es : List Entry}
    (hl : Laid pk es) : edgesAll es = mapAll (edgesOf (tgtOf (kindsOf pk) (linksOf es))) es := by
  have hk := laid_kinds hl
  have hn := nodesOf_inv es hk
  unfold edgesAll
  apply mapAll_zip
  · rw [Array.length_toList]
    exact hn.2.2.1.symm
  · intro j e c hj hc
    rw [Array.getElem?_toList] at hc
    show edges _ e = _
    apply edges_eq
    intro d hd
    exact target_eq hl hj hc (laid_names hl (List.mem_of_getElem? hj) d hd)

end FvdepAudit.Scan.Npm.Proof

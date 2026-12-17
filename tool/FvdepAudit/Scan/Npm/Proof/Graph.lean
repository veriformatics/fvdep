import FvdepAudit.Scan.Npm.Proof.Layout
import FvdepAudit.Scan.Npm.Proof.Walk

/-! F2's graph (P5 + L6, B3): the reference `group` + `edgesOf` (`Ref.lean`; the shipped `edgesAll`
equals them: `Bridge.lean`) decide `GraphS`'s per-entry rules + return each entry's targets and
(a root's) unresolved declarations; the link + index maps. -/

namespace FvdepAudit.Scan.Npm.Proof

open FvdepCore.Scan FvdepCore.Scan.Layout FvdepCore.Scan.Npm
open FvdepAudit.Scan.Layout.Proof FvdepAudit.Scan.Npm.Spec

/-! ## Registry specs (P5) -/

theorem schemeRest_iff :
    ∀ l : List Char,
      schemeRest l = true ↔
        ∃ r b, l = r ++ ':' :: b ∧ ∀ x ∈ r, x.isAlphanum = true ∨ x = '+' ∨ x = '.' ∨ x = '-'
  | [] => by simp [schemeRest]
  | c :: l => by
    simp only [schemeRest, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, or_assoc,
      schemeRest_iff l]
    constructor
    · rintro (rfl | ⟨hx, r, b, rfl, hr⟩)
      · exact ⟨[], l, rfl, by simp⟩
      · refine ⟨c :: r, b, rfl, fun x hm => ?_⟩
        rw [List.mem_cons] at hm
        rcases hm with rfl | hm
        · exact hx
        · exact hr x hm
    · rintro ⟨r, b, e, hr⟩
      cases r with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at e
        exact Or.inl e.1
      | cons y r =>
        simp only [List.cons_append, List.cons.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact Or.inr ⟨hr c (by simp), r, b, rfl, fun x hx => hr x (by simp [hx])⟩

theorem scheme_iff (s : String) : scheme s = true ↔ SchemeS s := by
  unfold scheme SchemeS
  cases h : s.toList with
  | nil => simp
  | cons c r =>
    simp only [Bool.and_eq_true, schemeRest_iff, List.cons.injEq, List.cons_append]
    constructor
    · rintro ⟨hc, r', b, rfl, hr⟩
      exact ⟨c, r', b, ⟨rfl, rfl⟩, hc, hr⟩
    · rintro ⟨c', r', b, ⟨rfl, rfl⟩, hc, hr⟩
      exact ⟨hc, r', b, rfl, hr⟩

theorem registrySpec_iff (s : String) : registrySpec s = true ↔ RegistrySpecS s := by
  unfold registrySpec RegistrySpecS
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_imp,
    pre_iff]
  have hc : s.toList.contains '/' = true ↔ '/' ∈ s.toList := List.contains_iff_mem
  constructor
  · rintro (h | ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩)
    · exact Or.inl h
    · right
      rintro (h | h | h | h | ⟨hm, hn⟩)
      · rw [(scheme_iff s).mpr h] at h1
        cases h1
      · rw [(pre_iff _ _).mpr h] at h2
        cases h2
      · rw [(pre_iff _ _).mpr h] at h3
        cases h3
      · rw [(pre_iff _ _).mpr h] at h4
        cases h4
      · have := h5 (hc.mpr hm)
        exact hn ((pre_iff _ _).mp (by simpa using this))
  · rintro (h | h)
    · exact Or.inl h
    · right
      refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · cases e : scheme s
        · rfl
        · exact absurd (Or.inl ((scheme_iff s).mp e)) h
      · cases e : pre "." s
        · rfl
        · exact absurd (Or.inr (Or.inl ((pre_iff _ _).mp e))) h
      · cases e : pre "/" s
        · rfl
        · exact absurd (Or.inr (Or.inr (Or.inl ((pre_iff _ _).mp e)))) h
      · cases e : pre "~/" s
        · rfl
        · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl ((pre_iff _ _).mp e))))) h
      · intro hm
        cases e : pre "@" s
        · exact
            absurd
              (Or.inr
                (Or.inr
                  (Or.inr
                    (Or.inr
                      ⟨hc.mp hm, fun hp => by
                        rw [(pre_iff _ _).mpr hp] at e; cases e⟩))))
              h
        · rfl

/-! ## Groups (P5 + L6) -/

theorem group_skip (tgt : String → Option String) (key : String) :
    ∀ seen ds : List (String × String),
      group tgt key .skip seen ds = .ok (ds.filterMap fun d => tgt d.1, [])
  | _, [] => rfl
  | seen, d :: ds => by
    have ih := group_skip tgt key seen ds
    cases h : tgt d.1 with
    | none => simp [group, h, ih]
    | some t => simp [group, h, ih, Except.map]

theorem group_refuse (tgt : String → Option String) (key : String) :
    ∀ (seen ds : List (String × String)) (r : List String × List (String × String)),
      group tgt key .refuse seen ds = .ok r ↔
        (∀ d ∈ ds, (tgt d.1).isSome) ∧ r = (ds.filterMap fun d => tgt d.1, [])
  | _, [], r => by
    simp only [group, Except.ok.injEq, List.not_mem_nil, false_implies, implies_true, true_and,
      List.filterMap_nil]
    exact eq_comm
  | seen, d :: ds, r => by
    have ih := group_refuse tgt key seen ds
    cases h : tgt d.1 with
    | none => simp [group, h]
    | some t =>
      cases hr : group tgt key .refuse seen ds with
      | error e =>
        simp only [group, h, hr, Except.map, reduceCtorEq, false_iff, not_and]
        intro hall _
        have :=
          (ih (ds.filterMap fun d => tgt d.1, [])).mpr
            ⟨fun d hd => hall d (List.mem_cons_of_mem _ hd), rfl⟩
        rw [hr] at this
        cases this
      | ok r' =>
        obtain ⟨hall, rfl⟩ := (ih r').mp hr
        simp only [group, h, hr, Except.map, Except.ok.injEq, List.mem_cons, forall_eq_or_imp,
          Option.isSome_some, true_and, List.filterMap_cons]
        exact ⟨fun e => ⟨hall, e.symm⟩, fun e => e.2.symm⟩

theorem group_root (tgt : String → Option String) (key : String) :
    ∀ (seen ds : List (String × String)),
      (ds.map (·.1)).Nodup →
        ∀ r : List String × List (String × String),
          group tgt key .root seen ds = .ok r ↔
            (∀ d ∈ ds,
                tgt d.1 = none →
                  registrySpec d.2 = true ∧ ∀ s, seen.lookup d.1 = some s → s = d.2) ∧
              r =
                (ds.filterMap fun d => tgt d.1,
                  ds.filter fun d => (tgt d.1).isNone && (seen.lookup d.1).isNone)
  | _, [], _, r => by
    simp only [group, Except.ok.injEq, List.not_mem_nil, false_implies, implies_true, true_and,
      List.filterMap_nil, List.filter_nil]
    exact eq_comm
  | seen, d :: ds, hn, r => by
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨hd, hn⟩ := hn
    have ih := group_root tgt key seen ds hn
    cases h : tgt d.1 with
    | some t =>
      cases hr : group tgt key .root seen ds with
      | error e =>
        simp only [group, h, hr, Except.map, reduceCtorEq, false_iff, not_and]
        intro hall _
        have := (ih _).mpr ⟨fun d' hd' => hall d' (List.mem_cons_of_mem _ hd'), rfl⟩
        rw [hr] at this
        cases this
      | ok r' =>
        obtain ⟨hall, rfl⟩ := (ih r').mp hr
        simp only [group, h, hr, Except.map, Except.ok.injEq, List.mem_cons, forall_eq_or_imp,
          reduceCtorEq, false_implies, true_and, List.filterMap_cons, List.filter_cons,
          Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun e => ⟨hall, e.symm⟩, fun e => e.2.symm⟩
    | none =>
      cases hs : registrySpec d.2 with
      | false => simp [group, h, hs]
      | true =>
        cases hl : seen.lookup d.1 with
        | some s =>
          by_cases he : s = d.2
          · have hg : group tgt key .root seen (d :: ds) = group tgt key .root seen ds := by
              simp [group, h, hs, hl, he]
            rw [hg, ih]
            have hfm : ((d :: ds).filterMap fun d => tgt d.1) = ds.filterMap fun d => tgt d.1 := by
              simp [h]
            have hfl :
              ((d :: ds).filter fun d => (tgt d.1).isNone && (seen.lookup d.1).isNone) =
                ds.filter fun d => (tgt d.1).isNone && (seen.lookup d.1).isNone := by
              simp [h, hl]
            rw [hfm, hfl]
            constructor
            · rintro ⟨hall, e⟩
              refine ⟨fun d' hd' hn' => ?_, e⟩
              rw [List.mem_cons] at hd'
              rcases hd' with rfl | hd'
              · refine ⟨hs, fun s' e' => ?_⟩
                rw [hl, Option.some.injEq] at e'
                rw [← e', he]
              · exact hall d' hd' hn'
            · rintro ⟨hall, e⟩
              exact ⟨fun d' hd' hn' => hall d' (List.mem_cons_of_mem _ hd') hn', e⟩
          · have hg :
              group tgt key .root seen (d :: ds) =
                .error (d.1 ++ ": two root groups with different specs and no install") := by
              have hb : (s == d.2) = false := by simpa using he
              simp [group, h, hs, hl, hb]
            rw [hg]
            simp only [reduceCtorEq, false_iff, not_and]
            intro hall
            exact absurd ((hall d List.mem_cons_self h).2 s hl) he
        | none =>
          have ih' := group_root tgt key ((d.1, d.2) :: seen) ds hn
          have hlook : ∀ d' ∈ ds, ((d.1, d.2) :: seen).lookup d'.1 = seen.lookup d'.1 := by
            intro d' hd'
            have hne : d'.1 ≠ d.1 := fun e => hd (e ▸ List.mem_map_of_mem hd')
            have : (d'.1 == d.1) = false := by simpa using hne
            simp [List.lookup_cons, this]
          have hf :
            (ds.filter fun d' => (tgt d'.1).isNone && (((d.1, d.2) :: seen).lookup d'.1).isNone) =
              ds.filter fun d' => (tgt d'.1).isNone && (seen.lookup d'.1).isNone := by
            apply List.filter_congr
            intro d' hd'
            rw [hlook d' hd']
          have hfm : ((d :: ds).filterMap fun d => tgt d.1) = ds.filterMap fun d => tgt d.1 := by
            simp [h]
          have hfl :
            ((d :: ds).filter fun d => (tgt d.1).isNone && (seen.lookup d.1).isNone) =
              d :: ds.filter fun d => (tgt d.1).isNone && (seen.lookup d.1).isNone := by
            simp [h, hl]
          cases hr : group tgt key .root ((d.1, d.2) :: seen) ds with
          | error
            e =>
            have hg : group tgt key .root seen (d :: ds) = .error e := by
              simp [group, h, hs, hl, hr, Except.map]
            rw [hg]
            simp only [reduceCtorEq, false_iff, not_and]
            intro hall _
            have :=
              (ih' _).mpr
                ⟨fun d' hd' hn' => by
                  rw [hlook d' hd']
                  exact hall d' (List.mem_cons_of_mem _ hd') hn', rfl⟩
            rw [hr] at this
            cases this
          | ok
            r' =>
            have hg : group tgt key .root seen (d :: ds) = .ok (r'.1, d :: r'.2) := by
              simp [group, h, hs, hl, hr, Except.map]
            obtain ⟨hall, rfl⟩ := (ih' r').mp hr
            rw [hg, Except.ok.injEq, hfm, hfl, hf]
            constructor
            · intro e
              subst e
              refine ⟨fun d' hd' hn' => ?_, rfl⟩
              rw [List.mem_cons] at hd'
              rcases hd' with rfl | hd'
              · exact
                  ⟨hs, fun s e => by
                    rw [hl] at e
                    cases e⟩
              · rw [← hlook d' hd']
                exact hall d' hd' hn'
            · rintro ⟨-, e⟩
              rw [e]

/-! ## Links (P4: a link resolves to its target) -/

theorem links_absent (k : String) :
    ∀ (es : List Entry) (m : Std.HashMap String String),
      k ∉ es.map (·.key) → (es.foldl linkStep m)[k]? = m[k]?
  | [], _, _ => rfl
  | e :: es, m, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, links_absent k es _ h.2, linkStep]
    cases e.link with
    | none => rfl
    | some t =>
      have : (e.key == k) = false := by simpa using Ne.symm h.1
      simp [Std.HashMap.getElem?_insert, this]

theorem links_sound (k t : String) :
    ∀ (es : List Entry) (m : Std.HashMap String String),
      (es.foldl linkStep m)[k]? = some t → (∃ x ∈ es, x.key = k ∧ x.link = some t) ∨ m[k]? = some t
  | [], _, h => Or.inr h
  | e :: es, m, h => by
    rw [List.foldl_cons] at h
    rcases links_sound k t es _ h with ⟨x, hx, hk, hl⟩ | h'
    · exact Or.inl ⟨x, List.mem_cons_of_mem _ hx, hk, hl⟩
    · unfold linkStep at h'
      cases hl : e.link with
      | none =>
        rw [hl] at h'
        exact Or.inr h'
      | some t' =>
        rw [hl, Std.HashMap.getElem?_insert] at h'
        by_cases he : e.key = k
        · have : (e.key == k) = true := by simpa using he
          simp only [this, ↓reduceIte, Option.some.injEq] at h'
          subst h'
          exact Or.inl ⟨e, List.mem_cons_self, he, hl⟩
        · have : (e.key == k) = false := by simpa using he
          simp only [this, Bool.false_eq_true, ↓reduceIte] at h'
          exact Or.inr h'

theorem links_complete (k t : String) :
    ∀ (es : List Entry) (m : Std.HashMap String String),
      (es.map (·.key)).Nodup →
        (∃ x ∈ es, x.key = k ∧ x.link = some t) → (es.foldl linkStep m)[k]? = some t
  | [], _, _, ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | e :: es, m, hn, ⟨x, hx, hk, hl⟩ => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.foldl_cons]
    rw [List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [links_absent k es _ (hk ▸ hn.1), linkStep, hl]
      simp [hk]
    · exact links_complete k t es _ hn.2 ⟨x, hx, hk, hl⟩

theorem links_get (es : List Entry) (hn : (es.map (·.key)).Nodup) (k t : String) :
    (linksOf es)[k]? = some t ↔ ∃ x ∈ es, x.key = k ∧ x.link = some t := by
  constructor
  · intro h
    rcases links_sound k t es {} h with h | h
    · exact h
    · simp at h
  · exact links_complete k t es {} hn

theorem links_none (es : List Entry) (hn : (es.map (·.key)).Nodup) (k : String) :
    (linksOf es)[k]? = none ↔ ∀ x ∈ es, x.key = k → x.link = none := by
  constructor
  · intro h x hx hk
    cases hl : x.link with
    | none => rfl
    | some t =>
      have := (links_get es hn k t).mpr ⟨x, hx, hk, hl⟩
      rw [h] at this
      cases this
  · intro h
    cases hg : (linksOf es)[k]? with
    | none => rfl
    | some t =>
      obtain ⟨x, hx, hk, hl⟩ := (links_get es hn k t).mp hg
      rw [h x hx hk] at hl
      cases hl

/-! ## The layout's facts over the entries -/

/-- `LayoutS`'s per-entry clause: each `packages` member's record, in order. -/
def Laid (pk : List (String × FvdepCore.Json.Value)) (es : List Entry) : Prop :=
  pk.length = es.length ∧ ∀ q ∈ pk.zip es, EntryS pk q.1.1 q.1.2 q.2

theorem zip_keys :
    ∀ (pk : List (String × FvdepCore.Json.Value)) (es : List Entry),
      pk.length = es.length → (∀ q ∈ pk.zip es, q.2.key = q.1.1) → es.map (·.key) = pk.map (·.1)
  | [], [], _, _ => rfl
  | kv :: pk, e :: es, hl, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at h
    simp only [List.map_cons, h.1, zip_keys pk es hl h.2]
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem laid_keys {pk : List (String × FvdepCore.Json.Value)} {es : List Entry} (h : Laid pk es) :
    es.map (·.key) = pk.map (·.1) :=
  zip_keys pk es h.1 fun q hq => by
    obtain ⟨ms, hk, -⟩ := h.2 q hq
    exact hk

theorem laid_entry {pk : List (String × FvdepCore.Json.Value)} {es : List Entry} (h : Laid pk es)
    {e : Entry} (he : e ∈ es) : ∃ v, EntryS pk e.key v e := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hi' : i < pk.length := h.1 ▸ hi
  have hq := h.2 _ (zip_mem h.1 hi')
  obtain ⟨ms, hk, -⟩ := hq
  refine ⟨pk[i].2, ?_⟩
  have := h.2 _ (zip_mem h.1 hi')
  simp only at this hk
  rw [hk]
  exact this

theorem kinds_contains {pk : List (String × FvdepCore.Json.Value)} {es : List Entry}
    (h : Laid pk es) (k : String) : (kindsOf pk).contains k = true ↔ KeyS es k := by
  rw [Std.HashMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists]
  constructor
  · rintro ⟨kd, hkd⟩
    obtain ⟨hw, -⟩ := (kindsOf_get pk k kd).mp hkd
    rw [lookup_isSome, ← laid_keys h, List.mem_map] at hw
    obtain ⟨e, he, hk⟩ := hw
    exact ⟨e, he, hk⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨v, ms, -, hks, -⟩ := laid_entry h he
    refine ⟨e.kind, (kindsOf_get pk e.key e.kind).mpr ⟨?_, (kind_iff _ _).mpr hks⟩⟩
    rw [lookup_isSome, ← laid_keys h]
    exact List.mem_map_of_mem he

theorem keys_eq {pk : List (String × FvdepCore.Json.Value)} {es : List Entry} (h : Laid pk es) :
    Keys (kindsOf pk).contains = KeyS es := funext fun k => propext (kinds_contains h k)

/-! ## Targets (P5) -/

theorem locOf_eq (key : String) : locOf key = locS key := by
  unfold locOf locS
  by_cases h : key = ""
  · subst h
    rfl
  · have : key.isEmpty = false := by simpa using h
    simp [this, h]

theorem tgt_some {pk : List (String × FvdepCore.Json.Value)} {es : List Entry} (hl : Laid pk es)
    (hn : (es.map (·.key)).Nodup) (e : Entry) (n t : String) :
    tgtOf (kindsOf pk) (linksOf es) (locOf e.key) n = some t ↔ TargetS es e n t := by
  unfold tgtOf TargetS
  rw [locOf_eq]
  have hw :=
    (resolveGo_spec (kindsOf pk).contains n ((locS e.key).length + 1) (locS e.key) (by omega)).1
  rw [keys_eq hl] at hw
  rw [Option.map_eq_some_iff]
  simp only [hw]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k, hk, ?_⟩
    cases hg : (linksOf es)[k]? with
    | some t' =>
      obtain ⟨x, hx, hxk, hxl⟩ := (links_get es hn k t').mp hg
      exact Or.inl ⟨x, hx, hxk, by simp [hxl]⟩
    | none => exact Or.inr ⟨(links_none es hn k).mp hg, by simp⟩
  · rintro ⟨k, hk, ⟨x, hx, hxk, hxl⟩ | ⟨hall, rfl⟩⟩
    · refine ⟨k, hk, ?_⟩
      rw [(links_get es hn k t).mpr ⟨x, hx, hxk, hxl⟩]
      rfl
    · refine ⟨t, hk, ?_⟩
      rw [(links_none es hn t).mpr hall]
      rfl

theorem tgt_none {pk : List (String × FvdepCore.Json.Value)} {es : List Entry} (hl : Laid pk es)
    (e : Entry) (n : String) :
    tgtOf (kindsOf pk) (linksOf es) (locOf e.key) n = none ↔ MissedS es e n := by
  unfold tgtOf MissedS
  rw [locOf_eq]
  have hm :=
    (resolveGo_spec (kindsOf pk).contains n ((locS e.key).length + 1) (locS e.key) (by omega)).2
  rw [keys_eq hl] at hm
  rw [Option.map_eq_none_iff, hm]

/-! ## An entry's edges (P5 + L6) -/

theorem not_contains (l : List String) (x : String) : (!l.contains x) = decide (x ∉ l) := by
  by_cases h : x ∈ l <;> simp [h]

theorem prod_eq (e : Entry) :
    (e.deps.filter fun d => !(e.opt.map (·.1)).contains d.1) = prodS e := by
  unfold prodS
  apply List.filter_congr
  intro d _
  exact not_contains _ _

theorem isRoot_iff (e : Entry) : isRoot e = true ↔ IsRootS e := by
  unfold isRoot IsRootS
  cases e.kind <;> simp

theorem edges_nonroot (tgt : List (List Char) → String → Option String) (e : Entry)
    (hr : isRoot e = false) (r : List String × List (String × String)) :
    edgesOf tgt e = .ok r ↔
      (∀ d ∈ prodS e, (tgt (locOf e.key) d.1).isSome) ∧
        r =
          ((prodS e).filterMap (fun d => tgt (locOf e.key) d.1) ++
              e.opt.filterMap (fun d => tgt (locOf e.key) d.1) ++
              e.peer.filterMap (fun d => tgt (locOf e.key) d.1),
            []) := by
  unfold edgesOf
  simp only [prod_eq, hr, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, group_skip]
  cases ha : group (tgt (locOf e.key)) e.key .refuse [] (prodS e) with
  | error err =>
    simp only [reduceCtorEq, false_iff, not_and]
    intro hall _
    have := (group_refuse (tgt (locOf e.key)) e.key [] (prodS e) _).mpr ⟨hall, rfl⟩
    rw [ha] at this
    cases this
  | ok a =>
    obtain ⟨hall, rfl⟩ := (group_refuse _ _ _ _ _).mp ha
    simp only [pure, Except.pure, Except.ok.injEq, List.append_nil]
    constructor
    · intro h
      exact ⟨hall, h.symm⟩
    · rintro ⟨-, rfl⟩
      rfl

theorem edges_root (tgt : List (List Char) → String → Option String) (e : Entry)
    (hr : isRoot e = true) (hp : ((prodS e).map (·.1)).Nodup) (hd : (e.dev.map (·.1)).Nodup)
    (r : List String × List (String × String)) :
    edgesOf tgt e = .ok r ↔
      (∀ d ∈ prodS e, tgt (locOf e.key) d.1 = none → registrySpec d.2 = true) ∧
        (∀ d ∈ e.dev,
          tgt (locOf e.key) d.1 = none →
            registrySpec d.2 = true ∧
              ∀ s,
                ((prodS e).filter fun d =>
                          (tgt (locOf e.key) d.1).isNone &&
                            (([] : List (String × String)).lookup d.1).isNone).lookup
                      d.1 =
                    some s →
                  s = d.2) ∧
        r =
          ((prodS e).filterMap (fun d => tgt (locOf e.key) d.1) ++
              e.opt.filterMap (fun d => tgt (locOf e.key) d.1) ++
              e.peer.filterMap (fun d => tgt (locOf e.key) d.1) ++
              e.dev.filterMap (fun d => tgt (locOf e.key) d.1),
            ((prodS e).filter fun d =>
                (tgt (locOf e.key) d.1).isNone &&
                  (([] : List (String × String)).lookup d.1).isNone) ++
              e.dev.filter fun d =>
                (tgt (locOf e.key) d.1).isNone &&
                  (((prodS e).filter fun d =>
                          (tgt (locOf e.key) d.1).isNone &&
                            (([] : List (String × String)).lookup d.1).isNone).lookup
                      d.1).isNone) := by
  unfold edgesOf
  simp only [prod_eq, hr, ↓reduceIte, bind, Except.bind, group_skip]
  split
  · rename_i err ha
    simp only [reduceCtorEq, false_iff, not_and]
    intro hall _ _
    have :=
      (group_root (tgt (locOf e.key)) e.key [] (prodS e) hp _).mpr
        ⟨fun d hd' hn => ⟨hall d hd' hn, fun s h => by simp at h⟩, rfl⟩
    rw [ha] at this
    cases this
  · rename_i a ha
    obtain ⟨ha1, rfl⟩ := (group_root _ _ _ _ hp a).mp ha
    simp only
    split
    · rename_i err hb
      simp only [reduceCtorEq, false_iff, not_and]
      intro _ hall _
      have := (group_root (tgt (locOf e.key)) e.key _ e.dev hd _).mpr ⟨hall, rfl⟩
      rw [hb] at this
      cases this
    · rename_i b hb
      obtain ⟨hb1, rfl⟩ := (group_root _ _ _ _ hd b).mp hb
      simp only [pure, Except.pure, Except.ok.injEq]
      constructor
      · intro h
        exact ⟨fun d hd' hn => (ha1 d hd' hn).1, hb1, h.symm⟩
      · rintro ⟨-, -, rfl⟩
        rfl

/-! ## Lookups in a list with unique names -/

theorem lookup_mem :
    ∀ {xs : List (String × String)} {k s : String},
      (xs.map (·.1)).Nodup → (xs.lookup k = some s ↔ (k, s) ∈ xs)
  | [], _, _, _ => by simp
  | x :: xs, k, s, hn => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.lookup_cons, List.mem_cons]
    by_cases hk : k = x.1
    · subst hk
      have hb : (x.1 == x.1) = true := by simp
      simp only [hb, Option.some.injEq]
      constructor
      · rintro rfl
        exact Or.inl rfl
      · rintro (h | h)
        · rw [← h]
        · exact absurd (List.mem_map_of_mem (f := (·.1)) h) hn.1
    · have hb : (k == x.1) = false := by simpa using hk
      simp only [hb, lookup_mem hn.2]
      constructor
      · exact Or.inr
      · rintro (h | h)
        · rw [← h] at hk
          exact absurd rfl hk
        · exact h

theorem lookup_none :
    ∀ {xs : List (String × String)} {k : String}, xs.lookup k = none ↔ k ∉ xs.map (·.1)
  | [], _ => by simp
  | x :: xs, k => by
    rw [List.lookup_cons]
    by_cases hk : k = x.1
    · subst hk
      simp
    · have hb : (k == x.1) = false := by simpa using hk
      simp only [hb, lookup_none, List.map_cons, List.mem_cons, hk, false_or]

/-! ## The graph rules (P5 + L6, per entry) -/

/-- Each entry's dependency maps name each package once (J: an object's keys are unique). -/
def MapsNodup (es : List Entry) : Prop :=
  ∀ e ∈ es, (e.deps.map (·.1)).Nodup ∧ (e.dev.map (·.1)).Nodup

theorem prod_nodup {e : Entry} (h : (e.deps.map (·.1)).Nodup) : ((prodS e).map (·.1)).Nodup :=
  ((List.filter_sublist).map _).nodup h

theorem some_iff {pk : List (String × FvdepCore.Json.Value)} {es : List Entry} (hl : Laid pk es)
    (hn : (es.map (·.key)).Nodup) (e : Entry) (n : String) :
    (∃ t, TargetS es e n t) ↔ tgtOf (kindsOf pk) (linksOf es) (locOf e.key) n ≠ none := by
  constructor
  · rintro ⟨t, ht⟩ h
    rw [(tgt_some hl hn e n t).mpr ht] at h
    cases h
  · intro h
    cases hs : tgtOf (kindsOf pk) (linksOf es) (locOf e.key) n with
    | none => exact absurd hs h
    | some t => exact ⟨t, (tgt_some hl hn e n t).mp hs⟩

/-- An entry's graph rules (`GraphS`'s per-entry clause). -/
def EntryRules (es : List Entry) (e : Entry) : Prop :=
  (∀ d ∈ prodS e, (∃ t, TargetS es e d.1 t) ∨ IsRootS e ∧ RegistrySpecS d.2) ∧
    (IsRootS e → ∀ d ∈ e.dev, (∃ t, TargetS es e d.1 t) ∨ RegistrySpecS d.2) ∧
    (IsRootS e → ∀ d ∈ prodS e, ∀ d' ∈ e.dev, d.1 = d'.1 → MissedS es e d.1 → d.2 = d'.2)

theorem edge_exist {pk : List (String × FvdepCore.Json.Value)} {es : List Entry} (hl : Laid pk es)
    (hn : (es.map (·.key)).Nodup) (e : Entry) (hm1 : (e.deps.map (·.1)).Nodup)
    (hm2 : (e.dev.map (·.1)).Nodup) :
    (∃ r, edgesOf (tgtOf (kindsOf pk) (linksOf es)) e = .ok r) ↔ EntryRules es e := by
  unfold EntryRules
  cases hr : isRoot e with
  | false =>
    have hR : ¬IsRootS e := fun h => by
      rw [(isRoot_iff e).mpr h] at hr
      cases hr
    simp only [edges_nonroot _ e hr, exists_eq_right, hR, false_and, or_false, false_implies,
      and_true]
    apply forall_congr'
    intro d
    apply imp_congr_right
    intro _
    rw [some_iff hl hn, Option.isSome_iff_exists, Option.ne_none_iff_exists']
  | true =>
    have hR : IsRootS e := (isRoot_iff e).mp hr
    simp only [edges_root _ e hr (prod_nodup hm1) hm2, exists_eq_right_right, hR, true_and,
      true_implies]
    have hpm :
      ∀ k s,
        ((prodS e).filter fun d =>
                  (tgtOf (kindsOf pk) (linksOf es) (locOf e.key) d.1).isNone &&
                    (([] : List (String × String)).lookup d.1).isNone).lookup
              k =
            some s ↔
          (k, s) ∈ prodS e ∧ MissedS es e k := by
      intro k s
      rw [lookup_mem (((List.filter_sublist).map _).nodup (prod_nodup hm1)), List.mem_filter]
      simp only [List.lookup_nil, Option.isNone_none, Bool.and_true, Option.isNone_iff_eq_none,
        tgt_none hl]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun d hd => ?_, fun d hd => ?_, fun d hd d' hd' he hmiss => ?_⟩
      · cases hs : tgtOf (kindsOf pk) (linksOf es) (locOf e.key) d.1 with
        | some t => exact Or.inl ⟨t, (tgt_some hl hn e d.1 t).mp hs⟩
        | none => exact Or.inr ((registrySpec_iff _).mp (h1 d hd hs))
      · cases hs : tgtOf (kindsOf pk) (linksOf es) (locOf e.key) d.1 with
        | some t => exact Or.inl ⟨t, (tgt_some hl hn e d.1 t).mp hs⟩
        | none => exact Or.inr ((registrySpec_iff _).mp (h2 d hd hs).1)
      · have hn' : tgtOf (kindsOf pk) (linksOf es) (locOf e.key) d'.1 = none := by
          rw [tgt_none hl, ← he]
          exact hmiss
        refine ((h2 d' hd' hn').2 d.2 ((hpm _ _).mpr ⟨?_, ?_⟩))
        · rw [← he]
          exact hd
        · rw [← he]
          exact hmiss
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun d hd hs => ?_, fun d hd hs => ⟨?_, fun s hl' => ?_⟩⟩
      · rcases h1 d hd with ⟨t, ht⟩ | hreg
        · rw [(tgt_some hl hn e d.1 t).mpr ht] at hs
          cases hs
        · exact (registrySpec_iff _).mpr hreg
      · rcases h2 d hd with ⟨t, ht⟩ | hreg
        · rw [(tgt_some hl hn e d.1 t).mpr ht] at hs
          cases hs
        · exact (registrySpec_iff _).mpr hreg
      · obtain ⟨hmem, hmiss⟩ := (hpm _ _).mp hl'
        exact h3 (d.1, s) hmem d hd rfl hmiss

end FvdepAudit.Scan.Npm.Proof

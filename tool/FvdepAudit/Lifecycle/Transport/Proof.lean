import FvdepAudit.Lifecycle.Classify.Proof
import FvdepAudit.Package.Grammar.Proof
import FvdepAudit.Workflow.Check.Spec

/-! T2's `transportPath` = the unique simple path written apart (claim `pathExact`): a parent = an
edge; a chain climbs by edges, strictly down U2's order (no version twice); the path built from the
two chains is a simple walk; every simple walk = ups along its start's chain, then downs along its
end's chain, meeting at the first version of the start's chain that the end's chain holds. -/

namespace FvdepAudit.Lifecycle.Transport.Proof

open FvdepCore.Ids
open FvdepCore.Lifecycle (Node Step Dir parentOf parentOf_some chain transportPath below below_lt
  cmp_lt_iff cmp_lt_trans cmp_lt_irrefl)
open FvdepAudit.Lifecycle.Classify.Proof (find_first)
open FvdepAudit.Lifecycle.Transport.Spec
open FvdepAudit.Workflow.Check.Spec (infraS)

/-- A parent = a forest edge. -/
theorem parent_iff (ns : List Node) (w c : EntryVersion) :
    parentOf ns w = some c ↔ EdgeS ns w c := by
  constructor
  · intro h
    obtain ⟨⟨s, hb⟩, hl, ha⟩ := parentOf_some h
    obtain ⟨x, hx, hp⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨y, hy, hyc⟩ := List.any_eq_true.mp ha
    have hlt := (cmp_lt_iff c w).mp hl
    exact ⟨⟨x, s, (find_first ns w x).mp hx, hp⟩, hlt.1, hlt.2, y, hy, by simpa using hyc⟩
  · rintro ⟨⟨x, s, hx, hp⟩, hle, hne, y, hy, hyc⟩
    have hf := (find_first ns w x).mpr hx
    have hl : c.cmp w = .lt := (cmp_lt_iff c w).mpr ⟨hle, hne⟩
    have ha : ns.any (·.version == c) = true := List.any_eq_true.mpr ⟨y, hy, by simpa using hyc⟩
    unfold parentOf
    simp only [hf, Option.bind_some, hp, hl, ha, Bool.and_self, ↓reduceIte, beq_self_eq_true]

theorem chain_some {ns : List Node} {w c : EntryVersion} (h : parentOf ns w = some c) :
    chain ns w = w :: chain ns c := by
  rw [chain.eq_def]
  split
  · rename_i c' hc
    rw [h] at hc
    cases hc
    rfl
  · rename_i hn
    rw [h] at hn
    cases hn

theorem chain_none {ns : List Node} {w : EntryVersion} (h : parentOf ns w = none) :
    chain ns w = [w] := by
  rw [chain.eq_def]
  split
  · rename_i c' hc
    rw [h] at hc
    cases hc
  · rfl

theorem chain_cons (ns : List Node) (w : EntryVersion) : ∃ t, chain ns w = w :: t := by
  cases h : parentOf ns w with
  | some c => exact ⟨_, chain_some h⟩
  | none => exact ⟨[], chain_none h⟩

theorem chain_zero (ns : List Node) (w : EntryVersion) : (chain ns w)[0]? = some w := by
  obtain ⟨t, ht⟩ := chain_cons ns w
  rw [ht]
  rfl

theorem chain_zero_eq {ns : List Node} {w z : EntryVersion} (h : (chain ns w)[0]? = some z) :
    z = w := by
  rw [chain_zero] at h
  exact (Option.some.inj h).symm

/-- Each version of a chain = its start or below it. -/
theorem chain_mem (ns : List Node) (w : EntryVersion) :
    ∀ y ∈ chain ns w, y = w ∨ y.cmp w = .lt := by
  match h : parentOf ns w with
  | some c =>
    have := below_lt (parentOf_some h).2.1 (parentOf_some h).2.2
    intro y hy
    rw [chain_some h, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact .inl rfl
    · rcases chain_mem ns c y hy with rfl | hlt
      · exact .inr (parentOf_some h).2.1
      · exact .inr (cmp_lt_trans hlt (parentOf_some h).2.1)
  | none =>
    intro y hy
    rw [chain_none h, List.mem_singleton] at hy
    exact .inl hy
termination_by below ns w

/-- A chain descends strictly in U2's order. -/
theorem chain_pairwise (ns : List Node) (w : EntryVersion) :
    (chain ns w).Pairwise fun x y => y.cmp x = .lt := by
  match h : parentOf ns w with
  | some c =>
    have := below_lt (parentOf_some h).2.1 (parentOf_some h).2.2
    rw [chain_some h, List.pairwise_cons]
    refine ⟨fun y hy => ?_, chain_pairwise ns c⟩
    rcases chain_mem ns c y hy with rfl | hlt
    · exact (parentOf_some h).2.1
    · exact cmp_lt_trans hlt (parentOf_some h).2.1
  | none =>
    rw [chain_none h]
    exact List.pairwise_singleton _ _
termination_by below ns w

theorem chain_nodup (ns : List Node) (w : EntryVersion) : (chain ns w).Nodup :=
  (chain_pairwise ns w).imp fun {x y} h e => by
    subst e
    exact cmp_lt_irrefl x h

/-- A later version of a chain lies below an earlier one. -/
theorem chain_lt {ns : List Node} {w x y : EntryVersion} {i j : Nat}
    (hi : (chain ns w)[i]? = some x) (hj : (chain ns w)[j]? = some y) (hij : i < j) :
    y.cmp x = .lt := by
  obtain ⟨hil, hx⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hjl, hy⟩ := List.getElem?_eq_some_iff.mp hj
  have := List.pairwise_iff_getElem.mp (chain_pairwise ns w) i j hil hjl hij
  rw [hx, hy] at this
  exact this

/-- One version sits at one index of a chain. -/
theorem chain_idx {ns : List Node} {w x : EntryVersion} {i j : Nat} (hi : (chain ns w)[i]? = some x)
    (hj : (chain ns w)[j]? = some x) : i = j := by
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd (chain_lt hi hj h) (cmp_lt_irrefl x)
  · exact h
  · exact absurd (chain_lt hj hi h) (cmp_lt_irrefl x)

/-- The chain from a version at index `k` = that version's chain. -/
theorem chain_drop (ns : List Node) :
    ∀ (k : Nat) (w x : EntryVersion), (chain ns w)[k]? = some x → (chain ns w).drop k = chain ns x
  | 0, w, x, h => by
    have hx := chain_zero_eq h
    subst hx
    exact List.drop_zero
  | k + 1, w, x, h => by
    cases hp : parentOf ns w with
    | some c =>
      rw [chain_some hp] at h ⊢
      exact chain_drop ns k c x h
    | none =>
      rw [chain_none hp] at h
      simp at h

/-- `takeWhile (· != x)` of a list without repeats, `x` at index `m` = its first `m`. -/
theorem takeWhile_ne {x : EntryVersion} :
    ∀ (l : List EntryVersion) (m : Nat), l.Nodup → l[m]? = some x → l.takeWhile (· != x) = l.take m
  | [], m, _, h => by simp at h
  | y :: ys, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp
  | y :: ys, m + 1, hn, h => by
    simp only [List.getElem?_cons_succ] at h
    have hy : y ≠ x := by
      intro e
      subst e
      exact (List.nodup_cons.mp hn).1 (List.mem_of_getElem? h)
    have hb : (y != x) = true := bne_iff_ne.mpr hy
    simp only [List.takeWhile_cons, hb, ↓reduceIte, List.take_succ_cons]
    rw [takeWhile_ne ys m (List.nodup_cons.mp hn).2 h]

/-- A version kept by `takeWhile p` satisfies `p`. -/
theorem mem_takeWhile {p : EntryVersion → Bool} {x : EntryVersion} :
    ∀ {l : List EntryVersion}, x ∈ l.takeWhile p → p x = true
  | [], h => by simp at h
  | y :: ys, h => by
    cases hy : p y with
    | true =>
      simp only [List.takeWhile_cons, hy, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | h
      · exact hy
      · exact mem_takeWhile h
    | false => simp [hy] at h

/-- A walk gains a final `down` step along an edge into its end. -/
theorem walk_snoc {ns : List Node} {x c : EntryVersion} {ss : List Step} {vs : List EntryVersion}
    (hw : WalkS ns x ss vs c) :
    ∀ {y}, EdgeS ns y c → WalkS ns x (ss ++ [⟨.down, y⟩]) (vs ++ [y]) y := by
  induction hw with
  | nil z =>
    intro y he
    exact .down he (.nil y)
  | up e _ ih =>
    intro y he
    exact .up e (ih he)
  | down e _ ih =>
    intro y he
    exact .down e (ih he)

/-- Down `y`'s chain from its `m`-th version `x` to `y`. -/
theorem walk_down (ns : List Node) (x : EntryVersion) :
    ∀ (m : Nat) (y : EntryVersion),
      (chain ns y)[m]? = some x →
        WalkS ns x (((chain ns y).take m).reverse.map (Step.mk .down))
          (x :: ((chain ns y).take m).reverse) y
  | 0, y, h => by
    have hx := chain_zero_eq h
    subst hx
    simp only [List.take_zero, List.reverse_nil, List.map_nil]
    exact .nil x
  | m + 1, y, h => by
    cases hp : parentOf ns y with
    | none =>
      rw [chain_none hp] at h
      simp at h
    | some c =>
      rw [chain_some hp] at h ⊢
      have ih := walk_down ns x m c h
      simp only [List.take_succ_cons, List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil]
      exact walk_snoc ih ((parent_iff ns y c).mp hp)

/-- Up `x`'s chain to its `k`-th version `z`, then down `y`'s chain from its `m`-th version
`z`. -/
theorem walk_both (ns : List Node) (y z : EntryVersion) (m : Nat) (hm : (chain ns y)[m]? = some z) :
    ∀ (k : Nat) (x : EntryVersion),
      (chain ns x)[k]? = some z →
        WalkS ns x
          (((chain ns x).take k).map (Step.mk .up) ++
            ((chain ns y).take m).reverse.map (Step.mk .down))
          ((chain ns x).take k ++ z :: ((chain ns y).take m).reverse) y
  | 0, x, h => by
    have hx := chain_zero_eq h
    subst hx
    simp only [List.take_zero, List.map_nil, List.nil_append]
    exact walk_down ns z m y hm
  | k + 1, x, h => by
    cases hp : parentOf ns x with
    | none =>
      rw [chain_none hp] at h
      simp at h
    | some c =>
      rw [chain_some hp] at h ⊢
      exact .up ((parent_iff ns x c).mp hp) (walk_both ns y z m hm k c h)

/-- Every simple walk = ups along its start's chain to a version `z`, then downs along its end's
chain from `z`. -/
theorem walk_split {ns : List Node} {x y : EntryVersion} {ss : List Step} {vs : List EntryVersion}
    (hw : WalkS ns x ss vs y) :
    vs.Nodup →
      ∃ k m z,
        (chain ns x)[k]? = some z ∧
          (chain ns y)[m]? = some z ∧
          ss =
            ((chain ns x).take k).map (Step.mk .up) ++
              ((chain ns y).take m).reverse.map (Step.mk .down) ∧
          vs = (chain ns x).take k ++ z :: ((chain ns y).take m).reverse := by
  induction hw with
  | nil x =>
    intro _
    exact ⟨0, 0, x, chain_zero ns x, chain_zero ns x, by simp, by simp⟩
  | @up w c y ss vs e _ ih =>
    intro hn
    obtain ⟨k, m, z, hk, hm, hs, hv⟩ := ih (List.nodup_cons.mp hn).2
    have hp := (parent_iff ns w c).mpr e
    refine ⟨k + 1, m, z, ?_, hm, ?_, ?_⟩
    · rw [chain_some hp]
      exact hk
    · rw [chain_some hp, hs]
      rfl
    · rw [chain_some hp, hv]
      rfl
  | @down w c y ss vs e _ ih =>
    intro hn
    have hn' := List.nodup_cons.mp hn
    obtain ⟨k, m, z, hk, hm, hs, hv⟩ := ih hn'.2
    have hp := (parent_iff ns w c).mpr e
    have hk0 : k = 0 := by
      cases k with
      | zero => rfl
      | succ k =>
        exfalso
        apply hn'.1
        rw [hv, chain_some hp]
        rw [chain_some hp] at hk
        cases k with
        | zero =>
          have hz : z = c := chain_zero_eq hk
          subst hz
          simp
        | succ k =>
          obtain ⟨t, ht⟩ := chain_cons ns c
          rw [ht]
          simp
    subst hk0
    have hz : z = w := chain_zero_eq hk
    subst hz
    have hm1 : (chain ns y)[m + 1]? = some c := by
      have hd := chain_drop ns m y z hm
      have h1 : (chain ns y)[m + 1]? = ((chain ns y).drop m)[1]? := by rw [List.getElem?_drop]
      rw [h1, hd, chain_some hp]
      exact chain_zero ns c
    have ht : (chain ns y).take (m + 1) = (chain ns y).take m ++ [z] := by
      simp [List.take_add_one, hm]
    refine ⟨0, m + 1, c, chain_zero ns c, hm1, ?_, ?_⟩
    · rw [hs, ht]
      simp
    · rw [hv, ht]
      simp

/-- `transportPath`'s answer is a simple path. -/
theorem path_sound {ns : List Node} {u v : EntryVersion} {ss : List Step}
    (h : transportPath ns u v = some ss) : PathS ns u v ss := by
  unfold transportPath at h
  split at h
  · rename_i hl
    split at h
    · rename_i l hf
      cases h
      simp only [Bool.and_eq_true] at hl
      obtain ⟨hu, hv⟩ := hl
      obtain ⟨hcl, pre, post, hsplit, hpre⟩ := List.find?_eq_some_iff_append.mp hf
      have hlv : l ∈ chain ns v := by simpa using hcl
      obtain ⟨m, hm⟩ := List.mem_iff_getElem?.mp hlv
      have hk : (chain ns u)[pre.length]? = some l := by
        rw [hsplit]
        simp
      have ta := takeWhile_ne (chain ns u) pre.length (chain_nodup ns u) hk
      have tb := takeWhile_ne (chain ns v) m (chain_nodup ns v) hm
      refine
        ⟨by simpa using hu, by simpa using hv,
          (chain ns u).takeWhile (· != l) ++ l :: ((chain ns v).takeWhile (· != l)).reverse, ?_, ?_⟩
      · rw [ta, tb]
        exact walk_both ns v l m hm pre.length u hk
      · rw [List.nodup_append]
        refine ⟨(chain_nodup ns u).sublist (List.takeWhile_sublist _), ?_, ?_⟩
        · rw [List.nodup_cons]
          refine
            ⟨fun hx => ?_,
              List.pairwise_reverse.mpr
                (((chain_nodup ns v).sublist (List.takeWhile_sublist _)).imp fun h e => h e.symm)⟩
          rw [List.mem_reverse] at hx
          simpa using mem_takeWhile hx
        · intro a ha b hb e
          subst e
          have hne : (a != l) = true := mem_takeWhile (p := fun x => x != l) ha
          rw [List.mem_cons] at hb
          rcases hb with rfl | hb
          · simp at hne
          · rw [List.mem_reverse] at hb
            have hav : a ∈ chain ns v := (List.takeWhile_sublist _).subset hb
            have hpre' : a ∈ pre := by
              rw [ta, hsplit] at ha
              simpa using ha
            have := hpre a hpre'
            simp_all
    · cases h
  · cases h

/-- Every simple path is `transportPath`'s answer. -/
theorem path_complete {ns : List Node} {u v : EntryVersion} {ss : List Step} (h : PathS ns u v ss) :
    transportPath ns u v = some ss := by
  obtain ⟨⟨x, hx, hxu⟩, ⟨y, hy, hyv⟩, vs, hw, hn⟩ := h
  obtain ⟨k, m, z, hk, hm, hs, hv⟩ := walk_split hw hn
  have hlu : ns.any (·.version == u) = true := List.any_eq_true.mpr ⟨x, hx, by simp [hxu]⟩
  have hlv : ns.any (·.version == v) = true := List.any_eq_true.mpr ⟨y, hy, by simp [hyv]⟩
  have hzb : (chain ns v).contains z = true := by simpa using List.mem_of_getElem? hm
  have hzu : z ∈ chain ns u := List.mem_of_getElem? hk
  obtain ⟨l, hf⟩ : ∃ l, (chain ns u).find? (fun x => (chain ns v).contains x) = some l := by
    cases hc : (chain ns u).find? (fun x => (chain ns v).contains x) with
    | some l => exact ⟨l, rfl⟩
    | none =>
      have := List.find?_eq_none.mp hc z hzu
      simp_all
  obtain ⟨hcl, pre, post, hsplit, hpre⟩ := List.find?_eq_some_iff_append.mp hf
  have hk0 : (chain ns u)[pre.length]? = some l := by
    rw [hsplit]
    simp
  -- the meeting index = the first index of the start's chain on the end's chain
  have hle : pre.length ≤ k := by
    refine Nat.le_of_not_lt fun hlt => ?_
    have hzpre : z ∈ pre := by
      have : (chain ns u)[k]? = pre[k]? := by rw [hsplit, List.getElem?_append_left hlt]
      rw [this] at hk
      exact List.mem_of_getElem? hk
    have := hpre z hzpre
    simp_all
  have hge : k ≤ pre.length := by
    refine Nat.le_of_not_lt fun hlt => ?_
    have hlv' : l ∈ chain ns v := by simpa using hcl
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hlv'
    have hla : l ∈ (chain ns u).take k := by
      rw [List.mem_iff_getElem?]
      exact
        ⟨pre.length, by
          rw [List.getElem?_take_of_lt hlt]; exact hk0⟩
    rcases Nat.lt_or_ge j m with hjm | hjm
    · have hlb : l ∈ ((chain ns v).take m).reverse := by
        rw [List.mem_reverse, List.mem_iff_getElem?]
        exact
          ⟨j, by
            rw [List.getElem?_take_of_lt hjm]; exact hj⟩
      rw [hv, List.nodup_append] at hn
      exact hn.2.2 l hla l (List.mem_cons_of_mem _ hlb) rfl
    · rcases Nat.lt_or_eq_of_le hjm with hjm | hjm
      · have h1 := chain_lt hm hj hjm
        have h2 := chain_lt hk0 hk hlt
        exact cmp_lt_irrefl l (cmp_lt_trans h1 h2)
      · subst hjm
        rw [hm] at hj
        have hzl : z = l := Option.some.inj hj
        subst hzl
        exact absurd (chain_idx hk0 hk) (Nat.ne_of_lt hlt)
  have hkeq : k = pre.length := Nat.le_antisymm hge hle
  subst hkeq
  rw [hk0] at hk
  have hzl : l = z := Option.some.inj hk
  subst hzl
  unfold transportPath
  simp only [hlu, hlv, Bool.and_self, ↓reduceIte, hf]
  rw [takeWhile_ne (chain ns u) pre.length (chain_nodup ns u) hk0,
    takeWhile_ne (chain ns v) m (chain_nodup ns v) hm, hs]

/-- U11 T2 `pathExact`: `transportPath` = the unique simple path of the compat forest written
apart (`PathS`: endpoints listed, edges, directions + order; none ⇔ no such path). -/
theorem path_exact (ns : List Node) (u v : EntryVersion) (ss : List Step) :
    transportPath ns u v = some ss ↔ PathS ns u v ss := ⟨path_sound, path_complete⟩

/-! ## T3–T5 -/

open FvdepCore.Lifecycle (Descriptor Transport Feed nodesOf coherent locatorOf originStop
  descriptorOf proofsLed selection proofFiles transportSource chainTerm stepTerm stepArg rooted
  registryModules byName)
open FvdepAudit.Package.Grammar.Spec (PlainNameText)

theorem nodes_eq (f : Feed) (m : ModuleId) : nodesOf f m = nodesS f m := by
  unfold nodesOf nodesS
  congr 1

theorem coherent_iff (f : Feed) (i : FvdepCore.Index.IndexFile) :
    coherent f i = true ↔ CoherentS f i := by
  unfold coherent CoherentS
  simp

theorem row_ne (y : FvdepCore.Lifecycle.Op) (m : ModuleId) (w : EntryVersion) :
    (!(y.id == m && y.version == w)) = true ↔ ¬(y.id = m ∧ y.version = w) := by
  by_cases h1 : y.id = m <;> by_cases h2 : y.version = w <;> simp [h1, h2]

theorem locator_iff (f : Feed) (m : ModuleId) (w : EntryVersion) (t : String) :
    locatorOf f m w = some t ↔ LocatorS f m w t := by
  unfold locatorOf LocatorS
  constructor
  · intro h
    obtain ⟨c, hc, hl⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨o, ho, hoc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨h1, pre, post, h2, h3⟩ := List.find?_eq_some_iff_append.mp ho
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact ⟨pre, o, post, h2, fun y hy => (row_ne y m w).mp (h3 y hy), h1.1, h1.2, c, hoc, hl⟩
  · rintro ⟨pre, o, post, h2, h3, hm, hw, c, hoc, hl⟩
    have ho : (f.operations.find? fun o => o.id == m && o.version == w) = some o := by
      rw [List.find?_eq_some_iff_append]
      exact ⟨by simp [hm, hw], pre, post, h2, fun y hy => (row_ne y m w).mpr (h3 y hy)⟩
    simp [ho, hoc, hl]

/-- U11 T3 `descriptorExact` (origin): `u` passes T3's first stop exactly when it is an operation
of the pinned snapshot. -/
theorem origin_none (i : FvdepCore.Index.IndexFile) (pin : Commit) (m : ModuleId)
    (u : EntryVersion) :
    originStop i pin m u = none ↔ ∃ o ∈ i.operations, o.id = m ∧ o.version = u := by
  unfold originStop
  by_cases h : i.operations.any fun o => o.id == m && o.version == u
  · simp only [h, ↓reduceIte, true_iff]
    obtain ⟨o, ho, hb⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    exact ⟨o, ho, hb⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
    rintro ⟨o, ho, hm, hv⟩
    exact h (List.any_eq_true.mpr ⟨o, ho, by simp [hm, hv]⟩)

/-- U11 T3 `descriptorExact` (soundness): an accepted descriptor = one the decoded feed + the
manifest entry support (`DescOkS`). -/
theorem descriptor_sound (i : FvdepCore.Index.IndexFile) (pin : Commit) (tree : String)
    (e : FvdepCore.Manifest.Entry) (u : EntryVersion) (o : FvdepCore.Project.FileObs)
    (d : Descriptor) (h : descriptorOf i pin tree e u o = .ok d) :
    ∃ b f, o = .bytes b ∧ FvdepCore.Lifecycle.decodeLifecycle b = .ok f ∧ DescOkS i e u f d := by
  cases o with
  | absent => simp [descriptorOf] at h
  | tooLarge => simp [descriptorOf] at h
  | nonregular k => simp [descriptorOf] at h
  | fault r => simp [descriptorOf] at h
  | bytes b =>
    simp only [descriptorOf] at h
    cases hf : FvdepCore.Lifecycle.decodeLifecycle b with
    | error x => simp [hf] at h
    | ok f =>
      simp only [hf] at h
      refine ⟨b, f, rfl, hf, ?_⟩
      split at h
      · simp at h
      · rename_i hc
        have hco : coherent f i = true := by simpa using hc
        split at h
        · simp at h
        · rename_i ss hp
          split at h
          · simp at h
          · rename_i hloc
            split at h
            · simp at h
            · rename_i hnames
              cases h
              have hpath := (path_exact _ _ _ _).mp hp
              rw [nodes_eq] at hpath
              refine ⟨(coherent_iff f i).mp hco, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩
              · have hm :
                  ∀ l : List Step,
                    (l.map fun s => (s, (locatorOf f e.decl.module s.version).getD "")).map (·.1) =
                      l := by
                  intro l
                  induction l with
                  | nil => rfl
                  | cons x xs ih => simp only [List.map_cons, ih]
                simp only [hm]
                exact hpath
              · intro x hx
                simp only [List.mem_map] at hx
                obtain ⟨s, hs, rfl⟩ := hx
                have hn := List.find?_eq_none.mp hloc s hs
                cases hl : locatorOf f e.decl.module s.version with
                | none => simp [hl] at hn
                | some t => exact (locator_iff _ _ _ _).mp (by simpa using hl)
              · intro n hn
                have := List.find?_eq_none.mp hnames n hn
                exact (FvdepAudit.Package.Grammar.Proof.isPlainText_iff n).mp (by simpa using this)
              · refine ⟨List.mergeSort_perm _ _, ?_⟩
                have hs :=
                  List.pairwise_mergeSort (le := fun a b : String => decide (a ≤ b))
                    (fun a b c hab hbc => by
                      simpa using Std.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc))
                    (fun a b => by simpa using Std.le_total (a := a) (b := b)) e.proofModules
                exact hs.imp fun hab => of_decide_eq_true hab

/-- U11 T3 `descriptorExact` (completeness): whenever the decoded feed + the manifest entry support
a descriptor (`DescOkS`), T3 accepts one. -/
theorem descriptor_complete (i : FvdepCore.Index.IndexFile) (pin : Commit) (tree : String)
    (e : FvdepCore.Manifest.Entry) (u : EntryVersion) (b : ByteArray) (f : Feed) (d : Descriptor)
    (hf : FvdepCore.Lifecycle.decodeLifecycle b = .ok f) (hd : DescOkS i e u f d) :
    ∃ d', descriptorOf i pin tree e u (.bytes b) = .ok d' := by
  obtain ⟨hc, hp, hl, hn, -, -, -, -⟩ := hd
  have hco : coherent f i = true := (coherent_iff f i).mpr hc
  rw [← nodes_eq] at hp
  have hpath := (path_exact _ _ _ _).mpr hp
  have hloc :
    (d.steps.map (·.1)).find? (fun s => (locatorOf f e.decl.module s.version).isNone) = none := by
    rw [List.find?_eq_none]
    intro s hs
    simp only [List.mem_map] at hs
    obtain ⟨x, hx, rfl⟩ := hs
    have := (locator_iff _ _ _ _).mpr (hl x hx)
    simp [this]
  have hnames :
    (e.decl.impl.toList ++ e.decl.proof.toList ++ e.proofModules).find?
        (fun n => !FvdepCore.Package.Grammar.isPlainText n) =
      none := by
    rw [List.find?_eq_none]
    intro n hn'
    have := (FvdepAudit.Package.Grammar.Proof.isPlainText_iff n).mpr (hn n hn')
    simp [this]
  refine
    ⟨{  id := e.decl.module
        src := u
        dst := e.decl.version
        proofModules := byName e.proofModules
        steps :=
          (d.steps.map (·.1)).map fun s => (s, (locatorOf f e.decl.module s.version).getD "") },
      ?_⟩
  simp only [descriptorOf, hf, hco, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hpath, hloc,
    hnames]

/-- U11 T3 `descriptorExact` (bytes): the descriptor's canonical bytes = U3 J4's text of its layout
+ LF. -/
theorem descriptor_bytes (d : Descriptor) :
    d.bytes = (FvdepCore.Json.print (descLayoutS d)).push 0x0A := by
  have hw : ∀ x : FvdepCore.Lifecycle.Dir, x.word = if x = .up then "up" else "down" := by
    intro x
    cases x <;> rfl
  simp only [Descriptor.bytes, Descriptor.toJson, descLayoutS, hw,
    FvdepCore.Lifecycle.transportRecipe]

theorem led_eq (m : String) : proofsLed m = decide (ProofsLedS m) := by
  unfold proofsLed ProofsLedS
  by_cases h : (m.splitOn ".").head? = some "FvdepProofs" <;> simp [h]

/-- U11 T4 `proofInputsExact` (selection): the selection = `SelOkS`'s (complete, within S1's caps,
the `FvdepProofs` sources in discovery order). -/
theorem selection_ok (pin : Commit) (roots : List String) (srcs : List FvdepCore.Oracle.Src)
    (sel : List (String × ByteArray)) :
    selection pin roots srcs = .ok sel ↔ SelOkS roots srcs sel := by
  have hf :
    (srcs.filter fun s => proofsLed s.module) = srcs.filter fun s => decide (ProofsLedS s.module) :=
    List.filter_congr fun s _ => led_eq s.module
  have hwant :
    ∀ x,
      x ∈
          roots ++
            (srcs.filter fun s => proofsLed s.module).flatMap
              (fun s => s.imports.filter proofsLed) ↔
        x ∈ roots ∨ ∃ s ∈ srcs, ProofsLedS s.module ∧ x ∈ s.imports ∧ ProofsLedS x := by
    intro x
    simp only [List.mem_append, List.mem_flatMap, List.mem_filter, led_eq, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨s, ⟨hs, hl⟩, hx, hxl⟩)
      · exact .inl h
      · exact .inr ⟨s, hs, hl, hx, hxl⟩
    · rintro (h | ⟨s, hs, hl, hx, hxl⟩)
      · exact .inl h
      · exact .inr ⟨s, ⟨hs, hl⟩, hx, hxl⟩
  have hfound : ∀ x, (srcs.map (·.module)).contains x = true ↔ ∃ s ∈ srcs, s.module = x := by
    intro x
    simp
  unfold selection SelOkS
  simp only []
  split
  · rename_i x hx
    simp only [reduceCtorEq, false_iff]
    rintro ⟨hall, -, -, -⟩
    have h0 := List.find?_some (p := fun y => !(srcs.map (·.module)).contains y) hx
    have h1 : (!(srcs.map (·.module)).contains x) = true := h0
    have h2 := List.mem_of_find?_eq_some hx
    have h3 := (hfound x).mpr (hall x ((hwant x).mp h2))
    rw [h3] at h1
    exact absurd h1 (by decide)
  · rename_i hnone
    split
    · rename_i s hs
      simp only [reduceCtorEq, false_iff]
      rintro ⟨-, hcap, -, -⟩
      have h1 := List.find?_some hs
      have h2 := List.mem_of_find?_eq_some hs
      rw [List.mem_filter] at h2
      have h4 := hcap s h2.1 (by simpa [led_eq] using h2.2)
      simp only [decide_eq_true_eq] at h1
      omega
    · rename_i hsize
      split
      · rename_i hsum
        simp only [reduceCtorEq, false_iff]
        rintro ⟨-, -, hs, -⟩
        rw [hf] at hsum
        omega
      · rename_i hsum
        simp only [Except.ok.injEq]
        constructor
        · rintro rfl
          refine ⟨fun x hx => ?_, fun s hs hl => ?_, ?_, by rw [hf]⟩
          · have := List.find?_eq_none.mp hnone x ((hwant x).mpr hx)
            exact (hfound x).mp (by simpa using this)
          · have :=
              List.find?_eq_none.mp hsize s (List.mem_filter.mpr ⟨hs, by simpa [led_eq] using hl⟩)
            simp only [decide_eq_true_eq] at this
            omega
          · rw [hf] at hsum
            omega
        · rintro ⟨-, -, -, rfl⟩
          rw [hf]

/-- U11 T3 (U11 close) `originCode`: T3's origin stop is a `schema` stop (`infraS`). -/
theorem origin_code (i : FvdepCore.Index.IndexFile) (pin : Commit) (m : ModuleId) (u : EntryVersion)
    (st : FvdepCore.Workflow.Stop) :
    originStop i pin m u = some st → ∃ msg, st = infraS .schema msg := by
  unfold originStop
  split
  · intro h
    cases h
  · intro h
    exact ⟨_, (Option.some.inj h).symm⟩

/-- U11 T3 (U11 close) `descriptorCode`: an unreadable feed = an `io` stop, every other refusal a
`schema` stop. -/
theorem descriptor_code (i : FvdepCore.Index.IndexFile) (pin : Commit) (tree : String)
    (e : FvdepCore.Manifest.Entry) (u : EntryVersion) :
    (∀ k, ∃ msg, descriptorOf i pin tree e u (.nonregular k) = .error (infraS .io msg)) ∧
      (∀ r, ∃ msg, descriptorOf i pin tree e u (.fault r) = .error (infraS .io msg)) ∧
      ∀ (o : FvdepCore.Project.FileObs) (st : FvdepCore.Workflow.Stop),
        (∀ k, o ≠ .nonregular k) →
          (∀ r, o ≠ .fault r) →
          descriptorOf i pin tree e u o = .error st → ∃ msg, st = infraS .schema msg := by
  refine ⟨fun _ => ⟨_, rfl⟩, fun _ => ⟨_, rfl⟩, fun o st hk hr => ?_⟩
  cases o with
  | absent =>
    intro h
    exact ⟨_, (Except.error.inj h).symm⟩
  | tooLarge =>
    intro h
    exact ⟨_, (Except.error.inj h).symm⟩
  | nonregular k => exact absurd rfl (hk k)
  | fault r => exact absurd rfl (hr r)
  | bytes b =>
    intro h
    simp only [descriptorOf] at h
    split at h
    · exact ⟨_, (Except.error.inj h).symm⟩
    · split at h
      · exact ⟨_, (Except.error.inj h).symm⟩
      · split at h
        · exact ⟨_, (Except.error.inj h).symm⟩
        · split at h
          · exact ⟨_, (Except.error.inj h).symm⟩
          · split at h
            · exact ⟨_, (Except.error.inj h).symm⟩
            · cases h

/-- U11 T4 (U11 close) `selectionCode`: a refused selection is a `schema` stop exactly when K2's
discovery is incomplete, else an `io` stop (S1's caps). -/
theorem selection_code (pin : Commit) (roots : List String) (srcs : List FvdepCore.Oracle.Src)
    (st : FvdepCore.Workflow.Stop) :
    selection pin roots srcs = .error st →
      ((∃ msg, st = infraS .schema msg) ∧ ¬CompleteS roots srcs) ∨
        ((∃ msg, st = infraS .io msg) ∧ CompleteS roots srcs) := by
  have hwant :
    ∀ x,
      x ∈
          roots ++
            (srcs.filter fun s => proofsLed s.module).flatMap
              (fun s => s.imports.filter proofsLed) ↔
        x ∈ roots ∨ ∃ s ∈ srcs, ProofsLedS s.module ∧ x ∈ s.imports ∧ ProofsLedS x := by
    intro x
    simp only [List.mem_append, List.mem_flatMap, List.mem_filter, led_eq, decide_eq_true_eq]
    constructor
    · rintro (h | ⟨s, ⟨hs, hl⟩, hx, hxl⟩)
      · exact .inl h
      · exact .inr ⟨s, hs, hl, hx, hxl⟩
    · rintro (h | ⟨s, hs, hl, hx, hxl⟩)
      · exact .inl h
      · exact .inr ⟨s, ⟨hs, hl⟩, hx, hxl⟩
  have hfound : ∀ x, (srcs.map (·.module)).contains x = true ↔ ∃ s ∈ srcs, s.module = x := by
    intro x
    simp
  unfold selection
  simp only []
  split
  · rename_i x hx
    intro h
    refine .inl ⟨⟨_, (Except.error.inj h).symm⟩, fun hall => ?_⟩
    have h0 := List.find?_some (p := fun y => !(srcs.map (·.module)).contains y) hx
    have h1 : (!(srcs.map (·.module)).contains x) = true := h0
    have h2 := List.mem_of_find?_eq_some hx
    have h3 := (hfound x).mpr (hall x ((hwant x).mp h2))
    rw [h3] at h1
    exact absurd h1 (by decide)
  · rename_i hnone
    have hc : CompleteS roots srcs := fun x hx => by
      have := List.find?_eq_none.mp hnone x ((hwant x).mpr hx)
      exact (hfound x).mp (by simpa using this)
    split
    · intro h
      exact .inr ⟨⟨_, (Except.error.inj h).symm⟩, hc⟩
    · split
      · intro h
        exact .inr ⟨⟨_, (Except.error.inj h).symm⟩, hc⟩
      · intro h
        cases h

/-- U11 T4 `proofInputsExact` (files): `proof_sources`' frame binds the proof files alone without a
transport (every earlier receipt's digest unchanged); with one, + the selected library proof
sources + the descriptor's canonical bytes at `.fvdep/transport`. -/
theorem proof_files (proof : List (String × ByteArray)) (t : Transport) :
    proofFiles proof none = FvdepCore.Phase.sourceFiles proof ∧
      proofFiles proof (some t) =
        FvdepCore.Phase.sourceFiles proof ++ FvdepCore.Phase.sourceFiles t.library ++
          [(".fvdep/transport", (FvdepCore.Json.print (descLayoutS t.descriptor)).push 0x0A)] := by
  refine ⟨rfl, ?_⟩
  simp only [proofFiles, descriptor_bytes]

theorem chain_eq : ∀ xs : List (Step × String), chainTerm xs = chainS xs
  | [] => rfl
  | [(⟨.up, _⟩, _)] => rfl
  | [(⟨.down, _⟩, _)] => rfl
  | (⟨.up, _⟩, _) :: y :: ys => by
    simp only [chainTerm, stepArg, rooted, chainS, rootedS]
    rw [chain_eq (y :: ys)]
  | (⟨.down, _⟩, _) :: y :: ys => by
    simp only [chainTerm, stepArg, stepTerm, rooted, chainS, rootedS]
    rw [chain_eq (y :: ys)]

/-- T5: a step's registry module as the shipped code spells it (`nameText ∘ reroot ∘ entryModule`)
= `regNameS`. -/
theorem regName_eq (m : ModuleId) (v : EntryVersion) :
    FvdepCore.Package.Grammar.nameText
        (FvdepCore.Index.Statuses.reroot (FvdepCore.Index.Rules.entryModule m v)) =
      regNameS m v := rfl

/-- T4 + T5: the shipped registry modules of a descriptor's steps = `regsS`. -/
theorem regs_eq (d : Descriptor) : registryModules d.id (d.steps.map (·.1)) = regsS d := by
  simp [registryModules, regsS, List.map_map, Function.comp_def, regName_eq]

/-- U11 T5 `transportSourceExact`: the generated module's text = T5's layout written apart. -/
theorem transport_source (d : Descriptor) (impl proof spec : String) (abi : Option String) :
    transportSource d impl proof spec abi = sourceS d impl proof spec abi := by
  have hr := regs_eq d
  cases abi <;> simp only [transportSource, sourceS, hr, chain_eq, rooted, rootedS]

end FvdepAudit.Lifecycle.Transport.Proof

import FvdepAudit.Doc.Proof.Rules
import FvdepAudit.Index.Rules.Proof.Rows
import FvdepAudit.Package.Grammar.Proof
import FvdepAudit.Package.Statement.Proof

/-! U10 P (contract `docs/contracts/U10-profiles.md` P0–P10): each shipped profile row against its
spec row — the generic first-offender, optional + repeat rows, the helpers' decisions against the
relations written apart (`Closed`, `PlainName`, `ModuleForm`, `CurrentPair`), then each rule's
rows in order (`profile_corr`, `p0_corr`, `unlisted_corr`). -/

namespace FvdepAudit.Index.Rules.Proof

open Lean FvdepCore.Ids FvdepCore.Index.Registry FvdepCore.Index.Rules FvdepAudit.Index.Rules.Spec
open FvdepCore.Package.Statement FvdepCore.Package.Algebra FvdepAudit.Package.Statement.Spec
open FvdepAudit.Package.Statement.Proof (closedAt_iff)

/-! ## Generic rows -/

theorem rowOk_findSome {α : Type} (xs : List α) (g : α → Option Violation) (s : String)
    (r : α → Row) (h : ∀ x ∈ xs, RowOk ((g x).map (s, ·)) (r x)) :
    RowOk ((xs.findSome? g).map (s, ·)) (firstRow xs r) := by
  induction xs with
  | nil => simp [RowOk, firstRow]
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have ih := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    cases hg : g x with
    | some v =>
      have hn : ¬(r x).1 := fun hp => by simpa [hg] using hx.1.mpr hp
      rw [List.findSome?_cons, hg]
      refine ⟨by simp [firstRow, hn], fun f hf => ?_⟩
      simp only [Option.map_some, Option.some.injEq] at hf
      exact ⟨[], x, xs, rfl, by simp, hn, hx.2 f (by simp [hg, hf])⟩
    | none =>
      have hp : (r x).1 := hx.1.mp (by simp [hg])
      rw [List.findSome?_cons, hg]
      refine ⟨?_, fun f hf => ?_⟩
      · rw [ih.1]
        simp [firstRow, hp]
      · obtain ⟨pre, y, post, e, hpre, hy, hr⟩ := ih.2 f hf
        refine ⟨x :: pre, y, post, by simp [e], fun z hz => ?_, hy, hr⟩
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hp
        · exact hpre z hz

theorem rowOk_ifRow {α : Type} (o : Option α) (P : α → Prop) (hP : ∀ x, o = some x ↔ P x)
    (g : α → Option Violation) (s : String) (r : α → Row)
    (h : ∀ x, P x → RowOk ((g x).map (s, ·)) (r x)) :
    RowOk ((o.bind g).map (s, ·)) (ifRow P r) := by
  cases o with
  | none =>
    refine ⟨?_, fun f hf => by simp at hf⟩
    simp only [Option.bind_none, Option.map_none, ifRow, true_iff]
    intro x hx
    exact absurd ((hP x).mpr hx) (by simp)
  | some y =>
    have hy : P y := (hP y).mp rfl
    have huniq : ∀ x, P x → x = y := fun x hx => (Option.some.inj ((hP x).mpr hx)).symm
    obtain ⟨h1, h2⟩ := h y hy
    simp only [Option.bind_some]
    refine ⟨?_, fun f hf => ⟨y, hy, h2 f hf⟩⟩
    rw [h1]
    exact ⟨fun hr x hx => huniq x hx ▸ hr, fun hall => hall y hy⟩

theorem rowOk_opt {α : Type} (o : Option α) (g : α → Option Violation) (s : String) (r : α → Row)
    (h : ∀ x, o = some x → RowOk ((g x).map (s, ·)) (r x)) :
    RowOk ((o.bind g).map (s, ·)) (optRow o r) := rowOk_ifRow o _ (fun _ => Iff.rfl) g s r h

theorem rowOk_dup {α β : Type} [DecidableEq β] (xs : List α) (k : α → β) (v : α → Violation)
    (s : String) :
    RowOk (((firstRepeatBy k xs).map v).map (s, ·)) (dupRow xs k fun x => (s, v x)) := by
  rw [Option.map_map]
  exact rowOk_repeatBy k xs _

theorem beq_beq_iff {a b : Bool} {P Q : Prop} (ha : a = true ↔ P) (hb : b = true ↔ Q) :
    (a == b) = true ↔ (P ↔ Q) := by cases a <;> cases b <;> simp_all

/-! ## Helpers against the relations written apart -/

theorem isPlainName_iff (n : Name) :
    FvdepCore.Package.Grammar.isPlainName n = true ↔ PlainName n := by
  unfold FvdepCore.Package.Grammar.isPlainName PlainName
  cases h : FvdepCore.Package.Grammar.strComps n with
  | none => simp
  | some cs =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true,
      FvdepAudit.Package.Grammar.Proof.isComp_iff, decide_eq_true_eq, Option.some.injEq,
      exists_eq_left', ne_eq, and_assoc]

theorem profileModuleOk_iff (lib : String) (e : ProfileEntry) :
    profileModuleOk lib e = true ↔ ModuleForm lib e := by
  unfold profileModuleOk ModuleForm
  constructor
  · intro h
    split at h
    · rename_i a r p rest hs
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha, hr⟩, hp⟩, hlen⟩, hup⟩, hv⟩, hbytes⟩, heco⟩, hver⟩ := h
      subst ha hr hp
      refine ⟨rest, hs, hlen, fun c hc => ?_, ?_, hbytes, fun hid => ?_, fun v hpv => ?_⟩
      · exact (FvdepAudit.Package.Grammar.Proof.isUpperComp_iff _).mp (hup c hc)
      · obtain ⟨c, hc, hcv⟩ := (Option.any_eq_true _ _).mp hv
        obtain ⟨v, hv'⟩ := (FvdepAudit.Package.Grammar.Proof.isVPart_iff _).mp hcv
        exact ⟨c, v, hc, hv'⟩
      · rcases heco with hn | hh
        · exact absurd ((FvdepAudit.Package.Grammar.Proof.isPackageId_iff _).mpr hid) (by simp [hn])
        · obtain ⟨c, hc, hce⟩ := (Option.any_eq_true _ _).mp hh
          exact ⟨c, hc, by simpa using hce⟩
      · rw [hpv] at hver
        obtain ⟨c, hc, hce⟩ := (Option.any_eq_true _ _).mp hver
        exact ⟨c, hc, by simpa using hce⟩
    · simp at h
  · rintro ⟨rest, hs, hlen, hup, ⟨c, v, hc, hcv⟩, hbytes, heco, hver⟩
    rw [hs]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', true_and]
    refine
      ⟨⟨⟨⟨⟨hlen, fun c hc => (FvdepAudit.Package.Grammar.Proof.isUpperComp_iff _).mpr (hup c hc)⟩,
              (Option.any_eq_true _ _).mpr
                ⟨c, hc, (FvdepAudit.Package.Grammar.Proof.isVPart_iff _).mpr ⟨v, hcv⟩⟩⟩,
            hbytes⟩,
          ?_⟩,
        ?_⟩
    · by_cases hid : FvdepCore.Package.Grammar.isPackageId e.id = true
      · obtain ⟨c', hc', hce⟩ := heco ((FvdepAudit.Package.Grammar.Proof.isPackageId_iff _).mp hid)
        exact .inr ((Option.any_eq_true _ _).mpr ⟨c', hc', by simp [hce]⟩)
      · exact .inl (by simpa using hid)
    · cases hp : EntryVersion.parse e.version with
      | none => rfl
      | some w =>
        obtain ⟨c', hc', hce⟩ := hver w hp
        exact (Option.any_eq_true _ _).mpr ⟨c', hc', by simp [hce]⟩

/-! ## P4: the current pair -/

theorem verLt_iff (a b : String) : verLt a b = true ↔ VerLt a b := by
  unfold verLt VerLt
  cases EntryVersion.parse a <;> cases EntryVersion.parse b <;> simp

theorem latestOf_iff (es : List ProfileEntry) (x : ProfileEntry) :
    latestOf es x = true ↔ LatestIn es x := by simp [latestOf, LatestIn, verLt_iff]

theorem currentAgainst_iff (l : Lists) (pre : Bool) (e p : ProfileEntry) :
    currentAgainst? l pre e = some p ↔ CurrentPair l pre e p := by
  unfold currentAgainst? currentPub? CurrentPair
  by_cases hc : (pre && !e.operations.isEmpty && latestOf l.previews e) = true
  · simp only [hc, ↓reduceIte]
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, latestOf_iff] at hc
    obtain ⟨⟨hpre, hops⟩, hlat⟩ := hc
    rw [List.find?_eq_some_iff_append]
    simp only [Bool.and_eq_true, beq_iff_eq, latestOf_iff, Bool.not_eq_true', Bool.and_eq_false_iff,
      beq_eq_false_iff_ne, ne_eq]
    constructor
    · rintro ⟨⟨hid, hl⟩, before, after, he, hb⟩
      refine ⟨hpre, hops, hlat, before, after, he, hid, hl, fun y hy ⟨hyid, hyl⟩ => ?_⟩
      rcases hb y hy with h | h
      · exact h hyid
      · exact (Bool.eq_false_iff.mp h) ((latestOf_iff _ _).mpr hyl)
    · rintro ⟨_, _, _, before, after, he, hid, hl, hb⟩
      refine ⟨⟨hid, hl⟩, before, after, he, fun y hy => ?_⟩
      by_cases hyid : y.id = e.id
      · exact
          .inr
            (by
              rw [Bool.eq_false_iff]
              intro hyl
              exact hb y hy ⟨hyid, (latestOf_iff _ _).mp hyl⟩)
      · exact .inl hyid
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
    rintro ⟨hpre, hops, hlat, _⟩
    apply hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, latestOf_iff]
    exact ⟨⟨hpre, hops⟩, hlat⟩

/-! ## Each rule's rows -/

theorem notTrue_iff {b : Bool} {P : Prop} (h : b = true ↔ P) : (!b) = true ↔ ¬P := by
  cases b <;> simp_all

theorem allContains_iff {A B : List String} :
    (A.all B.contains && B.all A.contains) = true ↔ ∀ n, n ∈ A ↔ n ∈ B := by
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun h n => ⟨h.1 n, h.2 n⟩, fun h => ⟨fun n hn => (h n).mp hn, fun n hn => (h n).mpr hn⟩⟩

theorem p13_corr (F : Facts) (all : List ProfileEntry) (pre : Bool) (j : Nat) (e : ProfileEntry) :
    Corr ((p13Checks F all pre j e).map (·.map (subject e.id e.version, ·)))
      (p13Rows F all pre j e) := by
  simp only [p13Checks, p13Rows, List.map_cons, List.map_nil]
  refine
    .cons (rowOk_fail _ _ (profileModuleOk_iff _ e))
      (.cons (rowOk_fail _ _ (by simp))
        (.cons ?_
          (.cons (rowOk_fail _ _ (by simp))
            (.cons (rowOk_fail _ _ (FvdepAudit.Package.Grammar.Proof.isPackageId_iff _))
              (.cons (rowOk_fail _ _ (by simp [Option.isSome_iff_ne_none]))
                (.cons (rowOk_fail _ _ (by simp)) .nil))))))
  exact rowOk_findSome _ _ _ _ fun x _ => rowOk_fail _ _ (beq_beq_iff beq_iff_eq beq_iff_eq)

theorem p4_corr (l : Lists) (pre : Bool) (e : ProfileEntry) :
    Corr ((p4Checks l pre e).map (·.map (subject e.id e.version, ·))) (p4Rows l pre e) := by
  simp only [p4Checks, p4Rows, List.map_cons, List.map_nil]
  have hP := fun p => currentAgainst_iff l pre e p
  refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
  · exact
      rowOk_ifRow _ _ hP _ _ _ fun p _ => rowOk_findSome _ _ _ _ fun o _ => rowOk_fail _ _ (by simp)
  · exact rowOk_ifRow _ _ hP _ _ _ fun p _ => rowOk_fail _ _ allContains_iff
  · exact rowOk_ifRow _ _ hP _ _ _ fun p _ => rowOk_fail _ _ (by simp [and_assoc])

theorem p5_corr (l : Lists) (pre : Bool) (e : ProfileEntry) :
    Corr ((p5Checks l pre e).map (·.map (subject e.id e.version, ·))) (p5Rows l pre e) := by
  simp only [p5Checks, p5Rows, List.map_cons, List.map_nil]
  refine
    .cons (rowOk_fail _ _ (by cases pre <;> simp))
      (.cons (rowOk_fail _ _ (by cases pre <;> simp))
        (.cons (rowOk_fail _ _ ?_)
          (.cons
            (rowOk_findSome _ _ _ _ fun o _ =>
              rowOk_fail _ _ (FvdepAudit.Package.Grammar.Proof.isOpName_iff _))
            (.cons (rowOk_dup _ _ _ _)
              (.cons
                (rowOk_findSome _ _ _ _ fun o _ =>
                  rowOk_fail _ _ (by simp [Option.isSome_iff_ne_none]))
                (.cons (rowOk_findSome _ _ _ _ fun o _ => rowOk_fail _ _ (by simp))
                  (.cons
                    (rowOk_findSome _ _ _ _ fun o _ =>
                      rowOk_findSome _ _ _ _ fun d _ =>
                        rowOk_fail _ _ (FvdepAudit.Package.Grammar.Proof.isDevName_iff _))
                    (.cons (rowOk_findSome _ _ _ _ fun o _ => rowOk_dup _ _ _ _)
                      (.cons (rowOk_fail _ _ (by simp))
                        (.cons
                          (rowOk_findSome _ _ _ _ fun u _ =>
                            rowOk_fail _ _ (FvdepAudit.Doc.Proof.isText_iff 256 u))
                          (.cons (rowOk_dup _ _ _ _)
                            (.cons (rowOk_findSome _ _ _ _ fun u _ => rowOk_fail _ _ (by simp))
                              .nil))))))))))))
  cases pre <;> (by_cases hn : e.operations.length = 0) <;> simp [hn, verLt_iff]

theorem inClosure_iff (F : Facts) (M c : Name) :
    inClosure F (closureIn F profileLibs M) c = true ↔
      ∃ d,
        libDeclIn? F profileLibs c = some d ∧
          d.kind = .defn ∧ ImportReachIn F profileLibs M d.module := by
  unfold inClosure
  cases libDeclIn? F profileLibs c with
  | none => simp
  | some d => simp [(closureIn_exact F profileLibs M d.module).1]

theorem mem_carriersIn (F : Facts) (libs roots : List Name) (fl : Flag) (c : Name) :
    c ∈ (reachIn F libs roots).filter (carriesIn F libs fl) ↔
      (ConstReachIn F libs roots c ∧ libDeclIn? F libs c ≠ none) ∧
        ∃ d, libDeclIn? F libs c = some d ∧ HasFlag F d fl := by
  simp only [List.mem_filter, reachIn_exact, carriesIn]
  constructor
  · rintro ⟨⟨hr, hl⟩, hc⟩
    split at hc
    · rename_i d hd
      exact ⟨⟨hr, hl⟩, d, hd, (hasFlag_iff F d fl).mp hc⟩
    · simp at hc
  · rintro ⟨⟨hr, hl⟩, d, hd, hf⟩
    refine ⟨⟨hr, hl⟩, ?_⟩
    rw [hd]
    exact (hasFlag_iff F d fl).mpr hf

/-- U10 P7: `roles` = `rolesS` (written apart) on a shape of one or two arguments. -/
theorem roles_eq (s : FvdepCore.Package.Statement.Shape) (o : ProfileOp)
    (hx : s.xs.length = 1 ∨ s.xs.length = 2) (ha : s.as.length = 1 ∨ s.as.length = 2) :
    roles s o = FvdepAudit.Package.Statement.Spec.rolesS s.xs s.y s.as s.b o := by
  simp only [roles, FvdepAudit.Package.Statement.Spec.rolesS, FvdepCore.Package.Statement.domainTy,
    FvdepCore.Package.Statement.inputTy, FvdepCore.Package.Statement.outputTy,
    FvdepCore.Package.Statement.samplesTy, FvdepCore.Package.Statement.guardTy,
    FvdepCore.Package.Statement.behaviourTy, FvdepCore.Package.Statement.witnessTy,
    FvdepCore.Package.Statement.arrow, FvdepCore.Package.Statement.boolTy,
    FvdepCore.Package.Statement.Shape.x, FvdepCore.Package.Statement.Shape.a,
    FvdepAudit.Package.Statement.Proof.prodOf_eq hx,
    FvdepAudit.Package.Statement.Proof.prodOf_eq ha]

theorem profileLibsS_eq : profileLibsS = profileLibs := rfl

theorem flagsS_eq : flagsS = Flag.all := rfl

theorem p6_corr (F : Facts) (l : Lists) (e : ProfileEntry) :
    Corr
      ((p6Checks F l (closureIn F profileLibs e.module) e).map (·.map (subject e.id e.version, ·)))
      (p6Rows F l e) := by
  simp only [p6Checks, p6Rows, profileLibsS_eq, flagsS_eq, List.map_append, List.map_cons,
    List.map_nil, List.map_flatMap, List.map_map]
  refine Corr.append (Corr.append ?_ ?_) ?_
  · refine
      .cons (rowOk_findSome _ _ _ _ fun c _ => rowOk_fail _ _ (isPlainName_iff _))
        (.cons (rowOk_findSome _ _ _ _ fun c _ => rowOk_fail _ _ (inClosure_iff F e.module _))
          (.cons (rowOk_findSome _ _ _ _ fun c _ => rowOk_fail _ _ ?_)
            (.cons (rowOk_findSome _ _ _ _ fun c _ => rowOk_fail _ _ ?_)
              (.cons (rowOk_findSome _ _ _ _ fun c _ => rowOk_fail _ _ ?_)
                (.cons (rowOk_dup _ _ _ _) .nil)))))
    · cases libDeclIn? F profileLibs c.2.1 <;> simp
    · cases libDeclIn? F profileLibs c.2.1 <;> simp [closedAt_iff]
    · cases c.2.2 <;> cases libDeclIn? F profileLibs c.2.1 <;> simp [alphaEq_iff, erase]
  · apply corr_flatMap
    intro o _
    apply corr_map
    intro fl _
    simp only [Function.comp_apply, Option.map_map]
    exact
      rowOk_least (fun c => (subject e.id e.version, .opFlagged o.name c fl))
        (mem_carriersIn F profileLibs (codeConsts o) fl)
  · refine .cons ?_ .nil
    exact
      rowOk_findSome _ _ _ _ fun o _ =>
        rowOk_opt _ _ _ _ fun x _ =>
          rowOk_opt _ _ _ _ fun d _ =>
            rowOk_fail _ _
              (by
                simp only [List.contains_iff_mem]; exact (closureIn_exact F profileLibs _ _).1)

theorem p7_corr (F : Facts) (l : Lists) (e : ProfileEntry) :
    Corr ((p7Checks F l e).map (·.map (subject e.id e.version, ·))) (p7Rows F l e) := by
  simp only [p7Checks, p7Rows, profileLibsS_eq, List.map_cons, List.map_nil]
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil)))
  · exact rowOk_findSome _ _ _ _ fun o _ => rowOk_opt _ _ _ _ fun p _ => rowOk_fail _ _ Iff.rfl
  · exact
      rowOk_findSome _ _ _ _ fun o _ =>
        rowOk_opt _ _ _ _ fun p _ =>
          rowOk_opt _ _ _ _ fun mt _ => rowOk_fail _ _ (by cases specArity p.2 <;> simp)
  · exact
      rowOk_findSome _ _ _ _ fun o _ =>
        rowOk_opt _ _ _ _ fun sh _ =>
          rowOk_findSome _ _ _ _ fun r _ =>
            rowOk_fail _ _ (by cases libDeclIn? F profileLibs r.1 <;> simp [alphaEq_iff])
  · exact
      rowOk_findSome _ _ _ _ fun o _ =>
        rowOk_opt _ _ _ _ fun mt _ => rowOk_fail _ _ (by simp [Option.isSome_iff_ne_none])

theorem p8_corr (F : Facts) (l : Lists) (e : ProfileEntry) :
    Corr ((p8Checks F l e).map (·.map (subject e.id e.version, ·))) (p8Rows F l e) := by
  simp only [p8Checks, p8Rows, List.map_cons, List.map_nil]
  refine .cons ?_ (.cons ?_ .nil)
  · exact
      rowOk_findSome _ _ _ _ fun o _ =>
        rowOk_opt _ _ _ _ fun b _ =>
          rowOk_fail _ _ (by cases claimValue? F o.claim <;> simp [alphaEq_iff])
  · exact
      rowOk_findSome _ _ _ _ fun o _ =>
        rowOk_opt _ _ _ _ fun b _ =>
          rowOk_findSome _ _ _ _ fun p _ =>
            rowOk_fail _ _ (by cases claimValue? F p.1.claim <;> simp [alphaEq_iff])

theorem profileHoldsOk_iff (pre : Bool) (M m : Name) :
    profileHoldsOk pre M m = true ↔ ProfileHoldsOk pre M m := by
  cases pre <;> simp [profileHoldsOk, ProfileHoldsOk, or_assoc]

theorem profileImportOk_iff (i : Name) : profileImportOk i = true ↔ ProfileImportOk i := by
  simp [profileImportOk, ProfileImportOk, or_assoc]

theorem p9_corr (F : Facts) (pre : Bool) (e : ProfileEntry) :
    Corr
      ((p9Checks F pre (closureIn F profileLibs e.module) e).map
        (·.map (subject e.id e.version, ·)))
      (p9Rows F pre e) := by
  simp only [p9Checks, p9Rows, profileLibsS_eq, List.map_cons, List.map_nil]
  refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
  · rw [Option.map_map]
    exact
      rowOk_least (fun m => (subject e.id e.version, .closureHolds m)) fun m =>
        List.mem_filter.trans
          (and_congr (closureIn_exact F profileLibs e.module m).1
            (notTrue_iff (profileHoldsOk_iff pre e.module m)))
  · rw [Option.map_map]
    refine rowOk_least (fun i => (subject e.id e.version, .closureImports i)) fun i => ?_
    simp only [List.mem_flatMap, (closureIn_exact F profileLibs e.module _).1, profileBadImports]
    constructor
    · rintro ⟨m, hm, hi⟩
      split at hi
      · rename_i x hx
        simp only [List.mem_filter] at hi
        exact ⟨m, x, hm, hx, hi.1, (notTrue_iff (profileImportOk_iff i)).mp hi.2⟩
      · simp at hi
    · rintro ⟨m, x, hm, hx, hi, hn⟩
      refine ⟨m, hm, ?_⟩
      rw [hx]
      simp only [List.mem_filter]
      exact ⟨hi, (notTrue_iff (profileImportOk_iff i)).mpr hn⟩
  · rw [Option.map_map]
    refine
      rowOk_least (fun m => (subject e.id e.version, .notRegularFile m (modulePath m))) fun m => ?_
    simp only [List.mem_filter, (closureIn_exact F profileLibs e.module m).1, regularFile]
    constructor
    · rintro ⟨hm, hr⟩
      refine ⟨hm, fun x hx => ?_⟩
      rw [hx] at hr
      simpa using hr
    · rintro ⟨hm, hr⟩
      refine ⟨hm, ?_⟩
      cases hx : modFacts? F m with
      | none => simp
      | some x => simp [hr x hx]

theorem p10_corr (e : ProfileEntry) :
    Corr ((p10Checks e).map (·.map (subject e.id e.version, ·))) (p10Rows e) := by
  have hk : FvdepCore.Package.Grammar.keyOf = FvdepAudit.Package.Grammar.Spec.optKey :=
    funext FvdepAudit.Package.Grammar.Proof.keyOf_eq
  simp only [p10Checks, p10Rows, List.map_cons, List.map_nil, hk]
  refine
    .cons (rowOk_fail _ _ (FvdepAudit.Package.Grammar.Proof.isArtifact_iff _))
      (.cons (rowOk_fail _ _ (FvdepAudit.Package.Grammar.Proof.isRuntime_iff _))
        (.cons (rowOk_fail _ _ (by simp))
          (.cons (rowOk_findSome _ _ _ _ fun o _ => rowOk_fail _ _ ?_)
            (.cons (rowOk_dup _ _ _ _)
              (.cons (rowOk_fail _ _ (FvdepAudit.Doc.Proof.ascendingStrs_iff _))
                (.cons (rowOk_fail _ _ (by simp))
                  (.cons
                    (rowOk_findSome _ _ _ _ fun t _ =>
                      rowOk_fail _ _ (FvdepAudit.Doc.Proof.isText_iff 1024 t.2))
                    .nil)))))))
  simp [optionOk, FvdepAudit.Package.Grammar.Proof.isOption_iff, FvdepCore.Doc.isControl,
    FvdepAudit.Doc.Spec.Control]

theorem profile_corr (F : Facts) (l : Lists) (pre : Bool) (j : Nat) (e : ProfileEntry) :
    Corr ((profileChecks F l pre j e).map (·.map (subject e.id e.version, ·)))
      (profileRows F l pre j e) := by
  simp only [profileChecks, profileRows, List.map_append]
  exact
    (((((((p13_corr F _ pre j e).append (p4_corr l pre e)).append (p5_corr l pre e)).append
                      (p6_corr F l e)).append
                  (p7_corr F l e)).append
              (p8_corr F l e)).append
          (p9_corr F pre e)).append
      (p10_corr e)

theorem p0_corr (F : Facts) : Corr ((p0Checks F).map (·.map (algebraSubject, ·))) (p0Rows F) := by
  simp only [p0Checks, p0Rows, List.map_cons, List.map_map]
  refine .cons ?_ (corr_map _ _ _ fun c _ => ?_)
  · cases h : F.algebraFile with
    | none => simp [RowOk]
    | some b => simp [RowOk, fail]
  · simp only [Function.comp_apply]
    exact rowOk_fail _ _ (by simp [List.any_eq_true])

theorem unlisted_corr (F : Facts) (l : Lists) : Corr (unlistedProfiles F l) (unlistedRows F l) := by
  unfold unlistedProfiles unlistedRows
  apply corr_map
  intro p _
  cases hp : profilePath p with
  | none => simp [RowOk, passRow]
  | some o =>
    cases o with
    | none => simp [RowOk, row]
    | some pre =>
      simp only
      exact rowOk_fail _ _ (by simp [or_and_right, exists_or])

end FvdepAudit.Index.Rules.Proof

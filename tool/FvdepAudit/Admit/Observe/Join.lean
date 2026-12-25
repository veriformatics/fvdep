import FvdepAudit.Admit.Observe.Spec
import FvdepAudit.Admit.Wire.Proof
import FvdepAudit.Judge.Proof.View

/-! Proofs: U7 Part B B4a's questions (`questions_asked`: every e1 constant, the ABI + compat pairs,
each certificate literal's table, the record types, the names in e1's order — J8 + J10 +
reviewer-27 A1-2) + B5's join (`observed_exact`: each e1 constant's declaration from its own
positional answer, the real rows before any synthetic companion — J11 + J11-2). -/

namespace FvdepAudit.Admit.Observe.Join

open Lean FvdepCore.Admit FvdepCore.Export FvdepCore.Judge FvdepCore.Index FvdepCore.Index.Registry
open FvdepCore.Index.Rules FvdepCore.Index.Command FvdepAudit.Judge.Statement.Spec
open FvdepAudit.Admit.Observe.Spec

/-! ## J10: every certificate literal lies in the node tables' subset -/

theorem tableGo_some {e : Expr} (h : InTable e) : ∀ acc, ∃ ns, tableGo acc e = some ns := by
  induction h with
  | app _ _ ihf iha =>
    intro acc
    obtain ⟨acc1, h1⟩ := ihf acc
    obtain ⟨acc2, h2⟩ := iha acc1
    exact ⟨acc2.push (.app (acc1.size - 1) (acc2.size - 1)), by simp [tableGo, h1, h2]⟩
  | @const c us hz =>
    intro acc
    have hall : us.all isZero = true :=
      List.all_eq_true.mpr fun u hu => by
        rw [hz u hu]
        rfl
    exact ⟨acc.push (.const c us.length), by simp [tableGo, hall]⟩
  | str =>
    intro acc
    exact ⟨_, rfl⟩

theorem inTable_zero (c : Name) : InTable (.const c [.zero]) := .const (by simp)

theorem inTable_nil (c : Name) : InTable (.const c []) := .const (by simp)

theorem inTable_nameExpr (n : Name) : InTable (nameExpr n) := by
  induction n with
  | anonymous => exact inTable_nil _
  | str p s ih => exact .app (.app (inTable_nil _) ih) .str
  | num p k _ => exact inTable_nil _

theorem inTable_tyOf (f : Form) : InTable (tyOf f) := by
  induction f with
  | str
  | name
  | enum _
  | ctor _
  | any => exact inTable_nil _
  | app f _ ihf _ => exact ihf
  | opt f ih
  | list f ih => exact .app (inTable_zero _) ih
  | entry f ih => exact ih

theorem inTable_reencode (v : Val) : ∀ f, InTable (reencode f v) ∧ InTable (reencodeList f v) := by
  have unit : InTable (.const ``Unit.unit []) := inTable_nil _
  have nil (f : Form) : InTable (.app (.const ``List.nil [.zero]) (tyOf f)) :=
    .app (inTable_zero _) (inTable_tyOf f)
  induction v with
  | str s =>
    intro f
    refine ⟨?_, by simpa [reencodeList] using nil f⟩
    cases f <;> simp only [reencode, reencodeList] <;>
      first
      | exact .str
      | exact unit
      | exact nil _
  | name n =>
    intro f
    refine ⟨?_, by simpa [reencodeList] using nil f⟩
    cases f <;> simp only [reencode, reencodeList] <;>
      first
      | exact inTable_nameExpr n
      | exact unit
      | exact nil _
  | const c =>
    intro f
    refine ⟨?_, by simpa [reencodeList] using nil f⟩
    cases f <;> simp only [reencode, reencodeList] <;>
      first
      | exact inTable_nil c
      | exact unit
      | exact nil _
  | app v₁ v₂ ih₁ ih₂ =>
    intro f
    refine ⟨?_, by simpa [reencodeList] using nil f⟩
    cases f with
    | app ff fa =>
      simp only [reencode]
      exact .app (ih₁ ff).1 (ih₂ fa).1
    | list g =>
      simp only [reencode, reencodeList]
      exact nil g
    | _ =>
      simp only [reencode]
      exact unit
  | none =>
    intro f
    refine ⟨?_, by simpa [reencodeList] using nil f⟩
    cases f with
    | opt g =>
      simp only [reencode]
      exact .app (inTable_zero _) (inTable_tyOf g)
    | list g =>
      simp only [reencode, reencodeList]
      exact nil g
    | _ =>
      simp only [reencode]
      exact unit
  | some v ih =>
    intro f
    refine ⟨?_, by simpa [reencodeList] using nil f⟩
    cases f with
    | opt g =>
      simp only [reencode]
      exact .app (.app (inTable_zero _) (inTable_tyOf g)) (ih g).1
    | list g =>
      simp only [reencode, reencodeList]
      exact nil g
    | _ =>
      simp only [reencode]
      exact unit
  | nil =>
    intro f
    refine ⟨?_, by simpa [reencodeList] using nil f⟩
    cases f with
    | list g =>
      simp only [reencode, reencodeList]
      exact nil g
    | _ =>
      simp only [reencode]
      exact unit
  | cons h tl ihh iht =>
    intro f
    have hl (g : Form) : InTable (reencodeList g (.cons h tl)) := by
      simp only [reencodeList]
      exact .app (.app (.app (inTable_zero _) (inTable_tyOf g)) (ihh g).1) (iht g).2
    refine ⟨?_, hl f⟩
    cases f with
    | list g =>
      simp only [reencode]
      exact hl g
    | _ =>
      simp only [reencode]
      exact unit
  | entry m v ih =>
    intro f
    refine ⟨?_, by simpa [reencodeList] using nil f⟩
    cases f with
    | entry g =>
      simp only [reencode]
      exact (ih g).1
    | list g =>
      simp only [reencode, reencodeList]
      exact nil g
    | _ =>
      simp only [reencode]
      exact unit
  | unread =>
    intro f
    refine ⟨?_, by simpa [reencodeList] using nil f⟩
    cases f with
    | list g =>
      simp only [reencode, reencodeList]
      exact nil g
    | _ =>
      simp only [reencode]
      exact unit

theorem inTable_foldl (f : Form) :
    ∀ (xs : List Expr) (acc : Expr),
      InTable acc →
        (∀ x ∈ xs, InTable x) →
        InTable
          (xs.foldl (fun acc x => .app (.app (.app (.const ``List.cons [.zero]) (tyOf f)) x) acc)
            acc)
  | [], _, ha, _ => ha
  | x :: xs, acc, ha, hx =>
    inTable_foldl f xs _ (.app (.app (.app (inTable_zero _) (inTable_tyOf f)) (hx x (by simp))) ha)
      fun y hy => hx y (by simp [hy])

/-- J10: a registry list's canonical literal lies in the node tables' subset. -/
theorem inTable_listLiteral (f : Form) (vs : List Val) : InTable (listLiteral f vs) := by
  unfold listLiteral
  refine inTable_foldl f _ _ (.app (inTable_zero _) (inTable_tyOf f)) fun x hx => ?_
  simp only [List.mem_reverse, List.mem_map] at hx
  obtain ⟨v, _, rfl⟩ := hx
  exact (inTable_reencode v f).1

/-! ## J8: the questions -/

theorem find?_firstWith {α : Type} (p : α → Bool) (l : List α) (x : α) :
    l.find? p = some x ↔ FirstWith (fun y => p y = true) l x := by
  induction l with
  | nil => simp [FirstWith]
  | cons y ys ih =>
    by_cases hy : p y = true
    · simp only [List.find?_cons, hy, Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨[], ys, rfl, hy, by simp⟩
      · rintro ⟨pre, post, he, _, hpre⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at he
          exact he.1
        | cons z zs =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, -⟩ := he
          exact absurd hy (hpre _ (by simp))
    · simp only [List.find?_cons, hy, ih]
      constructor
      · rintro ⟨pre, post, he, hx, hpre⟩
        refine ⟨y :: pre, post, by simp [he], hx, ?_⟩
        intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hy
        · exact hpre z hz
      · rintro ⟨pre, post, he, hx, hpre⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at he
          obtain ⟨rfl, -⟩ := he
          exact absurd hx hy
        | cons z zs =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨zs, post, rfl, hx, fun w hw => hpre w (by simp [hw])⟩

theorem listedAt_iff (l : Lists) (i v : String) (old : Registry.Entry) :
    listedAt? l i v = some old ↔
      FirstWith (fun y : Registry.Entry => y.id = i ∧ y.version = v) l.entries old := by
  unfold listedAt?
  rw [find?_firstWith]
  simp only [Bool.and_eq_true, beq_iff_eq]

theorem mem_e1Names (t : Tables) (n : Name) : n ∈ e1Names t ↔ ∃ e, Named t n e := by
  unfold e1Names
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hn⟩
    exact ⟨e, FvdepAudit.Judge.Proof.named_iff.mpr ⟨he, hn⟩⟩
  · rintro ⟨e, he⟩
    obtain ⟨h1, h2⟩ := FvdepAudit.Judge.Proof.named_iff.mp he
    exact ⟨e, h1, h2⟩

theorem certificate_tables (r : RawLists) :
    ∃ cs,
      (certificate r).mapM (fun x => (table (listLiteral x.2.1 x.2.2)).map (x.1, ·)) = some cs ∧
        cs.map (fun y => (y.1, literal y.2)) =
          (certificate r).map fun x => (x.1, some (listLiteral x.2.1 x.2.2)) := by
  generalize certificate r = xs
  induction xs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨cs, hcs, hmap⟩ := ih
    obtain ⟨as, has⟩ := tableGo_some (inTable_listLiteral x.2.1 x.2.2) #[]
    have ht : table (listLiteral x.2.1 x.2.2) = some as.toList := by simp [table, has]
    refine ⟨(x.1, as.toList) :: cs, ?_, ?_⟩
    · simp [List.mapM_cons, ht, hcs]
    · simp only [List.map_cons, hmap, FvdepAudit.Admit.Wire.Proof.literal_table _ _ ht]

/-- U7 B4a (a)–(e) `questionsAsked` (reviewer-26 J8 + J10; reviewer-27 A1-2): a request always
exists; it asks about each constant of e1 in the reader's order (the join's positions: answer `i`
belongs to constant `i`), none else, each entry's (ABI shape, spec), each compat entry's (spec, the
first listed target's spec), each certificate literal (its table denotes that literal) + the six
record types (U10 R4). -/
theorem e1Names_consts (t : Tables) : e1Names t = (constsS t).map Prod.fst := by
  unfold e1Names constsS
  rw [List.map_filterMap]
  congr 1
  funext e
  cases t.names[e.name]? <;> rfl

theorem questions_asked (t : Tables) (r : RawLists) :
    ∃ q,
      questionsOf (e1Names t) r = some q ∧
        q.names = (constsS t).map Prod.fst ∧
        (∀ n, n ∈ q.names ↔ ∃ e, Named t n e) ∧
        (∀ x, x ∈ q.abi ↔ AbiAsked (Lists.ofRaw r) x) ∧
        (∀ x, x ∈ q.compat ↔ CompatAsked (Lists.ofRaw r) x) ∧
        q.certificate.map (fun y => (y.1, literal y.2)) =
          (certificate r).map (fun x => (x.1, some (listLiteral x.2.1 x.2.2))) ∧
        q.records = recordTypesS := by
  obtain ⟨cs, hcs, hmap⟩ := certificate_tables r
  refine
    ⟨_, by
      simp only [questionsOf, hcs]; rfl, e1Names_consts t, ?_, ?_, ?_, hmap, ?_⟩
  · exact mem_e1Names t
  · intro x
    simp only [List.mem_filterMap, Option.map_eq_some_iff, AbiAsked]
    constructor
    · rintro ⟨e, he, a, ha, rfl⟩
      exact ⟨e, he, ha, rfl⟩
    · rintro ⟨e, he, ha, hs⟩
      exact ⟨e, he, x.1, ha, by rw [hs]⟩
  · intro x
    simp only [List.mem_filterMap, Option.bind_eq_some_iff, Option.map_eq_some_iff, CompatAsked]
    constructor
    · rintro ⟨e, he, c, hc, old, ho, rfl⟩
      exact ⟨e, he, c, old, hc, (listedAt_iff _ _ _ _).mp ho, rfl⟩
    · rintro ⟨e, he, c, old, hc, ho, rfl⟩
      exact ⟨e, he, c, hc, old, (listedAt_iff _ _ _ _).mpr ho, rfl⟩
  · rfl

/-! ## J11: the join -/

theorem kind_eq (e : FvdepCore.Judge.Entry) : entryKind e = kindS e := by cases e <;> rfl

theorem type_eq (e : FvdepCore.Judge.Entry) : entryType e = typeIdxS e := by cases e <;> rfl

theorem value_eq (e : FvdepCore.Judge.Entry) : entryValue? e = valueIdxS e := by cases e <;> rfl

theorem levels_eq (e : FvdepCore.Judge.Entry) : entryLevels e = levelsS e := by cases e <;> rfl

theorem joinOne_ok (t : Tables) (n : Name) (e : FvdepCore.Judge.Entry) (a : Option NameAnswer)
    (p : Registry.Decl × List Registry.Decl) :
    joinOne t n e a = .ok p ↔
      ∃ x ty lps,
        a = some x ∧
          x.kind = kindS e ∧
          t.exprs[typeIdxS e]? = some ty ∧
          (levelsS e).mapM (fun j => t.names[j]?) = some lps ∧
          p = (mainS t n e x ty lps, compS n x) := by
  cases a with
  | none => simp [joinOne]
  | some x =>
    rw [← kind_eq, ← type_eq, ← levels_eq]
    by_cases hk : entryKind e = x.kind
    · cases hty : t.exprs[entryType e]? with
      | none => simp [joinOne, hk, hty]
      | some ty =>
        cases hl : (entryLevels e).mapM fun j => t.names[j]? with
        | none => simp [joinOne, hk, hty, hl]
        | some lps =>
          have hne : (entryKind e != x.kind) = false := by simp [hk]
          simp only [joinOne, hne, Bool.false_eq_true, ↓reduceIte, hty, hl, Except.ok.injEq]
          constructor
          · rintro rfl
            exact
              ⟨x, ty, lps, rfl, hk.symm, rfl, rfl, by simp [mainS, compS, companionDecl, value_eq]⟩
          · rintro ⟨x', ty', lps', hx, -, hty', hl', rfl⟩
            simp only [Option.some.injEq] at hx hty' hl'
            subst hx hty' hl'
            simp [mainS, compS, companionDecl, value_eq]
    · have hne : (entryKind e != x.kind) = true := by simp [hk]
      constructor
      · intro h
        simp [joinOne, hne] at h
      · rintro ⟨x', ty', lps', hx, hk', -⟩
        simp only [Option.some.injEq] at hx
        subst hx
        exact absurd hk'.symm hk

theorem withCompanions_eq : withCompanions = withCompanionsS := by
  funext mains comps
  unfold withCompanions withCompanionsS
  congr 1
  congr 1
  funext c
  simp [List.all_eq_not_any_not, bne, Bool.not_not]

theorem mapM_zip_ok {α β γ : Type} (f : α × β → Except String γ) :
    ∀ (xs : List α) (ys : List β) (zs : List γ),
      xs.length = ys.length →
        (xs.zip ys).mapM f = .ok zs →
        zs.length = xs.length ∧
          ∀ (i : Nat) (x : α) (y : β),
            xs[i]? = some x → ys[i]? = some y → ∃ z, zs[i]? = some z ∧ f (x, y) = .ok z
  | [], [], zs, _, h => by
    simp only [List.zip_nil_left, List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    simp
  | x :: xs, y :: ys, zs, hl, h => by
    simp only [List.zip_cons_cons, List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i z hz
      split at h
      · cases h
      · rename_i zs' hzs
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨hlen, hall⟩ :=
          mapM_zip_ok f xs ys zs' (by simpa using hl) (by simpa [bind, Except.bind, pure] using hzs)
        refine ⟨by simp [hlen], ?_⟩
        intro i a b ha hb
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
          subst ha hb
          exact ⟨z, rfl, hz⟩
        | succ i =>
          simp only [List.getElem?_cons_succ] at ha hb ⊢
          exact hall i a b ha hb
  | [], _ :: _, _, hl, _ => by simp at hl
  | _ :: _, [], _, hl, _ => by simp at hl

/-- U7 B5 `joinExact` (reviewer-26 J11 + J11-2): on answers of the request's length, a successful
join holds, for each e1 constant at its position, the declaration its own answer makes with e1's
type, value + universe parameters (`mainS`) and the companion it names (`compS`) — every real row
before any synthetic companion, a companion an e1 row already declares dropped
(`withCompanionsS`) —, the modules + entry files as given, no axiom list, and each ABI, compat,
record + certificate answer paired with its own question by position. -/
theorem observed_exact (t : Tables) (q : Questions) (a : Answers) (mods : List ModFacts)
    (files : List String) (o : Observed) (hlen : a.names.length = (constsS t).length)
    (h : observed t q a mods files = .ok o) :
    (∃ ps : List (Registry.Decl × List Registry.Decl),
        o.facts.decls = withCompanionsS (ps.map (·.1)) (ps.flatMap (·.2)) ∧
          ps.length = (constsS t).length ∧
          ∀ i n e,
            (constsS t)[i]? = some (n, e) →
              ∃ x ty lps,
                AnsweredAt t a i n e x ty lps ∧ ps[i]? = some (mainS t n e x ty lps, compS n x)) ∧
      o.facts.modules = mods ∧
      o.facts.entryFiles = files ∧
      o.axioms = [] ∧
      o.facts.abiType = (q.abi.zip a.abi).map (fun x => (x.1, x.2.toFacts)) ∧
      o.facts.specDefeq = (q.compat.zip a.compat).filterMap (fun x => x.2.map (x.1, ·)) ∧
      o.fields = q.records.zip a.records ∧
      o.certified = (q.certificate.zip a.certificate).map fun x => (x.1.1, x.2) := by
  unfold observed at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · rename_i ps hd
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hl : (constsS t).length = a.names.length := hlen.symm
    obtain ⟨hlen', hall⟩ := mapM_zip_ok _ (constsS t) a.names ps hl hd
    refine ⟨⟨ps, by rw [withCompanions_eq], hlen', ?_⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    intro i n e hi
    have hb : ∃ y, a.names[i]? = some y := by
      have hlt : i < (constsS t).length := (List.getElem?_eq_some_iff.mp hi).1
      exact ⟨a.names[i]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨y, hy⟩ := hb
    obtain ⟨p, hp, hj⟩ := hall i (n, e) y hi hy
    obtain ⟨x, ty, lps, rfl, hk, hty, hlps, rfl⟩ := (joinOne_ok t n e y p).mp hj
    exact ⟨x, ty, lps, ⟨hi, hy, hk, hty, hlps⟩, hp⟩

/-- B4a's wire kind table = `declKindS` (written apart). -/
theorem kind_table (k : DKind) : k.toDecl = declKindS k := by cases k <;> rfl

/-- B4a's wire safety table = `safetyS` (written apart). -/
theorem safety_table (s : DSafety) : s.toDecl = safetyS s := by cases s <;> rfl

end FvdepAudit.Admit.Observe.Join

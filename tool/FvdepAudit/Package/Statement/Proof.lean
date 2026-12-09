import FvdepAudit.Package.Statement.Spec

/-! S (contract `docs/contracts/U10-profiles.md` S1) against A2 + P7 written apart: `closedAt` ↔
`Closed`, `arrows` ↔ `Arrows` (sound + unique), `shapeOf` ↔ `ArityOk`, the forms ↔ `ExactS` /
`WitnessS`; the claims `exactBuild`, `witnessBuild`, `buildTotal` (headers = the ledger
statements). -/

namespace FvdepAudit.Package.Statement.Proof

open Lean FvdepCore.Index.Registry FvdepCore.Package.Statement FvdepCore.Package.Algebra
open FvdepAudit.Package.Statement.Spec

theorem closedAt_iff : ∀ (e : Expr) (d : Nat), closedAt e d = true ↔ Closed e d
  | .bvar i, d => by simp [closedAt, Closed]
  | .fvar _, _ => by simp [closedAt, Closed]
  | .mvar _, _ => by simp [closedAt, Closed]
  | .sort _, _ => by simp [closedAt, Closed]
  | .const _ _, _ => by simp [closedAt, Closed]
  | .lit _, _ => by simp [closedAt, Closed]
  | .app f a, d => by simp [closedAt, Closed, closedAt_iff f d, closedAt_iff a d]
  | .lam _ t b _, d => by simp [closedAt, Closed, closedAt_iff t d, closedAt_iff b (d + 1)]
  | .forallE _ t b _, d => by simp [closedAt, Closed, closedAt_iff t d, closedAt_iff b (d + 1)]
  | .letE _ t v b _, d => by
    simp [closedAt, Closed, closedAt_iff t d, closedAt_iff v d, closedAt_iff b (d + 1), and_assoc]
  | .mdata _ e, d => by simp [closedAt, Closed, closedAt_iff e d]
  | .proj _ _ e, d => by simp [closedAt, Closed, closedAt_iff e d]

theorem arrows_sound : ∀ e : Expr, Arrows e (arrows e).1 (arrows e).2
  | .mdata m e => by
    simp only [arrows]
    exact .mdata (arrows_sound e)
  | .forallE n t b i => by
    by_cases h : closedAt b 0 = true
    · simp only [arrows, h, ↓reduceIte]
      exact .arrow ((closedAt_iff b 0).mp h) (arrows_sound b)
    · simp only [arrows, h, Bool.false_eq_true, ↓reduceIte]
      exact .dep fun hc => h ((closedAt_iff b 0).mpr hc)
  | .bvar _ => .stop (fun _ _ h => by cases h) fun _ _ _ _ h => by cases h
  | .fvar _ => .stop (fun _ _ h => by cases h) fun _ _ _ _ h => by cases h
  | .mvar _ => .stop (fun _ _ h => by cases h) fun _ _ _ _ h => by cases h
  | .sort _ => .stop (fun _ _ h => by cases h) fun _ _ _ _ h => by cases h
  | .const _ _ => .stop (fun _ _ h => by cases h) fun _ _ _ _ h => by cases h
  | .app _ _ => .stop (fun _ _ h => by cases h) fun _ _ _ _ h => by cases h
  | .lam _ _ _ _ => .stop (fun _ _ h => by cases h) fun _ _ _ _ h => by cases h
  | .letE _ _ _ _ _ => .stop (fun _ _ h => by cases h) fun _ _ _ _ h => by cases h
  | .lit _ => .stop (fun _ _ h => by cases h) fun _ _ _ _ h => by cases h
  | .proj _ _ _ => .stop (fun _ _ h => by cases h) fun _ _ _ _ h => by cases h

theorem arrows_unique {e : Expr} {ds : List Expr} {r : Expr} (h : Arrows e ds r) :
    arrows e = (ds, r) := by
  induction h with
  | mdata _ ih =>
    simp only [arrows]
    exact ih
  | arrow hc _ ih => simp [arrows, (closedAt_iff _ 0).mpr hc, ih]
  | dep
    hc =>
    have : closedAt _ 0 = false := Bool.eq_false_iff.mpr fun h => hc ((closedAt_iff _ 0).mp h)
    simp [arrows, this]
  | @stop e h1 h2 =>
    cases e with
    | mdata m e => exact absurd rfl (h1 m e)
    | forallE n t b i => exact absurd rfl (h2 n t b i)
    | _ => rfl

theorem arrows_iff (e : Expr) (ds : List Expr) (r : Expr) : arrows e = (ds, r) ↔ Arrows e ds r := by
  refine ⟨fun h => ?_, arrows_unique⟩
  have := arrows_sound e
  rw [h] at this
  exact this

theorem shapeOf_spec {mt st : Expr} {s : Shape} (h : shapeOf mt st = some s) :
    ArityOk mt st s.xs s.y s.as s.b := by
  unfold shapeOf at h
  split at h
  · rename_i hc
    cases h
    simp only [specArity, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hcl, hlen⟩, hxs⟩ := hc
    exact ⟨arrows_sound st, (closedAt_iff st 0).mp hcl, hlen, arrows_sound mt, hxs⟩
  · cases h

theorem shapeOf_total {mt st : Expr} {xs : List Expr} {y : Expr} {as : List Expr} {b : Expr}
    (h : ArityOk mt st xs y as b) : shapeOf mt st = some ⟨xs, y, as, b⟩ := by
  obtain ⟨ha, hc, hl, hm, hx⟩ := h
  have e1 := arrows_unique ha
  have e2 := arrows_unique hm
  unfold shapeOf specArity
  simp [e1, e2, (closedAt_iff st 0).mpr hc, hl, hx]

theorem prodOf_eq {xs : List Expr} (h : xs.length = 1 ∨ xs.length = 2) : prodOf xs = prodS xs := by
  match xs, h with
  | [_], _ => rfl
  | [_, _], _ => rfl

theorem curried_eq (xs : List Expr) (y : Expr) (f : Name) : curried xs y f = curriedS xs y f := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | _ :: _ :: _ :: _ => rfl

theorem devLit_eq (x y : Expr) : ∀ ds : List (Name × Name), devLit x y ds = devsS x y ds
  | [] => rfl
  | _ :: ds => congrArg (Expr.app _) (devLit_eq x y ds)

theorem exactOf_eq (s : Shape) (o : ProfileOp) (spec : Name)
    (hx : s.xs.length = 1 ∨ s.xs.length = 2) (ha : s.as.length = 1 ∨ s.as.length = 2) :
    exactOf s o spec = ExactS s.xs s.y s.as s.b o spec := by
  simp only [exactOf, ExactS, Shape.x, Shape.a, prodOf_eq hx, prodOf_eq ha, curried_eq, devLit_eq,
    devPairs, appS, List.foldl, exactName]

theorem witnessOf_eq (s : Shape) (o : ProfileOp) (spec : Name) (i : Nat) (d : ProfileDev)
    (hx : s.xs.length = 1 ∨ s.xs.length = 2) (ha : s.as.length = 1 ∨ s.as.length = 2) :
    witnessOf s o spec i d = WitnessS s.xs s.y s.as s.b o spec i d := by
  simp only [witnessOf, WitnessS, Shape.x, Shape.a, prodOf_eq hx, prodOf_eq ha, curried_eq,
    devLit_eq, devPairs, appS, List.foldl, witnessName, devMk, devMkS, deviationMkName]

theorem arity_lengths {mt st : Expr} {xs : List Expr} {y : Expr} {as : List Expr} {b : Expr}
    (h : ArityOk mt st xs y as b) :
    (xs.length = 1 ∨ xs.length = 2) ∧ (as.length = 1 ∨ as.length = 2) :=
  ⟨h.2.2.2.2 ▸ h.2.2.1, h.2.2.1⟩

/-! ## Claims -/

/-- S1 `exactBuild`: a built exact claim = A2's form over P7's arity clauses. -/
theorem exactBuild (o : ProfileOp) (spec : Name) (mt st e : Expr) (ws : List Expr)
    (h : build o spec mt st = some (e, ws)) :
    ∃ xs y as b, ArityOk mt st xs y as b ∧ e = ExactS xs y as b o spec := by
  simp only [build, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨s, hs, he, _⟩ := h
  have ha := shapeOf_spec hs
  obtain ⟨hx, has⟩ := arity_lengths ha
  exact ⟨s.xs, s.y, s.as, s.b, ha, he ▸ exactOf_eq s o spec hx has⟩

/-- S1 `witnessBuild`: one witness claim per deviation, deviation `i`'s = A2's form. -/
theorem witnessBuild (o : ProfileOp) (spec : Name) (mt st e : Expr) (ws : List Expr)
    (h : build o spec mt st = some (e, ws)) :
    ∃ xs y as b,
      ArityOk mt st xs y as b ∧
        ws.length = o.deviations.length ∧
        ∀ i d, o.deviations[i]? = some d → ws[i]? = some (WitnessS xs y as b o spec i d) := by
  simp only [build, Option.map_eq_some_iff, Prod.mk.injEq] at h
  obtain ⟨s, hs, _, hw⟩ := h
  have ha := shapeOf_spec hs
  obtain ⟨hx, has⟩ := arity_lengths ha
  refine
    ⟨s.xs, s.y, s.as, s.b, ha, by
      rw [← hw]; simp, fun i d hd => ?_⟩
  rw [← hw, List.getElem?_map, List.getElem?_zipIdx, hd]
  simp [witnessOf_eq s o spec i d hx has]

/-- S1 `buildTotal`: the statements are built exactly when P7's arity clauses hold. -/
theorem buildTotal (o : ProfileOp) (spec : Name) (mt st : Expr) :
    (build o spec mt st).isSome = true ↔ ∃ xs y as b, ArityOk mt st xs y as b := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
    simp only [build, Option.map_eq_some_iff] at hp
    obtain ⟨s, hs, _⟩ := hp
    exact ⟨_, _, _, _, shapeOf_spec hs⟩
  · rintro ⟨xs, y, as, b, h⟩
    simp [build, shapeOf_total h]

end FvdepAudit.Package.Statement.Proof

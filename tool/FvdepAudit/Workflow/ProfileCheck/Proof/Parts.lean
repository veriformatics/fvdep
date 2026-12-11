import FvdepAudit.Json.Proof.Print
import FvdepAudit.Protocol.Proof.Val
import FvdepAudit.Workflow.ProfileCheck.Spec

/-! The pure parts of `fvdep profile … --check` (contract `docs/contracts/U10-profiles.md` C1, C5,
C6): C1's single entry (`checkTarget` = `TargetS`), the verdict's fold (`opOut` = `OpOutS`), the
plain-name guard (`plainRefs` = `PlainRefsS`), the request check (`requests` = `RequestsS`). -/

namespace FvdepAudit.Workflow.ProfileCheck.Proof

open FvdepCore FvdepCore.Workflow
open FvdepCore.Index (ProfileRow Area)
open FvdepAudit.Workflow.ProfileCheck.Spec

theorem filter_id_area (rs : List ProfileRow) (id : String) (a : Area) :
    ((rs.filter fun x => x.id == id).filter fun x => x.area == a) =
      rs.filter fun y => decide (y.id = id ∧ y.area = a) := by
  rw [List.filter_filter]
  congr 1
  funext y
  cases h1 : (y.area == a) <;> cases h2 : (y.id == id) <;> simp_all

/-- U10 C1 (`checkTargetExact`): `checkTarget` = `TargetS`. -/
theorem checkTarget_exact (rs : List ProfileRow) (r : FvdepCore.Package.ProfileRef) :
    TargetS rs r (ProfileCheck.checkTarget rs r) := by
  unfold TargetS ProfileCheck.checkTarget FvdepCore.Workflow.Report.currentIn
  cases r.version with
  | some v => simp
  | none =>
    simp only [filter_id_area]
    cases (rs.filter fun y => decide (y.id = r.id ∧ y.area = Area.published)).getLast? with
    | none =>
      simp only
      cases (rs.filter fun y => decide (y.id = r.id ∧ y.area = Area.preview)).getLast? with
      | none => rfl
      | some q =>
        by_cases hq : q.operations = []
        · simp [hq]
        · simp [hq]
    | some p =>
      by_cases hp : p.operations = []
      · simp only [hp, List.isEmpty_nil, ↓reduceIte]
        cases (rs.filter fun y => decide (y.id = r.id ∧ y.area = Area.preview)).getLast? with
        | none => rfl
        | some q =>
          by_cases hq : q.operations = []
          · simp [hq]
          · simp [hq]
      · simp [hp]

theorem takeWhile_keep {x : Evidence.Obs} (xs : List Evidence.Obs) (hx : infraS x = none) :
    (x :: xs).takeWhile (fun y => (infraS y).isNone) =
      x :: xs.takeWhile (fun y => (infraS y).isNone) := by
  simp [hx]

/-- U10 C5 (`profileVerdict`): `opOut` = `OpOutS`. -/
theorem opOut_exact (subject op : String) :
    ∀ obs : List Evidence.Obs, OpOutS subject op obs (ProfileCheck.opOut subject op obs)
  | [] => by simp [OpOutS, ProfileCheck.opOut]
  | x :: xs => by
    obtain ⟨h1, h2, h3⟩ := opOut_exact subject op xs
    cases x with
    | infra k d => refine ⟨?_, ?_, ?_⟩ <;> simp [ProfileCheck.opOut, infraS, List.findSome?_cons]
    | compare a o i c =>
      have hx : infraS (.compare a o i c) = none := rfl
      unfold OpOutS
      rw [takeWhile_keep xs hx]
      cases c with
      | matched =>
        refine ⟨?_, ?_, ?_⟩
        · simp [ProfileCheck.opOut, List.filter_cons, supportedS, h1]
        · simp [ProfileCheck.opOut, List.findSome?_cons, mismatchLineS, h2]
        · simp [ProfileCheck.opOut, hx, h3]
      | mismatch got want =>
        refine ⟨?_, ?_, ?_⟩
        · simp [ProfileCheck.opOut, List.filter_cons, supportedS, h1]
        · simp [ProfileCheck.opOut, List.findSome?_cons, mismatchLineS, ProfileCheck.differsLine]
        · simp [ProfileCheck.opOut, hx, h3]
      | unsupported =>
        refine ⟨?_, ?_, ?_⟩
        · simp [ProfileCheck.opOut, supportedS, h1]
        · simp [ProfileCheck.opOut, List.findSome?_cons, mismatchLineS, h2]
        · simp [ProfileCheck.opOut, hx, h3]
    | implProfile _
    | phase1 _
    | phase2 _ _
    | statement _ _ _
    | graph _ _ _
    | axioms _ _
    | kernel _ _ _ =>
      unfold OpOutS
      rw [takeWhile_keep xs rfl]
      refine ⟨?_, ?_, ?_⟩
      · simp [ProfileCheck.opOut, supportedS, h1]
      · simp [ProfileCheck.opOut, List.findSome?_cons, mismatchLineS, h2]
      · simp [ProfileCheck.opOut, List.findSome?_cons, infraS, h3]

/-- C6 + P6 (`plainRefsExact`): `plainRefs` = `PlainRefsS`. -/
theorem plainRefs_exact (ops : List FvdepCore.Index.Registry.ProfileOp) :
    ProfileCheck.plainRefs ops = true ↔ PlainRefsS ops := by
  unfold ProfileCheck.plainRefs PlainRefsS
  rw [List.all_eq_true]
  apply forall_congr'
  intro o
  apply imp_congr_right
  intro _
  rw [Bool.and_eq_true, List.all_eq_true]

theorem decodesBack_iff (sig : Protocol.Sig) (xs : List Protocol.Val) :
    Workflow.Adapter.decodesBack sig xs = true ↔ ReadsBack sig xs := by
  unfold Workflow.Adapter.decodesBack ReadsBack
  split
  · rename_i ys h
    rw [h, beq_iff_eq]
    constructor
    · rintro rfl
      rfl
    · intro he
      cases he
      rfl
  · rename_i e h
    rw [h]
    simp

theorem firstOutside_none (sig : Protocol.Sig) :
    ∀ (k : Nat) (reqs : List (List Protocol.Val)),
      ProfileCheck.firstOutside sig k reqs = none ↔ ∀ xs ∈ reqs, ReadsBack sig xs
  | k, [] => by simp [ProfileCheck.firstOutside]
  | k, xs :: rest => by
    simp only [ProfileCheck.firstOutside]
    by_cases h : Workflow.Adapter.decodesBack sig xs = true
    · simp only [h, ↓reduceIte, firstOutside_none sig (k + 1) rest, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun hr => ⟨(decodesBack_iff sig xs).1 h, hr⟩, fun hr => hr.2⟩
    · simp only [h, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, List.mem_cons,
        forall_eq_or_imp, not_and]
      intro hx
      exact absurd ((decodesBack_iff sig xs).2 hx) h

theorem firstOutside_some (sig : Protocol.Sig) :
    ∀ (k : Nat) (reqs : List (List Protocol.Val)) (j : Nat),
      ProfileCheck.firstOutside sig k reqs = some j →
        k ≤ j ∧
          ∃ xs,
            reqs[j - k]? = some xs ∧
              ¬ReadsBack sig xs ∧ ∀ i < j - k, ∀ ys, reqs[i]? = some ys → ReadsBack sig ys
  | k, [], j, h => by simp [ProfileCheck.firstOutside] at h
  | k, xs :: rest, j, h => by
    simp only [ProfileCheck.firstOutside] at h
    by_cases hb : Workflow.Adapter.decodesBack sig xs = true
    · simp only [hb, ↓reduceIte] at h
      obtain ⟨hkj, ys, hys, hn, hall⟩ := firstOutside_some sig (k + 1) rest j h
      refine ⟨by omega, ys, ?_, hn, ?_⟩
      · have he : j - k = (j - (k + 1)) + 1 := by omega
        rw [he]
        simpa using hys
      · intro i hi zs hz
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hz
          subst hz
          exact (decodesBack_iff sig _).1 hb
        | succ i => exact hall i (by omega) zs (by simpa using hz)
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨Nat.le_refl _, xs, by simp, fun hr => hb ((decodesBack_iff sig xs).2 hr), ?_⟩
      intro i hi
      omega

/-- A request line's bytes = §8's object as J's canonical text over the values' claimed layouts
(`print_exact`, `val_layout`). -/
theorem requestBytes_data (sig : Protocol.Sig) (xs : List Protocol.Val) :
    (Workflow.Adapter.requestBytes sig xs).data.toList =
      FvdepAudit.Json.Spec.canonical
        (.obj [("args", .arr (xs.map FvdepAudit.Protocol.Spec.valSpec)), ("op", .str sig.op)]) := by
  have h : ∀ x ∈ xs, Protocol.encodeVal x = FvdepAudit.Protocol.Spec.valSpec x := fun x _ =>
    FvdepAudit.Protocol.Proof.val_layout x
  unfold Workflow.Adapter.requestBytes
  rw [FvdepAudit.Json.Proof.print_exact, List.map_congr_left h]

/-- `Differential.batch`'s fold from any accumulator: the accumulator's bytes, then the stream. -/
theorem batch_foldl (sig : Protocol.Sig) :
    ∀ (reqs : List (List Protocol.Val)) (acc : ByteArray),
      (reqs.foldl (fun acc xs => (acc ++ Workflow.Adapter.requestBytes sig xs).push 0x0A)
            acc).data.toList =
        acc.data.toList ++ StreamS sig reqs
  | [], acc => by simp [StreamS]
  | xs :: rest, acc => by
    rw [List.foldl_cons, batch_foldl sig rest]
    simp [StreamS, ByteArray.push, Array.toList_push, List.flatMap_cons, requestBytes_data]

/-- The batch's bytes = the stream written apart (`StreamS`). -/
theorem batch_data (sig : Protocol.Sig) (reqs : List (List Protocol.Val)) :
    (Differential.batch sig reqs).data.toList = StreamS sig reqs := by
  have h := batch_foldl sig reqs .empty
  simpa [Differential.batch] using h

theorem batch_size (sig : Protocol.Sig) (reqs : List (List Protocol.Val)) :
    (Differential.batch sig reqs).size = (StreamS sig reqs).length := by
  rw [← batch_data]
  generalize Differential.batch sig reqs = b
  rw [Array.length_toList]
  rfl

/-- C5 (`requestsBound`): `requests` = `RequestsS`. -/
theorem requests_exact (sig : Protocol.Sig) (cap : Nat) (reqs : List (List Protocol.Val)) :
    RequestsS sig cap reqs (ProfileCheck.requests sig cap reqs) := by
  unfold ProfileCheck.requests
  cases h : ProfileCheck.firstOutside sig 1 reqs with
  | some k =>
    obtain ⟨hk, xs, hxs, hn, hall⟩ := firstOutside_some sig 1 reqs k h
    exact ⟨xs, hxs, hk, hn, hall⟩
  | none =>
    have hall := (firstOutside_none sig 1 reqs).1 h
    simp only
    by_cases hc : cap < (Differential.batch sig reqs).size
    · simp only [hc, ↓reduceIte]
      exact
        ⟨hall, by
          rw [← batch_size]; exact hc⟩
    · simp only [hc, ↓reduceIte]
      exact ⟨hall, batch_data sig reqs, by omega⟩

end FvdepAudit.Workflow.ProfileCheck.Proof

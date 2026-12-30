import FvdepAudit.CLib.Proof
import FvdepAudit.Wasm.Spec

/-! The names of a WebAssembly build + its record against their spec (contract
`docs/contracts/U21-wasm.md` B1, B2, Q2, H1). -/

namespace FvdepAudit.Wasm.Proof

open Lean FvdepCore.Ids FvdepCore.Wasm FvdepAudit.Wasm.Spec

/-! ## B1 -/

theorem nameOk_iff (s : String) : nameOk s = true ↔ NameS s := by
  unfold nameOk NameS
  rw [← String.length_toList]
  cases s.toList with
  | nil => simp
  | cons c
    cs =>
    simp only [Bool.and_eq_true, List.all_eq_true, isLower, isLater, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq, List.length_cons, List.cons.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨by omega, c, cs, ⟨rfl, rfl⟩, h1, fun x hx => by simpa [or_assoc] using h2 x hx⟩
    · rintro ⟨h3, c', cs', ⟨rfl, rfl⟩, h1, h2⟩
      exact ⟨⟨h1, fun x hx => by simpa [or_assoc] using h2 x hx⟩, by omega⟩

theorem buildName_exact (asked : Option String) (ids : List ModuleId) (n : String) :
    buildName asked ids = some n ↔ BuildNameS asked ids n := by
  unfold BuildNameS buildName
  split
  next
    a =>
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, reduceCtorEq, false_and, or_false,
      nameOk_iff]
    exact ⟨fun h => ⟨h.2 ▸ h.1, h.2⟩, fun h => ⟨h.2 ▸ h.1, h.2⟩⟩
  next
    m =>
    have e : defaultName m = "fvdep_" ++ FvdepAudit.CLib.Spec.stemS m := by
      rw [defaultName, FvdepAudit.CLib.Proof.stem_exact]
    rw [e, Option.ite_none_right_eq_some, nameOk_iff]
    constructor
    · rintro ⟨h, hn⟩
      cases hn
      exact ⟨h, .inr ⟨rfl, m, rfl, rfl⟩⟩
    · rintro ⟨h, h2 | ⟨-, m', h2, rfl⟩⟩
      · simp at h2
      · cases h2
        exact ⟨h, rfl⟩
  next h =>
    refine ⟨fun hn => by simp at hn, ?_⟩
    rintro ⟨-, h2 | ⟨-, m, rfl, -⟩⟩
    · simp at h2
    · exact (h m rfl).elim

/-! ## B2 -/

theorem text_injective {a b : ModuleId} (h : toString a = toString b) : a = b :=
  FvdepAudit.CLib.Proof.stem_injective a b
    (by
      rw [FvdepAudit.CLib.Proof.stem_exact, FvdepAudit.CLib.Proof.stem_exact,
        FvdepAudit.CLib.Spec.stemS, FvdepAudit.CLib.Spec.stemS, h])

theorem sorted_perm (ids : List ModuleId) : (sorted ids).Perm ids := List.mergeSort_perm _ _

theorem sorted_pairwise (ids : List ModuleId) :
    (sorted ids).Pairwise fun a b => toString a ≤ toString b := by
  have :=
    List.pairwise_mergeSort (le := fun a b : ModuleId => decide (toString a ≤ toString b))
      (fun a b c h1 h2 => by
        simp only [decide_eq_true_eq] at *
        exact Std.le_trans h1 h2)
      (fun a b => by simpa using Std.le_total (a := toString a) (b := toString b)) ids
  simpa [sorted] using this

theorem sorted_same {ids other : List ModuleId} (h : ids.Perm other) : sorted ids = sorted other :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => text_injective (Std.le_antisymm h1 h2))
    (sorted_pairwise ids) (sorted_pairwise other)
    ((sorted_perm ids).trans (h.trans (sorted_perm other).symm))

/-! ## Q2 -/

theorem shapeOf_exact (n : Name) (s : Shape) : shapeOf n = some s ↔ (n, s) ∈ shapesS := by
  unfold shapeOf shapesS
  simp only [beq_iff_eq]
  split
  next h =>
    subst h; cases s <;> simp
  next h1 =>
    split
    next h =>
      subst h; cases s <;> simp
    next h2 =>
      split
      next h =>
        subst h; cases s <;> simp
      next h3 => simp [h1, h2, h3]

/-! ## H1 -/

theorem record_layout (r : Record) : r.toJson = recordLayout r := rfl

theorem encodeRecord_exact (r : Record) :
    (encodeRecord r).data.toList = FvdepAudit.Json.Spec.canonical (recordLayout r) ++ [10] := by
  simp only [encodeRecord, ByteArray.push, Array.toList_push]
  rw [← record_layout, ← FvdepAudit.Json.Proof.print_exact]

section

open FvdepAudit.Json.Spec
open FvdepCore.Json (Value)

/-- One module of the record. -/
def entryLayout (m : RecordModule) : Value :=
  .obj
    [("module", .str m.module), ("receipt", .str m.receipt), ("shape", .str m.shape),
      ("version", .str m.version)]

theorem entries_ints (ms : List RecordModule) : intsFitList (ms.map entryLayout) = true := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [entryLayout, intsFitList, intsFit, intsFitMembers, ih]

theorem entries_depth (ms : List RecordModule) : depthList (ms.map entryLayout) ≤ 1 := by
  induction ms with
  | nil => simp [depthList]
  | cons m ms ih =>
    simp only [List.map_cons, depthList, entryLayout, depth, depthMembers]
    omega

theorem entries_keys (ms : List RecordModule) : keysAscendList (ms.map entryLayout) = true := by
  have k : ["module", "receipt", "shape", "version"].Pairwise (· < ·) := by decide
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [entryLayout, keysAscendList, keysAscend, keysAscendMembers, ih, k]

theorem entries_strings (ms : List RecordModule)
    (h :
      ∀ m ∈ ms, ∀ s ∈ [m.module, m.receipt, m.shape, m.version], s.utf8ByteSize ≤ maxStringBytes) :
    stringsFitList (ms.map entryLayout) = true := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    have hm := h m (by simp)
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hm
    obtain ⟨h1, h2, h3, h4⟩ := hm
    simp only [List.map_cons, entryLayout, stringsFitList, stringsFit, stringsFitMembers,
      Bool.and_eq_true, decide_eq_true_eq]
    exact
      ⟨⟨⟨by decide, h1⟩, ⟨by decide, h2⟩, ⟨by decide, h3⟩, ⟨by decide, h4⟩, trivial⟩,
        ih fun x hx => h x (by simp [hx])⟩

theorem record_valid (r : Record) (h : RecordFitsS r) : Valid (recordLayout r) := by
  obtain ⟨h, hm⟩ := h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have k :
    ["built", "fvdep", "library_commit", "loader", "modules", "name", "recipe", "runtime", "schema",
          "types", "verification_profile", "wasm"].Pairwise
      (· < ·) := by
    decide
  have e :
    recordLayout r =
      .obj
        [("built", .str r.built), ("fvdep", .str r.fvdep), ("library_commit", .str r.libraryCommit),
          ("loader", .str r.loader), ("modules", .arr (r.modules.map entryLayout)),
          ("name", .str r.name), ("recipe", .str "fvdep/wasm-build/1"),
          ("runtime", .str "fvdep/wasm-runtime/1"), ("schema", .int 1), ("types", .str r.types),
          ("verification_profile", .str r.verificationProfile), ("wasm", .str r.wasm)] :=
    rfl
  rw [e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [intsFit, intsFitMembers, entries_ints, maxInt]
  · simp only [stringsFit, stringsFitMembers, Bool.and_eq_true, decide_eq_true_eq]
    refine
      ⟨⟨by decide, h1⟩, ⟨by decide, h2⟩, ⟨by decide, h3⟩, ⟨by decide, h4⟩,
        ⟨by decide, entries_strings _ hm⟩, ⟨by decide, h5⟩, ⟨by decide, by decide⟩,
        ⟨by decide, by decide⟩, ⟨by decide, trivial⟩, ⟨by decide, h6⟩, ⟨by decide, h7⟩,
        ⟨by decide, h8⟩, trivial⟩
  · have := entries_depth r.modules
    simp only [depth, depthMembers, maxDepth]
    omega
  · simp [keysAscend, keysAscendMembers, entries_keys, k]

end

theorem record_decodes (r : Record) (h : RecordFitsS r) :
    FvdepCore.Json.decode (encodeRecord r) = .ok (recordLayout r) :=
  FvdepAudit.Json.Proof.print_lf_decode _ (record_valid r h)

/-! ## The ledger's statements -/

theorem names_claim :
    (∀ s : String, nameOk s = true ↔ NameS s) ∧
      (∀ (asked : Option String) (ids : List ModuleId) (n : String),
        buildName asked ids = some n ↔ BuildNameS asked ids n) ∧
      (∀ ids : List ModuleId,
        (sorted ids).Perm ids ∧ (sorted ids).Pairwise fun a b => toString a ≤ toString b) ∧
      (∀ ids other : List ModuleId, ids.Perm other → sorted ids = sorted other) ∧
      ∀ (n : Name) (s : Shape), shapeOf n = some s ↔ (n, s) ∈ shapesS :=
  ⟨nameOk_iff, buildName_exact, fun ids => ⟨sorted_perm ids, sorted_pairwise ids⟩, fun _ _ h =>
    sorted_same h, shapeOf_exact⟩

theorem record_claim :
    (∀ r : Record,
        (encodeRecord r).data.toList = FvdepAudit.Json.Spec.canonical (recordLayout r) ++ [10]) ∧
      ∀ r : Record, RecordFitsS r → FvdepCore.Json.decode (encodeRecord r) = .ok (recordLayout r) :=
  ⟨encodeRecord_exact, record_decodes⟩

end FvdepAudit.Wasm.Proof

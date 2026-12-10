import FvdepAudit.Oracle.Command.Proof.Stage

/-! U10 C4's V1–V2 over a profile entry's partitions against the run written apart: the staging over
byte offsets (`stageAll`) = V2's outcome over `Protocol.lines` (`StagedAll`: one budget per kind
across every partition; the first line passing one names it). -/

namespace FvdepAudit.Oracle.Command.Proof

open Lean FvdepCore FvdepCore.Protocol FvdepCore.Oracle FvdepCore.Oracle.Command
open FvdepAudit.Oracle.Command.Spec

/-- The plan's staging over the partitions, line by line over a list. -/
def stageAllList (lim : Command.Limits) (sigs : List Sig) :
    List ByteArray → Batch → Except Over Batch
  | [], st => .ok st
  | l :: ls, st =>
    match decodeAmong sigs l with
    | .error r =>
      let c := st.charged + (encodeReply (.invalid r)).size
      if lim.batchBytes < c then .error .batch
      else
        stageAllList lim sigs ls
          { st with
            slots := .invalid r :: st.slots, charged := c }
    | .ok (k, xs) =>
      let w := Wire.encodeArgs xs ++ "\n"
      let n := st.stagedBytes + w.utf8ByteSize
      if lim.stagingBytes < n then .error .staging
      else
        stageAllList lim sigs ls
          { st with
            slots := .valid k :: st.slots
            staged := (k, w) :: st.staged
            stagedBytes := n }

/-- The offset walk from `i` = the list walk over the lines from `i`. -/
theorem stageAll_list (lim : Command.Limits) (sigs : List Sig) (b : ByteArray) (i : Nat)
    (st : Batch) : stageAll lim sigs b i st = stageAllList lim sigs (linesAt b i) st := by
  rw [stageAll.eq_def]
  by_cases h : i < b.size
  · simp only [h, ↓reduceDIte]
    have := Export.le_lineEnd b i (Nat.le_of_lt h)
    rw [linesAt, FvdepAudit.Export.Proof.lines_drop b i h, List.map_cons, bytes_eta, stageAllList]
    cases decodeAmong sigs (b.extract i (Export.lineEnd b i)) with
    | error r =>
      dsimp only
      split
      · rfl
      · rw [stageAll_list]
        rfl
    | ok p =>
      obtain ⟨k, xs⟩ := p
      dsimp only
      split
      · rfl
      · rw [stageAll_list]
        rfl
  · simp only [h, ↓reduceDIte]
    rw [linesAt, FvdepAudit.Export.Proof.lines_end b i h]
    rfl
termination_by b.size - i
decreasing_by all_goals omega

/-- The state after the lines `pre` within both budgets. -/
def stateAll (sigs : List Sig) (pre : List ByteArray) : Batch :=
  { slots := (pre.map (slotOf sigs)).reverse
    staged := (pre.filterMap (stagedAt sigs)).reverse
    stagedBytes := ((pre.filterMap (stagedAt sigs)).map fun x => x.2.utf8ByteSize).sum
    charged := (pre.map (chargeAt sigs)).sum }

theorem withinAll_prefix {lim : Command.Limits} {sigs : List Sig} {xs ys : List ByteArray}
    (h : WithinAll lim sigs (xs ++ ys)) : WithinAll lim sigs xs := by
  obtain ⟨h1, h2⟩ := h
  simp only [List.filterMap_append, List.map_append, List.sum_append] at h1 h2
  exact ⟨by omega, by omega⟩

theorem stateAll_invalid (sigs : List Sig) (pre : List ByteArray) (l : ByteArray) (r : String)
    (hd : decodeAmong sigs l = .error r) :
    stateAll sigs (pre ++ [l]) =
      { stateAll sigs pre with
        slots := .invalid r :: (stateAll sigs pre).slots
        charged := (stateAll sigs pre).charged + (encodeReply (.invalid r)).size } := by
  simp [stateAll, slotOf, stagedAt, chargeAt, hd]

theorem stateAll_valid (sigs : List Sig) (pre : List ByteArray) (l : ByteArray) (k : Nat)
    (xs : List Val) (hd : decodeAmong sigs l = .ok (k, xs)) :
    stateAll sigs (pre ++ [l]) =
      { stateAll sigs pre with
        slots := .valid k :: (stateAll sigs pre).slots
        staged := (k, Wire.encodeArgs xs ++ "\n") :: (stateAll sigs pre).staged
        stagedBytes :=
          (stateAll sigs pre).stagedBytes + (Wire.encodeArgs xs ++ "\n").utf8ByteSize } := by
  simp [stateAll, slotOf, stagedAt, chargeAt, hd]

theorem withinAll_invalid (lim : Command.Limits) (sigs : List Sig) (pre : List ByteArray)
    (l : ByteArray) (r : String) (hd : decodeAmong sigs l = .error r)
    (hw : WithinAll lim sigs pre) :
    WithinAll lim sigs (pre ++ [l]) ↔
      (stateAll sigs pre).charged + (encodeReply (.invalid r)).size ≤ lim.batchBytes := by
  obtain ⟨h1, h2⟩ := hw
  have hs : stagedAt sigs l = none := by simp [stagedAt, hd]
  have hc : chargeAt sigs l = (encodeReply (.invalid r)).size := by simp [chargeAt, hd]
  simp only [WithinAll, stateAll, List.filterMap_append, List.map_append, List.sum_append,
    List.filterMap_cons, List.filterMap_nil, hs, hc, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  omega

theorem withinAll_valid (lim : Command.Limits) (sigs : List Sig) (pre : List ByteArray)
    (l : ByteArray) (k : Nat) (xs : List Val) (hd : decodeAmong sigs l = .ok (k, xs))
    (hw : WithinAll lim sigs pre) :
    WithinAll lim sigs (pre ++ [l]) ↔
      (stateAll sigs pre).stagedBytes + (Wire.encodeArgs xs ++ "\n").utf8ByteSize ≤
        lim.stagingBytes := by
  obtain ⟨h1, h2⟩ := hw
  have hs : stagedAt sigs l = some (k, Wire.encodeArgs xs ++ "\n") := by simp [stagedAt, hd]
  have hc : chargeAt sigs l = 0 := by simp [chargeAt, hd]
  simp only [WithinAll, stateAll, List.filterMap_append, List.map_append, List.sum_append,
    List.filterMap_cons, List.filterMap_nil, hs, hc, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  omega

/-- The list walk from the state after `pre` (within both budgets) ends `ok` exactly when every
line stays within both budgets, with the state after all of them. -/
theorem stageAllList_ok (lim : Command.Limits) (sigs : List Sig) (ls : List ByteArray) :
    ∀ (pre : List ByteArray) (st : Batch),
      WithinAll lim sigs pre →
        (stageAllList lim sigs ls (stateAll sigs pre) = .ok st ↔
          WithinAll lim sigs (pre ++ ls) ∧ st = stateAll sigs (pre ++ ls)) := by
  induction ls with
  | nil =>
    intro pre st hw
    simp only [stageAllList, Except.ok.injEq, List.append_nil]
    constructor
    · rintro rfl
      exact ⟨hw, rfl⟩
    · rintro ⟨_, rfl⟩
      rfl
  | cons l rest ih =>
    intro pre st hw
    simp only [stageAllList]
    cases hd : decodeAmong sigs l with
    | error r =>
      dsimp only
      by_cases hc : lim.batchBytes < (stateAll sigs pre).charged + (encodeReply (.invalid r)).size
      · rw [ite_eq_left hc]
        simp only [reduceCtorEq, false_iff, not_and]
        intro hall
        have hpre : WithinAll lim sigs (pre ++ [l]) :=
          withinAll_prefix (ys := rest) (by simpa using hall)
        have := (withinAll_invalid lim sigs pre l r hd hw).mp hpre
        omega
      · rw [ite_eq_right hc]
        have hw' : WithinAll lim sigs (pre ++ [l]) :=
          (withinAll_invalid lim sigs pre l r hd hw).mpr (by omega)
        rw [← stateAll_invalid sigs pre l r hd, ih (pre ++ [l]) st hw']
        simp
    | ok p =>
      obtain ⟨k, xs⟩ := p
      dsimp only
      by_cases hc :
        lim.stagingBytes <
          (stateAll sigs pre).stagedBytes + (Wire.encodeArgs xs ++ "\n").utf8ByteSize
      · rw [ite_eq_left hc]
        simp only [reduceCtorEq, false_iff, not_and]
        intro hall
        have hpre : WithinAll lim sigs (pre ++ [l]) :=
          withinAll_prefix (ys := rest) (by simpa using hall)
        have := (withinAll_valid lim sigs pre l k xs hd hw).mp hpre
        omega
      · rw [ite_eq_right hc]
        have hw' : WithinAll lim sigs (pre ++ [l]) :=
          (withinAll_valid lim sigs pre l k xs hd hw).mpr (by omega)
        rw [← stateAll_valid sigs pre l k xs hd, ih (pre ++ [l]) st hw']
        simp

/-- A line's budget class over the partitions (V2). -/
def classAll (sigs : List Sig) (l : ByteArray) : Over :=
  if (stagedAt sigs l).isSome then .staging else .batch

/-- The list walk from the state after `pre` ends refused exactly at the first line whose addition
passes a budget, naming that line's budget. -/
theorem stageAllList_error (lim : Command.Limits) (sigs : List Sig) (ls : List ByteArray) :
    ∀ (pre : List ByteArray) (o : Over),
      WithinAll lim sigs pre →
        (stageAllList lim sigs ls (stateAll sigs pre) = .error o ↔
          ∃ mid l post,
            ls = mid ++ l :: post ∧
              WithinAll lim sigs (pre ++ mid) ∧
              ¬WithinAll lim sigs (pre ++ mid ++ [l]) ∧ o = classAll sigs l) := by
  induction ls with
  | nil =>
    intro pre o hw
    simp only [stageAllList, reduceCtorEq, false_iff, not_exists, not_and]
    intro mid l post h
    simp at h
  | cons l rest ih =>
    intro pre o hw
    simp only [stageAllList]
    cases hd : decodeAmong sigs l with
    | error r =>
      dsimp only
      have hcl : classAll sigs l = .batch := by simp [classAll, stagedAt, hd]
      by_cases hc : lim.batchBytes < (stateAll sigs pre).charged + (encodeReply (.invalid r)).size
      · rw [ite_eq_left hc]
        have hn : ¬WithinAll lim sigs (pre ++ [l]) := fun h =>
          absurd ((withinAll_invalid lim sigs pre l r hd hw).mp h) (by omega)
        simp only [Except.error.injEq]
        constructor
        · rintro rfl
          exact ⟨[], l, rest, rfl, by simpa using hw, by simpa using hn, hcl.symm⟩
        · rintro ⟨mid, l', post, hs, hwm, hnw, rfl⟩
          cases mid with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            exact hcl.symm
          | cons x mid =>
            simp only [List.cons_append, List.cons.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            exact absurd (withinAll_prefix (ys := mid) (by simpa using hwm)) hn
      · rw [ite_eq_right hc]
        have hw' : WithinAll lim sigs (pre ++ [l]) :=
          (withinAll_invalid lim sigs pre l r hd hw).mpr (by omega)
        rw [← stateAll_invalid sigs pre l r hd, ih (pre ++ [l]) o hw']
        constructor
        · rintro ⟨mid, l', post, rfl, hwm, hnw, ho⟩
          exact ⟨l :: mid, l', post, rfl, by simpa using hwm, by simpa using hnw, ho⟩
        · rintro ⟨mid, l', post, hs, hwm, hnw, ho⟩
          cases mid with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            exact absurd (by simpa using hw') hnw
          | cons x mid =>
            simp only [List.cons_append, List.cons.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            exact ⟨mid, l', post, rfl, by simpa using hwm, by simpa using hnw, ho⟩
    | ok p =>
      obtain ⟨k, xs⟩ := p
      dsimp only
      have hcl : classAll sigs l = .staging := by simp [classAll, stagedAt, hd]
      by_cases hc :
        lim.stagingBytes <
          (stateAll sigs pre).stagedBytes + (Wire.encodeArgs xs ++ "\n").utf8ByteSize
      · rw [ite_eq_left hc]
        have hn : ¬WithinAll lim sigs (pre ++ [l]) := fun h =>
          absurd ((withinAll_valid lim sigs pre l k xs hd hw).mp h) (by omega)
        simp only [Except.error.injEq]
        constructor
        · rintro rfl
          exact ⟨[], l, rest, rfl, by simpa using hw, by simpa using hn, hcl.symm⟩
        · rintro ⟨mid, l', post, hs, hwm, hnw, rfl⟩
          cases mid with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            exact hcl.symm
          | cons x mid =>
            simp only [List.cons_append, List.cons.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            exact absurd (withinAll_prefix (ys := mid) (by simpa using hwm)) hn
      · rw [ite_eq_right hc]
        have hw' : WithinAll lim sigs (pre ++ [l]) :=
          (withinAll_valid lim sigs pre l k xs hd hw).mpr (by omega)
        rw [← stateAll_valid sigs pre l k xs hd, ih (pre ++ [l]) o hw']
        constructor
        · rintro ⟨mid, l', post, rfl, hwm, hnw, ho⟩
          exact ⟨l :: mid, l', post, rfl, by simpa using hwm, by simpa using hnw, ho⟩
        · rintro ⟨mid, l', post, hs, hwm, hnw, ho⟩
          cases mid with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            exact absurd (by simpa using hw') hnw
          | cons x mid =>
            simp only [List.cons_append, List.cons.injEq] at hs
            obtain ⟨rfl, rfl⟩ := hs
            exact ⟨mid, l', post, rfl, by simpa using hwm, by simpa using hnw, ho⟩

theorem stateAll_nil (sigs : List Sig) : stateAll sigs [] = {} := rfl

theorem withinAll_nil (lim : Command.Limits) (sigs : List Sig) : WithinAll lim sigs [] := by
  simp [WithinAll]

/-- Two first-failing decompositions of one list name the same line. -/
theorem firstAll_unique {lim : Command.Limits} {sigs : List Sig}
    {pre1 pre2 post1 post2 : List ByteArray} {l1 l2 : ByteArray}
    (hs : pre1 ++ l1 :: post1 = pre2 ++ l2 :: post2) (hw1 : WithinAll lim sigs pre1)
    (hn1 : ¬WithinAll lim sigs (pre1 ++ [l1])) (hw2 : WithinAll lim sigs pre2)
    (hn2 : ¬WithinAll lim sigs (pre2 ++ [l2])) : l1 = l2 := by
  rcases List.append_eq_append_iff.mp hs with ⟨a, rfl, ha⟩ | ⟨c, rfl, hc⟩
  · cases a with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at ha
      exact ha.1
    | cons x a =>
      simp only [List.cons_append, List.cons.injEq] at ha
      obtain ⟨rfl, _⟩ := ha
      exact absurd (withinAll_prefix (ys := a) (by simpa using hw2)) hn1
  · cases c with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hc
      exact hc.1.symm
    | cons x c =>
      simp only [List.cons_append, List.cons.injEq] at hc
      obtain ⟨rfl, _⟩ := hc
      exact absurd (withinAll_prefix (ys := c) (by simpa using hw1)) hn2

/-- V2's outcome over the partitions is unique. -/
theorem stagedAll_unique {lim : Command.Limits} {sigs : List Sig} {ls : List ByteArray}
    {r1 r2 : Except Over (List Slot × List (Nat × String) × Nat)} (h1 : StagedAll lim sigs ls r1)
    (h2 : StagedAll lim sigs ls r2) : r1 = r2 := by
  rcases h1 with ⟨hw, rfl⟩ | ⟨pre1, l1, post1, rfl, hw1, hn1, rfl⟩ <;>
    rcases h2 with ⟨hw', rfl⟩ | ⟨pre2, l2, post2, hs, hw2, hn2, rfl⟩
  · rfl
  · subst hs
    exact absurd (withinAll_prefix (ys := post2) (by simpa using hw)) hn2
  · exact absurd (withinAll_prefix (ys := post1) (by simpa using hw')) hn1
  · rw [firstAll_unique hs hw1 hn1 hw2 hn2]

/-- The plan's staging over the partitions (from offset 0, the empty state) meets V2's outcome over
the lines. -/
theorem stagedAll_plan (lim : Command.Limits) (sigs : List Sig) (b : ByteArray) :
    StagedAll lim sigs (Protocol.lines b)
      ((stageAll lim sigs b 0 {}).map fun st =>
        (st.slots.reverse, st.staged.reverse, st.charged)) := by
  rw [stageAll_list, linesAt_zero, ← stateAll_nil sigs]
  cases hs : stageAllList lim sigs (Protocol.lines b) (stateAll sigs []) with
  | ok st =>
    obtain ⟨hw, rfl⟩ := (stageAllList_ok lim sigs _ [] st (withinAll_nil lim sigs)).mp hs
    refine .inl ⟨by simpa using hw, ?_⟩
    simp [Except.map, stateAll]
  | error
    o =>
    obtain ⟨mid, l, post, hl, hwm, hnw, rfl⟩ :=
      (stageAllList_error lim sigs _ [] o (withinAll_nil lim sigs)).mp hs
    exact .inr ⟨mid, l, post, hl, by simpa using hwm, by simpa using hnw, rfl⟩

/-- A statement about V2's outcome over the partitions = that statement about the plan's staging. -/
theorem stagedAll_iff (lim : Command.Limits) (sigs : List Sig) (b : ByteArray)
    (P : Except Over (List Slot × List (Nat × String) × Nat) → Prop) :
    (∃ r, StagedAll lim sigs (Protocol.lines b) r ∧ P r) ↔
      P
        ((stageAll lim sigs b 0 {}).map fun st =>
          (st.slots.reverse, st.staged.reverse, st.charged)) := by
  constructor
  · rintro ⟨r, hr, hp⟩
    rw [stagedAll_unique hr (stagedAll_plan lim sigs b)] at hp
    exact hp
  · intro hp
    exact ⟨_, stagedAll_plan lim sigs b, hp⟩

end FvdepAudit.Oracle.Command.Proof

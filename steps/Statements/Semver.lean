import FvdepProofs.Semver.Compare.V1_1_0
import FvdepProofs.Semver.Parse.V1_1_0
import Statements.Change

/-! The SemVer statements need every part. -/

namespace Statements.Semver

open Fvdep.Semver.Version.V1_0_0

/-! ## `Precedes` -/

section

open Fvdep.Semver.Compare.V1_1_0
open FvdepProofs.Semver.Compare.V1_1_0 (compare_lt)

def release (major minor patch : Nat) : Version := ⟨major, minor, patch, [], []⟩

def early (major minor patch : Nat) (word : Char) : Version :=
  ⟨major, minor, patch, [.alnum [word]], []⟩

theorem before {a b : Version} (h : compare a b = .lt) : Precedes a b := (compare_lt a b).mp h

theorem not_before {a b : Version} (h : compare a b ≠ .lt) : ¬Precedes a b := fun p =>
  h ((compare_lt a b).mpr p)

theorem number_cut : changed% cut 1 Precedes (release 1 0 0) (release 2 0 0) :=
  ⟨by simp [release], before (by decide)⟩

theorem number_free : changed% free 1 Precedes (release 1 0 0) (release 1 0 0) :=
  ⟨.inl trivial, not_before (by decide)⟩

theorem same_number : changed% weaker 2 Precedes (early 1 1 0 'a') (release 1 0 0) :=
  ⟨.inr ⟨rfl, by simp [early], .inl rfl⟩, not_before (by decide)⟩

theorem pre_release : changed% weaker 3 Precedes (release 1 0 0) (early 1 0 0 'a') :=
  ⟨.inr ⟨rfl, trivial, .inr .nil⟩, not_before (by decide)⟩

theorem release_cut : changed% cut 4 Precedes (early 1 0 0 'a') (release 1 0 0) :=
  ⟨by simp [early, release], before (by decide)⟩

theorem release_free : changed% free 4 Precedes (early 1 0 0 'b') (early 1 0 0 'a') :=
  ⟨.inr ⟨rfl, by simp [early], .inl trivial⟩, not_before (by decide)⟩

theorem identifiers_cut : changed% cut 5 Precedes (early 1 0 0 'a') (early 1 0 0 'b') :=
  ⟨by simp [early], before (by decide)⟩

theorem identifiers_free : changed% free 5 Precedes (early 1 0 0 'b') (early 1 0 0 'a') :=
  ⟨.inr ⟨rfl, by simp [early], .inr trivial⟩, not_before (by decide)⟩

/-! ## `Correct`: a program that never answers `lt`, and one that never answers `gt` -/

def neverLt (a b : Version) : Ordering := if compare b a = .lt then .gt else .eq

def neverGt (a b : Version) : Ordering := if compare a b = .lt then .lt else .eq

theorem answer_lt : changed% weaker 1 Correct neverLt := by
  refine ⟨fun a b => ⟨trivial, ?_⟩, fun all => ?_⟩
  · rw [← compare_lt, neverLt]
    split <;> simp [*]
  · have := (all (release 1 0 0) (release 2 0 0)).1.mpr (before (by decide))
    revert this
    decide

theorem answer_gt : changed% weaker 2 Correct neverGt := by
  refine ⟨fun a b => ⟨?_, trivial⟩, fun all => ?_⟩
  · rw [← compare_lt, neverGt]
    split <;> simp [*]
  · have := (all (release 2 0 0) (release 1 0 0)).2.mpr (before (by decide))
    revert this
    decide

end

/-! ## `IsVersion` -/

open Fvdep.Semver.Parse.V1_1_0 (IsVersion)

theorem text : changed% weaker 1 IsVersion "1.2.4".toList ⟨1, 2, 3, [], []⟩ := by decide

theorem pre_identifiers :
    changed% weaker 2 IsVersion "1.0.0-01".toList ⟨1, 0, 0, [.alnum ['0', '1']], []⟩ := by decide

theorem build_identifiers :
    changed% weaker 3 IsVersion "1.0.0+a_b".toList ⟨1, 0, 0, [], [['a', '_', 'b']]⟩ := by decide

end Statements.Semver

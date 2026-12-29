import FvdepProofs.Semver.Parse.V1_1_0
import Steps.Semver.Parse.Rules

/-! The 1.0.0 contract is itself a program that reads each part by its own rule. The library proves
that it equals the program of 1.1.0. So each rule here is compared with the one there. -/

namespace StepsProof.Semver.Parse.Rules

open Fvdep.Semver.Version.V1_0_0 (Version)
open FvdepProofs.Semver.Parse.V1_0_0 (splitFirst_none splitFirst_some)
open FvdepProofs.Semver.Parse.V1_1_0 (char_eq cut_at cut_without)
open Steps.Semver.Parse.Rules (cut ident isWord number)

theorem number_eq (digits : List Char) :
    number digits = Fvdep.Semver.Parse.V1_0_0.numeric digits := by
  unfold number Fvdep.Semver.Parse.V1_0_0.numeric
  split
  · rfl
  · rfl
  · rename_i rest h
    cases rest with
    | nil => exact absurd rfl h
    | cons c rest => simp
  · rename_i none zero zeros
    cases digits with
    | nil => exact absurd rfl none
    | cons c rest =>
      have first : c ≠ '0' := fun e => zeros rest (e ▸ rfl)
      by_cases all : (c :: rest).all Char.isDigit = true <;>
        simp [all, first, Nat.ofDigitChars_eq_foldl]

theorem isWord_eq (word : List Char) :
    isWord word = !(word.isEmpty || !word.all Fvdep.Semver.Parse.V1_0_0.identChar) := by
  simp only [isWord, char_eq]
  cases word <;> simp

theorem ident_eq (word : List Char) : ident word = Fvdep.Semver.Parse.V1_0_0.preIdent word := by
  rw [ident, Fvdep.Semver.Parse.V1_0_0.preIdent, isWord_eq, number_eq]
  cases word with
  | nil => rfl
  | cons c rest =>
    by_cases digits : (c :: rest).all Char.isDigit = true
    · have all : (c :: rest).all Fvdep.Semver.Parse.V1_0_0.identChar = true :=
        List.all_eq_true.mpr fun d hd =>
          FvdepProofs.Semver.Parse.V1_0_0.identChar_of_isDigit (List.all_eq_true.mp digits d hd)
      simp only [digits, all, ↓reduceIte, List.isEmpty_cons, Bool.not_true, Bool.or_self,
        Bool.false_eq_true]
    · by_cases all : (c :: rest).all Fvdep.Semver.Parse.V1_0_0.identChar = true <;>
        simp only [digits, all, ↓reduceIte, List.isEmpty_cons, Bool.not_true, Bool.not_false,
          Bool.or_self, Bool.false_or, Bool.false_eq_true]

theorem builds_eq (words : List (List Char)) :
    words.mapM Fvdep.Semver.Parse.V1_0_0.buildIdent =
      if words.all isWord then some words else none := by
  induction words with
  | nil => rfl
  | cons word words
    ih =>
    have one :
      Fvdep.Semver.Parse.V1_0_0.buildIdent word = if isWord word then some word else none := by
      rw [Fvdep.Semver.Parse.V1_0_0.buildIdent, isWord_eq]
      cases word.isEmpty || !word.all Fvdep.Semver.Parse.V1_0_0.identChar <;> rfl
    rw [List.mapM_cons, ih, one, List.all_cons]
    cases isWord word <;> cases words.all isWord <;> rfl

theorem split_eq (sign : Char) :
    ∀ text : List Char, Fvdep.Semver.Parse.V1_0_0.splitOn sign text = text.splitOn sign
  | [] => rfl
  | c :: text => by
    rw [Fvdep.Semver.Parse.V1_0_0.splitOn, List.splitOn_cons_eq_ite_modifyHead, split_eq sign text]
    by_cases h : c = sign
    · simp [h]
    · have some := List.splitOn_ne_nil sign text
      cases e : text.splitOn sign with
      | nil => exact absurd e some
      | cons word words => simp [h]

/-- The parts that `cut` gives, from the 1.0.0 contract's way to cut. -/
theorem cut_eq (sign : Char) (text : List Char) :
    cut sign text =
      match Fvdep.Semver.Parse.V1_0_0.splitFirst sign text with
      | (before, none) => (before, [])
      | (before, some rest) => (before, rest.splitOn '.') := by
  split <;> rename_i h
  · obtain ⟨rfl, no⟩ := splitFirst_none h
    exact cut_without no
  · obtain ⟨rfl, no⟩ := splitFirst_some h
    exact cut_at no

/-- A check before the last part, or after it. -/
theorem check_eq {α β : Type} (p : Prop) [Decidable p] (a : α) (next : α → Option β) :
    ((if p then some a else none) >>= next) = if p then next a else none := by split <;> rfl

theorem parse : Steps.Semver.Parse.Rules.parse = Fvdep.Semver.Parse.V1_1_0.parse := by
  rw [FvdepProofs.Semver.Parse.V1_1_0.same]
  funext text
  have idents : ident = Fvdep.Semver.Parse.V1_0_0.preIdent := funext ident_eq
  rw [Steps.Semver.Parse.Rules.parse, Fvdep.Semver.Parse.V1_0_0.parse, cut_eq]
  rcases Fvdep.Semver.Parse.V1_0_0.splitFirst '+' text with ⟨rest, _ | build⟩ <;>
    simp only [cut_eq] <;>
    rcases Fvdep.Semver.Parse.V1_0_0.splitFirst '-' rest with ⟨core, _ | pre⟩ <;>
    simp only [split_eq, number_eq, idents, builds_eq, check_eq] <;>
    rcases core.splitOn '.' with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, more⟩⟩⟩⟩ <;>
    rfl

end StepsProof.Semver.Parse.Rules

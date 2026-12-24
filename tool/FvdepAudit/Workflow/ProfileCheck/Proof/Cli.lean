import FvdepAudit.Doc.Answer.Proof
import FvdepAudit.Workflow.ProfileCheck.Spec
import FvdepCore.Cli

/-! C5's command line (contract `docs/contracts/U10-profiles.md` C5 + U8 A3): `Cli.profileArgs` =
the grammar written apart (`ProfileLine`, `ProfileTokens`). -/

namespace FvdepAudit.Workflow.ProfileCheck.Proof

open FvdepAudit.Doc.Answer.Proof (takeJson_sound takeJson_taken)
open FvdepCore FvdepAudit.Workflow.ProfileCheck.Spec

theorem pt_target {x : String} (rest : List String) (c : Bool) (p : Option String)
    (hx : x.startsWith "--" = false) :
    Cli.profileToks (x :: rest) none c p = Cli.profileToks rest (some x) c p := by
  have h1 : x ≠ "--" := by
    rintro rfl
    simp at hx
  have h2 : x ≠ "--check" := by
    rintro rfl
    simp at hx
  have h3 : x ≠ "--project" := by
    rintro rfl
    simp at hx
  rw [Cli.profileToks.eq_def]
  split <;> simp_all

theorem pt_check (t : Option String) (p : Option String) (rest : List String) :
    Cli.profileToks ("--check" :: rest) t false p = Cli.profileToks rest t true p := by
  simp [Cli.profileToks]

theorem pt_project (t : Option String) (c : Bool) (d : String) (rest : List String)
    (hd : d ≠ "--") :
    Cli.profileToks ("--project" :: d :: rest) t c none = Cli.profileToks rest t c (some d) := by
  simp [Cli.profileToks, hd]

/-- Every derivation is the parser's answer. -/
theorem profileToks_sound {t : Option String} {c : Bool} {p : Option String} {rest : List String}
    {r : String × Option String × Option (List String)} (h : ProfileTokens t c p rest r) :
    Cli.profileToks rest t c p = some r := by
  induction h with
  | done => simp [Cli.profileToks]
  | argv t p a as => simp [Cli.profileToks]
  | check t p rest r _ ih => rw [pt_check, ih]
  | project t c d rest r hd _ ih => rw [pt_project t c d rest hd, ih]
  | target c p x rest r hx _ ih => rw [pt_target rest c p hx, ih]

/-- Every parser answer has its derivation. -/
theorem profileToks_complete :
    ∀ (rest : List String) (t : Option String) (c : Bool) (p : Option String)
      (r : String × Option String × Option (List String)),
      Cli.profileToks rest t c p = some r → ProfileTokens t c p rest r
  | [], t, c, p, r, h => by
    cases t with
    | none => simp [Cli.profileToks] at h
    | some t =>
      cases c with
      | false => simp [Cli.profileToks] at h
      | true =>
        simp only [Cli.profileToks, Option.some.injEq] at h
        subst h
        exact .done t p
  | x :: rest, t, c, p, r, h => by
    by_cases hd : x = "--" ∧ t.isSome ∧ c = true
    · obtain ⟨rfl, ht, rfl⟩ := hd
      obtain ⟨t, rfl⟩ := Option.isSome_iff_exists.mp ht
      cases rest with
      | nil => simp [Cli.profileToks] at h
      | cons a
        as =>
        simp only [Cli.profileToks, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at h
        subst h
        exact .argv t p a as
    · by_cases hc : x = "--check" ∧ c = false
      · obtain ⟨rfl, rfl⟩ := hc
        rw [pt_check] at h
        exact .check t p rest r (profileToks_complete rest t true p r h)
      · by_cases hp : x = "--project" ∧ rest ≠ [] ∧ p = none
        · obtain ⟨rfl, hr, rfl⟩ := hp
          match hm : rest, hr, h with
          | d :: rest', _, h =>
            by_cases hd : d = "--"
            · subst hd
              simp [Cli.profileToks] at h
            · rw [pt_project t c d rest' hd] at h
              exact .project t c d rest' r hd (profileToks_complete rest' t c (some d) r h)
        · cases t with
          | none =>
            by_cases hs : x.startsWith "--" = true
            · exfalso
              rw [Cli.profileToks.eq_def] at h
              split at h <;> simp_all
            · have hf : x.startsWith "--" = false := by simpa using hs
              rw [pt_target rest c p hf] at h
              exact .target c p x rest r hf (profileToks_complete rest (some x) c p r h)
          | some _ =>
            exfalso
            rw [Cli.profileToks.eq_def] at h
            split at h <;> simp_all
termination_by rest => rest.length
decreasing_by all_goals (simp_all; try omega)

theorem profileToks_iff (rest : List String) (t : Option String) (c : Bool) (p : Option String)
    (r : String × Option String × Option (List String)) :
    Cli.profileToks rest t c p = some r ↔ ProfileTokens t c p rest r :=
  ⟨profileToks_complete rest t c p r, profileToks_sound⟩

/-- U10 C5 + A3 (`cliProfileArgs`): `profileArgs` = the grammar written apart. -/
theorem profile_args_eq (args : List String) (a : FvdepCore.Workflow.ProfileCheck.Args) :
    Cli.profileArgs args = some a ↔ ProfileLine args a := by
  unfold ProfileLine
  constructor
  · intro h
    unfold Cli.profileArgs at h
    split at h
    · rename_i rest
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨⟨t, p, av⟩, hx, r, hr, rfl⟩ := h
      exact
        .inl
          ⟨rest, (Cli.takeJson rest).2, t, rfl, takeJson_taken rest,
            (profileToks_iff _ none false none _).mp hx, hr⟩
    · rename_i d rest
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨⟨t, p, av⟩, hx, h2⟩ := h
      cases p with
      | some _ => simp at h2
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.map_eq_some_iff] at h2
        obtain ⟨r, hr, rfl⟩ := h2
        exact
          .inr
            ⟨d, rest, (Cli.takeJson rest).2, t, rfl, takeJson_taken rest,
              (profileToks_iff _ none false none _).mp hx, hr, rfl⟩
    · cases h
  · obtain ⟨target, project, argv, json⟩ := a
    rintro (⟨ts, rest, t, rfl, hj, ht, hr⟩ | ⟨d, ts, rest, t, rfl, hj, ht, hr, hp⟩)
    · simp only at hr hj ht
      simp [Cli.profileArgs, takeJson_sound hj, profileToks_sound ht, hr]
    · simp only at hr hp hj ht
      subst hp
      simp [Cli.profileArgs, takeJson_sound hj, profileToks_sound ht, hr]

end FvdepAudit.Workflow.ProfileCheck.Proof

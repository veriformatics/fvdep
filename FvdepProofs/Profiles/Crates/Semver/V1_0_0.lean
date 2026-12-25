import Fvdep.Profiles.Crates.Semver.V1_0_0
import FvdepProofs.Semver.Parse.V1_0_0

/-! Proofs of `crates:semver@1.0.28` 1.0.0's claims (phase 2). `parse`: the cursor reads exactly the
valid versions' spellings whose core numbers fit u64 (`parse_sound`, `parse_complete`), the contract
reads every valid version's (`onlyValid`, `canonical`, `complete`). `cmp_precedence`: on canonical
decimal spellings the order by length, then text = the order by value (`preIdent_decimal`). `cmp`:
the build order of equal build parts is `eq`. -/

namespace FvdepProofs.Profiles.Crates.Semver.V1_0_0

open Fvdep.Profile.V1_0_0
open Fvdep.Profiles.Crates.Semver.V1_0_0
open Fvdep.Semver.Version.V1_0_0
open Fvdep.Semver.Parse.V1_0_0 (Valid decimal identChar joinDot render renderIdent)
open FvdepProofs.Semver.Parse.V1_0_0 (canonical complete decimal_facts decimal_of_canonical
  dot_not_identChar foldl_step_ge identChar_of_isDigit isDigit_toNat onlyValid plus_not_identChar
  render_eq step)

/-! ## Numbers -/

/-- The text ahead begins with no digit. -/
def NoDigit (s : List Char) : Prop := ∀ c, s.head? = some c → c.isDigit = false

theorem numberGo_digits (rest : List Char) (hr : NoDigit rest) :
    ∀ (ds : List Char) (v : Nat),
      (∀ c ∈ ds, c.isDigit = true) →
        v ≤ u64Max →
        numberGo true v (ds ++ rest) =
          if v = 0 ∧ ds ≠ [] then none
          else if ds.foldl step v > u64Max then none else some (ds.foldl step v, rest)
  | [], v, _, hv => by
    have hn : ¬v > u64Max := Nat.not_lt.mpr hv
    cases rest with
    | nil => simp [numberGo, hn]
    | cons c cs =>
      have hc := hr c rfl
      simp [numberGo, hc, hn]
  | d :: ds, v, hd, hv => by
    have hdd := hd d (List.mem_cons_self ..)
    have hds : ∀ c ∈ ds, c.isDigit = true := fun c hc => hd c (List.mem_cons_of_mem _ hc)
    by_cases h0 : v = 0
    · simp [numberGo, hdd, h0]
    · have hs : 10 * v + (d.toNat - 48) = step v d := rfl
      simp only [List.cons_append, numberGo, hdd, ↓reduceIte, h0, false_and, Bool.and_true,
        decide_false, Bool.false_eq_true, hs, List.foldl_cons]
      by_cases hm : step v d > u64Max
      · have := foldl_step_ge ds (step v d)
        have hm' : ds.foldl step (step v d) > u64Max := by omega
        simp [hm, hm']
      · have hne : step v d ≠ 0 := by
          unfold step
          omega
        rw [numberGo_digits rest hr ds (step v d) hds (by omega)]
        simp [hm, hne]

/-- A digit run read by `numeric_identifier`. -/
theorem number_digits {ds rest : List Char} (hne : ds ≠ []) (hd : ∀ c ∈ ds, c.isDigit = true)
    (hr : NoDigit rest) :
    number (ds ++ rest) =
      if ds.head? = some '0' ∧ ds.length > 1 then none
      else if ds.foldl step 0 > u64Max then none else some (ds.foldl step 0, rest) := by
  cases ds with
  | nil => exact absurd rfl hne
  | cons d ds =>
    have hdd := hd d (List.mem_cons_self ..)
    have hds : ∀ c ∈ ds, c.isDigit = true := fun c hc => hd c (List.mem_cons_of_mem _ hc)
    have hb := isDigit_toNat hdd
    have hs : 10 * 0 + (d.toNat - 48) = step 0 d := rfl
    have hm : ¬step 0 d > u64Max := by
      unfold step u64Max
      omega
    have hz : step 0 d = 0 ↔ d = '0' := by
      constructor
      · intro h
        apply Char.toNat_inj.mp
        have : ('0' : Char).toNat = 48 := rfl
        unfold step at h
        omega
      · intro h
        subst h
        rfl
    simp only [number, List.cons_append, numberGo, hdd, ↓reduceIte, Bool.and_false,
      Bool.false_eq_true, hs, hm]
    rw [numberGo_digits rest hr ds (step 0 d) hds (by omega)]
    by_cases h0 : d = '0'
    · subst h0
      have h0 : step 0 '0' = 0 := rfl
      cases ds with
      | nil => simp [h0]
      | cons e es => simp [h0]
    · have h0' : step 0 d ≠ 0 := fun h => h0 (hz.mp h)
      simp [h0, h0']

theorem takeWhile_digits (s : List Char) : ∀ c ∈ s.takeWhile Char.isDigit, c.isDigit = true := by
  induction s with
  | nil => simp
  | cons c cs ih =>
    intro x hx
    by_cases hc : c.isDigit = true
    · rw [List.takeWhile_cons_of_pos hc] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hc
      · exact ih x hx
    · rw [List.takeWhile_cons_of_neg hc] at hx
      cases hx

theorem dropWhile_noDigit (s : List Char) : NoDigit (s.dropWhile Char.isDigit) := by
  induction s with
  | nil =>
    intro c hc
    cases hc
  | cons c cs ih =>
    by_cases hc : c.isDigit = true
    · rw [List.dropWhile_cons_of_pos hc]
      exact ih
    · rw [List.dropWhile_cons_of_neg hc]
      intro x hx
      cases hx
      simpa using hc

theorem number_sound {s rest : List Char} {n : Nat} (h : number s = some (n, rest)) :
    s = decimal n ++ rest ∧ n ≤ u64Max := by
  have hs := List.takeWhile_append_dropWhile (p := Char.isDigit) (l := s)
  by_cases hne : s.takeWhile Char.isDigit = []
  · exfalso
    have hr := dropWhile_noDigit s
    rw [hne, List.nil_append] at hs
    rw [hs] at hr
    cases s with
    | nil => cases h
    | cons c cs =>
      have hc := hr c rfl
      simp [number, numberGo, hc] at h
  · have hd := takeWhile_digits s
    rw [← hs, number_digits hne hd (dropWhile_noDigit s)] at h
    split at h
    · cases h
    · rename_i hz
      split at h
      · cases h
      · rename_i hm
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        exact ⟨by rw [decimal_of_canonical hne hd hz, hs], by omega⟩

theorem number_complete {n : Nat} {rest : List Char} (hn : n ≤ u64Max) (hr : NoDigit rest) :
    number (decimal n ++ rest) = some (n, rest) := by
  obtain ⟨hne, hd, hv, hh⟩ := decimal_facts n
  have hz : ¬((decimal n).head? = some '0' ∧ (decimal n).length > 1) := by
    intro ⟨h1, h2⟩
    by_cases h0 : n = 0
    · subst h0
      have : decimal 0 = ['0'] := by
        unfold decimal
        rfl
      simp [this] at h2
    · exact hh h0 h1
  rw [number_digits hne hd hr, ite_eq_right hz, show (decimal n).foldl step 0 = n from hv,
    ite_eq_right (by omega)]

theorem dot_sound {s rest : List Char} (h : dot s = some rest) : s = '.' :: rest := by
  cases s with
  | nil => cases h
  | cons c cs =>
    simp only [dot] at h
    split at h
    · rename_i hc
      cases h
      rw [hc]
    · cases h

theorem dotNumber_sound {s rest : List Char} {n : Nat} (h : (dot s).bind number = some (n, rest)) :
    s = '.' :: (decimal n ++ rest) ∧ n ≤ u64Max := by
  cases hd : dot s with
  | none => simp [hd] at h
  | some t =>
    rw [hd] at h
    obtain ⟨h1, h2⟩ := number_sound h
    exact ⟨by rw [dot_sound hd, h1], h2⟩

theorem dotNumber_complete {n : Nat} {rest : List Char} (hn : n ≤ u64Max) (hr : NoDigit rest) :
    (dot ('.' :: (decimal n ++ rest))).bind number = some (n, rest) := by
  simp [dot, number_complete hn hr]

/-! ## Identifiers -/

/-- The text ahead ends the part: empty, or a character that is neither `.` nor `[0-9A-Za-z-]`. -/
def Stop (s : List Char) : Prop := ∀ c, s.head? = some c → identChar c = false ∧ c ≠ '.'

theorem segment_some {pre : Bool} {w v : List Char} (h : segment pre w = some v) : v = w := by
  unfold segment at h
  split at h
  · cases h
  · exact (Option.some.inj h).symm

/-- A segment the loop accepts. -/
def Good (pre : Bool) (w : List Char) : Prop :=
  (∀ c ∈ w, identChar c = true) ∧ segment pre w = some w

theorem identifierGo_sound (pre : Bool) :
    ∀ (s : List Char) (ws : List (List Char)) (w : List Char) (r : List (List Char))
      (rest : List Char),
      (∀ c ∈ w, identChar c = true) →
        identifierGo pre ws w s = some (r, rest) →
        ∃ vs,
          r = ws ++ vs ∧ vs ≠ [] ∧ w ++ s = joinDot vs ++ rest ∧ (∀ v ∈ vs, Good pre v) ∧ Stop rest
  | [], ws, w, r, rest, hw, h => by
    simp only [identifierGo] at h
    cases hs : segment pre w with
    | none => simp [hs] at h
    | some v =>
      have hv := segment_some hs
      subst hv
      simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨[v], rfl, List.cons_ne_nil _ _, rfl, ?_, fun c hc => by cases hc⟩
      intro u hu
      rw [List.mem_singleton.mp hu]
      exact ⟨hw, hs⟩
  | c :: s, ws, w, r, rest, hw, h => by
    simp only [identifierGo] at h
    by_cases hc : identChar c = true
    · simp only [hc, ↓reduceIte] at h
      have hw' : ∀ x ∈ w ++ [c], identChar x = true := by
        intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact hw x hx
        · rw [List.mem_singleton.mp hx]
          exact hc
      obtain ⟨vs, h1, h2, h3, h4, h5⟩ := identifierGo_sound pre s ws (w ++ [c]) r rest hw' h
      exact
        ⟨vs, h1, h2, by
          rw [← h3]; simp, h4, h5⟩
    · have hc' : identChar c = false := by simpa using hc
      simp only [hc', Bool.false_eq_true, ↓reduceIte] at h
      cases hs : segment pre w with
      | none => simp [hs] at h
      | some v =>
        have hv := segment_some hs
        subst hv
        simp only [hs] at h
        split at h
        · rename_i hd
          subst hd
          obtain ⟨vs, h1, h2, h3, h4, h5⟩ :=
            identifierGo_sound pre s (ws ++ [v]) [] r rest (by simp) h
          cases vs with
          | nil => exact absurd rfl h2
          | cons u
            us =>
            refine
              ⟨v :: u :: us, by
                rw [h1]; simp, List.cons_ne_nil _ _, ?_, ?_, h5⟩
            · simp only [joinDot, List.append_assoc, List.cons_append]
              rw [← h3, List.nil_append]
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact ⟨hw, hs⟩
              · exact h4 x hx
        · rename_i hd
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine ⟨[v], rfl, List.cons_ne_nil _ _, rfl, ?_, ?_⟩
          · intro u hu
            rw [List.mem_singleton.mp hu]
            exact ⟨hw, hs⟩
          · intro x hx
            cases hx
            exact ⟨hc', hd⟩

theorem identifierGo_run (pre : Bool) (ws : List (List Char)) (t : List Char) :
    ∀ (u w : List Char),
      (∀ c ∈ u, identChar c = true) →
        identifierGo pre ws w (u ++ t) = identifierGo pre ws (w ++ u) t
  | [], w, _ => by simp
  | c :: u, w, h => by
    have hc := h c (List.mem_cons_self ..)
    simp only [List.cons_append, identifierGo, hc, ↓reduceIte]
    rw [identifierGo_run pre ws t u (w ++ [c]) (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp

theorem identifierGo_complete (pre : Bool) {rest : List Char} (hr : Stop rest) :
    ∀ (vs ws : List (List Char)),
      vs ≠ [] →
        (∀ v ∈ vs, Good pre v) → identifierGo pre ws [] (joinDot vs ++ rest) = some (ws ++ vs, rest)
  | [], _, h, _ => absurd rfl h
  | [v], ws, _, h => by
    obtain ⟨h1, h2⟩ := h v (List.mem_singleton_self v)
    rw [show joinDot [v] = v from rfl, identifierGo_run pre ws rest v [] h1, List.nil_append]
    cases rest with
    | nil => simp [identifierGo, h2]
    | cons c cs =>
      obtain ⟨hc, hd⟩ := hr c rfl
      simp [identifierGo, h2, hc, hd]
  | v :: u :: us, ws, _, h => by
    obtain ⟨h1, h2⟩ := h v (List.mem_cons_self ..)
    have hj : joinDot (v :: u :: us) ++ rest = v ++ '.' :: (joinDot (u :: us) ++ rest) := by
      simp [joinDot]
    rw [hj, identifierGo_run pre ws _ v [] h1, List.nil_append]
    simp only [identifierGo, dot_not_identChar, Bool.false_eq_true, ↓reduceIte, h2]
    rw [identifierGo_complete pre hr (u :: us) (ws ++ [v]) (List.cons_ne_nil _ _)
        (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp

/-- A part's text: its mark + its segments, nothing without one. -/
def partText (mark : Char) (vs : List (List Char)) : List Char :=
  if vs.isEmpty then [] else mark :: joinDot vs

theorem part_sound {mark : Char} {pre : Bool} {s rest : List Char} {vs : List (List Char)}
    (h : part mark pre s = some (vs, rest)) :
    s = partText mark vs ++ rest ∧ ∀ v ∈ vs, Good pre v := by
  cases s with
  | nil =>
    simp only [part, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, by simp⟩
  | cons c cs =>
    simp only [part] at h
    split at h
    · rename_i hc
      obtain ⟨us, h1, h2, h3, h4, -⟩ := identifierGo_sound pre cs [] [] vs rest (by simp) h
      rw [List.nil_append] at h1 h3
      subst h1
      refine ⟨?_, h4⟩
      rw [partText, List.isEmpty_eq_false_iff.mpr h2, hc, h3]
      rfl
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, by simp⟩

theorem part_complete {mark : Char} {pre : Bool} {rest : List Char} {vs : List (List Char)}
    (hr : Stop rest) (hm : rest.head? ≠ some mark) (h : ∀ v ∈ vs, Good pre v) :
    part mark pre (partText mark vs ++ rest) = some (vs, rest) := by
  cases vs with
  | nil =>
    cases rest with
    | nil => rfl
    | cons c
      cs =>
      have hc : c ≠ mark := fun e =>
        hm
          (by
            rw [e]; rfl)
      simp [partText, part, hc]
  | cons v
    vs =>
    simp only [partText, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.cons_append, part]
    rw [identifierGo_complete pre hr (v :: vs) [] (List.cons_ne_nil _ _) h]
    rfl

/-! ## `Version::parse` -/

theorem good_ne {pre : Bool} {w : List Char} (h : Good pre w) : w ≠ [] := by
  intro e
  subst e
  have := h.2
  simp [segment] at this

theorem good_canonical {w : List Char} (h : Good true w) :
    ¬(w.all Char.isDigit = true ∧ w.head? = some '0' ∧ w.length > 1) := by
  intro ⟨h1, h2, h3⟩
  have := h.2
  simp [segment, h1, h2, h3] at this

/-- An accepted pre-release segment = its identifier's spelling, a valid one. -/
theorem identOf_spec {w : List Char} (h : Good true w) :
    renderIdent (identOf w) = w ∧
      match identOf w with
      | .num _ => True
      | .alnum s => s ≠ [] ∧ (∀ c ∈ s, identChar c = true) ∧ ∃ c ∈ s, c.isDigit = false := by
  by_cases hd : w.all Char.isDigit = true
  · have hz : ¬(w.head? = some '0' ∧ w.length > 1) := fun ⟨a, b⟩ => good_canonical h ⟨hd, a, b⟩
    simp only [identOf, hd, ↓reduceIte, renderIdent, and_true]
    exact decimal_of_canonical (good_ne h) (List.all_eq_true.mp hd) hz
  · have hd' : w.all Char.isDigit = false := by simpa using hd
    simp only [identOf, hd', Bool.false_eq_true, ↓reduceIte, renderIdent, true_and]
    refine ⟨good_ne h, h.1, ?_⟩
    simpa using hd

/-- A valid identifier's spelling is an accepted segment, read back as the identifier. -/
theorem identOf_render {i : Ident}
    (h :
      match i with
      | .num _ => True
      | .alnum s => s ≠ [] ∧ (∀ c ∈ s, identChar c = true) ∧ ∃ c ∈ s, c.isDigit = false) :
    Good true (renderIdent i) ∧ identOf (renderIdent i) = i := by
  cases i with
  | num n =>
    obtain ⟨hne, hd, hv, hh⟩ := decimal_facts n
    have hall : (decimal n).all Char.isDigit = true := List.all_eq_true.mpr hd
    have hz : ¬((decimal n).head? = some '0' ∧ (decimal n).length > 1) := by
      intro ⟨h1, h2⟩
      by_cases h0 : n = 0
      · subst h0
        have : decimal 0 = ['0'] := by
          unfold decimal
          rfl
        simp [this] at h2
      · exact hh h0 h1
    refine ⟨⟨fun c hc => identChar_of_isDigit (hd c hc), ?_⟩, ?_⟩
    · have he : (decimal n).isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
      show segment true (decimal n) = some (decimal n)
      unfold segment
      refine ite_eq_right ?_
      simp only [he, hall, Bool.true_and, Bool.and_true, Bool.false_or, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq]
      exact fun ⟨h1, h2⟩ => hz ⟨h2, h1⟩
    · have hv' : (decimal n).foldl (fun n c => 10 * n + (c.toNat - 48)) 0 = n := hv
      simp only [renderIdent, identOf, hall, ↓reduceIte, hv']
  | alnum s =>
    obtain ⟨h1, h2, c, hc, hcd⟩ := h
    have hall : s.all Char.isDigit = false := by
      cases ha : s.all Char.isDigit
      · rfl
      · have := List.all_eq_true.mp ha c hc
        simp [hcd] at this
    have he : s.isEmpty = false := List.isEmpty_eq_false_iff.mpr h1
    exact ⟨⟨h2, by simp [renderIdent, segment, he, hall]⟩, by simp [renderIdent, identOf, hall]⟩

theorem good_build {b : List Char} (h : b ≠ [] ∧ ∀ c ∈ b, identChar c = true) : Good false b :=
  ⟨h.2, by simp [segment, List.isEmpty_eq_false_iff.mpr h.1]⟩

/-- The core numbers fit u64. -/
def Fits (v : Version) : Prop := v.major ≤ u64Max ∧ v.minor ≤ u64Max ∧ v.patch ≤ u64Max

/-- A version's spelling, its parts as `part` reads them. -/
theorem render_parts (v : Version) :
    render v =
      decimal v.major ++
        '.' ::
          (decimal v.minor ++
            '.' ::
              (decimal v.patch ++
                (partText '-' (v.pre.map renderIdent) ++ (partText '+' v.build ++ [])))) := by
  have h1 : (v.pre.map renderIdent).isEmpty = v.pre.isEmpty := by cases v.pre <;> rfl
  simp [render, partText, h1]

theorem parse_sound {s : List Char} {v : Version} (h : parse s = some v) :
    Valid v ∧ render v = s ∧ Fits v := by
  unfold parse at h
  split at h
  · cases h
  rename_i major s1 h1
  split at h
  · cases h
  rename_i minor s2 h2
  split at h
  · cases h
  rename_i patch s3 h3
  split at h
  · cases h
  rename_i pre s4 h4
  split at h
  · cases h
  rename_i build s5 h5
  split at h
  · rename_i he
    cases h
    obtain ⟨e1, b1⟩ := number_sound h1
    obtain ⟨e2, b2⟩ := dotNumber_sound h2
    obtain ⟨e3, b3⟩ := dotNumber_sound h3
    obtain ⟨e4, g4⟩ := part_sound h4
    obtain ⟨e5, g5⟩ := part_sound h5
    have e6 : s5 = [] := List.isEmpty_iff.mp he
    have hp : (pre.map identOf).map renderIdent = pre := by
      rw [List.map_map]
      conv =>
        rhs; rw [← List.map_id pre]
      exact List.map_congr_left fun w hw => (identOf_spec (g4 w hw)).1
    refine ⟨⟨?_, fun b hb => ⟨good_ne (g5 b hb), (g5 b hb).1⟩⟩, ?_, b1, b2, b3⟩
    · intro i hi
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hi
      exact (identOf_spec (g4 w hw)).2
    · rw [render_parts]
      dsimp only
      rw [hp, e1, e2, e3, e4, e5, e6]
  · cases h

theorem stop_nil : Stop [] := fun _ h => by cases h

theorem noDigit_dot (s : List Char) : NoDigit ('.' :: s) := by
  intro c hc
  cases hc
  decide

theorem noDigit_parts (p b : List (List Char)) :
    NoDigit (partText '-' p ++ (partText '+' b ++ [])) := by
  intro c hc
  cases p <;> cases b <;> simp [partText] at hc <;> subst hc <;> decide

theorem stop_plus (b : List (List Char)) : Stop (partText '+' b ++ []) := by
  intro c hc
  cases b with
  | nil => simp [partText] at hc
  | cons w ws =>
    simp [partText] at hc
    subst hc
    decide

theorem parse_complete {v : Version} (hv : Valid v) (hf : Fits v) : parse (render v) = some v := by
  obtain ⟨h1, h2, h3⟩ := hf
  have hp : ∀ w ∈ v.pre.map renderIdent, Good true w := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    exact (identOf_render (hv.1 i hi)).1
  have hb : ∀ w ∈ v.build, Good false w := fun w hw => good_build (hv.2 w hw)
  have hm : (v.pre.map renderIdent).map identOf = v.pre := by
    rw [List.map_map]
    conv =>
      rhs; rw [← List.map_id v.pre]
    exact List.map_congr_left fun i hi => (identOf_render (hv.1 i hi)).2
  have hd : (partText '+' v.build ++ []).head? ≠ some '-' := by cases v.build <;> simp [partText]
  rw [render_parts]
  unfold parse
  rw [number_complete h1 (noDigit_dot _)]
  dsimp only
  rw [dotNumber_complete h2 (noDigit_dot _)]
  dsimp only
  rw [dotNumber_complete h3 (noDigit_parts _ _)]
  dsimp only
  rw [part_complete (stop_plus v.build) hd hp]
  dsimp only
  rw [part_complete stop_nil (by simp) hb]
  simp [hm]

theorem aboveU64_eq (v : Version) : aboveU64 v = false ↔ Fits v := by
  simp [aboveU64, Fits, and_assoc]

theorem parseExact : Fvdep.Profiles.Crates.Semver.V1_0_0.parseExact := by
  intro s _
  unfold expected
  cases hc : Fvdep.Semver.Parse.V1_0_0.parse s with
  | none =>
    have hg : aboveGuard s = false := by simp [aboveGuard, hc]
    have hn : parse s = none := by
      cases hp : parse s with
      | none => rfl
      | some v =>
        obtain ⟨h1, h2, -⟩ := parse_sound hp
        have := complete v h1
        rw [h2, hc] at this
        cases this
    simp [pick, hg, textIn, versionOut, hc, hn]
  | some v =>
    have hv := onlyValid s v hc
    have hr := canonical s v hc
    cases ha : aboveU64 v with
    | false =>
      have hg : aboveGuard s = false := by simp [aboveGuard, hc, ha]
      have hp : parse s = some v := by
        rw [← hr]
        exact parse_complete hv ((aboveU64_eq v).mp ha)
      simp [pick, hg, textIn, versionOut, hc, hp]
    | true =>
      have hg : aboveGuard s = true := by simp [aboveGuard, hc, ha]
      have hn : parse s = none := by
        cases hp : parse s with
        | none => rfl
        | some u =>
          obtain ⟨h1, h2, h3⟩ := parse_sound hp
          have h4 := complete u h1
          rw [h2, hc] at h4
          cases h4
          rw [(aboveU64_eq v).mpr h3] at ha
          cases ha
      simp [pick, hg, aboveBehaviour, hn]

/-! ## The order of numeric spellings -/

theorem nat_lt {a b : Nat} (h : a < b) : int a b = .lt := by
  simp [int, Fvdep.Semver.Compare.V1_0_0.nat, h]

theorem nat_eq (a : Nat) : int a a = .eq := by simp [int, Fvdep.Semver.Compare.V1_0_0.nat]

theorem nat_gt {a b : Nat} (h : b < a) : int a b = .gt := by
  have h1 : ¬a < b := by omega
  have h2 : a ≠ b := by omega
  simp [int, Fvdep.Semver.Compare.V1_0_0.nat, h1, h2]

theorem step_lt {x y : Nat} {d e : Char} (h : x < y) (hd : d.isDigit = true) :
    step x d < step y e := by
  have := isDigit_toNat hd
  unfold step
  omega

theorem fold_lt :
    ∀ (ds es : List Char) (x y : Nat),
      ds.length = es.length →
        (∀ c ∈ ds, c.isDigit = true) → x < y → ds.foldl step x < es.foldl step y
  | [], [], _, _, _, _, h => h
  | [], _ :: _, _, _, h, _, _ => by cases h
  | _ :: _, [], _, _, h, _, _ => by cases h
  | d :: ds, e :: es, x, y, hl, hd, h =>
    fold_lt ds es (step x d) (step y e) (Nat.succ.inj hl)
      (fun c hc => hd c (List.mem_cons_of_mem _ hc)) (step_lt h (hd d (List.mem_cons_self ..)))

/-- Digit strings of one length: the text's order = the values'. -/
theorem text_fold :
    ∀ (ds es : List Char) (x : Nat),
      ds.length = es.length →
        (∀ c ∈ ds, c.isDigit = true) →
        (∀ c ∈ es, c.isDigit = true) → text ds es = int (ds.foldl step x) (es.foldl step x)
  | [], [], x, _, _, _ => (nat_eq x).symm
  | [], _ :: _, _, h, _, _ => by cases h
  | _ :: _, [], _, h, _, _ => by cases h
  | d :: ds, e :: es, x, hl, hd, he => by
    have hd0 := isDigit_toNat (hd d (List.mem_cons_self ..))
    have he0 := isDigit_toNat (he e (List.mem_cons_self ..))
    have hds : ∀ c ∈ ds, c.isDigit = true := fun c hc => hd c (List.mem_cons_of_mem _ hc)
    have hes : ∀ c ∈ es, c.isDigit = true := fun c hc => he c (List.mem_cons_of_mem _ hc)
    have hl' := Nat.succ.inj hl
    show (int d.toNat e.toNat).then (text ds es) = _
    simp only [List.foldl_cons]
    rcases Nat.lt_trichotomy d.toNat e.toNat with h | h | h
    · have hs : step x d < step x e := by
        unfold step
        omega
      rw [nat_lt h, nat_lt (fold_lt ds es _ _ hl' hds hs)]
      rfl
    · have hs : d = e := Char.toNat_inj.mp h
      subst hs
      rw [nat_eq, text_fold ds es (step x d) hl' hds hes]
      rfl
    · have hs : step x e < step x d := by
        unfold step
        omega
      rw [nat_gt h, nat_gt (fold_lt es ds _ _ hl'.symm hes hs)]
      rfl

theorem fold_upper :
    ∀ (ds : List Char) (x : Nat),
      (∀ c ∈ ds, c.isDigit = true) → ds.foldl step x < (x + 1) * 10 ^ ds.length
  | [], x, _ => by simp
  | d :: ds, x, h => by
    have hd := isDigit_toNat (h d (List.mem_cons_self ..))
    have ih := fold_upper ds (step x d) (fun c hc => h c (List.mem_cons_of_mem _ hc))
    have hs : step x d + 1 ≤ (x + 1) * 10 := by
      unfold step
      omega
    calc
      (d :: ds).foldl step x = ds.foldl step (step x d) := rfl
      _ < (step x d + 1) * 10 ^ ds.length := ih
      _ ≤ (x + 1) * 10 * 10 ^ ds.length := Nat.mul_le_mul_right _ hs
      _ = (x + 1) * 10 ^ (d :: ds).length := by
        rw [List.length_cons, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 10]

theorem fold_lower : ∀ (ds : List Char) (x : Nat), x * 10 ^ ds.length ≤ ds.foldl step x
  | [], x => by simp
  | d :: ds, x => by
    have ih := fold_lower ds (step x d)
    have hs : x * 10 ≤ step x d := by
      unfold step
      omega
    calc
      x * 10 ^ (d :: ds).length = x * 10 * 10 ^ ds.length := by
        rw [List.length_cons, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 10]
      _ ≤ step x d * 10 ^ ds.length := Nat.mul_le_mul_right _ hs
      _ ≤ (d :: ds).foldl step x := ih

/-- A longer canonical spelling is a greater number. -/
theorem decimal_length_lt {a b : Nat} (h : (decimal a).length < (decimal b).length) : a < b := by
  obtain ⟨hna, hda, hva, -⟩ := decimal_facts a
  obtain ⟨-, hdb, hvb, hhb⟩ := decimal_facts b
  have hva' : (decimal a).foldl step 0 = a := hva
  have hvb' : (decimal b).foldl step 0 = b := hvb
  have hb0 : b ≠ 0 := by
    intro e
    subst e
    have h0 : decimal 0 = ['0'] := by
      unfold decimal
      rfl
    rw [h0, show (['0'] : List Char).length = 1 from rfl] at h
    have : 0 < (decimal a).length := List.length_pos_iff.mpr hna
    omega
  have hhead := hhb hb0
  have hu := fold_upper (decimal a) 0 hda
  rw [hva', Nat.zero_add, Nat.one_mul] at hu
  cases hb : decimal b with
  | nil =>
    rw [hb] at h
    simp at h
  | cons e es =>
    rw [hb] at h hvb' hhead hdb
    have he := isDigit_toNat (hdb e (List.mem_cons_self ..))
    have he1 : 1 ≤ step 0 e := by
      have : e.toNat ≠ 48 := fun x =>
        hhead
          (by
            rw [show e = '0' from Char.toNat_inj.mp x]
            rfl)
      unfold step
      omega
    have hl := fold_lower es (step 0 e)
    have hle : (decimal a).length ≤ es.length := by
      simp at h
      omega
    calc
      a < 10 ^ (decimal a).length := hu
      _ ≤ 10 ^ es.length := Nat.pow_le_pow_right (by decide) hle
      _ ≤ step 0 e * 10 ^ es.length := Nat.le_mul_of_pos_left _ he1
      _ ≤ es.foldl step (step 0 e) := hl
      _ = b := hvb'

theorem decimal_digits (n : Nat) : (decimal n).all Char.isDigit = true :=
  List.all_eq_true.mpr (decimal_facts n).2.1

theorem preIdent_decimal (a b : Nat) : preIdent (decimal a) (decimal b) = int a b := by
  simp only [preIdent, decimal_digits, ↓reduceIte]
  have hva : (decimal a).foldl step 0 = a := (decimal_facts a).2.2.1
  have hvb : (decimal b).foldl step 0 = b := (decimal_facts b).2.2.1
  rcases Nat.lt_trichotomy (decimal a).length (decimal b).length with h | h | h
  · rw [nat_lt h, nat_lt (decimal_length_lt h)]
    rfl
  · rw [h, nat_eq, text_fold _ _ 0 h (decimal_facts a).2.1 (decimal_facts b).2.1, hva, hvb]
    rfl
  · rw [nat_gt h, nat_gt (decimal_length_lt h)]
    rfl

/-! ## `cmp_precedence` + `cmp` -/

theorem alnum_digits {s : List Char} (h : validIdent (.alnum s) = true) :
    s.all Char.isDigit = false := by
  simp only [validIdent, Bool.and_eq_true] at h
  obtain ⟨c, hc, hcd⟩ := List.any_eq_true.mp h.2
  cases ha : s.all Char.isDigit
  · rfl
  · have := List.all_eq_true.mp ha c hc
    simp [this] at hcd

theorem preIdent_ident {a b : Ident} (ha : validIdent a = true) (hb : validIdent b = true) :
    preIdent (renderIdent a) (renderIdent b) = Fvdep.Semver.Compare.V1_0_0.ident a b := by
  cases a with
  | num a =>
    cases b with
    | num b => exact preIdent_decimal a b
    | alnum b =>
      simp [preIdent, renderIdent, decimal_digits, alnum_digits hb,
        Fvdep.Semver.Compare.V1_0_0.ident]
  | alnum a =>
    cases b with
    | num b =>
      simp [preIdent, renderIdent, decimal_digits, alnum_digits ha,
        Fvdep.Semver.Compare.V1_0_0.ident]
    | alnum b =>
      simp [preIdent, renderIdent, alnum_digits ha, alnum_digits hb, text,
        Fvdep.Semver.Compare.V1_0_0.ident]

theorem segments_idents :
    ∀ (p q : List Ident),
      (∀ i ∈ p, validIdent i = true) →
        (∀ i ∈ q, validIdent i = true) →
        segments preIdent (p.map renderIdent) (q.map renderIdent) =
          Fvdep.Semver.Compare.V1_0_0.idents p q
  | [], [], _, _ => rfl
  | [], _ :: _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | a :: p, b :: q, hp, hq => by
    simp only [List.map_cons, segments, Fvdep.Semver.Compare.V1_0_0.idents]
    rw [preIdent_ident (hp a (List.mem_cons_self ..)) (hq b (List.mem_cons_self ..)),
      segments_idents p q (fun i hi => hp i (List.mem_cons_of_mem _ hi))
        (fun i hi => hq i (List.mem_cons_of_mem _ hi))]

theorem prerelease_pre {p q : List Ident} (hp : ∀ i ∈ p, validIdent i = true)
    (hq : ∀ i ∈ q, validIdent i = true) : prerelease p q = Fvdep.Semver.Compare.V1_0_0.pre p q := by
  cases p with
  | nil => cases q <;> rfl
  | cons a p =>
    cases q with
    | nil => rfl
    | cons b q => exact segments_idents (a :: p) (b :: q) hp hq

theorem operand_pre {v : Version} (h : operand v = true) : ∀ i ∈ v.pre, validIdent i = true := by
  simp only [operand, Bool.and_eq_true] at h
  exact List.all_eq_true.mp h.1.1.1.1.1.1

theorem cmpPrecedence_eq {a b : Version} (ha : operand a = true) (hb : operand b = true) :
    cmpPrecedence a b = Fvdep.Semver.Compare.V1_0_0.compare a b := by
  simp only [cmpPrecedence, Fvdep.Semver.Compare.V1_0_0.compare, int]
  rw [prerelease_pre (operand_pre ha) (operand_pre hb)]

theorem cmpPrecedenceExact : Fvdep.Profiles.Crates.Semver.V1_0_0.cmpPrecedenceExact := by
  intro ⟨a, b⟩ hd
  simp only [pairDomain, Bool.and_eq_true] at hd
  simp [expected, pick, pairIn, orderOut, uncurry2, cmpPrecedence_eq hd.1 hd.2]

theorem text_refl : ∀ s : List Char, text s s = .eq
  | [] => rfl
  | c :: s => by
    show (int c.toNat c.toNat).then (text s s) = .eq
    rw [nat_eq, text_refl s]
    rfl

theorem buildIdent_refl (w : List Char) : buildIdent w w = .eq := by
  simp only [buildIdent, nat_eq, text_refl]
  split <;> rfl

theorem segments_refl : ∀ l : List (List Char), segments buildIdent l l = .eq
  | [] => rfl
  | w :: l => by
    simp only [segments, buildIdent_refl, segments_refl l]
    rfl

theorem cmpExact : Fvdep.Profiles.Crates.Semver.V1_0_0.cmpExact := by
  intro ⟨a, b⟩ hd
  simp only [pairDomain, Bool.and_eq_true] at hd
  have hc := cmpPrecedence_eq hd.1 hd.2
  cases ho : Fvdep.Semver.Compare.V1_0_0.compare a b with
  | lt => simp [expected, pick, buildGuard, pairIn, orderOut, uncurry2, cmp, hc, ho]
  | gt => simp [expected, pick, buildGuard, pairIn, orderOut, uncurry2, cmp, hc, ho]
  | eq =>
    by_cases hb : a.build = b.build
    · have hr : buildMetadata b.build b.build = .eq := segments_refl _
      simp [expected, pick, buildGuard, pairIn, orderOut, uncurry2, cmp, hc, ho, hb, hr]
    · simp [expected, pick, buildGuard, buildBehaviour, uncurry2, cmp, hc, ho, hb]

set_option maxRecDepth 16384 in
theorem aboveClaim : Fvdep.Profiles.Crates.Semver.V1_0_0.aboveClaim := by
  unfold Fvdep.Profiles.Crates.Semver.V1_0_0.aboveClaim Witness
  decide

set_option maxRecDepth 16384 in
theorem buildClaim : Fvdep.Profiles.Crates.Semver.V1_0_0.buildClaim := by
  unfold Fvdep.Profiles.Crates.Semver.V1_0_0.buildClaim Witness
  decide

end FvdepProofs.Profiles.Crates.Semver.V1_0_0

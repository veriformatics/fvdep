import Fvdep.Profiles.Npm.Semver.V1_0_0

/-! Proofs of `npm:semver@7.7.3` 1.0.0's claims (phase 2). `parse` + `valid`: on each guard the
model is the guard's behaviour, outside every guard the contract (`parse_full`, `full_plain`).
`compare`: `comparePre` = the contract's `pre` unless the first unequal identifiers are numeric with
equal doubles (`preLoop_idents`, `preLoop_rounded`). -/

set_option linter.unusedSimpArgs false

namespace FvdepProofs.Profiles.Npm.Semver.V1_0_0

open Fvdep.Profile.V1_0_0
open Fvdep.Profiles.Npm.Semver.V1_0_0
open Fvdep.Semver.Version.V1_0_0

theorem dropV_of_head {s : List UInt16} (h : (s.head? == some 118) = false) : dropV s = s := by
  cases s with
  | nil => rfl
  | cons u
    rest =>
    have hu : u ≠ 118 := by
      intro e
      subst e
      simp at h
    simp [dropV, hu]

theorem parse_tooLong {s : List UInt16} (h : tooLongGuard s = true) : parse s = none := by
  have hl : s.length > 256 := by simpa [tooLongGuard] using h
  simp [parse, hl]

theorem parse_unsafe {s : List UInt16} (h1 : tooLongGuard s = false)
    (h2 : unsafeCoreGuard s = true) : parse s = none := by
  have hl : ¬s.length > 256 := by simpa [tooLongGuard] using h1
  cases hf : full s with
  | none => simp [parse, hl, hf]
  | some v =>
    have hu : unsafeCore v = true := by simpa [unsafeCoreGuard, hf] using h2
    simp [parse, hl, hf, hu]

theorem parse_full {s : List UInt16} (h1 : tooLongGuard s = false)
    (h2 : unsafeCoreGuard s = false) : parse s = full s := by
  have hl : ¬s.length > 256 := by simpa [tooLongGuard] using h1
  cases hf : full s with
  | none => simp [parse, hl, hf]
  | some v =>
    have hu : unsafeCore v = false := by simpa [unsafeCoreGuard, hf] using h2
    simp [parse, hl, hf, hu]

theorem full_plain {s : List UInt16} (h3 : trimmedGuard s = false) (h4 : leadingVGuard s = false) :
    full s = Fvdep.Semver.Parse.V1_0_0.parse (scalars s) := by
  have ht : trim s = s := by simpa [trimmedGuard] using h3
  simp only [full, ht, dropV_of_head h4]

theorem parseExact : Fvdep.Profiles.Npm.Semver.V1_0_0.parseExact := by
  intro s _
  unfold expected
  by_cases h1 : tooLongGuard s = true
  · simp [pick, h1, parse_tooLong h1, tooLongBehaviour]
  have h1' : tooLongGuard s = false := by simpa using h1
  by_cases h2 : unsafeCoreGuard s = true
  · simp [pick, h1', h2, parse_unsafe h1' h2, unsafeCoreBehaviour]
  have h2' : unsafeCoreGuard s = false := by simpa using h2
  by_cases h3 : trimmedGuard s = true
  · simp [pick, h1', h2', h3, parse_full h1' h2', trimmedBehaviour]
  have h3' : trimmedGuard s = false := by simpa using h3
  by_cases h4 : leadingVGuard s = true
  · simp [pick, h1', h2', h3', h4, parse_full h1' h2', leadingVBehaviour]
  have h4' : leadingVGuard s = false := by simpa using h4
  simp [pick, h1', h2', h3', h4', parse_full h1' h2', full_plain h3' h4', scalarsIn, versionOut]

theorem with_build_nil (v : Version) (h : v.build = []) : { v with build := [] } = v := by
  cases v
  simp_all

theorem validExact : Fvdep.Profiles.Npm.Semver.V1_0_0.validExact := by
  intro s _
  unfold expected
  by_cases h1 : tooLongGuard s = true
  · simp [pick, h1, valid, parse_tooLong h1, tooLongValidBehaviour]
  have h1' : tooLongGuard s = false := by simpa using h1
  by_cases h2 : unsafeCoreGuard s = true
  · simp [pick, h1', h2, valid, parse_unsafe h1' h2, unsafeCoreValidBehaviour]
  have h2' : unsafeCoreGuard s = false := by simpa using h2
  by_cases h3 : trimmedGuard s = true
  · simp [pick, h1', h2', h3, valid, parse_full h1' h2', trimmedValidBehaviour]
  have h3' : trimmedGuard s = false := by simpa using h3
  by_cases h4 : leadingVGuard s = true
  · simp [pick, h1', h2', h3', h4, valid, parse_full h1' h2', leadingVValidBehaviour]
  have h4' : leadingVGuard s = false := by simpa using h4
  by_cases h5 : buildGuard s = true
  · simp [pick, h1', h2', h3', h4', h5, valid, parse_full h1' h2', buildBehaviour]
  have h5' : buildGuard s = false := by simpa using h5
  have hfull := full_plain h3' h4'
  cases hp : Fvdep.Semver.Parse.V1_0_0.parse (scalars s) with
  | none =>
    simp [pick, h1', h2', h3', h4', h5', valid, parse_full h1' h2', hfull, hp, scalarsIn, renderOut]
  | some v =>
    have hb : v.build = [] := by simpa [buildGuard, hfull, hp] using h5'
    simp [pick, h1', h2', h3', h4', h5', valid, parse_full h1' h2', hfull, hp, scalarsIn, renderOut,
      versionText, with_build_nil v hb]

theorem then_eq {a b : Ordering} (h : a.then b = .eq) : a = .eq ∧ b = .eq := by
  cases a <;> simp_all [Ordering.then]

theorem then_congr {o x y : Ordering} (h : o = .eq → x = y) : o.then x = o.then y := by
  cases o <;> simp_all [Ordering.then]

theorem then_ne {o x : Ordering} (h : o ≠ .eq) : o.then x = o := by
  cases o <;> simp_all [Ordering.then]

theorem nat_self (a : Nat) : Fvdep.Semver.Compare.V1_0_0.nat a a = .eq := by
  simp [Fvdep.Semver.Compare.V1_0_0.nat]

theorem nat_eq {a b : Nat} (h : Fvdep.Semver.Compare.V1_0_0.nat a b = .eq) : a = b := by
  unfold Fvdep.Semver.Compare.V1_0_0.nat at h
  split at h
  · cases h
  · split at h
    · assumption
    · cases h

theorem chars_self : ∀ s : List Char, Fvdep.Semver.Compare.V1_0_0.chars s s = .eq
  | [] => rfl
  | c :: cs => by
    simp only [Fvdep.Semver.Compare.V1_0_0.chars, nat_self, chars_self cs]
    rfl

theorem chars_eq : ∀ s t : List Char, Fvdep.Semver.Compare.V1_0_0.chars s t = .eq → s = t
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [Fvdep.Semver.Compare.V1_0_0.chars] at h
  | _ :: _, [], h => by simp [Fvdep.Semver.Compare.V1_0_0.chars] at h
  | a :: as, b :: bs, h => by
    simp only [Fvdep.Semver.Compare.V1_0_0.chars] at h
    obtain ⟨hn, ht⟩ := then_eq h
    have hab : a = b := Char.ext (UInt32.toNat.inj (nat_eq hn))
    rw [hab, chars_eq as bs ht]

theorem ident_self (a : Ident) : Fvdep.Semver.Compare.V1_0_0.ident a a = .eq := by
  cases a with
  | num n => exact nat_self n
  | alnum s => exact chars_self s

theorem ident_eq {a b : Ident} (h : Fvdep.Semver.Compare.V1_0_0.ident a b = .eq) : a = b := by
  cases a <;> cases b <;> simp [Fvdep.Semver.Compare.V1_0_0.ident] at h
  · rw [nat_eq h]
  · rw [chars_eq _ _ h]

theorem preLoop_idents :
    ∀ (a b : List Ident),
      (∀ x y, firstDiff a b = some (.num x, .num y) → toDouble x ≠ toDouble y) →
        preLoop a b = Fvdep.Semver.Compare.V1_0_0.idents a b
  | [], [], _ => rfl
  | _ :: _, [], _ => rfl
  | [], _ :: _, _ => rfl
  | a :: as, b :: bs, h => by
    by_cases hab : a = b
    · subst hab
      have ih := preLoop_idents as bs (fun x y hf => h x y (by simp [firstDiff, hf]))
      simp [preLoop, Fvdep.Semver.Compare.V1_0_0.idents, ident_self, Ordering.then, ih]
    · have hne : Fvdep.Semver.Compare.V1_0_0.ident a b ≠ .eq := fun e => hab (ident_eq e)
      have hfd : firstDiff (a :: as) (b :: bs) = some (a, b) := by simp [firstDiff, hab]
      simp only [preLoop, hab, ite_false, Fvdep.Semver.Compare.V1_0_0.idents, then_ne hne]
      cases a <;> cases b <;> simp [compareIdent, Fvdep.Semver.Compare.V1_0_0.ident]
      rename_i x y
      exact fun e => absurd e (h x y hfd)

theorem preLoop_rounded :
    ∀ (a b : List Ident) (x y : Nat),
      firstDiff a b = some (.num x, .num y) → toDouble x = toDouble y → preLoop a b = .eq
  | [], _, _, _, h, _ => by simp [firstDiff] at h
  | _ :: _, [], _, _, h, _ => by simp [firstDiff] at h
  | a :: as, b :: bs, x, y, h, hd => by
    by_cases hab : a = b
    · subst hab
      have hf : firstDiff as bs = some (.num x, .num y) := by simpa [firstDiff] using h
      simp [preLoop, preLoop_rounded as bs x y hf hd]
    · have hf : (a, b) = (Ident.num x, Ident.num y) := by simpa [firstDiff, hab] using h
      simp only [Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      simp [preLoop, hab, compareIdent, hd]

theorem comparePre_pre (a b : List Ident)
    (h : ∀ x y, firstDiff a b = some (.num x, .num y) → toDouble x ≠ toDouble y) :
    comparePre a b = Fvdep.Semver.Compare.V1_0_0.pre a b := by
  match a, b with
  | [], [] => rfl
  | _ :: _, [] => rfl
  | [], _ :: _ => rfl
  | x :: xs, y :: ys => exact preLoop_idents (x :: xs) (y :: ys) h

theorem compareExact : Fvdep.Profiles.Npm.Semver.V1_0_0.compareExact := by
  intro p _
  rcases p with ⟨a, b⟩
  unfold expected
  by_cases hg : roundedGuard (a, b) = true
  · simp only [pick, hg, ite_true]
    show some (Fvdep.Profiles.Npm.Semver.V1_0_0.compare a b) = some .eq
    simp only [roundedGuard, Bool.and_eq_true, beq_iff_eq] at hg
    obtain ⟨⟨⟨hM, hm⟩, hp⟩, hr⟩ := hg
    split at hr
    · rename_i x y hfd
      have hd : toDouble x = toDouble y := by simpa using hr
      have hpre : comparePre a.pre b.pre = .eq := by
        match ha : a.pre, hb : b.pre with
        | [], _ => simp [ha, hb, firstDiff] at hfd
        | _ :: _, [] => simp [ha, hb, firstDiff] at hfd
        | u :: us, w :: ws =>
          rw [ha, hb] at hfd
          exact preLoop_rounded (u :: us) (w :: ws) x y hfd hd
      simp [Fvdep.Profiles.Npm.Semver.V1_0_0.compare, hM, hm, hp, nat_self, Ordering.then, hpre]
    · cases hr
  · have hg' : roundedGuard (a, b) = false := by simpa using hg
    simp only [pick, hg', Bool.false_eq_true, ite_false, pairIn, orderOut, Option.map_some]
    show
      some (Fvdep.Profiles.Npm.Semver.V1_0_0.compare a b) =
        some (Fvdep.Semver.Compare.V1_0_0.compare a b)
    congr 1
    unfold Fvdep.Profiles.Npm.Semver.V1_0_0.compare Fvdep.Semver.Compare.V1_0_0.compare
    apply then_congr
    intro hM
    apply then_congr
    intro hm
    apply then_congr
    intro hp
    apply comparePre_pre
    intro x y hfd hd
    have hM' := nat_eq hM
    have hm' := nat_eq hm
    have hp' := nat_eq hp
    simp [roundedGuard, hM', hm', hp', hfd, hd] at hg'

set_option maxRecDepth 16384 in
theorem tooLongClaim : Fvdep.Profiles.Npm.Semver.V1_0_0.tooLongClaim := by
  unfold Fvdep.Profiles.Npm.Semver.V1_0_0.tooLongClaim Witness
  decide

set_option maxRecDepth 16384 in
theorem unsafeCoreClaim : Fvdep.Profiles.Npm.Semver.V1_0_0.unsafeCoreClaim := by
  unfold Fvdep.Profiles.Npm.Semver.V1_0_0.unsafeCoreClaim Witness
  decide

set_option maxRecDepth 16384 in
theorem trimmedClaim : Fvdep.Profiles.Npm.Semver.V1_0_0.trimmedClaim := by
  unfold Fvdep.Profiles.Npm.Semver.V1_0_0.trimmedClaim Witness
  decide

set_option maxRecDepth 16384 in
theorem leadingVClaim : Fvdep.Profiles.Npm.Semver.V1_0_0.leadingVClaim := by
  unfold Fvdep.Profiles.Npm.Semver.V1_0_0.leadingVClaim Witness
  decide

set_option maxRecDepth 16384 in
theorem tooLongValidClaim : Fvdep.Profiles.Npm.Semver.V1_0_0.tooLongValidClaim := by
  unfold Fvdep.Profiles.Npm.Semver.V1_0_0.tooLongValidClaim Witness
  decide

set_option maxRecDepth 16384 in
theorem unsafeCoreValidClaim : Fvdep.Profiles.Npm.Semver.V1_0_0.unsafeCoreValidClaim := by
  unfold Fvdep.Profiles.Npm.Semver.V1_0_0.unsafeCoreValidClaim Witness
  decide

set_option maxRecDepth 16384 in
theorem trimmedValidClaim : Fvdep.Profiles.Npm.Semver.V1_0_0.trimmedValidClaim := by
  unfold Fvdep.Profiles.Npm.Semver.V1_0_0.trimmedValidClaim Witness
  decide

set_option maxRecDepth 16384 in
theorem leadingVValidClaim : Fvdep.Profiles.Npm.Semver.V1_0_0.leadingVValidClaim := by
  unfold Fvdep.Profiles.Npm.Semver.V1_0_0.leadingVValidClaim Witness
  decide

set_option maxRecDepth 16384 in
theorem buildClaim : Fvdep.Profiles.Npm.Semver.V1_0_0.buildClaim := by
  unfold Fvdep.Profiles.Npm.Semver.V1_0_0.buildClaim Witness
  have hp :
    Fvdep.Semver.Parse.V1_0_0.parse (scalars buildWitness) =
      some { major := 0, minor := 0, patch := 0, pre := [], build := [['0']] } := by
    decide
  have hf :
    full buildWitness =
      some { major := 0, minor := 0, patch := 0, pre := [], build := [['0']] } := by
    decide
  have hd : Fvdep.Semver.Parse.V1_0_0.decimal 0 = ['0'] := by
    unfold Fvdep.Semver.Parse.V1_0_0.decimal
    rfl
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp only [buildBehaviour, hf, scalarsIn, renderOut, hp, versionText, Option.map_some,
    Fvdep.Semver.Parse.V1_0_0.render, hd]
  decide

set_option maxRecDepth 16384 in
theorem roundedClaim : Fvdep.Profiles.Npm.Semver.V1_0_0.roundedClaim := by
  unfold Fvdep.Profiles.Npm.Semver.V1_0_0.roundedClaim Witness
  decide

end FvdepProofs.Profiles.Npm.Semver.V1_0_0

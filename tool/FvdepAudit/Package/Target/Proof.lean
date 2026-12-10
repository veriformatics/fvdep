import FvdepAudit.Package.Grammar.Proof
import FvdepCore.Package.Target

/-! U10 C1 (contract `docs/contracts/U10-profiles.md` C1): `ProfileRef.parse` accepts exactly the
texts `<id>` + `<id>@<x.y.z>` of a P2 id (`PackageIdText`) + a canonical entry version, each back to
its reference (claim `targetExact`). The key step: an id followed by `@` is no id (`<pkgver>` +
`<variant>` hold no `@`), so the whole-text reading never steals a versioned target. -/

namespace FvdepAudit.Package.Target.Proof

open FvdepCore.Ids FvdepCore.Package FvdepCore.Package.Grammar
open FvdepAudit.Package.Grammar.Spec FvdepAudit.Package.Grammar.Proof

theorem brk_prefix (sep : Char) :
    ∀ (a b : List Char), sep ∉ a → brk sep (a ++ b) = (a ++ (brk sep b).1, (brk sep b).2)
  | [], b, _ => by simp
  | c :: a, b, h => by
    have hc : (c == sep) = false := by
      simp only [beq_eq_false_iff_ne, ne_eq]
      exact fun e => h (e ▸ List.mem_cons_self)
    have ih := brk_prefix sep a b fun hm => h (List.mem_cons_of_mem _ hm)
    simp [brk, hc, ih]

theorem isKebab_at {cs : List Char} (h : '@' ∈ cs) : isKebab cs = false := by
  cases hk : isKebab cs
  · rfl
  · obtain ⟨parts, _, rfl, hp⟩ := (isKebab_iff _).mp hk
    refine absurd h (join_free '-' '@' (by decide) parts fun p hp' hm => ?_)
    have := (hp p hp').2 '@' hm
    simp [LowerAlnum, Lower, Dig, Char.le_def] at this

/-- An id followed by `@` + anything is no id. -/
theorem not_id_at {id : String} (h : isPackageId id = true) (x : List Char) :
    isPackageId (String.ofList (id.toList ++ '@' :: x)) = false := by
  obtain ⟨_, e, eco, scope, pkg, ver, var, hs, hel, heco, hsc, hpn, hpc, _, hvc, _⟩ :=
    (isPackageId_iff id).mp h
  have hcolon : ':' ∉ e :: eco := by
    intro hm
    rcases List.mem_cons.mp hm with he | hm
    · subst he
      simp [Lower, Char.le_def] at hel
    · have := heco _ hm
      simp [LowerAlnum, Lower, Dig, Char.le_def] at this
  have hat : '@' ∉ pkg := fun hm => by
    have := hpc _ hm
    simp [Alnum, Upper, Lower, Dig, Char.le_def] at this
  have hhash : '#' ∉ ver := fun hm => by
    have := hvc _ hm
    simp [Alnum, Upper, Lower, Dig, Char.le_def] at this
  have hun : ∀ T : List Char, unscoped (scope ++ pkg ++ '@' :: T) = pkg ++ '@' :: T := by
    intro T
    rcases hsc with rfl | rfl
    · obtain ⟨p, ps, rfl⟩ := List.exists_cons_of_ne_nil hpn
      have hp : (p == '@') = false := by
        have := hpc p List.mem_cons_self
        simp only [beq_eq_false_iff_ne, ne_eq]
        intro e
        subst e
        simp [Alnum, Upper, Lower, Dig, Char.le_def] at this
      simp [unscoped, hp]
    · simp [unscoped]
  have hlist :
    id.toList ++ '@' :: x =
      (e :: eco) ++ ':' :: (scope ++ pkg ++ '@' :: (ver ++ hashed var ++ '@' :: x)) := by
    rw [hs]
    simp [List.append_assoc]
  unfold isPackageId
  rw [String.toList_ofList, hlist, brk_append ':' (e :: eco) _ hcolon]
  simp only [hun, brk_append '@' pkg _ hat]
  cases var with
  | none =>
    have hb :
      brk '#' (ver ++ hashed none ++ '@' :: x) = (ver ++ '@' :: (brk '#' x).1, (brk '#' x).2) := by
      simp only [hashed, List.append_nil]
      rw [brk_prefix '#' ver _ hhash]
      simp [brk]
    have hat' : verChar '@' = false := by decide
    have hv : (ver ++ '@' :: (brk '#' x).1).all verChar = false := by
      rw [List.all_append, List.all_cons, hat']
      simp
    simp only [hb, hv, Bool.and_false, Bool.false_and]
  | some
    v =>
    have hb : brk '#' (ver ++ hashed (some v) ++ '@' :: x) = (ver, some (v ++ '@' :: x)) := by
      simp only [hashed, List.append_assoc, List.cons_append]
      exact brk_append '#' ver _ hhash
    have hk : isKebab (v ++ '@' :: x) = false :=
      isKebab_at (List.mem_append_right v List.mem_cons_self)
    simp only [hb, Option.all_some, hk, Bool.and_false]

theorem rough_chars {r : ProfileRef} (h : isPackageId r.id = true) :
    ProfileRef.rough r.chars = some r := by
  obtain ⟨id, v⟩ := r
  cases v with
  | none => simp [ProfileRef.rough, ProfileRef.chars, h]
  | some
    v =>
    simp only [ProfileRef.rough, ProfileRef.chars, not_id_at h, Bool.false_eq_true, ↓reduceIte]
    have hrev :
      (id.toList ++ '@' :: v.chars).reverse = v.chars.reverse ++ '@' :: id.toList.reverse := by simp
    have hfree : '@' ∉ v.chars.reverse := by simpa using EntryVersion.at_free v
    rw [hrev, brk_append '@' v.chars.reverse _ hfree]
    simp [h, EntryVersion.parseChars, EntryVersion.rough_chars, canon_some]

theorem rough_id {cs : List Char} {r : ProfileRef} (h : ProfileRef.rough cs = some r) :
    isPackageId r.id = true := by
  unfold ProfileRef.rough at h
  split at h
  · cases h
    assumption
  · split at h
    · split at h
      · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.mp h
        assumption
      · cases h
    · cases h

/-- The printed text of a reference, written apart. -/
theorem print_eq (r : ProfileRef) :
    toString r = r.version.elim r.id fun v => r.id ++ "@" ++ toString v := by
  obtain ⟨id, v⟩ := r
  cases v with
  | none => simp [toString, ProfileRef.chars]
  | some v =>
    apply String.ext
    simp [toString, ProfileRef.chars, Option.elim]

/-- U10 C1 `targetExact`: `parse` accepts exactly a P2 id, alone or followed by `@` + a canonical
entry version, each back to its reference (print ∘ parse = id on accepted text, parse ∘ print = id
on every reference with a P2 id). -/
theorem target_exact (s : String) (r : ProfileRef) :
    ProfileRef.parse s = some r ↔
      PackageIdText r.id ∧ s = r.version.elim r.id fun v => r.id ++ "@" ++ toString v := by
  rw [← print_eq]
  constructor
  · intro h
    have hp := canon_print h
    unfold ProfileRef.parse canon at h
    obtain ⟨hr, -⟩ := Option.filter_eq_some_iff.mp h
    refine ⟨(isPackageId_iff _).mp (rough_id hr), ?_⟩
    apply String.ext
    simp [toString, hp]
  · rintro ⟨hid, rfl⟩
    simp only [ProfileRef.parse, toString, String.toList_ofList,
      rough_chars ((isPackageId_iff _).mpr hid), canon_some]

end FvdepAudit.Package.Target.Proof

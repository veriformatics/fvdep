import FvdepAudit.Grow.Config.Spec

/-! S5 (contract `docs/contracts/U13-growth.md` S5, N2 `GrowConfigClaims`): `configOf` accepts
exactly the trees `ConfigS` describes, returning their settings; the file's read. -/

namespace FvdepAudit.Grow.Config.Proof

open FvdepCore.Grow FvdepAudit.Grow.Config.Spec
open FvdepCore.Scan.Toml (Value)

theorem memberCause_none (kv : String × Value) : memberCause kv = none ↔ MemberOkS kv := by
  rcases kv with ⟨k, v⟩
  unfold memberCause MemberOkS
  by_cases hk : k = "schema"
  · subst hk
    simp
  · have hb : (k == "schema") = false := by simpa using hk
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hk, false_or]
    cases hr : keyRule k with
    | none => simp
    | some r =>
      cases v with
      | int n =>
        simp only [Option.some.injEq, Value.int.injEq, exists_and_left, exists_eq_left']
        constructor
        · intro h
          split at h
          · rename_i hn
            exact ⟨n.toNat, by omega, by omega, by omega⟩
          · simp at h
        · rintro ⟨m, hm, h1, h2⟩
          subst hm
          simp only [ite_eq_left_iff, reduceCtorEq, imp_false, Decidable.not_not]
          omega
      | _ => simp

theorem findSome_none (kvs : List (String × Value)) :
    kvs.findSome? memberCause = none ↔ ∀ kv ∈ kvs, MemberOkS kv := by
  rw [List.findSome?_eq_none_iff]
  exact forall_congr' fun kv => imp_congr_right fun _ => memberCause_none kv

theorem settings_eq (kvs : List (String × Value)) : settingsOf kvs = settingsS kvs := rfl

/-- S5: `configOf` returns settings exactly for the trees `ConfigS` describes. -/
theorem config_ok (t : Value) (c : Config) : configOf t = .ok c ↔ ConfigS t c := by
  constructor
  · intro h
    unfold configOf at h
    split at h
    · rename_i kvs
      split at h
      · simp at h
      · rename_i hs
        split at h
        · simp at h
        · rename_i hf
          have hall := (findSome_none kvs).mp hf
          simp only at h
          split at h
          · simp at h
          · split at h
            · simp at h
            · rename_i ha hb
              simp only [Except.ok.injEq] at h
              subst h
              exact ⟨kvs, rfl, hs, hall, settings_eq kvs, by omega, by omega⟩
      · simp at h
    · simp at h
  · rintro ⟨kvs, rfl, hs, hall, rfl, h2, h3⟩
    have hf : kvs.findSome? memberCause = none := (findSome_none kvs).mpr hall
    have ha : ¬(settingsS kvs).daily < (settingsS kvs).attempt := by omega
    have hb : ¬(settingsS kvs).backoffMax < (settingsS kvs).backoff := by omega
    simp only [configOf, hs, hf, settings_eq, ha, hb, ↓reduceIte]

/-- S5: the read gives settings exactly for an absent file (every default) or bytes M reads to a
tree `ConfigS` describes. -/
theorem read_config_ok (path : String) (o : FvdepCore.Project.FileObs) (c : Config) :
    readConfig path o = .ok c ↔
      o = .absent ∧ c = Config.defaults ∨
        ∃ b t, o = .bytes b ∧ FvdepCore.Scan.Toml.read b = .ok t ∧ ConfigS t c := by
  cases o with
  | absent => simp [readConfig, eq_comm]
  | nonregular k =>
    simp only [readConfig, reduceCtorEq, false_and, false_or]; simp
  | tooLarge => simp [readConfig]
  | fault why => simp [readConfig]
  | bytes
    b =>
    simp only [readConfig, reduceCtorEq, false_and, false_or, FvdepCore.Project.FileObs.bytes.injEq]
    constructor
    · intro h
      split at h
      · simp at h
      · rename_i t ht
        split at h
        · rename_i c' hc
          simp only [ConfigRead.ok.injEq] at h
          subst h
          exact ⟨b, t, rfl, ht, (config_ok t _).mp hc⟩
        · simp at h
    · rintro ⟨b', t, rfl, ht, hc⟩
      simp only [ht, (config_ok t c).mpr hc]

/-- S5 (`configKeys`): the key table = `rulesS`. -/
theorem key_rules (k : String) (r : KeyRule) : keyRule k = some r ↔ (k, r) ∈ rulesS := by
  constructor
  · intro h
    unfold keyRule at h
    split at h <;> cases h <;> simp [rulesS]
  · intro h
    simp only [rulesS, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ <;>
      rfl

/-- S5 (`configReadIo`): the read is an `io` fault exactly for a link or a special file, a file past
the cap, or a fault. -/
theorem read_config_io (path : String) (o : FvdepCore.Project.FileObs) :
    (∃ d, readConfig path o = .io d) ↔
      (∃ k, o = .nonregular k) ∨ o = .tooLarge ∨ ∃ why, o = .fault why := by
  cases o with
  | absent => simp [readConfig]
  | nonregular k => simp [readConfig]
  | tooLarge => simp [readConfig]
  | fault why => simp [readConfig]
  | bytes
    b =>
    simp only [readConfig, reduceCtorEq, exists_false, or_self, iff_false, not_exists]
    intro d h
    split at h
    · cases h
    · split at h <;> cases h

end FvdepAudit.Grow.Config.Proof

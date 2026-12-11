import FvdepAudit.Oracle.Resolve.Spec
import FvdepAudit.Package.Target.Proof

/-! The oracle's entry resolution against its spec (contract `docs/contracts/U5b-oracle.md` E1–E5):
the target grammar's operations, the row, the coherence, E5's countdown = the spec's size, the
entry stage + its budget refusal, the signature stage + its type refusal. Headers = the ledger
statements. -/

namespace FvdepAudit.Oracle.Resolve.Proof

open Lean FvdepCore FvdepCore.Ids FvdepCore.Index FvdepCore.Index.Registry FvdepCore.Index.Rules
open FvdepCore.Index.Assemble FvdepCore.Oracle FvdepAudit.Oracle.Resolve.Spec

/-- E1: an operation target = exactly the printed `<id>@<x.y.z>` (U2 I4's canonical reference). -/
theorem target_op (s : String) (m : ModuleId) (v : EntryVersion) :
    Target.parse s = some (.op m v) ↔ toString (⟨m, some v⟩ : ModuleRef) = s := by
  unfold Target.parse
  constructor
  · intro h
    match hp : ModuleRef.parse s with
    | some ⟨m', some v'⟩ =>
      rw [hp] at h
      simp only [Option.some.injEq, Target.op.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ModuleRef.toString_parse hp
    | some ⟨_, none⟩ =>
      rw [hp] at h
      cases h
    | none =>
      rw [hp] at h
      dsimp only at h
      split at h <;> cases h
  · intro h
    subst h
    rw [ModuleRef.parse_toString]

/-- E1: a row the stage returns is the target's operation of the index. -/
theorem rowOf_listed (i : IndexFile) (m : ModuleId) (v : EntryVersion) (o : Operation) :
    rowOf i m v = some o → Listed i m v o := by
  intro h
  unfold rowOf at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hm, hp.1, hp.2⟩

/-- E1: no row exactly when the index lists no operation with the target's id + version. -/
theorem rowOf_none (i : IndexFile) (m : ModuleId) (v : EntryVersion) :
    rowOf i m v = none ↔ ∀ o, ¬Listed i m v o := by
  unfold rowOf Listed
  rw [List.find?_eq_none]
  constructor
  · intro h o ⟨hm, hid, hv⟩
    have := h o hm
    simp [hid, hv] at this
  · intro h o hm
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    intro hid hv
    exact h o ⟨hm, hid, hv⟩

/-- E2 over `libs` + `frame`: no failure exactly when every closure module has its source, the
toolchains agree + the row's digest = `h` of the frame. -/
theorem coherenceIn_none (h : ByteArray → String) (tc : String) (i : IndexFile) (libs : List Name)
    (frame : Facts → Name → ByteArray) (what digest : String) (M : Name) (srcs : List Src) :
    coherenceIn h tc i libs frame what digest M srcs = none ↔
      (∀ n ∈ closureIn (factsOf srcs) libs M, ∃ s ∈ srcs, nameOf s.module = n) ∧
        i.toolchain = trimText tc ∧ digest = h (frame (factsOf srcs) M) := by
  unfold coherenceIn
  cases hf :
    (closureIn (factsOf srcs) libs M).find? fun n => !srcs.any fun s => nameOf s.module == n with
  | some n =>
    have hp := List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    simp only [reduceCtorEq, false_iff, not_and]
    intro hall
    obtain ⟨s, hs, hn⟩ := hall n hm
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, beq_iff_eq] at hp
    exact absurd hn (hp s hs)
  | none =>
    have hall : ∀ n ∈ closureIn (factsOf srcs) libs M, ∃ s ∈ srcs, nameOf s.module = n := by
      intro n hn
      have := List.find?_eq_none.mp hf n hn
      simpa using this
    dsimp only
    rw [and_iff_right hall]
    by_cases h2 : i.toolchain = trimText tc
    · simp only [h2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
      by_cases h3 : digest = h (frame (factsOf srcs) M)
      · simp [h3]
      · have h3' : (h (frame (factsOf srcs) M) != digest) = true := by
          simpa [bne_iff_ne] using fun e => h3 e.symm
        simp [h3', h3]
    · have h2' : (i.toolchain != trimText tc) = true := by simpa [bne_iff_ne] using h2
      simp [h2', h2]

/-- E2: coherent exactly when the stage finds no failure. -/
theorem coherence_none (h : ByteArray → String) (tc : String) (i : IndexFile) (o : Operation)
    (M : Name) (srcs : List Src) : coherence h tc i o M srcs = none ↔ Coherent h tc i o M srcs :=
  coherenceIn_none h tc i [`Fvdep] entryFrame _ o.digest M srcs

theorem size_bvar_some {i : Nat} {env : List Expr} {v : Expr} (hv : env[i]? = some v) :
    size (.bvar i) env = 1 + size v (env.drop (i + 1)) := by
  rw [size.eq_def]
  dsimp only
  split <;> simp_all

theorem size_bvar_none {i : Nat} {env : List Expr} (hv : env[i]? = none) :
    size (.bvar i) env = 1 := by
  rw [size.eq_def]
  dsimp only
  split <;> simp_all

theorem within_bvar_some {k i : Nat} {env : List Expr} {v : Expr} (hv : env[i]? = some v) :
    within (k + 1) (.bvar i) env = within k v (env.drop (i + 1)) := by
  rw [within.eq_def]
  dsimp only
  split <;> simp_all

theorem within_bvar_none {k i : Nat} {env : List Expr} (hv : env[i]? = none) :
    within (k + 1) (.bvar i) env = some k := by
  rw [within.eq_def]
  dsimp only
  split <;> simp_all

theorem size_pos (e : Expr) (env : List Expr) : 0 < size e env := by
  cases e with
  | bvar i =>
    cases hv : env[i]? with
    | some v =>
      rw [size_bvar_some hv]
      omega
    | none =>
      rw [size_bvar_none hv]
      omega
  | _ =>
    rw [size.eq_def]
    dsimp only
    omega

/-- One node more on both sides. -/
theorem step_ite (n k : Nat) :
    (if n ≤ k then some (k - n) else none) =
      if 1 + n ≤ k + 1 then some (k + 1 - (1 + n)) else none := by
  by_cases h : n ≤ k
  · rw [ite_eq_left h, ite_eq_left (by omega)]
    congr 1
    omega
  · rw [ite_eq_right h, ite_eq_right (by omega)]

/-- E5: the countdown = the spec's size: the budget left, or `none` past it. -/
theorem within_eq (k : Nat) (e : Expr) (env : List Expr) :
    within k e env = if size e env ≤ k then some (k - size e env) else none := by
  have hp := size_pos e env
  match k, e with
  | 0, e => rw [within.eq_def, ite_eq_right (by omega)]
  | k + 1, .mdata d b =>
    have ih := within_eq k b env
    rw [within.eq_def, size.eq_def]
    dsimp only
    rw [ih]
    exact step_ite _ _
  | k + 1, .letE n t v b nd =>
    have ih := within_eq k b (v :: env)
    rw [within.eq_def, size.eq_def]
    dsimp only
    rw [ih]
    exact step_ite _ _
  | k + 1, .bvar i =>
    match hv : env[i]? with
    | some v =>
      have := env_le hv
      rw [within_bvar_some hv, size_bvar_some hv, within_eq k v (env.drop (i + 1))]
      exact step_ite _ _
    | none =>
      rw [within_bvar_none hv, size_bvar_none hv, ite_eq_left (by omega)]
      simp
  | k + 1, .app f a =>
    have ihf := within_eq k f env
    rw [within.eq_def, size.eq_def]
    dsimp only
    rw [ihf]
    by_cases hf : size f env ≤ k
    · rw [ite_eq_left hf]
      dsimp only
      rw [within_eq (k - size f env) a env]
      by_cases ha : size a env ≤ k - size f env
      · rw [ite_eq_left ha, ite_eq_left (by omega)]
        congr 1
        omega
      · rw [ite_eq_right ha, ite_eq_right (by omega)]
    · rw [ite_eq_right hf, ite_eq_right (by omega)]
  | k + 1, .fvar _ | k + 1, .mvar _ | k + 1, .sort _ | k + 1, .const _ _ | k + 1, .lam _ _ _ _ |
    k + 1, .forallE _ _ _ _ | k + 1, .lit _ | k + 1,
    .proj _ _ _ =>
    rw [within.eq_def, size.eq_def]
    dsimp only
    rw [ite_eq_left (by omega)]
    simp
termination_by sizeOf e + envSize env
decreasing_by all_goals (simp; omega)

/-- E5: the stage's countdown passes the budget exactly when the spec's size does. -/
theorem within_none (k : Nat) (e : Expr) (env : List Expr) :
    within k e env = none ↔ k < size e env := by
  rw [within_eq]
  by_cases h : size e env ≤ k
  · rw [ite_eq_left h]
    simp only [reduceCtorEq, false_iff]
    omega
  · rw [ite_eq_right h]
    simp only [true_iff]
    omega

/-- The countdown's `some` = within the budget. -/
theorem within_some {k : Nat} {e : Expr} {env : List Expr} {r : Nat} (h : within k e env = some r) :
    size e env ≤ k := by
  rw [within_eq] at h
  by_cases hs : size e env ≤ k
  · exact hs
  · rw [ite_eq_right hs] at h
    cases h

theorem within_isSome {k : Nat} {e : Expr} {env : List Expr} (h : size e env ≤ k) :
    within k e env = some (k - size e env) := by rw [within_eq, ite_eq_left h]

/-- E3 + E5: the entry stage yields `spec` exactly when the spec's checks all hold. -/
theorem entry_exact (budget : Nat) (m : ModuleId) (v : EntryVersion) (mods : List Name)
    (ds : List Export.Decl) (spec : Name) :
    entrySpec budget m v mods ds = .ok spec ↔ EntryOk budget m v mods ds spec := by
  unfold entrySpec EntryOk EntryDecl
  dsimp only
  constructor
  · intro h
    cases hd : ds.find? (fun x => x.name == .str (entryModule m v) "entry") with
    | none =>
      rw [hd] at h
      cases h
    | some d =>
      rw [hd] at h
      dsimp only at h
      obtain ⟨n, kind, lps, ty, value⟩ := d
      cases kind <;> cases value <;> dsimp only at h <;> try cases h
      rename_i val
      cases hw : within budget val [] with
      | none =>
        rw [hw] at h
        cases h
      | some r =>
        rw [hw] at h
        dsimp only at h
        cases hdec :
          decode noFacts rootModule moduleForm val [] [.str (entryModule m v) "entry"] with
        | error x =>
          rw [hdec] at h
          cases h
        | ok payload =>
          rw [hdec] at h
          dsimp only at h
          by_cases hid : ((entryOf (.entry (entryModule m v) payload)).id != toString m) = true
          · simp only [hid, ↓reduceIte] at h
            cases h
          · simp only [hid, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hver :
              ((entryOf (.entry (entryModule m v) payload)).version != toString v) = true
            · simp only [hver, ↓reduceIte] at h
              cases h
            · simp only [hver, Bool.false_eq_true, ↓reduceIte] at h
              generalize hs : (entryOf (.entry (entryModule m v) payload)).spec = sp at h
              cases sp with
              | str p fn =>
                dsimp only at h
                by_cases hpc :
                  (p == leanModule m v && FvdepCore.Manifest.isComponent fn.toList) = true
                · simp only [hpc, ↓reduceIte] at h
                  by_cases hm : mods.contains (leanModule m v) = true
                  · simp only [hm, ↓reduceIte, Except.ok.injEq] at h
                    subst h
                    simp only [Bool.and_eq_true, beq_iff_eq] at hpc
                    refine
                      ⟨⟨n, .defn, lps, ty, some val⟩, val, payload, rfl, rfl, rfl, within_some hw,
                        hdec, ?_, ?_, hs.symm, ⟨fn, by rw [hpc.1], hpc.2⟩, ?_⟩
                    · simpa [bne_iff_ne] using hid
                    · simpa [bne_iff_ne] using hver
                    · simpa using hm
                  · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
                    cases h
                · simp only [hpc, Bool.false_eq_true, ↓reduceIte] at h
                  cases h
              | anonymous =>
                dsimp only at h
                cases h
              | num p k =>
                dsimp only at h
                cases h
  · rintro ⟨d, val, payload, hd, hk, hv, hsz, hdec, hid, hver, hspec, ⟨fn, hfn, hcomp⟩, hm⟩
    rw [hd]
    dsimp only
    obtain ⟨n, kind, lps, ty, value⟩ := d
    dsimp only at hk hv
    subst hk
    subst hv
    dsimp only
    rw [within_isSome hsz]
    dsimp only
    rw [show
        decode noFacts rootModule moduleForm val [] [.str (entryModule m v) "entry"] = .ok payload
        from hdec]
    dsimp only
    have hid' : ((entryOf (.entry (entryModule m v) payload)).id != toString m) = false := by
      simpa [bne_iff_ne] using hid
    have hver' : ((entryOf (.entry (entryModule m v) payload)).version != toString v) = false := by
      simpa [bne_iff_ne] using hver
    simp only [hid', hver', Bool.false_eq_true, ↓reduceIte]
    rw [← hspec, hfn]
    dsimp only
    have hpc :
      (leanModule m v == leanModule m v && FvdepCore.Manifest.isComponent fn.toList) = true := by
      simp [hcomp]
    have hm' : mods.contains (leanModule m v) = true := by simpa using hm
    simp only [hpc, hm', ↓reduceIte]

/-- E5: the entry stage's budget refusal exactly when the spec's size passes the budget. -/
theorem entry_budget (budget : Nat) (m : ModuleId) (v : EntryVersion) (mods : List Name)
    (ds : List Export.Decl) :
    entrySpec budget m v mods ds = .error .budget ↔ EntryOver budget m v ds := by
  unfold entrySpec EntryOver EntryDecl
  dsimp only
  constructor
  · intro h
    cases hd : ds.find? (fun x => x.name == .str (entryModule m v) "entry") with
    | none =>
      rw [hd] at h
      cases h
    | some d =>
      rw [hd] at h
      dsimp only at h
      obtain ⟨n, kind, lps, ty, value⟩ := d
      cases kind <;> cases value <;> dsimp only at h <;> try cases h
      rename_i val
      cases hw : within budget val [] with
      | none => exact ⟨_, val, rfl, rfl, rfl, (within_none _ _ _).mp hw⟩
      | some r =>
        rw [hw] at h
        dsimp only at h
        cases hdec :
          decode noFacts rootModule moduleForm val [] [.str (entryModule m v) "entry"] with
        | error x =>
          rw [hdec] at h
          cases h
        | ok payload =>
          rw [hdec] at h
          dsimp only at h
          split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · split at h
                · split at h
                  · cases h
                  · cases h
                · cases h
              · cases h
  · rintro ⟨d, val, hd, hk, hv, hsz⟩
    rw [hd]
    obtain ⟨n, kind, lps, ty, value⟩ := d
    dsimp only at hk hv
    subst hk
    subst hv
    dsimp only
    rw [(within_none budget val []).mpr hsz]

/-- U8 C5 + U4 V5a: the ABI stage yields `r` exactly when the record's ABI field reads as `r`. -/
theorem entry_abi_exact (budget : Nat) (m : ModuleId) (v : EntryVersion) (mods : List Name)
    (ds : List Export.Decl) (r : Option (Name × Name)) :
    entryAbi budget m v mods ds = .ok r ↔ AbiOk budget m v mods ds r := by
  unfold entryAbi AbiOk EntryDecl
  dsimp only
  constructor
  · intro h
    cases hd : ds.find? (fun x => x.name == .str (entryModule m v) "entry") with
    | none =>
      rw [hd] at h
      cases h
    | some d =>
      rw [hd] at h
      dsimp only at h
      obtain ⟨n, kind, lps, ty, value⟩ := d
      cases kind <;> cases value <;> dsimp only at h <;> try cases h
      rename_i val
      cases hw : within budget val [] with
      | none =>
        rw [hw] at h
        cases h
      | some k =>
        rw [hw] at h
        dsimp only at h
        cases hdec :
          decode noFacts rootModule moduleForm val [] [.str (entryModule m v) "entry"] with
        | error x =>
          rw [hdec] at h
          cases h
        | ok payload =>
          rw [hdec] at h
          dsimp only at h
          refine
            ⟨⟨n, .defn, lps, ty, some val⟩, val, payload, rfl, rfl, rfl, within_some hw, hdec, ?_⟩
          generalize (entryOf (.entry (entryModule m v) payload)).abi = ab at h
          cases ab with
          | none =>
            cases h
            exact .inl ⟨rfl, rfl⟩
          | some a =>
            cases a with
            | anonymous => cases h
            | num p k => cases h
            | str P x =>
              dsimp only at h
              by_cases hm : mods.contains P = true
              · simp only [hm, ↓reduceIte, Except.ok.injEq] at h
                subst h
                exact .inr ⟨P, x, rfl, List.contains_iff_mem.mp hm, rfl⟩
              · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
                cases h
  · rintro ⟨d, val, payload, hd, hk, hv, hsz, hdec, hab⟩
    rw [hd]
    dsimp only
    obtain ⟨n, kind, lps, ty, value⟩ := d
    dsimp only at hk hv
    subst hk
    subst hv
    dsimp only
    rw [within_isSome hsz]
    dsimp only
    rw [show
        decode noFacts rootModule moduleForm val [] [.str (entryModule m v) "entry"] = .ok payload
        from hdec]
    dsimp only
    rcases hab with ⟨hn, rfl⟩ | ⟨P, x, hs, hm, rfl⟩
    · simp only [hn]
    · have hm' : mods.contains P = true := by simpa using hm
      simp only [hs, hm', ↓reduceIte]

/-- U8 C5 + E5: the ABI stage's budget refusal exactly when `<M>.entry`'s value passes the
budget. -/
theorem entry_abi_budget (budget : Nat) (m : ModuleId) (v : EntryVersion) (mods : List Name)
    (ds : List Export.Decl) :
    entryAbi budget m v mods ds = .error .budget ↔ EntryOver budget m v ds := by
  unfold entryAbi EntryOver EntryDecl
  dsimp only
  constructor
  · intro h
    cases hd : ds.find? (fun x => x.name == .str (entryModule m v) "entry") with
    | none =>
      rw [hd] at h
      cases h
    | some d =>
      rw [hd] at h
      dsimp only at h
      obtain ⟨n, kind, lps, ty, value⟩ := d
      cases kind <;> cases value <;> dsimp only at h <;> try cases h
      rename_i val
      cases hw : within budget val [] with
      | none => exact ⟨_, val, rfl, rfl, rfl, (within_none _ _ _).mp hw⟩
      | some k =>
        rw [hw] at h
        dsimp only at h
        cases hdec :
          decode noFacts rootModule moduleForm val [] [.str (entryModule m v) "entry"] with
        | error x =>
          rw [hdec] at h
          cases h
        | ok payload =>
          rw [hdec] at h
          dsimp only at h
          generalize (entryOf (.entry (entryModule m v) payload)).abi = ab at h
          cases ab with
          | none => cases h
          | some a =>
            cases a with
            | anonymous => cases h
            | num p k => cases h
            | str P x =>
              dsimp only at h
              by_cases hm : mods.contains P = true
              · simp only [hm, ↓reduceIte] at h
                cases h
              · simp only [hm, Bool.false_eq_true, ↓reduceIte] at h
                cases h
  · rintro ⟨d, val, hd, hk, hv, hsz⟩
    rw [hd]
    obtain ⟨n, kind, lps, ty, value⟩ := d
    dsimp only at hk hv
    subst hk
    subst hv
    dsimp only
    rw [(within_none budget val []).mpr hsz]

/-- U8 C5: every other refusal of the ABI stage = `inconsistent` (its text = tested
presentation). -/
theorem entry_abi_refuses (budget : Nat) (m : ModuleId) (v : EntryVersion) (mods : List Name)
    (ds : List Export.Decl) (w : Why) :
    entryAbi budget m v mods ds = .error w → w = .budget ∨ ∃ s, w = .inconsistent s := by
  unfold entryAbi
  intro h
  dsimp only at h
  split at h
  · cases h
    exact .inr ⟨_, rfl⟩
  · split at h
    · split at h
      · cases h
        exact .inl rfl
      · split at h
        · cases h
          exact .inr ⟨_, rfl⟩
        · split at h
          · cases h
          · split at h
            · split at h
              · cases h
              · cases h
                exact .inr ⟨_, rfl⟩
            · cases h
              exact .inr ⟨_, rfl⟩
    · cases h
      exact .inr ⟨_, rfl⟩

/-- E4: the signature stage yields `sig` exactly when the spec's checks hold. -/
theorem sig_exact (spec : Name) (ds : List Export.Decl) (sig : Protocol.Sig) :
    specSig spec ds = .ok sig ↔ SigOk spec ds sig := by
  unfold specSig SigOk
  cases hd : ds.find? (fun x => x.name == spec) with
  | none => simp
  | some d =>
    simp only [Option.some.injEq, exists_eq_left']
    by_cases hk : d.kind = .defn
    · simp only [hk, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
      cases hs : Protocol.sigOf d.type with
      | none => simp
      | some ar =>
        obtain ⟨args, r⟩ := ar
        obtain ⟨op, args', r'⟩ := sig
        simp only [Except.ok.injEq, Protocol.Sig.mk.injEq, Option.some.injEq, Prod.mk.injEq]
        have hf : fnOf spec = lastPart spec := by cases spec <;> rfl
        rw [hf]
        constructor
        · rintro ⟨rfl, rfl, rfl⟩
          exact ⟨⟨rfl, rfl⟩, rfl⟩
        · rintro ⟨⟨rfl, rfl⟩, rfl⟩
          exact ⟨rfl, rfl, rfl⟩
    · have : (d.kind != .defn) = true := by simpa [bne_iff_ne] using hk
      simp [this, hk]

/-- E4: the type refusal exactly when the spec is a definition whose type `sigOf` refuses. -/
theorem sig_refused (spec : Name) (ds : List Export.Decl) :
    specSig spec ds = .error .cannotCarry ↔ SigRefused spec ds := by
  unfold specSig SigRefused
  cases hd : ds.find? (fun x => x.name == spec) with
  | none => simp
  | some d =>
    simp only [Option.some.injEq, exists_eq_left']
    by_cases hk : d.kind = .defn
    · simp only [hk, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
      cases Protocol.sigOf d.type <;> simp
    · have : (d.kind != .defn) = true := by simpa [bne_iff_ne] using hk
      simp [this, hk]

/-- U5b E2 + U8 C3: K2's discovery read as facts = `factsOfS` written apart over the sources'
fields. -/
theorem factsOf_exact (srcs : List Src) : factsOf srcs = factsOfS srcs := rfl

/-! ## U10 C4: a profile target -/

/-- U10 C1 + C4: a profile target = exactly a text no operation reference reads, printed as a P2
id + `@` + a canonical entry version. -/
theorem target_profile (s p : String) (v : EntryVersion) :
    Target.parse s = some (.profile p v) ↔
      ModuleRef.parse s = none ∧
        FvdepAudit.Package.Grammar.Spec.PackageIdText p ∧ s = p ++ "@" ++ toString v := by
  unfold Target.parse
  constructor
  · intro h
    match hm : ModuleRef.parse s with
    | some ⟨m, some v'⟩ =>
      rw [hm] at h
      cases h
    | some ⟨_, none⟩ =>
      rw [hm] at h
      cases h
    | none =>
      rw [hm] at h
      dsimp only at h
      match hr : Package.ProfileRef.parse s with
      | some ⟨p', some v'⟩ =>
        rw [hr] at h
        simp only [Option.some.injEq, Target.profile.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hp, hs⟩ := (FvdepAudit.Package.Target.Proof.target_exact s ⟨p', some v'⟩).mp hr
        exact ⟨rfl, hp, hs⟩
      | some ⟨_, none⟩ =>
        rw [hr] at h
        cases h
      | none =>
        rw [hr] at h
        cases h
  · rintro ⟨hm, hp, hs⟩
    have hr : Package.ProfileRef.parse s = some ⟨p, some v⟩ :=
      (FvdepAudit.Package.Target.Proof.target_exact s ⟨p, some v⟩).mpr ⟨hp, hs⟩
    rw [hm]
    simp only [hr]

/-- U10 C4: a row the stage returns is the target's profile entry in `index.json`. -/
theorem profileRowOf_listed (i : IndexFile) (p : String) (v : EntryVersion) (r : ProfileRow) :
    profileRowOf i p v = some r → ProfileListed i p v r := by
  intro h
  unfold profileRowOf at h
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨hm, hp.1, hp.2⟩

/-- U10 C4: no row exactly when `index.json` lists no profile entry with the target's id + version
(schema 1: none). -/
theorem profileRowOf_none (i : IndexFile) (p : String) (v : EntryVersion) :
    profileRowOf i p v = none ↔ ∀ r, ¬ProfileListed i p v r := by
  unfold profileRowOf ProfileListed
  rw [List.find?_eq_none]
  constructor
  · intro h r ⟨hm, hid, hv⟩
    have := h r hm
    simp [hid, hv] at this
  · intro h r hm
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    intro hid hv
    exact h r ⟨hm, hid, hv⟩

/-- U10 C4's E2: the profile's coherence exactly when the stage finds no failure. -/
theorem profileCoherence_none (h : ByteArray → String) (tc : String) (i : IndexFile)
    (r : ProfileRow) (M : Name) (srcs : List Src) :
    profileCoherence h tc i r M srcs = none ↔ ProfileCoherent h tc i r M srcs :=
  coherenceIn_none h tc i profileLibs profileFrame _ r.digest M srcs

theorem pairwise2_nil {α β : Type} (R : α → β → Prop) (bs : List β) :
    Pairwise2 R [] bs ↔ bs = [] := by cases bs <;> simp [Pairwise2]

theorem pairwise2_cons {α β : Type} (R : α → β → Prop) (a : α) (as : List α) (bs : List β) :
    Pairwise2 R (a :: as) bs ↔ ∃ b bs', bs = b :: bs' ∧ R a b ∧ Pairwise2 R as bs' := by
  cases bs with
  | nil => simp [Pairwise2]
  | cons b bs' =>
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨b, bs', rfl, h2 (a, b) (by simp), ?_, fun p hp => h2 p (by simp [hp])⟩
      simpa using h1
    · rintro ⟨b'', bs'', he, hr, h1, h2⟩
      simp only [List.cons.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      refine ⟨by simp [h1], fun p hp => ?_⟩
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hr
      · exact h2 p hp

theorem allPairs_iff {α β : Type} (f : α → β → Bool) :
    ∀ (as : List α) (bs : List β),
      allPairs f as bs = true ↔ Pairwise2 (fun a b => f a b = true) as bs
  | [], bs => by
    rw [pairwise2_nil]
    cases bs <;> simp [allPairs]
  | a :: as, bs => by
    rw [pairwise2_cons]
    cases bs with
    | nil => simp [allPairs]
    | cons b
      bs' =>
      simp only [allPairs, Bool.and_eq_true, allPairs_iff f as bs', List.cons.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨b, bs', ⟨rfl, rfl⟩, h1, h2⟩
      · rintro ⟨_, _, ⟨rfl, rfl⟩, h1, h2⟩
        exact ⟨h1, h2⟩

theorem pairwise2_congr {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b ↔ S a b) :
    ∀ (as : List α) (bs : List β), Pairwise2 R as bs ↔ Pairwise2 S as bs := by
  intro as bs
  unfold Pairwise2
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p hp => (h p.1 p.2).mp (h2 p hp)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun p hp => (h p.1 p.2).mpr (h2 p hp)⟩

theorem sameName_iff (n : Name) (s : String) : sameName n s = true ↔ PlainAs n s := by
  simp [sameName, PlainAs]

theorem sameDev_iff (r : DevRow) (d : ProfileDev) : sameDev r d = true ↔ DevSame r d := by
  simp only [sameDev, DevSame, Bool.and_eq_true, beq_iff_eq, sameName_iff, and_assoc]

theorem sameOp_iff (r : OpRow) (o : ProfileOp) : sameOp r o = true ↔ OpSame r o := by
  simp only [sameOp, OpSame, Bool.and_eq_true, beq_iff_eq, sameName_iff, allPairs_iff, and_assoc]
  rw [pairwise2_congr sameDev_iff]

/-- U10 C4's E3: the projection check holds exactly when the decoded entry's represented fields =
the row's (`EntrySame`, written apart). -/
theorem sameEntry_iff (r : ProfileRow) (e : ProfileEntry) :
    sameEntry r e = true ↔ EntrySame r e := by
  simp only [sameEntry, EntrySame, Bool.and_eq_true, beq_iff_eq, allPairs_iff, and_assoc]
  rw [pairwise2_congr sameOp_iff]

/-- U10 C4's E3 + E5: the profile entry stage yields `e` exactly when the entry decodes to `e`
whose projection = the row. -/
theorem profileEntry_exact (budget : Nat) (r : ProfileRow) (M : Name) (ds : List Export.Decl)
    (e : ProfileEntry) : profileEntry budget r M ds = .ok e ↔ ProfileEntryOk budget r M ds e := by
  unfold profileEntry ProfileEntryOk ProfileDecoded
  dsimp only
  constructor
  · intro h
    cases hd : ds.find? (fun x => x.name == .str M "entry") with
    | none =>
      rw [hd] at h
      cases h
    | some d =>
      rw [hd] at h
      dsimp only at h
      obtain ⟨n, kind, lps, ty, value⟩ := d
      cases kind <;> cases value <;> dsimp only at h <;> try cases h
      rename_i val
      cases hw : within budget val [] with
      | none =>
        rw [hw] at h
        cases h
      | some k =>
        rw [hw] at h
        dsimp only at h
        cases hdec : decode noFacts rootModule profileForm val [] [.str M "entry"] with
        | error x =>
          rw [hdec] at h
          cases h
        | ok payload =>
          rw [hdec] at h
          dsimp only at h
          by_cases hs : sameEntry r (profileOf (.entry M payload)) = true
          · simp only [hs, ↓reduceIte, Except.ok.injEq] at h
            subst h
            exact
              ⟨payload, ⟨⟨n, .defn, lps, ty, some val⟩, val, rfl, rfl, rfl, within_some hw, hdec⟩,
                rfl, (sameEntry_iff _ _).mp hs⟩
          · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
            cases h
  · rintro ⟨payload, ⟨d, val, hd, hk, hv, hsz, hdec⟩, rfl, hsame⟩
    rw [hd]
    obtain ⟨n, kind, lps, ty, value⟩ := d
    dsimp only at hk hv
    subst hk
    subst hv
    dsimp only
    rw [within_isSome hsz]
    dsimp only
    rw [show decode noFacts rootModule profileForm val [] [.str M "entry"] = .ok payload from hdec]
    dsimp only
    simp only [(sameEntry_iff _ _).mpr hsame, ↓reduceIte]

/-- U10 C4's E3: the incoherence refusal exactly when the entry decodes to a record whose
projection differs from the row. -/
theorem profileEntry_incoherent (budget : Nat) (r : ProfileRow) (M : Name) (ds : List Export.Decl) :
    profileEntry budget r M ds = .error .incoherent ↔
      ∃ payload,
        ProfileDecoded budget M ds payload ∧ ¬EntrySame r (profileOf (.entry M payload)) := by
  unfold profileEntry ProfileDecoded
  dsimp only
  constructor
  · intro h
    cases hd : ds.find? (fun x => x.name == .str M "entry") with
    | none =>
      rw [hd] at h
      cases h
    | some d =>
      rw [hd] at h
      dsimp only at h
      obtain ⟨n, kind, lps, ty, value⟩ := d
      cases kind <;> cases value <;> dsimp only at h <;> try cases h
      rename_i val
      cases hw : within budget val [] with
      | none =>
        rw [hw] at h
        cases h
      | some k =>
        rw [hw] at h
        dsimp only at h
        cases hdec : decode noFacts rootModule profileForm val [] [.str M "entry"] with
        | error x =>
          rw [hdec] at h
          cases h
        | ok payload =>
          rw [hdec] at h
          dsimp only at h
          by_cases hs : sameEntry r (profileOf (.entry M payload)) = true
          · simp only [hs, ↓reduceIte] at h
            cases h
          · exact
              ⟨payload, ⟨⟨n, .defn, lps, ty, some val⟩, val, rfl, rfl, rfl, within_some hw, hdec⟩,
                fun hsame => hs ((sameEntry_iff _ _).mpr hsame)⟩
  · rintro ⟨payload, ⟨d, val, hd, hk, hv, hsz, hdec⟩, hn⟩
    rw [hd]
    obtain ⟨n, kind, lps, ty, value⟩ := d
    dsimp only at hk hv
    subst hk
    subst hv
    dsimp only
    rw [within_isSome hsz]
    dsimp only
    rw [show decode noFacts rootModule profileForm val [] [.str M "entry"] = .ok payload from hdec]
    dsimp only
    have hs : sameEntry r (profileOf (.entry M payload)) = false := by
      cases hb : sameEntry r (profileOf (.entry M payload)) with
      | false => rfl
      | true => exact absurd ((sameEntry_iff _ _).mp hb) hn
    simp only [hs, Bool.false_eq_true, ↓reduceIte]

/-- U10 C4: an operation's partition exactly when its model's checks hold. -/
theorem modelPart_ok (ds : List Export.Decl) (o : ProfileOp) (p : Part) :
    modelPart ds o = .ok p ↔ PartOk ds o p := by
  unfold modelPart PartOk
  cases hd : ds.find? (fun x => x.name == o.model) with
  | none => simp
  | some d =>
    simp only [Option.some.injEq, exists_eq_left']
    by_cases hk : d.kind = .defn
    · simp only [hk, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, true_and]
      cases hs : Protocol.sigOf d.type with
      | none => simp
      | some ar =>
        obtain ⟨args, rt⟩ := ar
        obtain ⟨⟨op, args', rt'⟩, fn, stage⟩ := p
        simp only [Except.ok.injEq, Part.mk.injEq, Protocol.Sig.mk.injEq, Option.some.injEq,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
          exact ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
        · rintro ⟨⟨rfl, rfl⟩, rfl, rfl, rfl⟩
          exact ⟨⟨rfl, rfl, rfl⟩, rfl, rfl⟩
    · have : (d.kind != .defn) = true := by simpa [bne_iff_ne] using hk
      simp [this, hk]

/-- U10 C4: every operation's partition (record order) exactly when each operation's model checks
hold for its partition, pairwise. -/
theorem modelParts_ok (ds : List Export.Decl) :
    ∀ (ops : List ProfileOp) (parts : List Part),
      modelParts ds ops = .ok parts ↔ Pairwise2 (PartOk ds) ops parts
  | [], parts => by
    rw [pairwise2_nil]
    cases parts <;> simp [modelParts]
  | o :: os, parts => by
    rw [pairwise2_cons]
    simp only [modelParts]
    cases h1 : modelPart ds o with
    | error w =>
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      intro p ps _ hp
      rw [(modelPart_ok ds o p).mpr hp] at h1
      cases h1
    | ok p =>
      have hp := (modelPart_ok ds o p).mp h1
      cases h2 : modelParts ds os with
      | error w =>
        simp only [reduceCtorEq, false_iff, not_exists, not_and]
        intro p' ps _ hp' hps
        rw [(modelParts_ok ds os ps).mpr hps] at h2
        cases h2
      | ok ps =>
        have hps := (modelParts_ok ds os ps).mp h2
        simp only [Except.ok.injEq]
        constructor
        · rintro rfl
          exact ⟨p, ps, rfl, hp, hps⟩
        · rintro ⟨p', ps', rfl, hp', hps'⟩
          have e1 : modelPart ds o = .ok p' := (modelPart_ok ds o p').mpr hp'
          have e2 : modelParts ds os = .ok ps' := (modelParts_ok ds os ps').mpr hps'
          rw [h1] at e1
          rw [h2] at e2
          cases e1
          cases e2
          rfl

/-- U10 C4's E5: the profile entry stage's budget refusal exactly when `<M>.entry`'s expanded size
passes the budget (`ProfileEntryOver`). -/
theorem profileEntry_budget (budget : Nat) (r : ProfileRow) (M : Name) (ds : List Export.Decl) :
    profileEntry budget r M ds = .error (.why .budget) ↔ ProfileEntryOver budget M ds := by
  unfold profileEntry ProfileEntryOver
  dsimp only
  constructor
  · intro h
    cases hd : ds.find? (fun x => x.name == .str M "entry") with
    | none =>
      rw [hd] at h
      cases h
    | some d =>
      rw [hd] at h
      dsimp only at h
      obtain ⟨n, kind, lps, ty, value⟩ := d
      cases kind <;> cases value <;> dsimp only at h <;> try cases h
      rename_i val
      cases hw : within budget val [] with
      | none => exact ⟨_, val, rfl, rfl, rfl, (within_none _ _ _).mp hw⟩
      | some k =>
        rw [hw] at h
        dsimp only at h
        cases hdec : decode noFacts rootModule profileForm val [] [.str M "entry"] with
        | error x =>
          rw [hdec] at h
          cases h
        | ok payload =>
          rw [hdec] at h
          dsimp only at h
          split at h
          · cases h
          · cases h
  · rintro ⟨d, val, hd, hk, hv, hsz⟩
    rw [hd]
    obtain ⟨n, kind, lps, ty, value⟩ := d
    dsimp only at hk hv
    subst hk
    subst hv
    dsimp only
    rw [(within_none budget val []).mpr hsz]

theorem firstOccS_congr :
    ∀ (ns s1 s2 : List Name), (∀ x, x ∈ s1 ↔ x ∈ s2) → firstOccS s1 ns = firstOccS s2 ns
  | [], _, _, _ => rfl
  | n :: ns, s1, s2, h => by
    by_cases hn : n ∈ s1
    · have h2 : n ∈ s2 := (h n).1 hn
      simp only [firstOccS, hn, h2, ↓reduceIte]
      exact firstOccS_congr ns s1 s2 h
    · have h2 : n ∉ s2 := fun m => hn ((h n).2 m)
      simp only [firstOccS, hn, h2, ↓reduceIte]
      rw [firstOccS_congr ns (n :: s1) (n :: s2) (fun x => by simp [h x])]

theorem modelRoots_fold :
    ∀ (ops : List ProfileOp) (acc : List Name),
      ops.foldl (fun acc o => if acc.contains o.model then acc else acc ++ [o.model]) acc =
        acc ++ firstOccS acc (ops.map (·.model))
  | [], acc => by simp [firstOccS]
  | o :: os, acc => by
    simp only [List.foldl_cons, List.map_cons]
    by_cases hc : acc.contains o.model = true
    · have hm : o.model ∈ acc := List.contains_iff_mem.mp hc
      simp only [hc, ↓reduceIte, firstOccS, hm]
      exact modelRoots_fold os acc
    · have hm : o.model ∉ acc := fun m => hc (List.contains_iff_mem.mpr m)
      simp only [hc, Bool.false_eq_true, ↓reduceIte, firstOccS, hm]
      rw [modelRoots_fold os (acc ++ [o.model]), List.append_assoc, List.singleton_append,
        firstOccS_congr _ (acc ++ [o.model]) (o.model :: acc) (fun x => by simp [or_comm])]

/-- U10 C4: the models export's roots = every operation's model, its first occurrence alone, in
record order (`firstOccS`, written apart). -/
theorem modelRoots_exact (ops : List ProfileOp) :
    modelRoots ops = firstOccS [] (ops.map (·.model)) := by
  unfold modelRoots
  rw [modelRoots_fold ops []]
  simp

theorem modelPart_error (ds : List Export.Decl) (o : ProfileOp) (w : ProfileWhy) :
    modelPart ds o = .error w ↔ PartRefused ds o w := by
  unfold modelPart PartRefused
  cases hf : ds.find? (fun x => x.name == o.model) with
  | none =>
    simp only [Except.error.injEq, true_and, reduceCtorEq, false_and, exists_false, or_false]
    exact eq_comm
  | some d =>
    by_cases hk : d.kind = .defn
    · have hb : (d.kind != .defn) = false := by simp [hk]
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      cases hs : Protocol.sigOf d.type with
      | none =>
        simp only [Except.error.injEq]
        constructor
        · rintro rfl
          exact Or.inr (Or.inr ⟨d, rfl, hk, hs, rfl⟩)
        · rintro (⟨h, _⟩ | ⟨d', h, hk', _⟩ | ⟨d', _, _, _, rfl⟩)
          · cases h
          · cases h
            exact absurd hk hk'
          · rfl
      | some x =>
        obtain ⟨args, rt⟩ := x
        simp only [reduceCtorEq, false_iff]
        rintro (⟨h, _⟩ | ⟨d', h, hk', _⟩ | ⟨d', h, _, hs', _⟩)
        · cases h
        · cases h
          exact hk' hk
        · cases h
          rw [hs] at hs'
          cases hs'
    · have hb : (d.kind != .defn) = true := by simpa [bne_iff_ne] using hk
      simp only [hb, ↓reduceIte, Except.error.injEq]
      constructor
      · rintro rfl
        exact Or.inr (Or.inl ⟨d, rfl, hk, rfl⟩)
      · rintro (⟨h, _⟩ | ⟨d', _, _, rfl⟩ | ⟨d', h, hk', _⟩)
        · cases h
        · rfl
        · cases h
          exact absurd hk' hk

/-- U10 C4: the partitions refused exactly when the first refused operation (record order) is
`PartRefused` + every earlier one's partition built (`PartsRefused`, written apart). -/
theorem modelParts_error (ds : List Export.Decl) :
    ∀ (ops : List ProfileOp) (w : ProfileWhy), modelParts ds ops = .error w ↔ PartsRefused ds ops w
  | [], w => by
    simp only [modelParts, reduceCtorEq, false_iff]
    rintro ⟨pre, o, post, parts, h, _, _⟩
    cases pre <;> simp at h
  | o :: os, w => by
    simp only [modelParts]
    cases h1 : modelPart ds o with
    | error w1 =>
      simp only [Except.error.injEq]
      constructor
      · rintro rfl
        exact ⟨[], o, os, [], rfl, (pairwise2_nil _ _).mpr rfl, (modelPart_error ds o w1).mp h1⟩
      · rintro ⟨pre, o', post, parts, h, hp, hr⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have := (modelPart_error ds o w).mpr hr
          rw [h1] at this
          cases this
          rfl
        | cons x pre' =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, _⟩ := h
          obtain ⟨p, ps, _, hp1, _⟩ := (pairwise2_cons _ _ _ _).mp hp
          rw [(modelPart_ok ds _ p).mpr hp1] at h1
          cases h1
    | ok p =>
      have hp := (modelPart_ok ds o p).mp h1
      cases h2 : modelParts ds os with
      | error w2 =>
        simp only [Except.error.injEq]
        constructor
        · rintro rfl
          obtain ⟨pre, o', post, parts, h, hpre, hr⟩ := (modelParts_error ds os w2).mp h2
          exact
            ⟨o :: pre, o', post, p :: parts, by simp [h],
              (pairwise2_cons _ _ _ _).mpr ⟨p, parts, rfl, hp, hpre⟩, hr⟩
        · rintro ⟨pre, o', post, parts, h, hpre, hr⟩
          cases pre with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have := (modelPart_error ds o w).mpr hr
            rw [h1] at this
            cases this
          | cons x pre' =>
            simp only [List.cons_append, List.cons.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨p', ps, rfl, _, hps⟩ := (pairwise2_cons _ _ _ _).mp hpre
            have :=
              (modelParts_error ds (pre' ++ o' :: post) w).mpr ⟨pre', o', post, ps, rfl, hps, hr⟩
            rw [h2] at this
            cases this
            rfl
      | ok ps =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨pre, o', post, parts, h, hpre, hr⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have := (modelPart_error ds o w).mpr hr
          rw [h1] at this
          cases this
        | cons x pre' =>
          simp only [List.cons_append, List.cons.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨p', ps', rfl, _, hps⟩ := (pairwise2_cons _ _ _ _).mp hpre
          have :=
            (modelParts_error ds (pre' ++ o' :: post) w).mpr ⟨pre', o', post, ps', rfl, hps, hr⟩
          rw [h2] at this
          cases this

end FvdepAudit.Oracle.Resolve.Proof

import FvdepAudit.Scan.Toml.Proof.Store
import FvdepAudit.Scan.Toml.Proof.Value

/-! The document reader (`docLoop`, `read`) against `TomlP`, `DepthOK` + the table rules (M1–M5,
B2): `read` returns a tree exactly when `Spec.Doc` derives it from the bytes (`tomlExact`). -/

namespace FvdepAudit.Scan.Toml.Proof

open FvdepCore.Scan.Toml
open FvdepAudit.Scan.Toml.Spec

/-! ## Heads + lengths -/

/-- A key's first character opens no other line form: no comment, line end or header. -/
theorem keyHead_ne {c : Char} (h : IsBare c ∨ c = '"' ∨ c = '\'') :
    c ≠ '#' ∧ c ≠ '\n' ∧ c ≠ '\r' ∧ c ≠ '[' := by
  rcases h with h | rfl | rfl
  · have hb := (isBare_iff c).2 h
    simp only [isBare, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e <;> exact absurd hb (by decide)
  · decide
  · decide

theorem keyP_head {cs rest : List Char} {k : String} (h : KeyP cs k rest) :
    ∃ c r, cs = c :: r ∧ (IsBare c ∨ c = '"' ∨ c = '\'') := by
  cases h with
  | bare hb hs _ =>
    cases hb with
    | stop _ => exact absurd rfl hs
    | more hc _ => exact ⟨_, _, rfl, .inl hc⟩
  | str hs =>
    rcases strP_head hs with e | e
    · exact ⟨_, _, cons_of_head e, .inr (.inl rfl)⟩
    · exact ⟨_, _, cons_of_head e, .inr (.inr rfl)⟩

theorem keyPathP_head {cs rest : List Char} {ks : List String} (h : KeyPathP cs ks rest) :
    ∃ c r, cs = c :: r ∧ (IsBare c ∨ c = '"' ∨ c = '\'') := by
  cases h with
  | one hk _ _ => exact keyP_head hk
  | more hk _ _ _ => exact keyP_head hk

/-- Each key of a path takes ≥ 1 character. -/
theorem keyPathP_length {cs rest : List Char} {ks : List String} (h : KeyPathP cs ks rest) :
    ks.length + rest.length ≤ cs.length := by
  induction h with
  | one hk hw _ =>
    have := keyP_length hk
    have := wsP_length hw
    simp only [List.length_cons, List.length_nil]
    omega
  | more hk hw hw' _ ih =>
    have := keyP_length hk
    have := wsP_length hw
    have := wsP_length hw'
    simp only [List.length_cons] at *
    omega

theorem optCommentP_length {cs rest : List Char} (h : OptCommentP cs rest) :
    rest.length ≤ cs.length := by
  cases h with
  | none _ => exact Nat.le_refl _
  | some hc =>
    have := commentP_length hc
    simp only [List.length_cons]
    omega

theorem newlineP_length {r r' : List Char} (h : NewlineP r r') : r'.length < r.length := by
  cases h <;> simp only [List.length_cons] <;> omega

theorem exprP_length {cs rest : List Char} {o : Option Stmt} (h : ExprP cs o rest) :
    rest.length ≤ cs.length := by
  cases h with
  | blank hw ho =>
    have := wsP_length hw
    have := optCommentP_length ho
    omega
  | kv hw hkv hw2 ho =>
    have := wsP_length hw
    have := keyvalP_length hkv
    have := wsP_length hw2
    have := optCommentP_length ho
    omega
  | table hw hw1 hkp hw3 ho =>
    have := wsP_length hw
    have := wsP_length hw1
    have := keyPathP_length hkp
    have := wsP_length hw3
    have := optCommentP_length ho
    simp only [List.length_cons] at *
    omega
  | aot hw hw1 hkp hw3 ho =>
    have := wsP_length hw
    have := wsP_length hw1
    have := keyPathP_length hkp
    have := wsP_length hw3
    have := optCommentP_length ho
    simp only [List.length_cons] at *
    omega

/-- A statement takes ≥ 1 character. -/
theorem exprP_some_length {cs rest : List Char} {x : Stmt} (h : ExprP cs (some x) rest) :
    rest.length < cs.length := by
  cases h with
  | kv hw hkv hw2 ho =>
    have := wsP_length hw
    have := keyvalP_length hkv
    have := wsP_length hw2
    have := optCommentP_length ho
    omega
  | table hw hw1 hkp hw3 ho =>
    have := wsP_length hw
    have := wsP_length hw1
    have := keyPathP_length hkp
    have := wsP_length hw3
    have := optCommentP_length ho
    simp only [List.length_cons] at *
    omega
  | aot hw hw1 hkp hw3 ho =>
    have := wsP_length hw
    have := wsP_length hw1
    have := keyPathP_length hkp
    have := wsP_length hw3
    have := optCommentP_length ho
    simp only [List.length_cons] at *
    omega

/-! ## Line pieces -/

/-- What ends a statement's line may follow a value: blanks, a comment, a line end or the end. -/
theorem delim_of_lineTail {r rest : List Char} (h : LineTail r rest) : delim r = true := by
  obtain ⟨q1, q2, hw, ho, hl⟩ := h
  cases hw with
  | skip hc _ => simp only [delim, (isWs_iff _).2 hc, Bool.true_or]
  | stop _ =>
    cases ho with
    | some _ => simp [delim]
    | none _ =>
      rcases hl with ⟨rfl, _⟩ | hl
      · rfl
      · cases hl <;> simp [delim]

theorem noHash {c : Char} {r : List Char} (h : c ≠ '#') : ∀ x ∈ (c :: r).head?, x ≠ '#' := by
  intro x hx
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
  subst hx
  exact h

theorem noQuote_bracket (r : List Char) : NoQuote (']' :: r) := by
  intro c hc
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hc
  subst hc
  decide

/-- Blanks never start at `[`. -/
theorem wsP_bracket {r1 r2 : List Char} (h : WsP r1 r2) (e : r1.head? = some '[') : r2 = r1 := by
  cases h with
  | stop _ => rfl
  | skip hc _ =>
    simp only [List.head?_cons, Option.some.injEq] at e
    subst e
    exact absurd ((isWs_iff '[').2 hc) (by decide)

theorem closer_true {r1 r2 : List Char} (h : closer true r1 = some r2) : r1 = ']' :: ']' :: r2 := by
  unfold closer at h
  split at h <;> simp_all

theorem closer_false {r1 r2 : List Char} (h : closer false r1 = some r2) : r1 = ']' :: r2 := by
  unfold closer at h
  split at h <;> simp_all

/-! ## The loop's end -/

theorem docLoop_nil {f : Nat} {st st' : Store} {t D : Nat} (h : docLoop f st t D [] = .ok st') :
    st' = st := by
  cases f with
  | zero => simp [docLoop, stop] at h
  | succ f =>
    simp only [docLoop, skipWs, Except.ok.injEq] at h
    exact h.symm

theorem docLoop_nil_ok {f : Nat} (st : Store) (t D : Nat) (hf : 0 < f) :
    docLoop f st t D [] = .ok st := by
  cases f with
  | zero => omega
  | succ f => simp only [docLoop, skipWs]

/-! ## Statements against the store -/

theorem fold_one {s s1 : State} {x : Stmt} (h : applyS s x = some s1) :
    [x].foldlM applyS s = some s1 := by
  rw [List.foldlM_cons, h]
  rfl

theorem foldlM_cons_some {s s' : State} {x : Stmt} {rest : List Stmt}
    (h : (x :: rest).foldlM applyS s = some s') :
    ∃ s1, applyS s x = some s1 ∧ rest.foldlM applyS s1 = some s' := by
  rw [List.foldlM_cons] at h
  cases hx : applyS s x with
  | none =>
    rw [hx] at h
    cases h
  | some s1 =>
    rw [hx] at h
    exact ⟨s1, rfl, h⟩

theorem applyS_kv {st : Store} (hi : StoreInv st) {t : Nat} {k : String} (v : Value)
    (hn : (tabAt st t).find? k = none) :
    applyS ⟨absStore st, t⟩ (.kv k v) = some ⟨absStore (st.modify t (·.add k (.val v))), t⟩ := by
  simp only [applyS, entryAt_abs hi, hn, Option.map_none, abs_add]
  rfl

theorem applyS_kv_some {st : Store} (hi : StoreInv st) {t : Nat} {k : String} {v : Value}
    {s1 : State} (h : applyS ⟨absStore st, t⟩ (.kv k v) = some s1) :
    (tabAt st t).find? k = none ∧ s1 = ⟨absStore (st.modify t (·.add k (.val v))), t⟩ := by
  cases hx : (tabAt st t).find? k with
  | none =>
    rw [applyS_kv hi v hx] at h
    exact ⟨rfl, (Option.some.inj h).symm⟩
  | some x => simp [applyS, entryAt_abs hi, hx] at h

theorem header_ok {st st1 : Store} (hi : StoreInv st) {p : List String} {t1 : Nat}
    {final : Store → Nat → String → String → Except String (Store × Nat)}
    {last : List Spec.Table → Nat → String → Option (List Spec.Table × Nat)}
    (hf : ∀ st t k name, StoreInv st → Refines (final st t k name) (last (absStore st) t k))
    (h : header st p final = .ok (st1, t1)) :
    headerS (absStore st) p last = some (absStore st1, t1) ∧ StoreInv st1 := by
  have hr := header_refines hi p hf
  rw [h] at hr
  exact refines_ok.1 hr

theorem header_some {st : Store} (hi : StoreInv st) {p : List String} {q : List Spec.Table × Nat}
    {final : Store → Nat → String → String → Except String (Store × Nat)}
    {last : List Spec.Table → Nat → String → Option (List Spec.Table × Nat)}
    (hf : ∀ st t k name, StoreInv st → Refines (final st t k name) (last (absStore st) t k))
    (h : headerS (absStore st) p last = some q) :
    ∃ st1 t1, header st p final = .ok (st1, t1) ∧ q = (absStore st1, t1) ∧ StoreInv st1 := by
  have hr := header_refines hi p hf
  cases hh : header st p final with
  | error e =>
    rw [hh] at hr
    rw [refines_error.1 hr] at h
    cases h
  | ok r =>
    obtain ⟨st1, t1⟩ := r
    rw [hh] at hr
    obtain ⟨hs, hi1⟩ := refines_ok.1 hr
    rw [hs] at h
    exact ⟨st1, t1, rfl, (Option.some.inj h).symm, hi1⟩

theorem applyS_table_ok {st st1 : Store} (hi : StoreInv st) (t : Nat) {p : List String} {t1 : Nat}
    (h : header st p defineTable = .ok (st1, t1)) :
    applyS ⟨absStore st, t⟩ (.table p) = some ⟨absStore st1, t1⟩ ∧ StoreInv st1 := by
  obtain ⟨hs, hi1⟩ :=
    header_ok (final := defineTable) (last := defineS) hi
      (fun _ _ _ _ hs => define_refines hs _ _ _) h
  refine ⟨?_, hi1⟩
  simp only [applyS, hs, Option.map_some]

theorem applyS_aot_ok {st st1 : Store} (hi : StoreInv st) (t : Nat) {p : List String} {t1 : Nat}
    (h : header st p appendAot = .ok (st1, t1)) :
    applyS ⟨absStore st, t⟩ (.aot p) = some ⟨absStore st1, t1⟩ ∧ StoreInv st1 := by
  obtain ⟨hs, hi1⟩ :=
    header_ok (final := appendAot) (last := appendS) hi (fun _ _ _ _ hs => append_refines hs _ _ _)
      h
  refine ⟨?_, hi1⟩
  simp only [applyS, hs, Option.map_some]

theorem applyS_table_some {st : Store} (hi : StoreInv st) {t : Nat} {p : List String} {s1 : State}
    (h : applyS ⟨absStore st, t⟩ (.table p) = some s1) :
    ∃ st1 t1, header st p defineTable = .ok (st1, t1) ∧ s1 = ⟨absStore st1, t1⟩ ∧ StoreInv st1 := by
  simp only [applyS, Option.map_eq_some_iff] at h
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨st1, t1, hh, rfl, hi1⟩ :=
    header_some (final := defineTable) (last := defineS) hi
      (fun _ _ _ _ hs => define_refines hs _ _ _) hq
  exact ⟨st1, t1, hh, rfl, hi1⟩

theorem applyS_aot_some {st : Store} (hi : StoreInv st) {t : Nat} {p : List String} {s1 : State}
    (h : applyS ⟨absStore st, t⟩ (.aot p) = some s1) :
    ∃ st1 t1, header st p appendAot = .ok (st1, t1) ∧ s1 = ⟨absStore st1, t1⟩ ∧ StoreInv st1 := by
  simp only [applyS, Option.map_eq_some_iff] at h
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨st1, t1, hh, rfl, hi1⟩ :=
    header_some (final := appendAot) (last := appendS) hi
      (fun _ _ _ _ hs => append_refines hs _ _ _) hq
  exact ⟨st1, t1, hh, rfl, hi1⟩

/-! ## Soundness: an accepted document has a derivation -/

/-- One line read (`he` up to its line end `hl`), then the loop on the rest: a derivation of the
whole, given the rest's (`ih`) when a line end follows. -/
theorem step_sound {cs q r' : List Char} {o : Option Stmt} {st st1 st' : Store} {t t1 d d1 f : Nat}
    (he : ExprP cs o q) (hl : LineEnd q r')
    (happ : o.toList.foldlM applyS ⟨absStore st, t⟩ = some ⟨absStore st1, t1⟩)
    (hdo : ∀ rest, DepthOK d1 rest → DepthOK d (o.toList ++ rest))
    (h : docLoop f st1 t1 (d1 + 1) r' = .ok st')
    (ih :
      ∃ (stmts : List Stmt) (t' : Nat),
        TomlP r' stmts ∧
          DepthOK d1 stmts ∧ stmts.foldlM applyS ⟨absStore st1, t1⟩ = some ⟨absStore st', t'⟩) :
    ∃ (stmts : List Stmt) (t' : Nat),
      TomlP cs stmts ∧
        DepthOK d stmts ∧ stmts.foldlM applyS ⟨absStore st, t⟩ = some ⟨absStore st', t'⟩ := by
  rcases hl with ⟨rfl, rfl⟩ | hn
  · obtain rfl := docLoop_nil h
    have hd := hdo [] trivial
    rw [List.append_nil] at hd
    exact ⟨o.toList, t1, .last he, hd, happ⟩
  · obtain ⟨stmts, t', ht, hdk, hf⟩ := ih
    refine ⟨o.toList ++ stmts, t', .more he hn ht, hdo stmts hdk, ?_⟩
    rw [List.foldlM_append, happ]
    exact hf

theorem docLoop_sound :
    ∀ (fuel : Nat) (st : Store) (t d : Nat) (cs : List Char) {st' : Store},
      StoreInv st →
        d + 1 ≤ 64 →
        docLoop fuel st t (d + 1) cs = .ok st' →
        ∃ (stmts : List Stmt) (t' : Nat),
          TomlP cs stmts ∧
            DepthOK d stmts ∧ stmts.foldlM applyS ⟨absStore st, t⟩ = some ⟨absStore st', t'⟩
  | 0, _, _, _, _, _, _, _, h => by simp [docLoop, stop] at h
  | f + 1, st, t, d, cs, st', hi, hd, h => by
    have hw := skipWs_sound cs
    simp only [docLoop] at h
    generalize skipWs cs = s at h hw
    cases s with
    | nil =>
      simp only [Except.ok.injEq] at h
      subst h
      exact ⟨[], t, .last (o := none) (.blank hw (.none (by simp))), trivial, rfl⟩
    | cons c r =>
      simp only at h
      by_cases h1 : c = '#'
      · subst h1
        simp only [beq_self_eq_true, ↓reduceIte] at h
        cases hm : comment r with
        | error e => simp [hm] at h
        | ok r1 =>
          simp only [hm] at h
          cases hl : lineEnd r1 with
          | error e => simp [hl] at h
          | ok r2 =>
            simp only [hl] at h
            exact
              step_sound (st1 := st) (t1 := t) (d1 := d) (.blank hw (.some (comment_sound hm)))
                (lineEnd_sound hl) rfl (fun _ hr => hr) h (docLoop_sound f st t d r2 hi hd h)
      by_cases h2 : c = '\n'
      · subst h2
        simp only [beq_iff_eq, h1, ↓reduceIte] at h
        exact
          step_sound (st1 := st) (t1 := t) (d1 := d) (.blank hw (.none (noHash h1))) (.inr .lf) rfl
            (fun _ hr => hr) h (docLoop_sound f st t d r hi hd h)
      by_cases h3 : c = '\r'
      · subst h3
        simp only [beq_iff_eq, h1, h2, ↓reduceIte] at h
        by_cases h5 : r.head? = some '\n'
        · obtain ⟨r', rfl⟩ : ∃ r', r = '\n' :: r' := ⟨r.tail, cons_of_head h5⟩
          simp only [List.head?_cons, List.tail_cons, ↓reduceIte] at h
          exact
            step_sound (st1 := st) (t1 := t) (d1 := d) (.blank hw (.none (noHash h1))) (.inr .crlf)
              rfl (fun _ hr => hr) h (docLoop_sound f st t d r' hi hd h)
        · simp [h5, stop] at h
      by_cases h4 : c = '['
      · subst h4
        simp only [beq_iff_eq, h1, h2, h3, ↓reduceIte] at h
        by_cases ha : r.head? = some '['
        · obtain ⟨r', rfl⟩ : ∃ r', r = '[' :: r' := ⟨r.tail, cons_of_head ha⟩
          simp only [List.head?_cons, List.tail_cons, beq_self_eq_true, ↓reduceIte] at h
          cases hk : keyPath (f + 1) (skipWs r') [] with
          | error e => simp [hk] at h
          | ok pr =>
            obtain ⟨path, r1⟩ := pr
            simp only [hk] at h
            cases hc : closer true r1 with
            | none => simp [hc, stop] at h
            | some r2 =>
              simp only [hc] at h
              cases hh : header st path appendAot with
              | error e => simp [hh, stop] at h
              | ok q =>
                obtain ⟨st1, t1⟩ := q
                simp only [hh] at h
                by_cases hlen : path.length + 1 ≤ maxDepth
                · simp only [hlen, ↓reduceIte] at h
                  cases he : eol r2 with
                  | error e => simp [he] at h
                  | ok r3 =>
                    simp only [he] at h
                    obtain ⟨ks, hkp, hks⟩ := keyPath_sound _ _ _ hk
                    simp only [List.reverse_nil, List.nil_append] at hks
                    subst hks
                    obtain ⟨q1, q2, hq1, hq2, hl⟩ := eol_sound he
                    obtain ⟨happ, hi1⟩ := applyS_aot_ok hi t hh
                    have hlen' : path.length + 1 ≤ 64 := hlen
                    rw [closer_true hc] at hkp
                    exact
                      step_sound (.aot hw (skipWs_sound r') hkp hq1 hq2) hl (fold_one happ)
                        (fun _ hr => ⟨by omega, hr⟩) h
                        (docLoop_sound f st1 t1 path.length r3 hi1 hlen' h)
                · simp [hlen, stop] at h
        · have ha' : (r.head? == some '[') = false := by simp [ha]
          simp only [ha, ha', ↓reduceIte] at h
          cases hk : keyPath (f + 1) (skipWs r) [] with
          | error e => simp [hk] at h
          | ok pr =>
            obtain ⟨path, r1⟩ := pr
            simp only [hk] at h
            cases hc : closer false r1 with
            | none => simp [hc, stop] at h
            | some r2 =>
              simp only [hc] at h
              cases hh : header st path defineTable with
              | error e => simp [hh, stop] at h
              | ok q =>
                obtain ⟨st1, t1⟩ := q
                simp only [hh] at h
                by_cases hlen : path.length + 1 ≤ maxDepth
                · simp only [hlen, ↓reduceIte] at h
                  cases he : eol r2 with
                  | error e => simp [he] at h
                  | ok r3 =>
                    simp only [he] at h
                    obtain ⟨ks, hkp, hks⟩ := keyPath_sound _ _ _ hk
                    simp only [List.reverse_nil, List.nil_append] at hks
                    subst hks
                    obtain ⟨q1, q2, hq1, hq2, hl⟩ := eol_sound he
                    obtain ⟨happ, hi1⟩ := applyS_table_ok hi t hh
                    have hlen' : path.length + 1 ≤ 64 := hlen
                    rw [closer_false hc] at hkp
                    exact
                      step_sound (.table hw (skipWs_sound r) hkp hq1 hq2) hl (fold_one happ)
                        (fun _ hr => ⟨by omega, hr⟩) h
                        (docLoop_sound f st1 t1 path.length r3 hi1 hlen' h)
                · simp [hlen, stop] at h
      simp only [beq_iff_eq, h1, h2, h3, h4, ↓reduceIte] at h
      cases hk : key (c :: r) with
      | error e => simp [hk] at h
      | ok pr =>
        obtain ⟨k, r1⟩ := pr
        simp only [hk] at h
        have hw1 := skipWs_sound r1
        generalize skipWs r1 = q at h hw1
        by_cases hdot : q.head? = some '.'
        · simp [hdot, stop] at h
        simp only [hdot, ↓reduceIte] at h
        by_cases hdup : ((tabAt st t).find? k).isSome = true
        · simp [hdup, stop] at h
        simp only [hdup] at h
        by_cases heq : q.head? = some '='
        · obtain ⟨q', rfl⟩ : ∃ q', q = '=' :: q' := ⟨q.tail, cons_of_head heq⟩
          simp only [List.head?_cons, List.tail_cons, ↓reduceIte] at h
          cases hv : value (2 * (f + 1)) (maxDepth - (d + 1)) true (skipWs q') with
          | error e => simp [hv] at h
          | ok pv =>
            obtain ⟨v, r3⟩ := pv
            simp only [hv] at h
            cases he : eol r3 with
            | error e => simp [he] at h
            | ok r4 =>
              simp only [he] at h
              have hfind : (tabAt st t).find? k = none := by
                cases hx : (tabAt st t).find? k with
                | none => rfl
                | some _ => simp [hx] at hdup
              obtain ⟨hvp, hvd⟩ := value_sound hv
              have hvd' : vdepth v ≤ 64 - (d + 1) := hvd
              obtain ⟨q1, q2, hq1, hq2, hl⟩ := eol_sound he
              exact
                step_sound (.kv hw (.mk (key_sound hk) hw1 (skipWs_sound q') hvp) hq1 hq2) hl
                  (fold_one (applyS_kv hi v hfind)) (fun _ hr => ⟨by omega, hr⟩) h
                  (docLoop_sound f (st.modify t (·.add k (.val v))) t d r4
                    (storeInv_modify hi (tabInv_add (hi t) hfind _)) hd h)
        · simp [heq, stop] at h

/-! ## Completeness: a derivation is accepted -/

theorem blank_end {cs : List Char} (he : ExprP cs none []) (f : Nat) (st : Store) (t D : Nat)
    (hf : cs.length < f + 1) : docLoop (f + 1) st t D cs = .ok st := by
  cases he with
  | blank hw ho =>
    cases ho with
    | none _ => simp only [docLoop, skipWs_complete hw]
    | some hc =>
      have := wsP_length hw
      simp only [List.length_cons] at this
      simp only [docLoop, skipWs_complete hw, beq_self_eq_true, ↓reduceIte, comment_complete hc,
        lineEnd_complete (.inl ⟨rfl, rfl⟩)]
      exact docLoop_nil_ok st t D (by omega)

theorem blank_nl {cs r r' : List Char} (he : ExprP cs none r) (hn : NewlineP r r') (f : Nat)
    (st : Store) (t D : Nat) : docLoop (f + 1) st t D cs = docLoop f st t D r' := by
  cases he with
  | blank hw ho =>
    cases ho with
    | none _ =>
      have n1 : ('\n' : Char) ≠ '#' := by decide
      have n2 : ('\r' : Char) ≠ '#' := by decide
      have n3 : ('\r' : Char) ≠ '\n' := by decide
      cases hn with
      | lf => simp only [docLoop, skipWs_complete hw, beq_iff_eq, n1, ↓reduceIte]
      | crlf =>
        simp only [docLoop, skipWs_complete hw, beq_iff_eq, n2, n3, ↓reduceIte, List.head?_cons,
          List.tail_cons]
    | some hc =>
      simp only [docLoop, skipWs_complete hw, beq_self_eq_true, ↓reduceIte, comment_complete hc,
        lineEnd_complete (.inr hn)]

theorem kv_step {cs rest rest' : List Char} {k : String} {v : Value}
    (he : ExprP cs (some (.kv k v)) rest) (hl : LineEnd rest rest') {f : Nat} {st : Store}
    {t D : Nat} (hn : (tabAt st t).find? k = none) (hv : vdepth v ≤ maxDepth - D)
    (hf : cs.length < f + 1) :
    docLoop (f + 1) st t D cs = docLoop f (st.modify t (·.add k (.val v))) t D rest' := by
  cases he with
  | kv hw hkv hw2 ho =>
    cases hkv with
    | mk hk hq hq2 hval =>
      obtain ⟨c, r, rfl, hc⟩ := keyP_head hk
      obtain ⟨h1, h2, h3, h4⟩ := keyHead_ne hc
      have l1 := wsP_length hw
      have l2 := keyP_length hk
      have l3 := wsP_length hq
      have l4 := wsP_length hq2
      simp only [List.length_cons] at l1 l2 l3
      have hval' :=
        value_complete (fuel := 2 * (f + 1)) hval (delim_of_lineTail ⟨_, _, hw2, ho, hl⟩) hv
          (by omega)
      have hkey := key_complete hk (noQuote_of_ws hq (by decide) (by decide))
      have e1 : ('=' : Char) ≠ '.' := by decide
      simp only [docLoop, skipWs_complete hw, beq_iff_eq, h1, h2, h3, h4, ↓reduceIte, hkey,
        skipWs_complete hq, List.head?_cons, Option.some.injEq, e1, hn, Option.isSome_none,
        Bool.false_eq_true, List.tail_cons, skipWs_complete hq2, hval',
        eol_complete ⟨_, _, hw2, ho, hl⟩]

theorem table_step {cs rest rest' : List Char} {p : List String}
    (he : ExprP cs (some (.table p)) rest) (hl : LineEnd rest rest') {f : Nat} {st st1 : Store}
    {t t1 D : Nat} (hh : header st p defineTable = .ok (st1, t1)) (hp : p.length + 1 ≤ maxDepth)
    (hf : cs.length < f + 1) :
    docLoop (f + 1) st t D cs = docLoop f st1 t1 (p.length + 1) rest' := by
  cases he with
  | @table r1 r2 r3 r4 _ _ hw hw1 hkp hw3
    ho =>
    obtain ⟨c, r, hr, hc⟩ := keyPathP_head hkp
    have hna : ¬r1.head? = some '[' := by
      intro e
      have e2 := wsP_bracket hw1 e
      rw [← e2, hr] at e
      simp only [List.head?_cons, Option.some.injEq] at e
      exact (keyHead_ne hc).2.2.2 e
    have hna' : (r1.head? == some '[') = false := by simp [hna]
    have n1 : ('[' : Char) ≠ '#' := by decide
    have n2 : ('[' : Char) ≠ '\n' := by decide
    have n3 : ('[' : Char) ≠ '\r' := by decide
    have l1 := wsP_length hw
    have l2 := wsP_length hw1
    simp only [List.length_cons] at l1
    have hkp' := keyPath_complete hkp (noQuote_bracket _) (f + 1) [] (by omega)
    simp only [List.reverse_nil, List.nil_append] at hkp'
    simp only [docLoop, skipWs_complete hw, beq_iff_eq, n1, n2, n3, ↓reduceIte, hna',
      skipWs_complete hw1, hkp', closer, Bool.false_eq_true, hh, hp,
      eol_complete ⟨_, _, hw3, ho, hl⟩]

theorem aot_step {cs rest rest' : List Char} {p : List String} (he : ExprP cs (some (.aot p)) rest)
    (hl : LineEnd rest rest') {f : Nat} {st st1 : Store} {t t1 D : Nat}
    (hh : header st p appendAot = .ok (st1, t1)) (hp : p.length + 1 ≤ maxDepth)
    (hf : cs.length < f + 1) :
    docLoop (f + 1) st t D cs = docLoop f st1 t1 (p.length + 1) rest' := by
  cases he with
  | aot hw hw1 hkp hw3 ho =>
    have n1 : ('[' : Char) ≠ '#' := by decide
    have n2 : ('[' : Char) ≠ '\n' := by decide
    have n3 : ('[' : Char) ≠ '\r' := by decide
    have l1 := wsP_length hw
    have l2 := wsP_length hw1
    simp only [List.length_cons] at l1
    have hkp' := keyPath_complete hkp (noQuote_bracket _) (f + 1) [] (by omega)
    simp only [List.reverse_nil, List.nil_append] at hkp'
    simp only [docLoop, skipWs_complete hw, beq_iff_eq, n1, n2, n3, ↓reduceIte, List.head?_cons,
      List.tail_cons, beq_self_eq_true, skipWs_complete hw1, hkp', closer, hh, hp,
      eol_complete ⟨_, _, hw3, ho, hl⟩]

theorem docLoop_complete {cs : List Char} {stmts : List Stmt} (h : TomlP cs stmts) :
    ∀ (fuel : Nat) (st : Store) (t d : Nat) {s' : State},
      StoreInv st →
        cs.length < fuel →
        DepthOK d stmts →
        stmts.foldlM applyS ⟨absStore st, t⟩ = some s' →
        ∃ st', docLoop fuel st t (d + 1) cs = .ok st' ∧ absStore st' = s'.tables := by
  induction h with
  | @last cs o he =>
    intro fuel st t d s' hi hf hd hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    cases o with
    | none =>
      have e : s' = ⟨absStore st, t⟩ := (Option.some.inj hs).symm
      subst e
      exact ⟨st, blank_end he f st t (d + 1) hf, rfl⟩
    | some x =>
      have hpos := exprP_some_length he
      simp only [List.length_nil] at hpos
      obtain ⟨s1, h1, h2⟩ := foldlM_cons_some (x := x) (rest := []) hs
      have e : s' = s1 := (Option.some.inj h2).symm
      subst e
      cases x with
      | kv k v =>
        obtain ⟨hd1, _⟩ := hd
        obtain ⟨hfind, rfl⟩ := applyS_kv_some hi h1
        have hv : vdepth v ≤ maxDepth - (d + 1) := show vdepth v ≤ 64 - (d + 1) by omega
        rw [kv_step he (.inl ⟨rfl, rfl⟩) hfind hv hf]
        exact ⟨_, docLoop_nil_ok _ _ _ (by omega), rfl⟩
      | table p =>
        obtain ⟨hd1, _⟩ := hd
        obtain ⟨st1, t1, hh, rfl, _⟩ := applyS_table_some hi h1
        have hp : p.length + 1 ≤ maxDepth := show p.length + 1 ≤ 64 by omega
        rw [table_step he (.inl ⟨rfl, rfl⟩) hh hp hf]
        exact ⟨_, docLoop_nil_ok _ _ _ (by omega), rfl⟩
      | aot p =>
        obtain ⟨hd1, _⟩ := hd
        obtain ⟨st1, t1, hh, rfl, _⟩ := applyS_aot_some hi h1
        have hp : p.length + 1 ≤ maxDepth := show p.length + 1 ≤ 64 by omega
        rw [aot_step he (.inl ⟨rfl, rfl⟩) hh hp hf]
        exact ⟨_, docLoop_nil_ok _ _ _ (by omega), rfl⟩
  | @more cs r r' o rest he hn _ ih =>
    intro fuel st t d s' hi hf hd hs
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have lr := exprP_length he
    have ln := newlineP_length hn
    cases o with
    | none =>
      rw [blank_nl he hn f st t (d + 1)]
      exact ih f st t d hi (by omega) hd hs
    | some x =>
      obtain ⟨s1, h1, h2⟩ := foldlM_cons_some (x := x) (rest := rest) hs
      cases x with
      | kv k v =>
        obtain ⟨hd1, hd2⟩ := hd
        obtain ⟨hfind, rfl⟩ := applyS_kv_some hi h1
        have hv : vdepth v ≤ maxDepth - (d + 1) := show vdepth v ≤ 64 - (d + 1) by omega
        rw [kv_step he (.inr hn) hfind hv hf]
        exact
          ih f (st.modify t (·.add k (.val v))) t d (storeInv_modify hi (tabInv_add (hi t) hfind _))
            (by omega) hd2 h2
      | table p =>
        obtain ⟨hd1, hd2⟩ := hd
        obtain ⟨st1, t1, hh, rfl, hi1⟩ := applyS_table_some hi h1
        have hp : p.length + 1 ≤ maxDepth := show p.length + 1 ≤ 64 by omega
        rw [table_step he (.inr hn) hh hp hf]
        exact ih f st1 t1 p.length hi1 (by omega) hd2 h2
      | aot p =>
        obtain ⟨hd1, hd2⟩ := hd
        obtain ⟨st1, t1, hh, rfl, hi1⟩ := applyS_aot_some hi h1
        have hp : p.length + 1 ≤ maxDepth := show p.length + 1 ≤ 64 by omega
        rw [aot_step he (.inr hn) hh hp hf]
        exact ih f st1 t1 p.length hi1 (by omega) hd2 h2

/-! ## The bytes -/

theorem decode_iff {b : ByteArray} {cs : List Char} :
    FvdepCore.Scan.decode b = some cs ↔ cs.utf8Encode = b := by
  constructor
  · intro h
    simp only [FvdepCore.Scan.decode, Option.map_eq_some_iff] at h
    obtain ⟨a, ha, rfl⟩ := h
    have hs : b.utf8Decode?.isSome = true := by
      rw [ha]; rfl
    obtain ⟨l, rfl⟩ := ByteArray.isSome_utf8Decode?_iff.1 hs
    rw [List.utf8Decode?_utf8Encode, Option.some.injEq] at ha
    subst ha
    simp
  · rintro rfl
    simp [FvdepCore.Scan.decode]

/-- M1 (`decodeExact`): `decode` returns the characters exactly when they encode to the bytes
(strict UTF-8). -/
theorem decodeExact :
    ∀ (b : ByteArray) (cs : List Char), FvdepCore.Scan.decode b = some cs ↔ cs.utf8Encode = b :=
  fun _ _ => decode_iff

/-- M (`tomlExact`): `read` returns a tree exactly when `Spec.Doc` derives it from the bytes. -/
theorem tomlExact :
    ∀ (b : ByteArray) (t : Value), FvdepCore.Scan.Toml.read b = .ok t ↔ Spec.Doc b t := by
  intro b t
  constructor
  · intro h
    unfold FvdepCore.Scan.Toml.read at h
    cases hd : FvdepCore.Scan.decode b with
    | none => simp [hd] at h
    | some cs =>
      simp only [hd] at h
      split at h
      · cases h
      · rename_i hbom
        split at h
        · cases h
        · rename_i st hl
          simp only [Except.ok.injEq] at h
          subst h
          obtain ⟨stmts, t', ht, hdk, hf⟩ :=
            docLoop_sound (cs.length + 1) #[Tab.empty true] 0 0 cs storeInv_init (by omega) hl
          refine ⟨cs, stmts, decode_iff.1 hd, ?_, ht, hdk, ?_⟩
          · intro e
            exact hbom _ (cons_of_head e)
          · rw [absStore_init] at hf
            simp only [run, hf, Option.map_some, build_eq, abs_length]
  · rintro ⟨cs, stmts, rfl, hbom, ht, hdk, hr⟩
    simp only [run, Option.map_eq_some_iff] at hr
    obtain ⟨s', hs, rfl⟩ := hr
    obtain ⟨st', hl, habs⟩ :=
      docLoop_complete (s' := s') ht (cs.length + 1) #[Tab.empty true] 0 0 storeInv_init (by omega)
        hdk
        (by
          rw [absStore_init]; exact hs)
    have hl' : docLoop (cs.length + 1) #[Tab.empty true] 0 1 cs = .ok st' := hl
    have hdec : FvdepCore.Scan.decode cs.utf8Encode = some cs := decode_iff.2 rfl
    unfold FvdepCore.Scan.Toml.read
    simp only [hdec]
    split
    · rename_i x
      exact absurd (by simp : (('\ufeff' : Char) :: x).head? = some '\ufeff') hbom
    · rw [hl']
      simp only [build_eq, ← habs, abs_length]

end FvdepAudit.Scan.Toml.Proof

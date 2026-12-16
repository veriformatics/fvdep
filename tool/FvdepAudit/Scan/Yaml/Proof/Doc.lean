import FvdepAudit.Scan.Toml.Proof.Doc
import FvdepAudit.Scan.Yaml.Proof.Complete

/-! Y's documents + bytes: the shipped `doc`, `docs` + `read` against `DocP` + `Spec.Doc`: `read`
returns the documents exactly when `Spec.Doc` derives them from the bytes (`yamlExact`). -/

namespace FvdepAudit.Scan.Yaml.Proof

open FvdepCore.Scan.Yaml hiding u16 hexValue hexNumber indent chomp Chomp digit sign hexd exponent
  infs nans coreInt coreFloat jsInt jsFloat digits12 blankC date timestamp literals
open FvdepAudit.Scan.Yaml.Spec

/-! ## One document -/

theorem doc_sound {fuel : Nat} {ls : List Line} {es : List (String × Node)}
    (h : doc fuel ls = .ok es) : DocP ls es ∧ vdepth (.map es) ≤ 64 ∧ KeysOK (.map es) := by
  cases hsk : skip ls with
  | nil => simp only [doc, hsk, reduceCtorEq] at h
  | cons l
    ls' =>
    have hsb : skipB ls = l :: ls' := by
      rw [← skip_eq]; exact hsk
    cases hk : checkLine l with
    | error x => simp only [doc, hsk, hk, reduceCtorEq] at h
    | ok u =>
      cases u
      by_cases hr :
        (FvdepCore.Scan.Yaml.indent l != 0 ||
            !(startsEntry (content l) || (content l).take 2 == ['?', ' '])) =
          true
      · simp only [doc, hsk, hk, hr, ↓reduceIte, reduceCtorEq] at h
      · simp only [Bool.not_eq_true] at hr
        have hi : FvdepCore.Scan.Yaml.indent l = 0 := by
          simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hr
          exact hr.1
        cases hm : mapRest fuel 1 0 {} [] ls with
        | error x =>
          simp only [doc, hsk, hk, hr, Bool.false_eq_true, ↓reduceIte, hm, reduceCtorEq] at h
        | ok p =>
          obtain ⟨es', r⟩ := p
          simp only [doc, hsk, hk, hr, Bool.false_eq_true, ↓reduceIte, hm, Except.ok.injEq] at h
          subst h
          obtain ⟨kvs, hkv, hT, hvd, hkk, hnd⟩ := mapRest_sound (by omega) (by simp) seen_empty hm
          simp only [List.reverse_nil, List.nil_append] at hkv hnd
          subst hkv
          refine
            ⟨⟨r,
                mapTail_map hsb
                  (by
                    rw [← indent_eq]; exact hi)
                  hT⟩,
              ?_, ?_⟩
          · simp only [vdepth]
            omega
          · simp only [KeysOK]
            exact ⟨hnd, hkk⟩

/-- An entry's line: the root check of `doc` holds on it (an implicit key starts an entry; an
explicit one opens with `? `). -/
theorem entryP_root {n : Nat} {ls r : List Line} {kv : String × Node} (h : EntryP n ls kv r) :
    ∃ l ls',
      skipB ls = l :: ls' ∧
        checkLine l = .ok () ∧
        FvdepCore.Scan.Yaml.indent l = n ∧
        (startsEntry (content l) || (content l).take 2 == ['?', ' ']) = true := by
  cases h with
  | @implicit _ _ ls' _ l st _ hsb hst
    hK =>
    obtain ⟨-, hck, hi, rfl⟩ := struct_iff.mp hst
    obtain ⟨_, _, hkey⟩ := keyedP_key hK
    exact ⟨l, ls', hsb, hck, hi, by simp [startsEntry_key hkey]⟩
  | @explicit _ _ ls' _ _ l _ _ _ _ _ hsb hst _ _ _ _ _
    _ =>
    obtain ⟨-, hck, hi, hct⟩ := struct_iff.mp hst
    exact
      ⟨l, ls', hsb, hck, hi, by
        rw [hct]; simp⟩

theorem doc_complete {fuel : Nat} {ls : List Line} {es : List (String × Node)} (h : DocP ls es)
    (hd : vdepth (.map es) ≤ 64) (hk : KeysOK (.map es)) (hf : 5 * ls.length + 1 ≤ fuel) :
    doc fuel ls = .ok es := by
  obtain ⟨rest, hM⟩ := h
  have hT := mapP_tail hM
  cases hM with
  | mk hE _ =>
    obtain ⟨l, ls', hsb, hck, hi, hst⟩ := entryP_root hE
    have hsk : skip ls = l :: ls' := by
      rw [skip_eq]; exact hsb
    have hr :
      (FvdepCore.Scan.Yaml.indent l != 0 ||
          !(startsEntry (content l) || (content l).take 2 == ['?', ' '])) =
        false := by
      rw [hi, hst]
      simp
    simp only [vdepth] at hd
    simp only [KeysOK] at hk
    have hm :=
      mapRest_complete (f := fuel) (dep := 1) hT (by omega) hk.2 {} [] seen_empty
        (by
          rw [List.reverse_nil, List.nil_append]; exact hk.1)
        hf
    simp only [List.reverse_nil, List.nil_append] at hm
    simp only [doc, hsk, hck, hr, Bool.false_eq_true, ↓reduceIte, hm]

/-! ## The stream -/

theorem docs_sound :
    ∀ {dls : List (List Line)} {out : List (List (String × Node))},
      docs dls = .ok out →
        dls.length = out.length ∧
          (∀ p ∈ dls.zip out, DocP p.1 p.2) ∧ ∀ d ∈ out, vdepth (.map d) ≤ 64 ∧ KeysOK (.map d)
  | [], out, h => by
    simp only [docs, Except.ok.injEq] at h
    subst h
    simp
  | d :: ds, out, h => by
    cases hd : doc (5 * d.length + 5) d with
    | error e => simp only [docs, hd, reduceCtorEq] at h
    | ok es =>
      cases hr : docs ds with
      | error e => simp only [docs, hd, hr, reduceCtorEq] at h
      | ok rest =>
        simp only [docs, hd, hr, Except.ok.injEq] at h
        subst h
        obtain ⟨hD, hv, hk⟩ := doc_sound hd
        obtain ⟨hl, hz, hm⟩ := docs_sound hr
        refine ⟨by simp [hl], ?_, ?_⟩
        · intro p hp
          simp only [List.zip_cons_cons, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact hD
          · exact hz p hp
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨hv, hk⟩
          · exact hm x hx

theorem docs_complete :
    ∀ {dls : List (List Line)} {out : List (List (String × Node))},
      dls.length = out.length →
        (∀ p ∈ dls.zip out, DocP p.1 p.2) →
        (∀ d ∈ out, vdepth (.map d) ≤ 64 ∧ KeysOK (.map d)) → docs dls = .ok out
  | [], [], _, _, _ => by simp [docs]
  | [], _ :: _, hl, _, _ => by simp at hl
  | _ :: _, [], hl, _, _ => by simp at hl
  | d :: ds, es :: rest, hl, hz, hm => by
    have hD : DocP d es := hz (d, es) (by simp)
    obtain ⟨hv, hk⟩ := hm es (by simp)
    have hdoc := doc_complete (fuel := 5 * d.length + 5) hD hv hk (by omega)
    have hrec :=
      docs_complete (dls := ds) (out := rest) (by simpa using hl) (fun p hp => hz p (by simp [hp]))
        (fun x hx => hm x (by simp [hx]))
    simp only [docs, hdoc, hrec]

/-! ## The bytes -/

/-- Y (`yamlExact`): `read` returns the documents exactly when `Spec.Doc` derives them from the
bytes. -/
theorem yamlExact :
    ∀ (b : ByteArray) (docs : List (List (String × Node))),
      FvdepCore.Scan.Yaml.read b = .ok docs ↔ Spec.Doc b docs := by
  intro b out
  constructor
  · intro h
    unfold FvdepCore.Scan.Yaml.read at h
    cases hd : FvdepCore.Scan.decode b with
    | none => simp [hd] at h
    | some cs =>
      simp only [hd] at h
      split at h
      · cases h
      · rename_i hbom
        cases hl : linesGo (cs.length + 1) 1 cs [] with
        | error e => simp only [hl, reduceCtorEq] at h
        | ok ls =>
          cases hp : partGo ls false [] [] with
          | error e => simp only [hl, hp, reduceCtorEq] at h
          | ok dls =>
            simp only [hl, hp] at h
            obtain ⟨ls', hL, hls⟩ := linesGo_sound hl
            simp only [List.reverse_nil, List.nil_append] at hls
            subst hls
            obtain ⟨hlen, hz, hm⟩ := docs_sound h
            refine
              ⟨cs, ls, dls, FvdepAudit.Scan.Toml.Proof.decode_iff.1 hd, ?_, hL, partGo_sound hp,
                hlen, hz, hm⟩
            intro e
            exact hbom (by simp [e])
  · rintro ⟨cs, ls, dls, rfl, hbom, hL, hS, hlen, hz, hm⟩
    have hdec : FvdepCore.Scan.decode cs.utf8Encode = some cs :=
      FvdepAudit.Scan.Toml.Proof.decode_iff.2 rfl
    have hl := linesGo_complete hL (f := cs.length + 1) [] (Nat.le_refl _)
    simp only [List.reverse_nil, List.nil_append] at hl
    unfold FvdepCore.Scan.Yaml.read
    simp only [hdec]
    split
    · rename_i hb
      exact absurd (by simpa using hb) hbom
    · simp only [hl, partGo_complete hS, docs_complete hlen hz hm]

end FvdepAudit.Scan.Yaml.Proof

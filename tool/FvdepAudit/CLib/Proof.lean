import FvdepAudit.CLib.Spec
import FvdepAudit.Json.Proof.Corollaries
import FvdepAudit.Json.Proof.Print
import FvdepAudit.Protocol.Proof.Lines

/-! U9's pure core against its spec (contract `docs/contracts/U9-clib.md` S7, Q, H2, P). -/

namespace FvdepAudit.CLib.Proof

open Lean FvdepCore FvdepCore.Ids FvdepCore.CLib FvdepCore.Json FvdepAudit.CLib.Spec

/-! ## S7 -/

theorem seg_free (g : Seg) : ∀ c ∈ g.chars, c ≠ '.' ∧ c ≠ '_' := by
  intro c hc
  simp only [Seg.chars, List.mem_cons, List.mem_map] at hc
  rcases hc with rfl | ⟨s, -, rfl⟩
  · exact ⟨(Sym.char_ne _).1, (Sym.char_ne _).2.1⟩
  · exact ⟨(Sym.char_ne s).1, (Sym.char_ne s).2.1⟩

theorem map_dot_free (p : List Char) (h : ∀ c ∈ p, c ≠ '.') :
    p.map (fun c => if c = '.' then '_' else c) = p := by
  induction p with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨by simp [h c (by simp)], ih fun x hx => h x (by simp [hx])⟩

theorem join_map_dot (ps : List (List Char)) (h : ∀ p ∈ ps, ∀ c ∈ p, c ≠ '.') :
    (join '_' ps).map (fun c => if c = '.' then '_' else c) = join '_' ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have hp := map_dot_free p (h p (by simp))
    cases ps with
    | nil => simpa [join] using hp
    | cons q qs =>
      simp only [join, List.map_append, List.map_cons, hp]
      rw [ih fun x hx => h x (by simp [hx])]
      simp

theorem stem_exact (m : ModuleId) : stem m = stemS m := by
  simp only [stem, stemS, stemChars]
  congr 1
  have ht : (toString m).toList = m.chars := by simp [toString, ModuleId.chars]
  rw [ht]
  simp only [ModuleId.chars, List.map_append, List.map_cons]
  have hfree : ∀ p ∈ m.op₀.chars :: m.ops.map Seg.chars, ∀ c ∈ p, c ≠ '.' := by
    intro p hp c hc
    simp only [List.mem_cons, List.mem_map] at hp
    rcases hp with rfl | ⟨g, -, rfl⟩
    · exact (seg_free _ c hc).1
    · exact (seg_free g c hc).1
  rw [map_dot_free _ fun c hc => (seg_free m.dep c hc).1, join_map_dot _ hfree]
  simp [join]

theorem seg_chars_inj (g h : Seg) (e : g.chars = h.chars) : g = h := by
  have := Seg.parse_chars g
  rw [e, Seg.parse_chars h] at this
  exact (Option.some.inj this).symm

theorem map_inj_of {α β : Type} (f : α → β) (hf : ∀ a b, f a = f b → a = b) :
    ∀ xs ys : List α, xs.map f = ys.map f → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hf x y h.1, map_inj_of f hf xs ys h.2]

theorem stem_injective (a b : ModuleId) (e : stem a = stem b) : a = b := by
  have hc : stemChars a = stemChars b := by
    have := congrArg String.toList e
    simpa [stem] using this
  have free (m : ModuleId) : ∀ p ∈ (m.dep :: m.op₀ :: m.ops).map Seg.chars, '_' ∉ p := by
    intro p hp hu
    simp only [List.mem_map] at hp
    obtain ⟨g, -, rfl⟩ := hp
    exact (seg_free g '_' hu).2 rfl
  have hl : (a.dep :: a.op₀ :: a.ops).map Seg.chars = (b.dep :: b.op₀ :: b.ops).map Seg.chars := by
    have := congrArg (cut '_') hc
    simp only [stemChars] at this
    rwa [cut_join '_' _ (by simp) (free a), cut_join '_' _ (by simp) (free b)] at this
  have hs := map_inj_of Seg.chars seg_chars_inj _ _ hl
  rcases a with ⟨d, o, os⟩
  rcases b with ⟨d', o', os'⟩
  simp only [List.cons.injEq] at hs
  obtain ⟨rfl, rfl, rfl⟩ := hs
  rfl

/-! ## Q -/

theorem occurs_iff (p : List UInt8) : ∀ l : List UInt8, occurs p l = true ↔ p <:+: l
  | [] => by simp only [occurs, List.isEmpty_iff, List.infix_nil]
  | x :: t => by
    simp only [occurs, Bool.or_eq_true, List.isPrefixOf_iff_prefix, occurs_iff p t]
    exact List.infix_cons_iff.symm

theorem bytesOf_eq (s : String) : bytesOf s = utf8S s := rfl

theorem names_iff (s l : List UInt8) : names s l = true ↔ NamesS s l := by
  simp only [names, Bool.and_eq_true, List.isPrefixOf_iff_prefix, List.isSuffixOf_iff_suffix,
    occurs_iff, NamesS, bytesOf_eq, and_assoc]

theorem start_iff (b : UInt8) : identStart b = true ↔ StartS b := by
  simp only [identStart, StartS, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    UInt8.le_iff_toNat_le]
  constructor
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | h)
    · exact .inl ⟨by simpa using h1, by simpa using h2⟩
    · exact .inr (.inl ⟨by simpa using h1, by simpa using h2⟩)
    · exact .inr (.inr (by simp [h]))
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | h)
    · exact .inl (.inl ⟨by simpa using h1, by simpa using h2⟩)
    · exact .inl (.inr ⟨by simpa using h1, by simpa using h2⟩)
    · exact .inr (UInt8.toNat_inj.mp (by simpa using h))

theorem byte_iff (b : UInt8) : identByte b = true ↔ StartS b ∨ (48 ≤ b.toNat ∧ b.toNat ≤ 57) := by
  simp only [identByte, Bool.or_eq_true, start_iff, Bool.and_eq_true, decide_eq_true_eq,
    UInt8.le_iff_toNat_le]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact .inl h
    · exact .inr ⟨by simpa using h1, by simpa using h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact .inl h
    · exact .inr ⟨by simpa using h1, by simpa using h2⟩

theorem cIdent_iff (v : List UInt8) : cIdent v = true ↔ CIdentS v := by
  cases v with
  | nil => simp [cIdent, CIdentS]
  | cons c
    cs =>
    simp only [cIdent, Bool.and_eq_true, start_iff, List.all_eq_true, byte_iff, CIdentS,
      List.cons.injEq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨c, cs, ⟨rfl, rfl⟩, h1, h2⟩
    · rintro ⟨c', cs', ⟨rfl, rfl⟩, h1, h2⟩
      exact ⟨h1, h2⟩

theorem objForm_iff (s l : List UInt8) : objForm s l = true ↔ ObjFormS s l := by
  simp only [objForm, Bool.and_eq_true, beq_iff_eq, cIdent_iff, ObjFormS]
  constructor
  · rintro ⟨hv, he⟩
    exact ⟨_, hv, he⟩
  · rintro ⟨v, hv, rfl⟩
    have hd :
      ((utf8S "LEAN_EXPORT lean_object* " ++ s ++ utf8S "(lean_object* " ++ v ++ utf8S "){").drop
              (objHead s).length).take
          ((utf8S "LEAN_EXPORT lean_object* " ++ s ++ utf8S "(lean_object* " ++ v ++
                utf8S "){").length -
            (objHead s).length -
            objTail.length) =
        v := by
      have e :
        utf8S "LEAN_EXPORT lean_object* " ++ s ++ utf8S "(lean_object* " ++ v ++ utf8S "){" =
          objHead s ++ (v ++ objTail) := by
        simp [objHead, objTail, bytesOf_eq, List.append_assoc]
      rw [e, List.drop_left]
      simp
    rw [hd]
    exact ⟨hv, by simp [objHead, objTail, bytesOf_eq, List.append_assoc]⟩

theorem filter_single {α : Type} (p : α → Bool) :
    ∀ (xs : List α) (x : α),
      xs.filter p = [x] ↔ ∃ a b, xs = a ++ x :: b ∧ p x = true ∧ ∀ y ∈ a ++ b, p y = false
  | [], x => by simp
  | y :: ys, x => by
    by_cases hy : p y = true
    · simp only [List.filter_cons, hy, ↓reduceIte, List.cons.injEq]
      constructor
      · rintro ⟨rfl, hn⟩
        refine ⟨[], ys, rfl, hy, ?_⟩
        intro z hz
        have := List.filter_eq_nil_iff.mp hn z (by simpa using hz)
        simpa using this
      · rintro ⟨a, b, hab, hx, hr⟩
        cases a with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hab
          obtain ⟨rfl, rfl⟩ := hab
          refine ⟨rfl, List.filter_eq_nil_iff.mpr fun z hz => ?_⟩
          simp [hr z (by simp [hz])]
        | cons a0 as =>
          simp only [List.cons_append, List.cons.injEq] at hab
          obtain ⟨rfl, rfl⟩ := hab
          have := hr y (by simp)
          simp [hy] at this
    · have hy' : p y = false := by simpa using hy
      simp only [List.filter_cons, hy', Bool.false_eq_true, ↓reduceIte]
      rw [filter_single p ys x]
      constructor
      · rintro ⟨a, b, rfl, hx, hr⟩
        refine ⟨y :: a, b, rfl, hx, fun z hz => ?_⟩
        simp only [List.cons_append, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact hy'
        · exact hr z hz
      · rintro ⟨a, b, hab, hx, hr⟩
        cases a with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at hab
          obtain ⟨rfl, rfl⟩ := hab
          simp [hx] at hy'
        | cons a0 as =>
          simp only [List.cons_append, List.cons.injEq] at hab
          obtain ⟨rfl, rfl⟩ := hab
          exact ⟨as, b, rfl, hx, fun z hz => hr z (by simp [hz])⟩

theorem defs_single (s : List UInt8) (ls : List (List UInt8)) (x : List UInt8) :
    defs s ls = [x] ↔ OnlyS (NamesS s) ls x := by
  simp only [defs, filter_single, OnlyS, ← names_iff]
  constructor
  · rintro ⟨a, b, h1, h2, h3⟩
    exact ⟨a, b, h1, h2, fun y hy => by simp [h3 y hy]⟩
  · rintro ⟨a, b, h1, h2, h3⟩
    exact ⟨a, b, h1, h2, fun y hy => by simpa using h3 y hy⟩

theorem defs_nil (s : List UInt8) (ls : List (List UInt8)) :
    defs s ls = [] ↔ ∀ l ∈ ls, ¬NamesS s l := by simp only [defs, List.filter_eq_nil_iff, names_iff]

theorem lines_eq (c : ByteArray) : linesOf c = linesS c := by
  simp only [linesOf, linesS]
  rw [FvdepAudit.Protocol.Proof.splitLines_eq _ [] (by simp)]
  simp

theorem qualifyIn_ok (impl mod : Name) (ls : List (List UInt8)) (b : Binding)
    (h : qualifyIn impl mod ls = .ok b) : QualifyInS impl mod ls b := by
  unfold qualifyIn at h
  split at h
  next dl hd =>
    split at h
    next il hi =>
      split at h
      next hil =>
        split at h
        next hb =>
          split at h
          next ho =>
            cases h
            exact
              ⟨rfl, rfl, dl, (defs_single _ _ _).mp hd, ⟨il, (defs_single _ _ _).mp hi, hil⟩,
                .inr ⟨(defs_nil _ _).mp hb, (objForm_iff _ _).mp ho, rfl, rfl⟩⟩
          next => cases h
        next bl hb =>
          split at h
          next ho =>
            cases h
            exact
              ⟨rfl, rfl, dl, (defs_single _ _ _).mp hd, ⟨il, (defs_single _ _ _).mp hi, hil⟩,
                .inl ⟨bl, (defs_single _ _ _).mp hb, (objForm_iff _ _).mp ho, rfl, rfl⟩⟩
          next => cases h
        next => cases h
      next => cases h
    next => cases h
    next => cases h
  next => cases h

theorem qualifyIn_of (impl mod : Name) (ls : List (List UInt8)) (b : Binding)
    (h : QualifyInS impl mod ls b) : qualifyIn impl mod ls = .ok b := by
  obtain ⟨hm, hi, dl, hdl, ⟨il, hil, hif⟩, hb⟩ := h
  have hd : defs (bytesOf (directName impl)) ls = [dl] := (defs_single _ _ _).mpr hdl
  have hi' : defs (bytesOf (initializer mod)) ls = [il] := (defs_single _ _ _).mpr hil
  have hif' : il = initLine (bytesOf (initializer mod)) := hif
  rcases b with ⟨bm, bs, bf, bi⟩
  simp only at hm hi
  subst hm hi
  unfold qualifyIn
  simp only [hd, hi', hif', ↓reduceIte]
  rcases hb with ⟨bl, hbl, hbf, hs, hf⟩ | ⟨hbn, hdf, hs, hf⟩
  · have hb' : defs (bytesOf (boxedName impl)) ls = [bl] := (defs_single _ _ _).mpr hbl
    have ho : objForm (bytesOf (boxedName impl)) bl = true := (objForm_iff _ _).mpr hbf
    simp only at hs hf
    subst hs hf
    simp only [hb', ho, ↓reduceIte]
    rfl
  · have hb' : defs (bytesOf (boxedName impl)) ls = [] := (defs_nil _ _).mpr hbn
    have ho : objForm (bytesOf (directName impl)) dl = true := (objForm_iff _ _).mpr hdf
    simp only at hs hf
    subst hs hf
    simp only [hb', ho, ↓reduceIte]
    rfl

theorem qualifyIn_exact (impl mod : Name) (ls : List (List UInt8)) (b : Binding) :
    qualifyIn impl mod ls = .ok b ↔ QualifyInS impl mod ls b :=
  ⟨qualifyIn_ok impl mod ls b, qualifyIn_of impl mod ls b⟩

theorem sel_true (impl : Name) (f : Name × ByteArray) :
    (!(defs (bytesOf (directName impl)) (linesOf f.2)).isEmpty) = true ↔
      ∃ l ∈ linesS f.2, NamesS (utf8S impl.mangle) l := by
  rw [lines_eq]
  cases hdd : defs (bytesOf (directName impl)) (linesS f.2) with
  | nil =>
    have := (defs_nil _ _).mp hdd
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, false_iff, not_exists, not_and]
    exact this
  | cons x xs =>
    have hx : x ∈ defs (bytesOf (directName impl)) (linesS f.2) := by simp [hdd]
    simp only [defs, List.mem_filter, names_iff] at hx
    simp only [List.isEmpty_cons, Bool.not_false, true_iff]
    exact ⟨x, hx.1, hx.2⟩

theorem qualify_exact (impl : Name) (files : List (Name × ByteArray)) (b : Binding) :
    qualify impl files = .ok b ↔ QualifyS impl files b := by
  unfold qualify
  constructor
  · intro h
    split at h
    next => cases h
    next mod c
      hF =>
      obtain ⟨pre, post, hfiles, -, hout⟩ := (filter_single _ files (mod, c)).mp hF
      have hq := qualifyIn_ok impl mod (linesOf c) b h
      rw [lines_eq] at hq
      have hmod : b.module = mod := hq.1
      refine
        ⟨pre, c, post, by
          rw [hmod]; exact hfiles, fun f hf => ?_, by
          rw [hmod]; exact hq⟩
      have := hout f hf
      intro l hl hn
      have h2 := (sel_true impl f).mpr ⟨l, hl, hn⟩
      simp_all
    next => cases h
  · rintro ⟨pre, c, post, hfiles, hn, hq⟩
    have hy : ∃ l ∈ linesS c, NamesS (utf8S impl.mangle) l := by
      obtain ⟨-, -, dl, ⟨a, b', he, hdl, -⟩, -⟩ := hq
      exact
        ⟨dl, by
          rw [he]; simp, hdl⟩
    have hsel :
      files.filter (fun f => !(defs (bytesOf (directName impl)) (linesOf f.2)).isEmpty) =
        [(b.module, c)] := by
      refine (filter_single _ files _).mpr ⟨pre, post, hfiles, (sel_true impl _).mpr hy, ?_⟩
      intro f hf
      have := hn f hf
      cases hs : (!(defs (bytesOf (directName impl)) (linesOf f.2)).isEmpty) with
      | false => rfl
      | true =>
        obtain ⟨l, hl, hnl⟩ := (sel_true impl f).mp hs
        exact absurd hnl (this l hl)
    rw [hsel]
    simp only
    rw [lines_eq]
    exact qualifyIn_of impl b.module (linesS c) b hq

/-! ## Q4 -/

theorem resultClass_exact (n : Name) : ResultClassS n (resultClass n) := by
  unfold resultClass
  by_cases h1 : n = `Fvdep.Abi.V1_0_0.encoder
  · subst h1
    simp [ResultClassS]
  · by_cases h2 : n = `Fvdep.Abi.V1_0_0.decoder
    · subst h2
      simp [ResultClassS]
    · have e1 : (n == `Fvdep.Abi.V1_0_0.encoder) = false := by simpa using h1
      have e2 : (n == `Fvdep.Abi.V1_0_0.decoder) = false := by simpa using h2
      simp [e1, e2, ResultClassS, h1, h2]

/-! ## H2 -/

theorem record_layout (r : Record) : r.toJson = recordLayout r := rfl

theorem encodeRecord_exact (r : Record) :
    (encodeRecord r).data.toList = FvdepAudit.Json.Spec.canonical (recordLayout r) ++ [10] := by
  simp only [encodeRecord, ByteArray.push, Array.toList_push]
  rw [← record_layout, ← FvdepAudit.Json.Proof.print_exact]

theorem record_valid (r : Record) (h : RecordFitsS r) :
    FvdepAudit.Json.Spec.Valid (recordLayout r) := by
  simp only [RecordFitsS, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have k :
    ["built", "header", "library", "module", "receipt", "schema", "shape", "shim",
          "verification_profile", "version"].Pairwise
      (· < ·) := by
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [recordLayout, FvdepAudit.Json.Spec.intsFit, FvdepAudit.Json.Spec.intsFitMembers,
      FvdepAudit.Json.Spec.maxInt]
  · simp only [recordLayout, FvdepAudit.Json.Spec.stringsFit,
      FvdepAudit.Json.Spec.stringsFitMembers, Bool.and_eq_true, decide_eq_true_eq]
    refine
      ⟨⟨by decide, h1⟩, ⟨by decide, h2⟩, ⟨by decide, h3⟩, ⟨by decide, h4⟩, ⟨by decide, h5⟩,
        ⟨by decide, trivial⟩, ⟨by decide, h6⟩, ⟨by decide, by decide⟩, ⟨by decide, h7⟩,
        ⟨by decide, h8⟩, trivial⟩
  · simp [recordLayout, FvdepAudit.Json.Spec.depth, FvdepAudit.Json.Spec.depthMembers,
      FvdepAudit.Json.Spec.maxDepth]
  · simp [recordLayout, FvdepAudit.Json.Spec.keysAscend, FvdepAudit.Json.Spec.keysAscendMembers, k]

theorem record_decodes (r : Record) (h : RecordFitsS r) :
    decode (print r.toJson) = .ok (recordLayout r) := by
  rw [record_layout]
  exact FvdepAudit.Json.Proof.print_decode _ (record_valid r h)

/-! ## P -/

theorem fingerprintStop_none (p : FvdepCore.Judge.VProfile) (fp : String) :
    fingerprintStop p fp = none ↔ fp = p.fingerprint := by
  unfold fingerprintStop
  by_cases h : fp = p.fingerprint
  · simp [h]
  · have : (fp != p.fingerprint) = true := by simpa using h
    simp [this, h]

theorem nativeStop_none :
    ∀ (pins : List NativeFile) (seen : List (Option (String × Nat))),
      nativeStop pins seen = none ↔ NativeOkS pins seen
  | [], [] => by simp [nativeStop, NativeOkS]
  | [], _ :: _ => by simp [nativeStop, NativeOkS]
  | _ :: _, [] => by simp [nativeStop, NativeOkS]
  | w :: ws, o :: os => by
    have ih := nativeStop_none ws os
    by_cases ho : o = some (w.sha256, w.mode)
    · subst ho
      simp only [nativeStop, beq_self_eq_true, ↓reduceIte, ih, NativeOkS, List.length_cons,
        List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, true_and, Nat.add_right_cancel_iff]
    · have : (o == some (w.sha256, w.mode)) = false := by simpa using ho
      simp only [nativeStop, this, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff,
        NativeOkS, List.zip_cons_cons, List.mem_cons, forall_eq_or_imp, not_and]
      intro _ h
      exact absurd h ho

theorem nativeStop_first :
    ∀ (pins : List NativeFile) (seen : List (Option (String × Nat))),
      seen.length ≤ pins.length → ∀ p, nativeStop pins seen = some p → NativeFirstS pins seen p
  | [], [], _, p, h => by simp [nativeStop] at h
  | [], _ :: _, hl, _, _ => by simp at hl
  | w :: _, [], _, p, h => by
    simp only [nativeStop, Option.some.injEq] at h
    subst h
    exact ⟨0, w, by simp, by simp, rfl, fun j hj => by omega⟩
  | w :: ws, o :: os, hl, p, h => by
    by_cases ho : o = some (w.sha256, w.mode)
    · subst ho
      simp only [nativeStop, beq_self_eq_true, ↓reduceIte] at h
      obtain ⟨k, u, hk, hs, rfl, hb⟩ := nativeStop_first ws os (by simpa using hl) p h
      refine ⟨k + 1, u, by simpa using hk, by simpa using hs, rfl, fun j hj v hv => ?_⟩
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hv
        subst hv
        rfl
      | succ j => simpa using hb j (by omega) v (by simpa using hv)
    · have : (o == some (w.sha256, w.mode)) = false := by simpa using ho
      simp only [nativeStop, this, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨0, w, by simp, by simpa using ho, rfl, fun j hj => by omega⟩

/-! ## The ledger's statements -/

theorem stem_claim :
    (∀ m : ModuleId, stem m = stemS m) ∧ ∀ a b : ModuleId, stem a = stem b → a = b :=
  ⟨stem_exact, stem_injective⟩

theorem qualify_claim :
    (∀ (impl : Name) (files : List (Name × ByteArray)) (b : FvdepCore.CLib.Binding),
        qualify impl files = .ok b ↔ QualifyS impl files b) ∧
      ∀ n : Name, ResultClassS n (resultClass n) := ⟨qualify_exact, resultClass_exact⟩

theorem record_claim :
    (∀ r : FvdepCore.CLib.Record,
        (encodeRecord r).data.toList = FvdepAudit.Json.Spec.canonical (recordLayout r) ++ [10]) ∧
      ∀ r : FvdepCore.CLib.Record,
        RecordFitsS r →
          FvdepCore.Json.decode (FvdepCore.Json.print r.toJson) = .ok (recordLayout r) :=
  ⟨encodeRecord_exact, record_decodes⟩

theorem pin_claim :
    (∀ (p : FvdepCore.Judge.VProfile) (fp : String),
        fingerprintStop p fp = none ↔ fp = p.fingerprint) ∧
      (∀ (pins : List NativeFile) (seen : List (Option (String × Nat))),
        nativeStop pins seen = none ↔ NativeOkS pins seen) ∧
      ∀ (pins : List NativeFile) (seen : List (Option (String × Nat))),
        seen.length ≤ pins.length → ∀ p, nativeStop pins seen = some p → NativeFirstS pins seen p :=
  ⟨fingerprintStop_none, nativeStop_none, nativeStop_first⟩

end FvdepAudit.CLib.Proof

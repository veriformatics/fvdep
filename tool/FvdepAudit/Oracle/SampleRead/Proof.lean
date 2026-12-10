import FvdepAudit.Oracle.Proof
import FvdepAudit.Oracle.SampleRead.Spec
import FvdepCore.Oracle.SampleRead

/-! Proofs: the sample step's output reader (contract `docs/contracts/U10-profiles.md` C6, claim
`sampleReadExact`): the reader accepts exactly the count line + s + w records, every line
LF-terminated, each record typed under the signature. -/

namespace FvdepAudit.Oracle.SampleRead.Proof

open FvdepCore.Protocol FvdepCore.Oracle FvdepAudit.Oracle.Spec FvdepAudit.Oracle.Wire.Spec
  FvdepAudit.Oracle.SampleRead.Spec FvdepAudit.Oracle.Proof

/-- Bytes equal to a string's UTF-8 = that string's byte array. -/
theorem bytes_of {a : ByteArray} {s : String} (h : a.data.toList = s.toUTF8.data.toList) :
    a = s.toByteArray := by
  apply ByteArray.ext
  apply Array.toList_inj.1
  rw [h, String.toUTF8_eq_toByteArray]

/-- A canonical decimal below 10 is one digit. -/
theorem decimal_lt_ten {n : Nat} (h : n < 10) : (FvdepCore.Ids.decimal n).length = 1 := by
  rw [FvdepCore.Ids.decimal.eq_def]
  simp [h]

/-- A canonical decimal below 10^(k + 1) has at most k + 1 digits. -/
theorem decimal_length_le :
    ∀ (k n : Nat), n < 10 ^ (k + 1) → (FvdepCore.Ids.decimal n).length ≤ k + 1
  | 0, n, h => by
    have h' : n < 10 := by simpa using h
    simp [decimal_lt_ten h']
  | k + 1, n, h => by
    by_cases h10 : n < 10
    · rw [decimal_lt_ten h10]
      omega
    · rw [FvdepCore.Ids.decimal_ge (by omega)]
      have hp : n < 10 ^ (k + 1) * 10 := by rwa [Nat.pow_succ] at h
      have := decimal_length_le k (n / 10) (by omega)
      simp only [List.length_append, List.length_singleton]
      omega

/-- C6's count line: read = a canonical decimal from 1 to 4,096 (UTF-8). -/
theorem countLine_iff (l : ByteArray) (s : Nat) :
    SampleRead.countLine l = some s ↔ 1 ≤ s ∧ s ≤ 4096 ∧ l.data.toList = countBytes s := by
  constructor
  · intro h
    unfold SampleRead.countLine at h
    split at h
    · rename_i t ht
      split at h
      · split at h
        · rename_i n hn
          split at h
          · rename_i hc
            cases h
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, SampleRead.maxSamples] at hc
            obtain ⟨⟨hd, h1⟩, h2⟩ := hc
            have h2' : s ≤ 4096 := of_decide_eq_true h2
            refine ⟨h1, h2', ?_⟩
            have hl := (fromUTF8?_eq_some l t).1 ht
            have htt : t = String.ofList (dec s) := by
              rw [dec, ← FvdepAudit.Oracle.Wire.Proof.decimal_eq, hd, String.ofList_toList]
            rw [← hl, htt, countBytes, String.toUTF8_eq_toByteArray]
          · cases h
        · cases h
      · cases h
    · cases h
  · rintro ⟨h1, h2, hl⟩
    have hb : l = (String.ofList (dec s)).toByteArray := bytes_of hl
    subst hb
    have hlen : (Wire.decimal s).length ≤ 4 := by
      rw [FvdepAudit.Oracle.Wire.Proof.decimal_eq]
      exact decimal_length_le 3 s (by omega)
    unfold SampleRead.countLine
    rw [(fromUTF8?_eq_some _ _).2 rfl]
    simp only [String.toList_ofList, String.length_ofList, dec,
      ← FvdepAudit.Oracle.Wire.Proof.decimal_eq, FvdepAudit.Oracle.Wire.Proof.readDecimal_decimal,
      SampleRead.maxSamples]
    simp [hlen, h1, h2]

/-- C6's arguments line: read = W1's layout of values of the argument types (UTF-8). -/
theorem argsLine_iff (ts : List Ty) (l : ByteArray) (xs : List Val) :
    SampleRead.argsLine ts l = some xs ↔ xs.map Val.ty = ts ∧ l.data.toList = argsBytes xs := by
  unfold SampleRead.argsLine argsBytes
  constructor
  · intro h
    obtain ⟨s, hs, hp⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ht, rfl⟩ := (FvdepAudit.Oracle.Wire.Proof.decodeArgs_exact ts s xs).1 hp
    refine ⟨ht, ?_⟩
    rw [String.toUTF8_eq_toByteArray, (fromUTF8?_eq_some l _).1 hs]
  · rintro ⟨ht, hl⟩
    have hb : l = (argsLayout xs).toByteArray := bytes_of hl
    subst hb
    rw [(fromUTF8?_eq_some _ _).2 rfl, Option.bind_some]
    exact (FvdepAudit.Oracle.Wire.Proof.decodeArgs_exact ts _ xs).2 ⟨ht, rfl⟩

/-- One LF-free line `l` at offset `i`, then LF + `rest`: `lineEnd` stops at that LF (inside the
bytes), the segment = `l`, the bytes after its LF = `rest`. -/
theorem line_at (b : ByteArray) (i : Nat) (l rest : List UInt8) (hi : i ≤ b.size)
    (h : b.data.toList.drop i = l ++ 0x0A :: rest) (hl : 0x0A ∉ l) :
    FvdepCore.Export.lineEnd b i < b.size ∧
      (b.extract i (FvdepCore.Export.lineEnd b i)).data.toList = l ∧
      b.data.toList.drop (FvdepCore.Export.lineEnd b i + 1) = rest := by
  have he := lineEnd_of b i l rest hi h hl
  have hlen : (b.data.toList.drop i).length = l.length + 1 + rest.length := by
    rw [h]
    simp only [List.length_append, List.length_cons]
    omega
  have hlt : FvdepCore.Export.lineEnd b i < b.size := by
    simp at hlen
    omega
  obtain ⟨_, hsplit⟩ := lf_split b i hi
  have hs := hsplit hlt
  rw [h] at hs
  have hseg : (b.extract i (FvdepCore.Export.lineEnd b i)).data.toList = l := by
    exact
      (List.append_inj hs
          (by
            have hl2 := congrArg List.length hs
            simp only [List.length_append, List.length_cons] at hl2
            rw [he]
            simp
            omega)).1.symm
  refine ⟨hlt, hseg, ?_⟩
  rw [hseg] at hs
  simpa using hs.symm

theorem recordLines_cons (r : List Val × Reply) (rs : List (List Val × Reply)) :
    recordLines (r :: rs) = argsBytes r.1 :: lineBytes r.2 :: recordLines rs := by
  simp [recordLines]

/-- C6 from offset `i`: `n` records read = exactly `n` typed records whose lines frame the bytes
after `i`, every line LF-free. -/
theorem recordsFrom_ok (ts : List Ty) (rt : RTy) (b : ByteArray) :
    ∀ (n k i : Nat) (rs : List (List Val × Reply)),
      i ≤ b.size →
        (SampleRead.recordsFrom ts rt b k i n = .ok rs ↔
          rs.length = n ∧
            (∀ r ∈ rs, r.1.map Val.ty = ts ∧ Typed rt r.2) ∧
            b.data.toList.drop i = framed (recordLines rs) ∧ ∀ l ∈ recordLines rs, 0x0A ∉ l)
  | 0, k, i, rs, hi => by
    simp only [SampleRead.recordsFrom, beq_iff_eq]
    constructor
    · intro h
      split at h
      · rename_i he
        cases h
        subst he
        refine ⟨rfl, by simp, ?_, by simp [recordLines]⟩
        simp [recordLines, framed, List.drop_eq_nil_of_le]
      · cases h
    · rintro ⟨hn, -, hd, -⟩
      have hrs : rs = [] := List.eq_nil_of_length_eq_zero hn
      subst hrs
      have : i = b.size := by
        have h0 : (b.data.toList.drop i).length = 0 := by simp [hd, recordLines, framed]
        simp at h0
        omega
      simp [this]
  | n + 1, k, i, rs, hi => by
    constructor
    · intro h
      simp only [SampleRead.recordsFrom] at h
      split at h
      · rename_i h1
        split at h
        · rename_i xs hxs
          split at h
          · rename_i h2
            split at h
            · rename_i r hr
              generalize he1 : FvdepCore.Export.lineEnd b i = e1 at h1 hxs h2 hr h
              generalize he2 : FvdepCore.Export.lineEnd b (e1 + 1) = e2 at h2 hr h
              cases hm : SampleRead.recordsFrom ts rt b (k + 1) (e2 + 1) n with
              | error e =>
                simp [hm] at h
                cases h
              | ok rs' =>
                simp only [hm] at h
                cases h
                obtain ⟨ht1, hl1⟩ := (argsLine_iff ts _ xs).1 hxs
                obtain ⟨ht2, hl2⟩ := (parseLine_iff rt _ r).1 hr
                obtain ⟨hn, hok, hd, hlf⟩ :=
                  (recordsFrom_ok ts rt b n (k + 1) (e2 + 1) rs' (by omega)).1 hm
                obtain ⟨hno1, hsplit1⟩ := lf_split b i hi
                obtain ⟨hno2, hsplit2⟩ := lf_split b (e1 + 1) (by omega)
                rw [he1] at hno1 hsplit1
                rw [he2] at hno2 hsplit2
                refine ⟨by simp [hn], ?_, ?_, ?_⟩
                · intro x hx
                  simp only [List.mem_cons] at hx
                  rcases hx with rfl | hx
                  · exact ⟨ht1, ht2⟩
                  · exact hok x hx
                · rw [hsplit1 h1, hsplit2 h2, recordLines_cons, framed_cons, framed_cons, hd, hl1,
                    hl2]
                · intro l hl
                  rw [recordLines_cons] at hl
                  simp only [List.mem_cons] at hl
                  rcases hl with rfl | rfl | hl
                  · rw [← hl1]
                    exact hno1
                  · rw [← hl2]
                    exact hno2
                  · exact hlf l hl
            · cases h
          · cases h
        · cases h
      · cases h
    · rintro ⟨hn, hok, hd, hlf⟩
      match rs, hn, hok, hd, hlf with
      | (xs, r) :: rs', hn, hok, hd,
        hlf =>
        rw [recordLines_cons, framed_cons, framed_cons] at hd
        have hl1 : 0x0A ∉ argsBytes xs := hlf _ (by simp [recordLines_cons])
        have hl2 : 0x0A ∉ lineBytes r := hlf _ (by simp [recordLines_cons])
        obtain ⟨h1, hseg1, hrest1⟩ := line_at b i (argsBytes xs) _ hi hd hl1
        obtain ⟨h2, hseg2, hrest2⟩ :=
          line_at b (FvdepCore.Export.lineEnd b i + 1) (lineBytes r) _ (by omega) hrest1 hl2
        obtain ⟨ht1, ht2⟩ := hok (xs, r) (by simp)
        have hxs := (argsLine_iff ts _ xs).2 ⟨ht1, hseg1⟩
        have hr := (parseLine_iff rt _ r).2 ⟨ht2, hseg2⟩
        have hm :=
          (recordsFrom_ok ts rt b n (k + 1)
                (FvdepCore.Export.lineEnd b (FvdepCore.Export.lineEnd b i + 1) + 1) rs'
                (by omega)).2
            ⟨by simpa using hn, fun x hx => hok x (by simp [hx]), hrest2, fun l hl =>
              hlf l
                (by
                  rw [recordLines_cons]; simp [hl])⟩
        simp only [SampleRead.recordsFrom, h1, ↓reduceIte, hxs, h2, hr, hm]
        rfl

/-- C6 `sampleReadExact`: the reader returns `rs` exactly when the bytes frame the count line of
some s ∈ 1–4,096 + the s + w records' lines (each record typed under `sig`), every line LF-free. -/
theorem read_exact (sig : Sig) (w : Nat) (b : ByteArray) (rs : List (List Val × Reply)) :
    SampleRead.read sig w b = .ok rs ↔
      ∃ s : Nat,
        1 ≤ s ∧
          s ≤ 4096 ∧
          rs.length = s + w ∧
          (∀ r ∈ rs, RecordOk sig r) ∧
          b.data.toList = framed (outLines s rs) ∧ ∀ l ∈ outLines s rs, 0x0A ∉ l := by
  constructor
  · intro h
    unfold SampleRead.read at h
    dsimp only at h
    split at h
    · rename_i he
      split at h
      · rename_i s hs
        obtain ⟨h1, h2, hl⟩ := (countLine_iff _ s).1 hs
        obtain ⟨hn, hok, hd, hlf⟩ :=
          (recordsFrom_ok sig.args sig.result b (s + w) 1 _ rs (by omega)).1 h
        obtain ⟨hno, hsplit⟩ := lf_split b 0 (Nat.zero_le _)
        refine ⟨s, h1, h2, hn, hok, ?_, ?_⟩
        · have := hsplit he
          rw [List.drop_zero] at this
          rw [this, outLines, framed_cons, hl, hd]
        · intro l hl'
          simp only [outLines, List.mem_cons] at hl'
          rcases hl' with rfl | hl'
          · rw [← hl]
            exact hno
          · exact hlf l hl'
      · cases h
    · cases h
  · rintro ⟨s, h1, h2, hn, hok, hd, hlf⟩
    have hd0 : b.data.toList.drop 0 = countBytes s ++ 0x0A :: framed (recordLines rs) := by
      rw [List.drop_zero, hd, outLines, framed_cons]
    obtain ⟨hlt, hseg, hrest⟩ :=
      line_at b 0 (countBytes s) _ (Nat.zero_le _) hd0 (hlf _ (by simp [outLines]))
    have hc : SampleRead.countLine (b.extract 0 (FvdepCore.Export.lineEnd b 0)) = some s :=
      (countLine_iff _ s).2 ⟨h1, h2, hseg⟩
    have hr :=
      (recordsFrom_ok sig.args sig.result b (s + w) 1 (FvdepCore.Export.lineEnd b 0 + 1) rs
            (by omega)).2
        ⟨hn, hok, hrest, fun l hl => hlf l (by simp [outLines, hl])⟩
    unfold SampleRead.read
    simp only [hlt, ↓reduceIte, hc, hr]

end FvdepAudit.Oracle.SampleRead.Proof

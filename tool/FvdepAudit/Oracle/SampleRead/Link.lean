import FvdepAudit.Json.Proof.Decode.Utf8
import FvdepAudit.Oracle.Sample.Proof
import FvdepAudit.Oracle.SampleRead.Proof
import FvdepAudit.Oracle.Wire.Serve

/-! Proofs: the sample step's emission reads back (contract `docs/contracts/U10-profiles.md` C6,
claims `emissionRead` + `modelServed`): W1's + W2's lines hold no LF, so the emission's bytes =
the framed lines the reader accepts. -/

namespace FvdepAudit.Oracle.SampleRead.Link

open FvdepCore.Protocol FvdepCore.Oracle FvdepAudit.Oracle.Spec FvdepAudit.Oracle.Wire.Spec
  FvdepAudit.Oracle.SampleRead.Spec FvdepAudit.Oracle.Wire.Proof Fvdep.Semver.Version.V1_0_0

/-! ## No token character is a control character or a space -/

/-- Above the space: no separator between tokens, no line break. -/
abbrev Vis (c : Char) : Prop := 33 ≤ c.toNat

theorem hexDigit_vis : ∀ d : Fin 16, Vis (Wire.hexDigit d.val) := by decide

theorem digit_vis : ∀ d : Fin 10, Vis (FvdepCore.Ids.digit d.val) := by decide

theorem hexByte_vis {c : Char} {b : UInt8} (h : c ∈ Wire.hexByte b) : Vis c := by
  have hb : b.toNat < 256 := b.toNat_lt
  simp only [Wire.hexByte, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact hexDigit_vis ⟨b.toNat / 16, by omega⟩
  · exact hexDigit_vis ⟨b.toNat % 16, Nat.mod_lt _ (by decide)⟩

theorem hexUnit_vis {c : Char} {u : UInt16} (h : c ∈ Wire.hexUnit u) : Vis c := by
  have hu : u.toNat < 65536 := u.toNat_lt
  simp only [Wire.hexUnit, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact hexDigit_vis ⟨u.toNat / 4096, by omega⟩
  · exact hexDigit_vis ⟨u.toNat / 256 % 16, Nat.mod_lt _ (by decide)⟩
  · exact hexDigit_vis ⟨u.toNat / 16 % 16, Nat.mod_lt _ (by decide)⟩
  · exact hexDigit_vis ⟨u.toNat % 16, Nat.mod_lt _ (by decide)⟩

theorem hex_vis {bs : List UInt8} : ∀ c ∈ bs.flatMap Wire.hexByte, Vis c := by
  intro c h
  obtain ⟨b, -, hc⟩ := List.mem_flatMap.1 h
  exact hexByte_vis hc

theorem decimal_vis {n : Nat} : ∀ c ∈ Wire.decimal n, Vis c := by
  intro c h
  rw [decimal_eq] at h
  obtain ⟨d, rfl⟩ := FvdepAudit.Library.Proof.mem_decimal n c h
  exact digit_vis d

theorem cons_vis {a : Char} {cs : List Char} (ha : Vis a) (h : ∀ c ∈ cs, Vis c) :
    ∀ c ∈ a :: cs, Vis c := by
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact ha
  · exact h c hc

theorem joinWith_vis {sep : Char} {ps : List (List Char)} (hs : Vis sep)
    (h : ∀ p ∈ ps, ∀ c ∈ p, Vis c) : ∀ c ∈ Wire.joinWith sep ps, Vis c := by
  intro c hc
  rcases mem_joinWith hc with rfl | ⟨p, hp, hcp⟩
  · exact hs
  · exact h p hp c hcp

theorem ident_vis : ∀ i : Ident, ∀ c ∈ Wire.identPayload i, Vis c
  | .num _ => cons_vis (by decide) decimal_vis
  | .alnum _ => cons_vis (by decide) hex_vis

theorem build_vis (s : List Char) : ∀ c ∈ Wire.buildPayload s, Vis c := cons_vis (by decide) hex_vis

theorem version_vis (v : Version) : ∀ c ∈ Wire.versionPayload v, Vis c := by
  refine joinWith_vis (by decide) fun p hp => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · refine joinWith_vis (by decide) fun q hq => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;> exact decimal_vis
  · refine joinWith_vis (by decide) fun q hq => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hq
    exact ident_vis i
  · refine joinWith_vis (by decide) fun q hq => ?_
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 hq
    exact build_vis s

theorem token_vis : ∀ v : Val, ∀ c ∈ Wire.token v, Vis c
  | .bytes _ | .text _ => cons_vis (by decide) (cons_vis (by decide) hex_vis)
  | .utf16 u =>
    cons_vis (by decide)
      (cons_vis (by decide) fun c h => by
        obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 h
        exact hexUnit_vis hx)
  | .nat _ => cons_vis (by decide) (cons_vis (by decide) decimal_vis)
  | .int i =>
    cons_vis (by decide)
      (cons_vis (by decide)
        (by
          split
          · exact cons_vis (by decide) decimal_vis
          · exact decimal_vis))
  | .ordering .lt | .ordering .eq | .ordering .gt => by decide
  | .version v => cons_vis (by decide) (cons_vis (by decide) (version_vis v))

/-! ## Lines without LF -/

/-- A text's UTF-8 bytes. -/
theorem bytes_eq (s : String) : s.toUTF8.data.toList = s.toList.flatMap String.utf8EncodeChar :=
  congrArg (fun b : ByteArray => b.data.toList)
    (String.toUTF8_eq_toByteArray.trans String.utf8Encode_toList.symm)

/-- A text without a line break has no 0x0A among its UTF-8 bytes. -/
theorem no_lf {s : String} (h : ∀ c ∈ s.toList, c ≠ '\n') : 0x0A ∉ s.toUTF8.data.toList := by
  intro hm
  rw [bytes_eq] at hm
  obtain ⟨c, hc, hb⟩ := List.mem_flatMap.1 hm
  rcases FvdepAudit.Json.Proof.utf8EncodeChar_byte_cases hb with ⟨hle, he⟩ | ⟨-, hge⟩
  · refine h c hc (Char.ext ?_)
    have hn := congrArg UInt8.toNat he
    rw [UInt32.toNat_toUInt8] at hn
    change c.val.toNat ≤ 127 at hle
    apply UInt32.toNat_inj.1
    change (10 : Nat) = c.val.toNat % 256 at hn
    change c.val.toNat = 10
    omega
  · exact absurd hge (by decide)

theorem ne_lf {c : Char} (h : Vis c) : c ≠ '\n' := by
  rintro rfl
  exact absurd h (by decide)

theorem count_lf (s : Nat) : 0x0A ∉ countBytes s := by
  refine no_lf fun c hc => ?_
  rw [String.toList_ofList, dec, ← decimal_eq] at hc
  exact ne_lf (decimal_vis c hc)

theorem args_lf (xs : List Val) : 0x0A ∉ argsBytes xs := by
  refine no_lf fun c hc => ?_
  rw [← encodeArgs_eq, Wire.encodeArgs, String.toList_ofList] at hc
  rcases mem_joinWith hc with rfl | ⟨p, hp, hcp⟩
  · decide
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hp
    exact ne_lf (token_vis v c hcp)

theorem reply_lf (r : Reply) : 0x0A ∉ lineBytes r := by
  refine no_lf fun c hc => ?_
  cases r with
  | ok v =>
    rw [resultLayout, String.toList_ofList, ← token_eq] at hc
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hc
    rcases hc with rfl | rfl | rfl | hc
    · decide
    · decide
    · decide
    · exact ne_lf (token_vis v c hc)
  | err =>
    rw [resultLayout, String.toList_ofList] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> decide
  | invalid _ => exact absurd hc (by simp [resultLayout])

/-! ## The emission's bytes = the framed lines -/

theorem bytes_append (s t : String) :
    (s ++ t).toUTF8.data.toList = s.toUTF8.data.toList ++ t.toUTF8.data.toList := by
  simp only [bytes_eq, String.toList_append, List.flatMap_append]

theorem bytes_lf : "\n".toUTF8.data.toList = [0x0A] := by
  rw [bytes_eq]
  decide

theorem framed_records {X : Type} (g : X → List Val × Reply) :
    ∀ l : List X,
      (String.join
            (l.map fun x =>
              argsLayout (g x).1 ++ "\n" ++ resultLayout (g x).2 ++ "\n")).toUTF8.data.toList =
        framed (recordLines (l.map g))
  | [] => by
    rw [List.map_nil, String.join_nil, bytes_eq]
    rfl
  | x :: l => by
    rw [List.map_cons, String.join_cons, bytes_append, framed_records g l, List.map_cons,
      Proof.recordLines_cons, FvdepAudit.Oracle.Proof.framed_cons,
      FvdepAudit.Oracle.Proof.framed_cons]
    simp only [bytes_append, bytes_lf, argsBytes, lineBytes, List.append_assoc, List.cons_append,
      List.nil_append]

/-- C6 `emissionRead`: a model serving each input with an admitted reply → its emission reads back
as exactly those inputs' values + replies, samples then witnesses. -/
theorem emission_read {X F : Type} [Sample.Args X] [Wire.Serve F] (op : String) (f : F)
    (xs ws : List X) (r : X → Reply) (h1 : 1 ≤ xs.length) (h2 : xs.length ≤ 4096)
    (hs : ∀ x ∈ xs ++ ws, Serves f x (r x)) :
    SampleRead.read ⟨op, Wire.Serve.args F, Wire.Serve.rty F⟩ ws.length
        (Sample.emit f xs ws).toUTF8 =
      .ok ((xs ++ ws).map fun x => (Sample.Args.vals x, r x)) := by
  refine (Proof.read_exact _ _ _ _).2 ⟨xs.length, h1, h2, by simp, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact ⟨(hs x hx).1, (hs x hx).2.1⟩
  · have hj :
      ((xs ++ ws).map fun x =>
          argsLayout (Sample.Args.vals x) ++ "\n" ++
            (Wire.Serve.call f (Sample.Args.vals x)).getD "malformed" ++
            "\n") =
        (xs ++ ws).map fun x =>
          argsLayout (Sample.Args.vals x) ++ "\n" ++ resultLayout (r x) ++ "\n" :=
      List.map_congr_left fun x hx => by rw [(hs x hx).2.2, Option.getD_some]
    rw [Sample.Proof.emit_exact, hj, bytes_append, bytes_append, bytes_lf,
      framed_records fun x => (Sample.Args.vals x, r x), outLines,
      FvdepAudit.Oracle.Proof.framed_cons, List.append_assoc]
    rfl
  · intro l hl
    simp only [outLines, recordLines, List.mem_cons, List.mem_flatMap, List.not_mem_nil,
      or_false] at hl
    rcases hl with rfl | ⟨p, -, rfl | rfl⟩
    · exact count_lf _
    · exact args_lf _
    · exact reply_lf _

/-! ## Every typed model is served -/

/-- C6 `modelServed`: over lawful representations each served shape — one argument or a pair's two,
a plain or an optional result — gives every input the reply of the model's own value. -/
theorem model_served {α β γ : Type} [Wire.Native α] [Wire.Native β] [Wire.Native γ] (ha : Lawful α)
    (hb : Lawful β) (hc : Lawful γ) :
    (∀ (f : α → γ) (x : α), Serves f x (.ok (Wire.Native.toVal (f x)))) ∧
      (∀ (f : α → Option γ) (x : α), Serves f x (optReply (f x))) ∧
      (∀ (f : α → β → γ) (p : α × β), Serves f p (.ok (Wire.Native.toVal (f p.1 p.2)))) ∧
      ∀ (f : α → β → Option γ) (p : α × β), Serves f p (optReply (f p.1 p.2)) := by
  have va : ∀ x : α, (Wire.Native.ofVal (Wire.Native.toVal x) : Option α) = some x := fun x =>
    (ha.1 _ x).2 rfl
  have vb : ∀ x : β, (Wire.Native.ofVal (Wire.Native.toVal x) : Option β) = some x := fun x =>
    (hb.1 _ x).2 rfl
  have line : ∀ o : Option γ, Wire.Answer.line o = resultLayout (optReply o) := fun o => by
    cases o with
    | none => exact printNone_eq
    | some b => exact printResult_eq _
  have typed : ∀ o : Option γ, Typed (.option (Wire.Native.ty γ)) (optReply o) := fun o => by
    cases o with
    | none => trivial
    | some b => exact hc.2 b
  refine
    ⟨fun f x => ⟨?_, hc.2 _, ?_⟩, fun f x => ⟨?_, typed _, ?_⟩, fun f p => ⟨?_, hc.2 _, ?_⟩,
      fun f p => ⟨?_, typed _, ?_⟩⟩
  · exact congrArg (· :: []) (ha.2 x)
  · show (Wire.Native.ofVal (Wire.Native.toVal x)).bind _ = _
    rw [va, Option.bind_some, ← printResult_eq]
    rfl
  · exact congrArg (· :: []) (ha.2 x)
  · show (Wire.Native.ofVal (Wire.Native.toVal x)).bind _ = _
    rw [va, Option.bind_some, ← line]
    rfl
  · show [(Wire.Native.toVal p.1).ty, (Wire.Native.toVal p.2).ty] = _
    rw [ha.2, hb.2]
    rfl
  · show
      (Wire.Native.ofVal (Wire.Native.toVal p.1)).bind
          (fun a => (Wire.Native.ofVal (Wire.Native.toVal p.2)).bind _) =
        _
    rw [va, Option.bind_some, vb, Option.bind_some, ← printResult_eq]
    rfl
  · show [(Wire.Native.toVal p.1).ty, (Wire.Native.toVal p.2).ty] = _
    rw [ha.2, hb.2]
    rfl
  · show
      (Wire.Native.ofVal (Wire.Native.toVal p.1)).bind
          (fun a => (Wire.Native.ofVal (Wire.Native.toVal p.2)).bind _) =
        _
    rw [va, Option.bind_some, vb, Option.bind_some, ← line]
    rfl

/-- C6 `servedLawful`: every served representation is lawful. -/
theorem served_lawful :
    Lawful (List UInt8) ∧
      Lawful ByteArray ∧
      Lawful (List Char) ∧
      Lawful (List UInt16) ∧ Lawful Nat ∧ Lawful Int ∧ Lawful Ordering ∧ Lawful Version :=
  ⟨⟨native_bytes, native_tys.1⟩, ⟨native_byteArray, native_tys.2.1⟩,
    ⟨native_text, native_tys.2.2.1⟩, ⟨native_utf16, native_tys.2.2.2.1⟩,
    ⟨native_nat, native_tys.2.2.2.2.1⟩, ⟨native_int, native_tys.2.2.2.2.2.1⟩,
    ⟨native_ordering, native_tys.2.2.2.2.2.2.1⟩, ⟨native_version, native_tys.2.2.2.2.2.2.2⟩⟩

end FvdepAudit.Oracle.SampleRead.Link

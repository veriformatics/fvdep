import FvdepAudit.Hash.Proof.Frame
import FvdepAudit.Manifest.Proof.Rules
import FvdepAudit.Package.Grammar.Proof
import FvdepAudit.Scan.Model.Spec
import FvdepCore.Scan.Sri

/-! `sriExact`: the shipped SRI parse = K4's syntax (`Spec.SriS`). -/

namespace FvdepAudit.Scan.Model.Proof

open FvdepCore.Scan FvdepAudit.Scan.Model.Spec

/-! ## The alphabet -/

/-- The code point of the alphabet's character of value `n < 64`. -/
def code (n : Nat) : Nat :=
  if n < 26 then n + 65
  else if n < 52 then n + 71 else if n < 62 then n - 4 else if n = 62 then 43 else 47

theorem b64Char_code : ∀ n, n < 64 → (b64Char n).toNat = code n := by decide

theorem sextet_b64Char : ∀ n, n < 64 → Sri.sextet (b64Char n) = some n := by decide

theorem b64Char_ne : ∀ n, n < 64 → b64Char n ≠ '=' ∧ b64Char n ≠ ' ' := by decide

theorem sextet_code {c : Char} {n : Nat} (h : Sri.sextet c = some n) :
    n < 64 ∧ c.toNat = code n := by
  unfold Sri.sextet at h
  split at h <;> rename_i h1
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    simp only [Option.some.injEq] at h
    subst h
    unfold code
    refine ⟨by omega, ?_⟩
    repeat' split
    all_goals omega
  split at h <;> rename_i h2
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    simp only [Option.some.injEq] at h
    subst h
    unfold code
    refine ⟨by omega, ?_⟩
    repeat' split
    all_goals omega
  split at h <;> rename_i h3
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    simp only [Option.some.injEq] at h
    subst h
    unfold code
    refine ⟨by omega, ?_⟩
    repeat' split
    all_goals omega
  split at h <;> rename_i h4
  · simp only [beq_iff_eq] at h4
    simp only [Option.some.injEq] at h
    subst h
    simp [code, h4]
  split at h <;> rename_i h5
  · simp only [beq_iff_eq] at h5
    simp only [Option.some.injEq] at h
    subst h
    simp [code, h5]
  · simp at h

theorem sextet_some {c : Char} {n : Nat} (h : Sri.sextet c = some n) : n < 64 ∧ b64Char n = c := by
  obtain ⟨hn, hc⟩ := sextet_code h
  exact ⟨hn, Char.toNat_inj.mp (by rw [b64Char_code n hn, hc])⟩

theorem toUInt8_toNat {n : Nat} (h : n < 256) : n.toUInt8.toNat = n := by
  simp only [Nat.toUInt8, UInt8.toNat_ofNat', Nat.reducePow]
  omega

theorem byte_eq {n : Nat} {x : UInt8} (h : n = x.toNat) : n.toUInt8 = x := by
  have hx : x.toNat < 256 := x.toNat_lt
  apply UInt8.toNat_inj.mp
  rw [toUInt8_toNat (by omega)]
  exact h

theorem cons_congr {α : Type} {a b : α} {l l' : List α} (h : a = b) (h' : l = l') :
    a :: l = b :: l' := by rw [h, h']

/-! ## The encoding, group by group -/

theorem b64_three (x y z : UInt8) (rest : List UInt8) :
    b64 (x :: y :: z :: rest) =
      b64Char (x.toNat / 4) ::
        b64Char (x.toNat % 4 * 16 + y.toNat / 16) ::
        b64Char (y.toNat % 16 * 4 + z.toNat / 64) :: b64Char (z.toNat % 64) :: b64 rest := by
  have hx : x.toNat < 256 := x.toNat_lt
  have hy : y.toNat < 256 := y.toNat_lt
  have hz : z.toNat < 256 := z.toNat_lt
  simp only [b64, sixes, Nat.reducePow, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append]
  refine
      cons_congr (congrArg b64Char ?_)
        (cons_congr (congrArg b64Char ?_)
          (cons_congr (congrArg b64Char ?_) (cons_congr (congrArg b64Char ?_) rfl))) <;>
    omega

theorem b64_two (x y : UInt8) :
    b64 [x, y] =
      [b64Char (x.toNat / 4), b64Char (x.toNat % 4 * 16 + y.toNat / 16), b64Char (y.toNat % 16 * 4),
        '='] := by
  have hx : x.toNat < 256 := x.toNat_lt
  have hy : y.toNat < 256 := y.toNat_lt
  simp only [b64, sixes, Nat.reducePow, List.take_succ_cons, List.take_zero, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append]
  refine
      cons_congr (congrArg b64Char ?_)
        (cons_congr (congrArg b64Char ?_) (cons_congr (congrArg b64Char ?_) rfl)) <;>
    omega

theorem b64_one (x : UInt8) :
    b64 [x] = [b64Char (x.toNat / 4), b64Char (x.toNat % 4 * 16), '=', '='] := by
  have hx : x.toNat < 256 := x.toNat_lt
  simp only [b64, sixes, Nat.reducePow, List.take_succ_cons, List.take_zero, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append]
  refine cons_congr (congrArg b64Char ?_) (cons_congr (congrArg b64Char ?_) rfl) <;> omega

theorem b64_chars : ∀ (bs : List UInt8) (c : Char), c ∈ b64 bs → c ≠ ' '
  | x :: y :: z :: rest, c, h => by
    have hx : x.toNat < 256 := x.toNat_lt
    have hy : y.toNat < 256 := y.toNat_lt
    have hz : z.toNat < 256 := z.toNat_lt
    rw [b64_three] at h
    simp only [List.mem_cons] at h
    rcases h with rfl | rfl | rfl | rfl | h
    · exact (b64Char_ne _ (by omega)).2
    · exact (b64Char_ne _ (by omega)).2
    · exact (b64Char_ne _ (by omega)).2
    · exact (b64Char_ne _ (by omega)).2
    · exact b64_chars rest c h
  | [x, y], c, h => by
    have hx : x.toNat < 256 := x.toNat_lt
    have hy : y.toNat < 256 := y.toNat_lt
    rw [b64_two] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact (b64Char_ne _ (by omega)).2
    · exact (b64Char_ne _ (by omega)).2
    · exact (b64Char_ne _ (by omega)).2
    · decide
  | [x], c, h => by
    have hx : x.toNat < 256 := x.toNat_lt
    rw [b64_one] at h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact (b64Char_ne _ (by omega)).2
    · exact (b64Char_ne _ (by omega)).2
    · decide
    · decide
  | [], c, h => by simp [b64] at h

/-! ## Decoding -/

theorem decode_quad (p q r s : Nat) (hp : p < 64) (hq : q < 64) (hr : r < 64) (hs : s < 64)
    {rest : List Char} {t : List UInt8} (ht : Sri.decode rest = some t) :
    Sri.decode (b64Char p :: b64Char q :: b64Char r :: b64Char s :: rest) =
      some
        ((p * 4 + q / 16).toUInt8 ::
          (q % 16 * 16 + r / 4).toUInt8 :: (r % 4 * 64 + s).toUInt8 :: t) := by
  have hr' : b64Char r ≠ '=' := (b64Char_ne r hr).1
  have hs' : b64Char s ≠ '=' := (b64Char_ne s hs).1
  simp [Sri.decode, sextet_b64Char p hp, sextet_b64Char q hq, sextet_b64Char r hr,
    sextet_b64Char s hs, hr', hs', ht]

theorem decode_two (p q r : Nat) (hp : p < 64) (hq : q < 64) (hr : r < 64) :
    Sri.decode [b64Char p, b64Char q, b64Char r, '='] =
      if r % 4 = 0 then some [(p * 4 + q / 16).toUInt8, (q % 16 * 16 + r / 4).toUInt8]
      else none := by
  have hr' : b64Char r ≠ '=' := (b64Char_ne r hr).1
  simp [Sri.decode, sextet_b64Char p hp, sextet_b64Char q hq, sextet_b64Char r hr, hr']

theorem decode_one (p q : Nat) (hp : p < 64) (hq : q < 64) :
    Sri.decode [b64Char p, b64Char q, '=', '='] =
      if q % 16 = 0 then some [(p * 4 + q / 16).toUInt8] else none := by
  simp [Sri.decode, sextet_b64Char p hp, sextet_b64Char q hq]

theorem decode_b64 : ∀ bs : List UInt8, Sri.decode (b64 bs) = some bs
  | x :: y :: z :: rest => by
    have hx : x.toNat < 256 := x.toNat_lt
    have hy : y.toNat < 256 := y.toNat_lt
    have hz : z.toNat < 256 := z.toNat_lt
    rw [b64_three, decode_quad _ _ _ _ ?_ ?_ ?_ ?_ (decode_b64 rest)]
    · exact
        congrArg some
          (cons_congr (byte_eq (by omega))
            (cons_congr (byte_eq (by omega)) (cons_congr (byte_eq (by omega)) rfl)))
    all_goals omega
  | [x, y] => by
    have hx : x.toNat < 256 := x.toNat_lt
    have hy : y.toNat < 256 := y.toNat_lt
    have h4 : y.toNat % 16 * 4 % 4 = 0 := by omega
    rw [b64_two, decode_two _ _ _ (by omega) (by omega) (by omega),
      ite_eq_left_of_eq_true _ _ (eq_true h4)]
    exact congrArg some (cons_congr (byte_eq (by omega)) (cons_congr (byte_eq (by omega)) rfl))
  | [x] => by
    have hx : x.toNat < 256 := x.toNat_lt
    have h16 : x.toNat % 4 * 16 % 16 = 0 := by omega
    rw [b64_one, decode_one _ _ (by omega) (by omega), ite_eq_left_of_eq_true _ _ (eq_true h16)]
    exact congrArg some (cons_congr (byte_eq (by omega)) rfl)
  | [] => by simp [b64, Sri.decode]

theorem b64_of_decode : ∀ (cs : List Char) (bs : List UInt8), Sri.decode cs = some bs → cs = b64 bs
  | [], bs, h => by
    simp only [Sri.decode, Option.some.injEq] at h
    subst h
    rfl
  | [_], _, h => by simp [Sri.decode] at h
  | [_, _], _, h => by simp [Sri.decode] at h
  | [_, _, _], _, h => by simp [Sri.decode] at h
  | a :: b :: c :: d :: rest, bs, h => by
    rcases ha : Sri.sextet a with _ | p
    · simp [Sri.decode, ha] at h
    rcases hb : Sri.sextet b with _ | q
    · simp [Sri.decode, ha, hb] at h
    obtain ⟨hp, rfl⟩ := sextet_some ha
    obtain ⟨hq, rfl⟩ := sextet_some hb
    simp only [Sri.decode, ha, hb, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · rename_i h1
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h1
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h1
      split at h
      · rename_i h16
        simp only [beq_iff_eq] at h16
        simp only [Option.some.injEq] at h
        subst h
        rw [b64_one]
        refine cons_congr (congrArg b64Char ?_) (cons_congr (congrArg b64Char ?_) rfl)
        · rw [toUInt8_toNat (by omega)]
          omega
        · rw [toUInt8_toNat (by omega)]
          omega
      · simp at h
    rcases hc : Sri.sextet c with _ | r
    · simp [hc] at h
    obtain ⟨hr, rfl⟩ := sextet_some hc
    simp only [hc, Option.bind_some] at h
    split at h
    · rename_i h2
      simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      split at h
      · rename_i h4
        simp only [beq_iff_eq] at h4
        simp only [Option.some.injEq] at h
        subst h
        rw [b64_two]
        refine
          cons_congr (congrArg b64Char ?_)
            (cons_congr (congrArg b64Char ?_) (cons_congr (congrArg b64Char ?_) rfl))
        · rw [toUInt8_toNat (by omega)]
          omega
        · rw [toUInt8_toNat (by omega), toUInt8_toNat (by omega)]
          omega
        · rw [toUInt8_toNat (by omega)]
          omega
      · simp at h
    rcases hd : Sri.sextet d with _ | s
    · simp [hd] at h
    obtain ⟨hs, rfl⟩ := sextet_some hd
    simp only [hd, Option.bind_some] at h
    rcases ht : Sri.decode rest with _ | t
    · simp [ht] at h
    simp only [ht, Option.bind_some, Option.some.injEq] at h
    subst h
    rw [b64_three, b64_of_decode rest t ht]
    refine
      cons_congr (congrArg b64Char ?_)
        (cons_congr (congrArg b64Char ?_)
          (cons_congr (congrArg b64Char ?_) (cons_congr (congrArg b64Char ?_) rfl)))
    · rw [toUInt8_toNat (by omega)]
      omega
    · rw [toUInt8_toNat (by omega), toUInt8_toNat (by omega)]
      omega
    · rw [toUInt8_toNat (by omega), toUInt8_toNat (by omega)]
      omega
    · rw [toUInt8_toNat (by omega)]
      omega

/-! ## Tokens -/

theorem algBytes_some {cs : List Char} {n : Nat} (h : Sri.algBytes cs = some n) :
    (String.ofList cs, n) ∈ sriAlgs := by
  unfold Sri.algBytes at h
  split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> decide

theorem algBytes_mem {alg : String} {n : Nat} (h : (alg, n) ∈ sriAlgs) :
    Sri.algBytes alg.toList = some n ∧ '-' ∉ alg.toList ∧ ' ' ∉ alg.toList := by
  simp only [sriAlgs, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

theorem token_some {tok : List Char} {out : String × String} (h : Sri.token tok = some out) :
    SriTokenS tok out := by
  rcases hb : FvdepCore.Package.Grammar.brk '-' tok with ⟨alg, _ | text⟩
  · simp [Sri.token, hb] at h
  rcases hn : Sri.algBytes alg with _ | n
  · simp [Sri.token, hb, hn] at h
  rcases hd : Sri.decode text with _ | bs
  · simp [Sri.token, hb, hn, hd] at h
  simp only [Sri.token, hb, hn, hd] at h
  split at h
  · rename_i hlen
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨htok, -⟩ := FvdepAudit.Package.Grammar.Proof.brk_some hb
    refine ⟨String.ofList alg, n, bs, algBytes_some hn, by simpa using hlen, ?_, ?_⟩
    · rw [htok, String.toList_ofList, b64_of_decode text bs hd]
    · rw [FvdepAudit.Hash.Proof.hex_exact]
  · simp at h

theorem token_of {tok : List Char} {out : String × String} (h : SriTokenS tok out) :
    Sri.token tok = some out ∧ ' ' ∉ tok := by
  obtain ⟨alg, n, bs, hmem, rfl, rfl, rfl⟩ := h
  obtain ⟨hn, hdash, hsp⟩ := algBytes_mem hmem
  refine ⟨?_, ?_⟩
  · simp [Sri.token, FvdepAudit.Package.Grammar.Proof.brk_append '-' _ _ hdash, hn, decode_b64,
      FvdepAudit.Hash.Proof.hex_exact]
  · simp only [List.mem_append, List.mem_cons, not_or]
    exact ⟨hsp, by decide, fun hb => b64_chars bs ' ' hb rfl⟩

/-! ## The text -/

theorem mapM_zip {α β : Type} (f : α → Option β) :
    ∀ (l : List α) (r : List β),
      l.mapM f = some r ↔ l.length = r.length ∧ ∀ p ∈ l.zip r, f p.1 = some p.2
  | [], [] => by simp
  | [], _ :: _ => by simp
  | a :: l, [] => by
    constructor
    · intro h
      rw [List.mapM_cons] at h
      rcases hfa : f a with _ | x
      · simp [hfa] at h
      rcases hl : l.mapM f with _ | xs
      · simp [hfa, hl] at h
      simp [hfa, hl] at h
    · rintro ⟨h, -⟩
      simp at h
  | a :: l, b :: r => by
    have ih := mapM_zip f l r
    constructor
    · intro h
      rw [List.mapM_cons] at h
      rcases hfa : f a with _ | x
      · simp [hfa] at h
      rcases hl : l.mapM f with _ | xs
      · simp [hfa, hl] at h
      simp only [hfa, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
        List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hlen, hall⟩ := ih.mp hl
      refine ⟨by simp [hlen], ?_⟩
      intro p hp
      simp only [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact hfa
      · exact hall p hp
    · rintro ⟨hlen, hall⟩
      have hfa : f a = some b := hall (a, b) (by simp)
      have hl : l.mapM f = some r := ih.mpr ⟨by simpa using hlen, fun p hp => hall p (by simp [hp])⟩
      simp [List.mapM_cons, hfa, hl]

theorem mem_zip_left {α β : Type} :
    ∀ {l : List α} {r : List β} {a : α}, l.length = r.length → a ∈ l → ∃ b, (a, b) ∈ l.zip r
  | [], _, _, _, ha => by simp at ha
  | _ :: _, [], _, h, _ => by simp at h
  | x :: l, y :: r, a, h, ha => by
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact ⟨y, by simp⟩
    · obtain ⟨b, hb⟩ := mem_zip_left (by simpa using h) ha
      exact ⟨b, by simp [hb]⟩

/-- `sriExact`. -/
theorem parse_iff (s : String) (outs : List (String × String)) :
    Sri.parse s = some outs ↔ SriS s outs := by
  show (FvdepCore.Ids.cut ' ' s.toList).mapM Sri.token = some outs ↔ _
  rw [mapM_zip]
  constructor
  · rintro ⟨hlen, hall⟩
    refine
      ⟨FvdepCore.Ids.cut ' ' s.toList, FvdepCore.Ids.cut_ne_nil ' ' _, ?_, hlen, fun p hp =>
        token_some (hall p hp)⟩
    rw [← FvdepAudit.Manifest.Proof.join_eq, FvdepCore.Ids.join_cut]
  · rintro ⟨toks, hne, hs, hlen, hall⟩
    have hfree : ∀ tok ∈ toks, ' ' ∉ tok := by
      intro tok ht
      obtain ⟨o, ho⟩ := mem_zip_left hlen ht
      exact (token_of (hall _ ho)).2
    have hcut : FvdepCore.Ids.cut ' ' s.toList = toks := by
      rw [hs, ← FvdepAudit.Manifest.Proof.join_eq]
      exact FvdepCore.Ids.cut_join ' ' toks hne hfree
    rw [hcut]
    exact ⟨hlen, fun p hp => (token_of (hall p hp)).1⟩

end FvdepAudit.Scan.Model.Proof

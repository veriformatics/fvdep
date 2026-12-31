import FvdepAudit.Wasm.Number.Proof.Arith
import FvdepAudit.Wasm.Number.Proof.Bits
import FvdepAudit.Wasm.Number.Proof.Numbers
import FvdepAudit.Wasm.Number.Spec

/-! The claims about the runtime's numbers (contract `docs/contracts/U27-numbers.md` F4, N, Z), one
per entry, in the words of `FvdepAudit.Wasm.Number.Spec`. -/

namespace FvdepAudit.Wasm.Number.Proof

open FvdepCore.Wasm.Number
open FvdepAudit.Wasm.Number.Spec

theorem number_spells (b : ByteArray) : number b = spells b := by
  have h : ∀ l : List UInt8, value l = l.foldr (fun byte rest => byte.toNat + 256 * rest) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons b t ih => rw [value, ih, List.foldr_cons]
  exact h _

theorem plain_top (b : ByteArray) : Plain b ↔ Top b := by
  have l : b.data.toList.length = b.size := rfl
  rw [Top, List.getLast?_eq_getElem?, l]
  rcases Nat.eq_zero_or_pos b.size with z | pos
  · have : b.data.toList = [] := List.eq_nil_of_length_eq_zero z
    rw [this]
    simp only [List.getElem?_nil, reduceCtorEq, not_false_eq_true, iff_true, ne_eq]
    intro h
    omega
  · rw [List.getElem?_eq_getElem (by omega)]
    constructor
    · intro h e
      exact h pos (Option.some.inj e)
    · intro h _ e
      exact h (congrArg some e)

/-- A result in the claims' words. -/
theorem told {b : ByteArray} {n : Nat} (h : number b = n ∧ Plain b) : spells b = n ∧ Top b :=
  ⟨(number_spells b).symm.trans h.1, (plain_top b).mp h.2⟩

theorem big_exact : ∀ b : ByteArray, (∃ a : Big, a.bytes = b) ↔ Top b ∧ b.size + 16 ≤ 2 ^ 31 := by
  intro b
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨(plain_top _).mp a.plain, a.fits⟩
  · intro h
    exact ⟨⟨b, (plain_top b).mpr h.1, h.2⟩, rfl⟩

theorem of_exact : ∀ (room : USize) (n : UInt64), spells (of room n) = n.toNat ∧ Top (of room n) :=
  fun room n => told (of_number room n)

theorem low_exact : ∀ a : Big, (low a).toNat = spells a.bytes % 2 ^ 64 := by
  intro a
  rw [low_number, number_spells]

theorem compare_exact :
    ∀ a b : Big,
      FvdepCore.Wasm.Number.compare a b = Ord.compare (spells a.bytes) (spells b.bytes) := by
  intro a b
  rw [compare_order, number_spells, number_spells]

theorem add_exact :
    ∀ a b : Big, spells (add a b) = spells a.bytes + spells b.bytes ∧ Top (add a b) := by
  intro a b
  have h := told (add_number a b)
  rwa [number_spells, number_spells] at h

theorem sub_exact :
    ∀ a b : Big, spells (sub a b) = spells a.bytes - spells b.bytes ∧ Top (sub a b) := by
  intro a b
  have h := told (sub_number a b)
  rwa [number_spells, number_spells] at h

theorem mul_exact :
    ∀ a b : Big, spells (mul a b) = spells a.bytes * spells b.bytes ∧ Top (mul a b) := by
  intro a b
  have h := told (mul_number a b)
  rwa [number_spells, number_spells] at h

theorem divide_exact :
    ∀ a b : Big,
      (spells (divide a b).quotient = spells a.bytes / spells b.bytes ∧ Top (divide a b).quotient) ∧
        spells (divide a b).rest = spells a.bytes % spells b.bytes ∧ Top (divide a b).rest := by
  intro a b
  have ⟨q, qp, r, rp⟩ := divide_number a b
  have h := told ⟨q, qp⟩
  have g := told ⟨r, rp⟩
  rw [number_spells, number_spells] at h g
  exact ⟨h, g⟩

theorem up_exact :
    ∀ (a : Big) (s : UInt64),
      s.toNat < 2 ^ 34 → spells (up a s) = spells a.bytes * 2 ^ s.toNat ∧ Top (up a s) := by
  intro a s hs
  have h := told (up_number a s hs)
  rwa [number_spells] at h

theorem down_exact :
    ∀ a t : Big, spells (down a t) = spells a.bytes / 2 ^ spells t.bytes ∧ Top (down a t) := by
  intro a t
  have h := told (down_number a t)
  rwa [number_spells, number_spells] at h

theorem land_exact :
    ∀ a b : Big, spells (land a b) = spells a.bytes &&& spells b.bytes ∧ Top (land a b) := by
  intro a b
  have h := told (land_number a b)
  rwa [number_spells, number_spells] at h

theorem lor_exact :
    ∀ a b : Big, spells (lor a b) = spells a.bytes ||| spells b.bytes ∧ Top (lor a b) := by
  intro a b
  have h := told (lor_number a b)
  rwa [number_spells, number_spells] at h

theorem xor_exact :
    ∀ a b : Big, spells (xor a b) = spells a.bytes ^^^ spells b.bytes ∧ Top (xor a b) := by
  intro a b
  have h := told (xor_number a b)
  rwa [number_spells, number_spells] at h

theorem log2_exact : ∀ a : Big, (log2 a).toNat = (spells a.bytes).log2 := by
  intro a
  rw [log2_number, number_spells]

theorem trailing_exact : ∀ a : Big, (trailing a).toNat = (spells a.bytes).trailingZeros := by
  intro a
  rw [trailing_number, number_spells]

theorem power_exact : ∀ (a : Nat) (e : Big) (m : Nat), power a e m = a ^ spells e.bytes % m := by
  intro a e m
  rw [power_number, number_spells]

theorem gcd_exact : ∀ a b : Nat, FvdepCore.Wasm.Number.gcd a b = Nat.gcd a b := gcd_number

theorem decimal_exact :
    ∀ s : ByteArray,
      s.size + 16 ≤ 2 ^ 31 →
        (∀ c ∈ s.data.toList, 48 ≤ c.toNat ∧ c.toNat ≤ 57) →
        decimal s = spelled s.data.toList := decimal_number

theorem ilow_exact :
    ∀ (x : Bool) (d : Big), ((ilow x d).toNat : Int) = signed x (spells d.bytes) % 2 ^ 64 := by
  intro x d
  rw [ilow_number, number_spells]

end FvdepAudit.Wasm.Number.Proof

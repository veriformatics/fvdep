import FvdepCore.Wasm.Number

/-! The words of the claims about the runtime's numbers (contract `docs/contracts/U27-numbers.md`
F, N, Z), stated apart from the module that they are about. -/

namespace FvdepAudit.Wasm.Number.Spec

/-- The number that bytes spell in base 256, the lowest first. -/
def spells (b : ByteArray) : Nat := b.data.toList.foldr (fun byte rest => byte.toNat + 256 * rest) 0

/-- The highest byte is not 0; an array without a byte = 0. -/
def Top (b : ByteArray) : Prop := b.data.toList.getLast? ≠ some 0

/-- The integer that a sign (true = negative) + an amount mean. -/
def signed (x : Bool) (a : Nat) : Int := if x then -(a : Int) else (a : Int)

def meaning (s : FvdepCore.Wasm.Number.Signed) : Int := signed s.negative s.amount

/-- The number that the digits '0' (the byte 48) to '9' (57) spell. -/
def spelled (l : List UInt8) : Nat := l.foldl (fun n c => 10 * n + (c.toNat - 48)) 0

end FvdepAudit.Wasm.Number.Spec

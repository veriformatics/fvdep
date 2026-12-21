import FvdepCore.Hash.Frame

/-! SHA-512 by HACL*'s verified C (contract `docs/contracts/U13-growth.md` I3 + A5: an npm archive's
`dist.integrity`; `c/fvdep_sha512.c`). Tested residue `sha`: no Lean theorem covers the C. The
`@[extern]` constant lies in the residue's boundary (ledger). -/

namespace FvdepIO.Hash

/-- SHA-512 of the bytes (64 bytes); every size is hashed (the length counts in 128 bits). -/
@[extern "fvdep_sha512"]
opaque sha512 (input : @& ByteArray) : ByteArray

/-- SHA-512 as lowercase hex (128 characters). -/
def sha512Hex (b : ByteArray) : String := FvdepCore.Hash.hex (sha512 b)

end FvdepIO.Hash

import Fvdep.Profiles.Cpython.Base64.V1_0_0
import Fvdep.Profiles.Crates.Base64.V1_0_0
import Fvdep.Profiles.Npm.Base64Js.V1_0_0
import Fvdep.Profiles.Pypi.Pyjwt.V1_0_0

/-! The launch profiles' size bounds: each = the largest input its runtime's deterministic size
check passes (contract `docs/contracts/U10-profiles.md` L0). No proof registry imports this module:
Lean's kernel checks it (the build, `fvdep index`'s replay); the admission kernels never read it. -/

namespace FvdepProofs.Profiles.Bounds

section

open Fvdep.Profiles.Crates.Base64.V1_0_0

/-- crates: the padded encoding of `encodeMax` bytes fits one `Vec<u8>`; of one byte more, not. -/
theorem cratesEncodeMax :
    4 * ((encodeMax + 2) / 3) ≤ isizeMax ∧ isizeMax < 4 * ((encodeMax + 1 + 2) / 3) := by decide

/-- crates: the decoded estimate of the longest slice, 3·⌈n / 4⌉ bytes, fits one `Vec<u8>`. -/
theorem cratesDecodeEstimate : (isizeMax + 3) / 4 * 3 ≤ isizeMax := by decide

end

section

open Fvdep.Profiles.Cpython.Base64.V1_0_0

/-- CPython: `b2a_base64`'s request for `encodeMax` bytes (2n + 2) fits a bytes object; for one
byte more, not; `BASE64_MAXBIN` lies above `encodeMax`. -/
theorem cpythonEncodeMax :
    2 * encodeMax + 2 ≤ pySsizeTMax - bytesHeader ∧
      pySsizeTMax - bytesHeader < 2 * (encodeMax + 1) + 2 ∧ encodeMax < (pySsizeTMax - 3) / 2 := by
  decide

/-- CPython: `decodeMax` = the longest bytes object. -/
theorem cpythonDecodeMax : decodeMax = pySsizeTMax - bytesHeader := by decide

end

section

open Fvdep.Profiles.Npm.Base64Js.V1_0_0

/-- base64-js: the encoding of `encodeMax` bytes is a V8 string; of one byte more, not. -/
theorem base64JsEncodeMax :
    4 * ((encodeMax + 2) / 3) ≤ v8MaxLength ∧ v8MaxLength < 4 * ((encodeMax + 1 + 2) / 3) := by
  decide

end

section

open Fvdep.Profiles.Pypi.Pyjwt.V1_0_0

/-- PyJWT: over an input of at most `decodeMax` bytes, completed to a multiple of four, CPython's
`int` count of `=` signs + the group position (at most 3) stays within INT_MAX; four bytes more,
not. -/
theorem pyjwtDecodeMax :
    decodeMax % 4 = 0 ∧ decodeMax + 3 ≤ 2147483647 ∧ 2147483647 < decodeMax + 4 := by decide

end

end FvdepProofs.Profiles.Bounds

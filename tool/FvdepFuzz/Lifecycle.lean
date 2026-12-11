import FvdepCore.Lifecycle.Feed

/-! Fuzz target `lifecycle-decode` (contract U11 Q5): bytes → `decodeLifecycle`; an accepted feed
re-encodes (it is well formed) to bytes that decode back to it; a violation panics. -/

namespace FvdepFuzz

open FvdepCore.Lifecycle

@[export fvdep_fuzz_lifecycle]
def lifecycleTarget (b : ByteArray) : UInt8 :=
  match decodeLifecycle b with
  | .error _ => 0
  | .ok f =>
    match encodeLifecycle f with
    | .error _ => panic! "lifecycle-decode: an accepted feed does not re-encode"
    | .ok bytes =>
      match decodeLifecycle bytes with
      | .ok g =>
        if g = f then 0 else panic! "lifecycle-decode: re-encoded bytes decode to another feed"
      | .error _ => panic! "lifecycle-decode: re-encoded bytes are refused"

end FvdepFuzz

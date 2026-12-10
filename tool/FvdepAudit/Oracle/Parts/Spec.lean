import FvdepCore.Oracle
import FvdepCore.Protocol

/-! Spec of the oracle's partitions (contract `docs/contracts/U10-profiles.md` C4), written apart
from `FvdepCore.Protocol.decodeAmong` + `FvdepCore.Oracle.interleave`: a request line names an
operation (J's `{args, op}` layout) — the first signature of that name decides it as
`decodeRequest` would; the merged replies = one per request, each refused request's `invalid` reply
where it stands, each partition's replies at its requests' positions in order. Shared with the
shipped code: J's decoder + `decodeRequest` (U4 B3's stages + reasons). -/

namespace FvdepAudit.Oracle.Parts.Spec

open FvdepCore FvdepCore.Protocol FvdepCore.Oracle

/-- J reads the line as an object of exactly `args` (an array) + `op` = `op`. -/
def Names (line : ByteArray) (op : String) : Prop :=
  ∃ args, Json.decode line = .ok (.obj [("args", .arr args), ("op", .str op)])

/-- `s` = `sigs[k]`, the first signature named `s.op`. -/
def FirstOp (sigs : List Sig) (k : Nat) (s : Sig) : Prop :=
  sigs[k]? = some s ∧ ∀ j t, j < k → sigs[j]? = some t → t.op ≠ s.op

/-- The merged replies `out` of the slots `ss` + the partitions' replies `qs`: one per request, a
refused request's `invalid` reply where it stands, the replies at partition `k`'s positions =
`qs[k]` in order (every partition's replies used up). -/
def Interleaved (ss : List Slot) (qs : List (List Reply)) (out : List Reply) : Prop :=
  out.length = ss.length ∧
    (∀ (j : Nat) (r : String), ss[j]? = some (Slot.invalid r) → out[j]? = some (Reply.invalid r)) ∧
    ∀ k, ((ss.zip out).filter fun p => p.1 == .valid k).map (fun p => p.2) = qs[k]?.getD []

end FvdepAudit.Oracle.Parts.Spec

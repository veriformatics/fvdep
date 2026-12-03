import FvdepAudit.Json.Spec
import FvdepAudit.Protocol.Spec
import FvdepCore.Workflow.Adapter

/-! C9 + C10's pure parts written apart (contract `docs/contracts/U8-workflow.md`): the reply
profile (J's outcome without J1's string cap), §8's four reply forms, a reply line's reading. -/

namespace FvdepAudit.Workflow.Adapter.Spec

open FvdepCore.Json (Value DecodeError)
open FvdepCore.Protocol FvdepAudit.Json.Spec FvdepAudit.Protocol.Spec
open FvdepCore.Workflow.Adapter (AdapterReply ReplyFault)

/-- C10's reply profile: J's outcome without the string cap (a line ≤ 1 MiB bounds its strings) —
too deep, no derivation, a repeated key, else the value with members sorted. -/
inductive LooseOutcome (b : Bytes) : Except DecodeError Value → Prop
  | deep : maxDepth < lexicalDepth b → LooseOutcome b (.error .tooLarge)
  | malformed : lexicalDepth b ≤ maxDepth → (∀ v, ¬Text b v) → LooseOutcome b (.error .malformed)
  |
  duplicate {v : Value} :
    lexicalDepth b ≤ maxDepth →
      Text b v → hasDupKey v = true → LooseOutcome b (.error (.duplicateKey (site v)))
  |
  ok {v : Value} :
    lexicalDepth b ≤ maxDepth → Text b v → hasDupKey v = false → LooseOutcome b (.ok (canon v))

/-- The type an `ok` value carries: a result's, an optional result's `some` value's. -/
def okTy : RTy → Ty
  | .plain t => t
  | .option t => t

/-- §8's four reply forms over a decoded value (members sorted), an `ok` value at `t` — one no value
of type `t` encodes to = `foreign` (compared, never a fault). -/
inductive FormIs (t : Ty) : Value → AdapterReply → Prop
  | ok (x : Val) : x.ty = t → FormIs t (.obj [("ok", valSpec x)]) (.ok x)
  |
  foreign (w : Value) :
    (∀ x : Val, x.ty = t → valSpec x ≠ w) → FormIs t (.obj [("ok", w)]) (.foreign w)
  | err (s : String) : FormIs t (.obj [("err", .str s)]) .err
  | unsupported : FormIs t (.obj [("unsupported", .bool true)]) .unsupported
  | invalid (s : String) : FormIs t (.obj [("invalid", .str s)]) (.invalid s)

/-- C10: a reply line's reading — over 1 MiB = `overCap`; outside the profile = `notJson`; a value
in no form = `notReply`; else its form. -/
inductive ReplyOf (sig : Sig) (b : Bytes) : Except ReplyFault AdapterReply → Prop
  | overCap : 1048576 < b.length → ReplyOf sig b (.error .overCap)
  |
  notJson {e : DecodeError} :
    b.length ≤ 1048576 → LooseOutcome b (.error e) → ReplyOf sig b (.error .notJson)
  |
  form {v : Value} {r : AdapterReply} :
    b.length ≤ 1048576 →
      LooseOutcome b (.ok v) → FormIs (okTy sig.result) v r → ReplyOf sig b (.ok r)
  |
  notReply {v : Value} :
    b.length ≤ 1048576 →
      LooseOutcome b (.ok v) →
      (∀ r, ¬FormIs (okTy sig.result) v r) → ReplyOf sig b (.error .notReply)

end FvdepAudit.Workflow.Adapter.Spec

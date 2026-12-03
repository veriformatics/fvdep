import FvdepCore.Workflow.Adapter
import FvdepFuzz.Oracle
import FvdepFuzz.Protocol

/-! Fuzz target `protocol-reply` (contract U8 T): byte 0 picks a signature (the six launch
signatures + `mixed`); byte 1 even = raw (bytes 2.. as a reply line through `decodeReply`: no panic,
no hang; an accepted `ok` reply's canonical line reads back to the same value, else panic); odd =
generated (a value of the result type from the rest, printed as an `ok` line, read back: a mismatch
panics). -/

namespace FvdepFuzz

open FvdepCore.Protocol FvdepCore.Workflow.Adapter

/-- An `ok` reply's canonical line. -/
def okLine (v : Val) : ByteArray := FvdepCore.Json.print (.obj [("ok", encodeVal v)])

@[export fvdep_fuzz_protocol_reply]
def protocolReplyTarget (b : ByteArray) : UInt8 :=
  let sig := protocolSigs.getD (byteAt b 0 % protocolSigs.size) ⟨"encode", [.bytes], .plain .text⟩
  if byteAt b 1 % 2 == 0 then
    match decodeReply sig (b.extract 2 b.size) with
    | .ok (.ok v) =>
      match decodeReply sig (okLine v) with
      | .ok (.ok w) =>
        if w == v then 0 else panic! "protocol-reply: an ok reply re-reads as another value"
      | _ => panic! "protocol-reply: an ok reply's canonical line is refused"
    | _ => 0
  else
    let v := valOf b (resultTy sig.result) 2
    match decodeReply sig (okLine v) with
    | .ok (.ok w) =>
      if w == v then 0 else panic! "protocol-reply: a generated reply reads as another value"
    | _ => panic! "protocol-reply: a generated ok reply is refused"

end FvdepFuzz

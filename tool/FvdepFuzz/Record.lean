import FvdepCore.Lifecycle.Record

/-! Fuzz target `lifecycle-record` (contract U11 Q5): bytes → L3's `readRecord` for one store key;
a valid record re-encodes to the very bytes read (fvdep writes canonical bytes alone), and a
re-fetch of its own head at its own time leaves it unchanged (L4: its document's notices are
observed); a violation panics. -/

namespace FvdepFuzz

open FvdepCore.Lifecycle

/-- The store key of the seeds (64 hex digits). -/
def recordKey : String := String.ofList (List.replicate 64 'b')

@[export fvdep_fuzz_lifecycle_record]
def lifecycleRecordTarget (b : ByteArray) : UInt8 :=
  match readRecord recordKey (.bytes b) with
  | .valid r =>
    match encodeRecord r with
    | .error _ => panic! "lifecycle-record: a valid record does not re-encode"
    | .ok bytes =>
      if bytes.data != b.data then panic! "lifecycle-record: a valid record's bytes differ from it"
      else
        match transition recordKey (some r) r.document r.commit r.fetched with
        | .write r' b' =>
          if r' == r && b'.data == b.data then 0
          else panic! "lifecycle-record: a re-fetch of the recorded head changes the record"
        | _ => panic! "lifecycle-record: a re-fetch of the recorded head is refused"
  | _ => 0

end FvdepFuzz

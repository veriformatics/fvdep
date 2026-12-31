import FvdepCore.Workflow.Adapter

namespace AdapterT

open FvdepCore FvdepCore.Protocol FvdepCore.Workflow.Adapter

def encodeSig : Sig := ⟨"encode", [.bytes], .plain .text⟩

def decodeSig : Sig := ⟨"decode", [.text], .option .bytes⟩

def compareSig : Sig := ⟨"compare", [.version, .version], .plain .ordering⟩

def parseSig : Sig := ⟨"parse", [.text], .option .version⟩

def line (s : String) : ByteArray := s.toUTF8

def isOk (r : Except ReplyFault AdapterReply) (v : Val) : Bool :=
  match r with
  | .ok (.ok w) => w == v
  | _ => false

def isFault (r : Except ReplyFault AdapterReply) (f : ReplyFault) : Bool :=
  match r with
  | .error g => g == f
  | _ => false

def isReply (r : Except ReplyFault AdapterReply) (a : AdapterReply) : Bool :=
  match r with
  | .ok b => b == a
  | _ => false

/-- Every launch signature. -/
def launchSigs : List Sig :=
  [encodeSig, decodeSig, ⟨"encodeUrl", [.bytes], .plain .text⟩,
    ⟨"decodeUrl", [.text], .option .bytes⟩, parseSig, compareSig]

def cases : List (String × (Unit → Bool)) :=
  [("adapter: the four forms — ok at the result type, err, unsupported, invalid (U8 C10)", fun _ =>
      isOk (decodeReply encodeSig (line "{\"ok\":\"Zm9v\"}")) (.text "Zm9v".toList) &&
        isOk (decodeReply decodeSig (line "{\"ok\":\"666f6f\"}")) (.bytes [0x66, 0x6f, 0x6f]) &&
        isOk (decodeReply compareSig (line " {\"ok\" : \"lt\"} ")) (.ordering .lt) &&
        isReply (decodeReply decodeSig (line "{\"err\":\"bad padding\"}")) .err &&
        isReply (decodeReply encodeSig (line "{\"err\":\"\"}")) .err &&
        isReply (decodeReply encodeSig (line "{\"unsupported\":true}")) .unsupported &&
        isReply (decodeReply encodeSig (line "{\"invalid\":\"unknown op\"}"))
          (.invalid "unknown op")),
    ("adapter: an ok value outside its encoding = foreign (compared); outside §8's forms = " ++
        "notReply (another key, two keys, unsupported false) (U8 C10)",
      fun _ =>
      isReply (decodeReply decodeSig (line "{\"ok\":\"6g\"}")) (.foreign (.str "6g")) &&
        isReply (decodeReply encodeSig (line "{\"ok\":5}")) (.foreign (.int 5)) &&
        isFault (decodeReply encodeSig (line "{\"result\":\"Zm9v\"}")) .notReply &&
        isFault (decodeReply encodeSig (line "{\"err\":\"x\",\"ok\":\"y\"}")) .notReply &&
        isFault (decodeReply encodeSig (line "{\"unsupported\":false}")) .notReply &&
        isFault (decodeReply encodeSig (line "[\"ok\"]")) .notReply),
    ("adapter: not JSON = notJson (a bare word, a repeated key, an empty line, 33 levels) (U8 C10)",
      fun _ =>
      isFault (decodeReply encodeSig (line "not JSON")) .notJson &&
        isFault (decodeReply encodeSig (line "{\"ok\":\"a\",\"ok\":\"b\"}")) .notJson &&
        isFault (decodeReply encodeSig (line "")) .notJson &&
        isFault
          (decodeReply encodeSig
            (line (String.join (List.replicate 33 "[") ++ String.join (List.replicate 33 "]"))))
          .notJson),
    ("adapter: the reply profile — a 98,304-character string read whole; a line at 1 MiB read, " ++
        "one byte more = overCap (U8 C10)",
      fun _ =>
      let long := String.ofList (List.replicate 98304 'X')
      let reply := "{\"ok\":\"Zm9v\"}"
      let pad (n : Nat) := reply ++ String.ofList (List.replicate (n - reply.utf8ByteSize) ' ')
      isOk (decodeReply encodeSig (line ("{\"ok\":\"" ++ long ++ "\"}"))) (.text long.toList) &&
        isOk (decodeReply encodeSig (line (pad 1048576))) (.text "Zm9v".toList) &&
        isFault (decodeReply encodeSig (line (pad 1048577))) .overCap),
    ("adapter: base64.encode's requests — every single byte, lengths 0–4 + 255, distinct, each " ++
        "decoding back (U8 C9)",
      fun _ =>
      let rs := of encodeSig
      let lens :=
        rs.filterMap fun
          | [.bytes b] => some b.length
          | _ => none
      (List.range 256).all (fun b => rs.contains [.bytes [b.toUInt8]]) &&
        [0, 1, 2, 3, 4, 255].all lens.contains &&
        rs.all (fun xs => decodesBack encodeSig xs) &&
        rs.length == rs.eraseDups.length),
    ("adapter: every launch signature — requests decode back, ≥ 1 nonempty value per argument, " ++
        "the same list twice (U8 C9)",
      fun _ =>
      launchSigs.all fun sig =>
        let rs := of sig
        rs.all (fun xs => decodesBack sig xs) && rs == of sig &&
          (List.range sig.args.length).all fun i =>
            rs.any fun xs =>
              match xs.getD i (.nat 0) with
              | .bytes [] | .text [] | .utf16 [] => false
              | _ => true),
    ("adapter: a two-argument signature = per-coordinate edges against a partner + seeded " ++
        "tuples (U8 C9)",
      fun _ =>
      let rs := of compareSig
      let ex := exampleVersions.map Val.version
      ex.all (fun v => rs.contains [v, partner .version] && rs.contains [partner .version, v]) &&
        rs.length > 2 * ex.length)]

end AdapterT

import FvdepCore.Evidence
import FvdepCore.Protocol

/-! The adapter's side of a differential check (contract `docs/contracts/U8-workflow.md` C9 + C10,
interface §8): the requests fvdep sends for a signature (C9: per argument type an edge set + 64
seeded tuples, each line decoding back to its values) + the reply lines it reads (C10's reply
profile: a line ≤ 1 MiB under J's grammar without J1's string cap; §8's four forms, an `ok` value
read at the result type). -/

namespace FvdepCore.Workflow.Adapter

open FvdepCore FvdepCore.Protocol Fvdep.Semver.Version.V1_0_0

/-! ## Replies (C10) -/

/-- A reply line's cap (C10: §8's 98,304-character reply fits; no clipping before comparison). -/
def replyLineBytes : Nat := 1048576

/-- An adapter's reply (§8's four forms; distinct from the oracle's `Protocol.Reply`): `foreign` =
an `ok` value outside the result type's encoding — still an answer, compared (a mismatch: §8's
faults are its enumerated ones). -/
inductive AdapterReply where
  | ok (v : Val)
  | foreign (v : Json.Value)
  | err
  | unsupported
  | invalid (reason : String)
  deriving BEq, Repr

/-- Why a reply line breaks the protocol (C10: infra `adapter`). -/
inductive ReplyFault where
  | overCap
  | notJson
  | notReply
  deriving DecidableEq, Repr

/-- The type an `ok` value carries: the result's (an optional result's `some` value). -/
def resultTy : RTy → Ty
  | .plain t | .option t => t

/-- §8's four forms over a decoded value, an `ok` value read at `t` (outside its encoding =
`foreign`): anything else = `notReply`. -/
def formOf (t : Ty) : Json.Value → Except ReplyFault AdapterReply
  | .obj [("ok", v)] =>
    match decodeVal t v with
    | some x => .ok (.ok x)
    | none => .ok (.foreign v)
  | .obj [("err", .str _)] => .ok .err
  | .obj [("unsupported", .bool true)] => .ok .unsupported
  | .obj [("invalid", .str s)] => .ok (.invalid s)
  | _ => .error .notReply

/-- C10: a reply line (LF excluded) → its reply, or why it breaks the protocol. -/
def decodeReply (sig : Sig) (line : ByteArray) : Except ReplyFault AdapterReply :=
  if replyLineBytes < line.size then .error .overCap
  else
    match Json.decodeLoose line with
    | .error _ => .error .notJson
    | .ok v => formOf (resultTy sig.result) v

/-! ## Requests (C9) -/

/-- A request line (LF excluded): §8's object, its members in J's order. -/
def requestBytes (sig : Sig) (xs : List Val) : ByteArray :=
  Json.print (.obj [("args", .arr (xs.map encodeVal)), ("op", .str sig.op)])

/-- RFC 4648's two alphabets. -/
def standard : List Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList

def url : List Char := "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_".toList

/-- The launch decoders' example texts: RFC 4648 §10's canonical encodings (both alphabets), the
rejected forms (a wrong length, a missing or extra pad, unused bits set, a character outside the
alphabet), SemVer 2.0.0's valid + invalid versions. -/
def exampleTexts : List String :=
  ["Zg==", "Zm8=", "Zm9v", "Zm9vYg==", "Zm9vYmE=", "Zm9vYmFy", "-_-_", "+/+/", "Zg", "Zg=", "Zh==",
    "Zm9vYmFy====", "Z===", "!!!!", "Zm9v Ym", "1.0.0", "1.0.0-alpha", "1.0.0-alpha.1",
    "1.0.0-0.3.7", "1.0.0-x.7.z.92", "1.0.0+20130313144700", "1.0.0-beta+exp.sha.5114f85", "01.0.0",
    "1.0", "1.0.0-", "1.0.0-01", "v1.0.0"]

/-- SemVer 2.0.0's example versions (§9, §10, §11's precedence chain). -/
def exampleVersions : List Version :=
  [⟨1, 0, 0, [], []⟩, ⟨1, 0, 0, [.alnum "alpha".toList], []⟩,
    ⟨1, 0, 0, [.alnum "alpha".toList, .num 1], []⟩,
    ⟨1, 0, 0, [.alnum "alpha".toList, .alnum "beta".toList], []⟩,
    ⟨1, 0, 0, [.alnum "beta".toList], []⟩, ⟨1, 0, 0, [.alnum "beta".toList, .num 2], []⟩,
    ⟨1, 0, 0, [.alnum "beta".toList, .num 11], []⟩, ⟨1, 0, 0, [.alnum "rc".toList, .num 1], []⟩,
    ⟨1, 0, 0, [.num 0, .num 3, .num 7], []⟩,
    ⟨1, 0, 0, [.alnum "x".toList, .num 7, .alnum "z".toList, .num 92], []⟩,
    ⟨1, 0, 0, [.alnum "alpha".toList], ["001".toList]⟩, ⟨1, 0, 0, [], ["20130313144700".toList]⟩,
    ⟨2, 0, 0, [], []⟩, ⟨2, 1, 0, [], []⟩, ⟨2, 1, 1, [], []⟩]

/-- C9's edge values of a type. -/
def edges : Ty → List Val
  | .bytes =>
    ((List.range 5).map fun n => .bytes ((List.range n).map (·.toUInt8))) ++
      [.bytes ((List.range 255).map (·.toUInt8))] ++
      (List.range 256).map fun b => .bytes [b.toUInt8]
  | .text =>
    [.text []] ++
      ([standard, url].flatMap fun a =>
        (List.range 8).flatMap fun n =>
          [.text (a.take (n + 1)), .text (a.take (n + 1) ++ ['='])]) ++
      exampleTexts.map (fun s => .text s.toList) ++
      [.text ['é'], .text ['\x01']]
  | .utf16 => [.utf16 [], .utf16 [65], .utf16 [0xD83D, 0xDE00]]
  | .nat => [.nat 0, .nat 1, .nat 9007199254740991]
  | .int => [.int 0, .int 1, .int 9007199254740991, .int (-1), .int (-9007199254740991)]
  | .ordering => [.ordering .lt, .ordering .eq, .ordering .gt]
  | .version => exampleVersions.map .version

/-- A value's nonempty edge (a fixed partner for the other coordinates). -/
def partner (t : Ty) : Val :=
  ((edges t).filter fun v => v != .bytes [] && v != .text [] && v != .utf16 []).headD (.nat 1)

/-- The next state of C9's fixed generator (a 64-bit linear congruential step, Knuth's MMIX
constants). -/
def step (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616

/-- A seeded value of type `t` from state `s` (sizes bounded: ≤ 32 bytes, ≤ 16 characters, ≤ 4
identifiers) + the next state. -/
def seeded (t : Ty) (s : Nat) : Val × Nat :=
  let pool := standard ++ ['=', 'é', ' ', '.', '-', '+']
  let n := (s / 65536) % 33
  let xs := (List.range n).map fun k => (s / 2 ^ ((k % 7) * 8) + k * 31) % 256
  let s' := step s
  match t with
  | .bytes => (.bytes (xs.map (·.toUInt8)), s')
  | .text => (.text ((xs.take 16).map fun x => pool.getD (x % pool.length) 'A'), s')
  | .utf16 => (.utf16 ((xs.take 8).map fun x => (x * 257).toUInt16), s')
  | .nat => (.nat (s % 9007199254740992), s')
  | .int =>
    (.int
        (if s % 2 == 0 then (s / 2 % 9007199254740992 : Int)
        else -((s / 2 % 9007199254740992 : Nat) : Int)),
      s')
  | .ordering => (.ordering (if s % 3 == 0 then .lt else if s % 3 == 1 then .eq else .gt), s')
  | .version =>
    (.version
        ⟨s % 4, s / 4 % 4, s / 16 % 4,
          (xs.take (n % 5)).map fun x =>
            if x % 2 == 0 then .num (x / 2)
            else .alnum ((List.range (x % 3 + 1)).map fun k => pool.getD (x + k) 'a'),
          []⟩,
      s')

/-- 64 seeded tuples of `ts` from the seed `seed`. -/
def seededTuples (ts : List Ty) (seed : Nat) : List (List Val) :=
  ((List.range 64).foldl
      (fun (acc : List (List Val) × Nat) _ =>
          let (tuple, s) :=
          ts.foldl
            (fun (p : List Val × Nat) t =>
              let (v, s') := seeded t p.2;
              (p.1 ++ [v], s'))
            ([], acc.2)
          (acc.1 ++ [tuple], s))
      ([], seed)).1

/-- C9's per-coordinate edges: each edge of an argument's type, the other arguments at their
partner. -/
def edgeTuples (ts : List Ty) : List (List Val) :=
  (List.range ts.length).flatMap fun i =>
    (edges (ts.getD i .nat)).map fun e =>
      (List.range ts.length).map fun j => if j == i then e else partner (ts.getD j .nat)

/-- A tuple whose request line decodes back to it (§8's bounds: J1's profile). -/
def decodesBack (sig : Sig) (xs : List Val) : Bool :=
  match decodeRequest sig (requestBytes sig xs) with
  | .ok ys => ys == xs
  | .error _ => false

/-- The seed of `sig`'s tuples: fixed, from its operation name. -/
def seedOf (sig : Sig) : Nat :=
  sig.op.toList.foldl (fun h c => (h * 31 + c.toNat) % 18446744073709551616) 0x5EED

/-- C9: the requests of a differential check of `sig` — the per-coordinate edges, then the seeded
tuples, each decoding back, the first occurrence of each kept. -/
def of (sig : Sig) : List (List Val) :=
  Evidence.dedup
    ((edgeTuples sig.args ++ seededTuples sig.args (seedOf sig)).filter (decodesBack sig))

end FvdepCore.Workflow.Adapter

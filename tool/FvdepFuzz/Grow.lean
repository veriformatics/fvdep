import FvdepCore.Grow.Delta
import FvdepCore.Grow.Refs
import FvdepCore.Grow.Registry
import FvdepFuzz.Library

/-! Fuzz target `growth-delta` (contract U13 G3, T6): byte 0 even = raw (any bytes through `read`:
an accepted output printed back as git prints it must give the input, + `first` names a refused
record's path or none when every record is allowed: no panic, no hang); odd = generated (records of
a known kind built from the bytes — each allowed or refused by construction — printed as git prints
them: `read` must return exactly them + `first` the path of the first one built refused). -/

namespace FvdepFuzz

open FvdepCore.Grow.Delta

/-- A record as git prints it under `-z` (`:` m1 SP m2 SP o1 SP o2 SP S NUL path NUL). -/
def deltaBytes (r : Rec) : List UInt8 :=
  [58] ++ r.src ++ [32] ++ r.dst ++ [32] ++ r.srcOid ++ [32] ++ r.dstOid ++ [32, r.status, 0] ++
    r.path ++
    [0]

/-- Text as bytes. -/
def utf (s : String) : List UInt8 := s.toUTF8.data.toList

/-- A plain name of 1–8 letters + digits from the bytes at `i`. -/
def nameOf (b : ByteArray) (i : Nat) : String :=
  let alphabet := "abcxyzABC0189".toList
  String.ofList <|
    (List.range ((at0 b i).toNat % 8 + 1)).map fun k =>
      alphabet.getD ((at0 b (i + 1 + k)).toNat % alphabet.length) 'a'

/-- A path inside the growth file set from the bytes at `i`. -/
def insidePath (b : ByteArray) (i : Nat) : String :=
  let n := nameOf b (i + 1)
  match (at0 b i).toNat % 5 with
  | 0 => "Fvdep/" ++ n ++ ".lean"
  | 1 => "FvdepProofs/" ++ n ++ "/P.lean"
  | 2 => "profiles/npm/" ++ n ++ "/1.0.0/adapter.mjs"
  | 3 => "index.json"
  | _ => "FvdepPreview/" ++ n ++ ".lean"

/-- A path outside it from the bytes at `i`: another directory, a sibling name, a dot-led
component. -/
def outsidePath (b : ByteArray) (i : Nat) : String :=
  let n := nameOf b (i + 1)
  match (at0 b i).toNat % 3 with
  | 0 => "tests/" ++ n ++ ".py"
  | 1 => "FvdepX/" ++ n
  | _ => "Fvdep/." ++ n

def none6 : List UInt8 := utf "000000"

def zeros40 : List UInt8 := List.replicate 40 48

/-- A record of kind `k` (0–2 allowed, 3–10 refused) from the bytes at `i`. -/
def deltaOf (b : ByteArray) (i : Nat) : Rec × Bool :=
  let o1 := oidOf b (i + 2)
  let o2 := oidOf b (i + 22)
  let pin := utf (insidePath b (i + 42))
  let pout := utf (outsidePath b (i + 42))
  let f := utf "100644"
  let x := utf "100755"
  match (at0 b i).toNat % 11 with
  | 0 => (⟨none6, f, zeros40, o2, 65, pin⟩, true)
  | 1 => (⟨f, f, o1, o2, 77, pin⟩, true)
  | 2 => (⟨x, x, o1, o2, 77, pin⟩, true)
  | 3 => (⟨f, none6, o1, zeros40, 68, pin⟩, false)
  | 4 => (⟨none6, utf "120000", zeros40, o2, 65, pin⟩, false)
  | 5 => (⟨none6, utf "160000", zeros40, o2, 65, pin⟩, false)
  | 6 => (⟨none6, x, zeros40, o2, 65, pin⟩, false)
  | 7 => (⟨f, x, o1, o1, 77, pin⟩, false)
  | 8 => (⟨f, utf "120000", o1, o2, 84, pin⟩, false)
  | 9 => (⟨none6, f, zeros40, o2, 65, pout⟩, false)
  | _ => (⟨utf "120000", utf "120000", o1, o2, 77, pin⟩, false)

@[export fvdep_fuzz_growth_delta]
def growthDeltaTarget (b : ByteArray) : UInt8 :=
  if at0 b 0 % 2 == 0 then
    let input := b.extract 1 b.size
    match FvdepCore.Grow.Delta.read input with
    | some rs =>
      if rs.flatMap deltaBytes != input.data.toList then
        panic! "growth-delta: an accepted output printed back changed"
      else
        match first rs with
        | some p =>
          if rs.any fun r => r.path == p && !allowed r then 0
          else panic! "growth-delta: the named path is no refused record's"
        | none => if rs.all allowed then 0 else panic! "growth-delta: a refused record passed"
    | none => 0
  else
    let made := (List.range ((b.size - 1) / 64 + 1)).map fun k => deltaOf b (1 + 64 * k)
    let rs := made.map (·.1)
    let bytes := (rs.flatMap deltaBytes).toByteArray
    match FvdepCore.Grow.Delta.read bytes with
    | some rs' =>
      if rs' != rs then panic! "growth-delta: a generated output read back changed"
      else
        if first rs != (made.find? fun m => !m.2).map (·.1.path) then
          panic! "growth-delta: the first refused record differs from the generated one"
        else 0
    | none => panic! "growth-delta: a generated output was refused"

/-- A ref as git prints it under `%(objectname) %(refname)`: the object, SP, the name, LF. -/
def refBytes (r : FvdepCore.Grow.Refs.Ref) : List UInt8 := r.oid ++ [32] ++ r.name ++ [10]

/-- A ref from the bytes at `i` + the growth name it carries: `attempt/<n>` or `admitted/<n>`
(n ≥ 1, canonical), or `z` + 1–8 name bytes (any byte above the space but DEL: never growth's). -/
def refOf (b : ByteArray) (i : Nat) :
    FvdepCore.Grow.Refs.Ref × Option (FvdepCore.Grow.Refs.Kind × Nat) :=
  let o := oidOf b (i + 1)
  let n := (at0 b (i + 21)).toNat + 256 * (at0 b (i + 22)).toNat + 1
  match (at0 b i).toNat % 3 with
  | 0 => (⟨o, FvdepCore.Grow.Refs.attemptPre ++ utf (toString n)⟩, some (.attempt, n))
  | 1 => (⟨o, FvdepCore.Grow.Refs.admittedPre ++ utf (toString n)⟩, some (.admitted, n))
  | _ =>
    let raw := (List.range ((at0 b (i + 23)).toNat % 8 + 1)).map fun k => at0 b (i + 24 + k)
    (⟨o,
        FvdepCore.Grow.Refs.heads ++ 122 :: raw.map fun x => if x ≤ 32 || x == 127 then 120 else x⟩,
      none)

/-- Fuzz target `growth-refs` (contract U13 G4, T6): byte 0 even = raw (any bytes through `read`:
an accepted listing printed back as git prints it must give the input: no panic, no hang); odd =
generated (refs of a known kind built from the bytes, printed as git prints them: `read` must
return exactly them + `ours` each one's growth name). -/
@[export fvdep_fuzz_growth_refs]
def growthRefsTarget (b : ByteArray) : UInt8 :=
  if at0 b 0 % 2 == 0 then
    let input := b.extract 1 b.size
    match FvdepCore.Grow.Refs.read input with
    | some rs =>
      if rs.flatMap refBytes != input.data.toList then
        panic! "growth-refs: an accepted listing printed back changed"
      else 0
    | none => 0
  else
    let made := (List.range ((b.size - 1) / 32 + 1)).map fun k => refOf b (1 + 32 * k)
    let rs := made.map (·.1)
    match FvdepCore.Grow.Refs.read (rs.flatMap refBytes).toByteArray with
    | some rs' =>
      if rs' != rs then panic! "growth-refs: a generated listing read back changed"
      else
        if rs.map (fun r => FvdepCore.Grow.Refs.ours r.name) != made.map (·.2) then
          panic! "growth-refs: a growth name read otherwise"
        else 0
    | none => panic! "growth-refs: a generated listing was refused"

/-! ### State documents (contract U13 S4, S6, T6) -/

/-- Fuzz target `growth-state` (contract U13 S4, T6): bytes → `decodeState`; an accepted state
encodes (it is well formed) to bytes that decode back to it, and S4's typed read takes the input as
that state exactly when the input is those bytes (else `not in canonical form`); a refused input
reads damaged. A violation panics. -/
@[export fvdep_fuzz_growth_state]
def growthStateTarget (b : ByteArray) : UInt8 :=
  match FvdepCore.Grow.decodeState b with
  | .error _ =>
    match FvdepCore.Grow.readState (.bytes b) with
    | .damaged _ => 0
    | _ => panic! "growth-state: refused bytes read as a state"
  | .ok s =>
    match FvdepCore.Grow.encodeState s with
    | .error _ => panic! "growth-state: an accepted state does not encode"
    | .ok c =>
      match FvdepCore.Grow.decodeState c, FvdepCore.Grow.readState (.bytes b) with
      | .ok t, .valid u =>
        if t == s && u == s && c.data == b.data then 0
        else panic! "growth-state: a valid read is not the input's canonical text"
      | .ok t, .damaged _ =>
        if t == s && c.data != b.data then 0
        else panic! "growth-state: canonical bytes read as damaged"
      | _, _ => panic! "growth-state: re-encoded bytes are refused or read as absent"

/-- S6's typed read of `b`, the file named by the digest `sha` gives it (the name check passes). -/
def rankingRead (b : ByteArray) : FvdepCore.Grow.SnapshotRead :=
  FvdepCore.Grow.readSnapshot (fun _ => "r") "r" (.bytes b)

/-- Fuzz target `growth-ranking` (contract U13 S6, T6): `growth-state`'s property over S6's codec
(`decodeSnapshot`, `encodeSnapshot`) + typed read. -/
@[export fvdep_fuzz_growth_ranking]
def growthRankingTarget (b : ByteArray) : UInt8 :=
  match FvdepCore.Grow.decodeSnapshot b with
  | .error _ =>
    match rankingRead b with
    | .damaged _ => 0
    | _ => panic! "growth-ranking: refused bytes read as a snapshot"
  | .ok s =>
    match FvdepCore.Grow.encodeSnapshot s with
    | .error _ => panic! "growth-ranking: an accepted snapshot does not encode"
    | .ok c =>
      match FvdepCore.Grow.decodeSnapshot c, rankingRead b with
      | .ok t, .valid u =>
        if t == s && u == s && c.data == b.data then 0
        else panic! "growth-ranking: a valid read is not the input's canonical text"
      | .ok t, .damaged _ =>
        if t == s && c.data != b.data then 0
        else panic! "growth-ranking: canonical bytes read as damaged"
      | _, _ => panic! "growth-ranking: re-encoded bytes are refused or read as absent"

/-! ### Registry documents (contract U13 I2, T6) -/

/-- RFC 4648 §4's alphabet: the character of value `n` (`=` past 63). -/
def b64Char (n : Nat) : Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/".toList.getD n '='

/-- Canonical padded base64 (RFC 4648 §4) of `bs`: unused bits zero, `=` padding. -/
def base64 : List UInt8 → List Char
  | a :: b :: c :: rest =>
    let n := a.toNat * 65536 + b.toNat * 256 + c.toNat
    [b64Char (n / 262144), b64Char (n / 4096 % 64), b64Char (n / 64 % 64), b64Char (n % 64)] ++
      base64 rest
  | [a, b] =>
    let n := a.toNat * 65536 + b.toNat * 256
    [b64Char (n / 262144), b64Char (n / 4096 % 64), b64Char (n / 64 % 64), '=']
  | [a] => [b64Char (a.toNat / 4), b64Char (a.toNat % 4 * 16), '=', '=']
  | [] => []

/-- `base64 bs` with its last quad's unused bits set (`bs.length % 3 = 1`): no canonical text. -/
def base64Loose (bs : List UInt8) : List Char :=
  match bs.getLast? with
  | some a => (base64 bs).dropLast.dropLast.dropLast ++ [b64Char (a.toNat % 4 * 16 + 1), '=', '=']
  | none => []

/-- Each byte as two lowercase hex digits (a SHA-512 digest's hex, spelled apart from
`Hash.hex`). -/
def hexOf (bs : List UInt8) : String :=
  String.ofList <|
    bs.flatMap fun x => [x.toNat / 16, x.toNat % 16].map fun d => Char.ofNat (hexDigit d).toNat

/-- The string member `k` of `ms`. -/
def strMember (ms : List (String × FvdepCore.Json.Value)) (k : String) : Option String :=
  match ms.lookup k with
  | some (.str s) => some s
  | _ => none

/-- A registry document for `pkg` built from the bytes at `i` + what I2's checks make of it: the
version, the digest's hex + the tarball, or the cause of the first fault built in, in I2's order
(`docOf`'s texts; the outcomes written apart from it). -/
def registryDocOf (b : ByteArray) (i : Nat) (pkg : String) :
    FvdepCore.Json.Value × Except String (String × String × String) :=
  let bs := (List.range 64).map fun k => at0 b (i + 8 + k)
  let ver := ["1.2.3", "0.0.0-alpha.1", "10.20.30+build", "7"].getD ((at0 b (i + 1)).toNat % 4) "1"
  let origin := FvdepCore.Grow.Registry.archiveOrigin .npm
  let tar := origin ++ pkg ++ "/-/" ++ pkg ++ "-" ++ ver ++ ".tgz"
  let sri := "sha512-" ++ String.ofList (base64 bs)
  let n : List (String × FvdepCore.Json.Value) := [("name", .str pkg)]
  let v : List (String × FvdepCore.Json.Value) := [("version", .str ver)]
  let doc (n v d : List (String × FvdepCore.Json.Value)) : FvdepCore.Json.Value :=
    .obj (n ++ v ++ d ++ [("gitHead", .str "42")])
  let dist (ms : List (String × FvdepCore.Json.Value)) : List (String × FvdepCore.Json.Value) :=
    [("dist", .obj ms)]
  let token := FvdepCore.Grow.Registry.tokenCause
  let good := dist [("integrity", .str sri), ("tarball", .str tar)]
  match (at0 b i).toNat % 16 with
  | 0 => (.arr [], .error "the registry document is not a JSON object")
  | 1 => (doc [] v good, .error "the registry document has no name")
  | 2 =>
    (doc [("name", .str (pkg ++ "x"))] v good, .error "the registry document names another package")
  | 3 => (doc n [] good, .error "the registry document has no version")
  | 4 =>
    (doc n [("version", .str ".1")] good,
      .error "the registry document's version is not an npm version")
  | 5 => (doc n v [("dist", .str tar)], .error "the registry document has no dist object")
  | 6 =>
    (doc n v (dist [("integrity", .str sri)]), .error "the registry document has no dist.tarball")
  | 7 =>
    (doc n v (dist [("integrity", .str sri), ("tarball", .str ("https://x.invalid/" ++ pkg))]),
      .error s!"dist.tarball is not under {origin}")
  | 8 =>
    (doc n v (dist [("integrity", .str sri), ("tarball", .str (tar ++ " x"))]),
      .error FvdepCore.Grow.Registry.urlCause)
  | 9 =>
    (doc n v (dist [("tarball", .str tar)]), .error "the registry document has no dist.integrity")
  | 10 =>
    (doc n v (dist [("integrity", .int 1), ("tarball", .str tar)]),
      .error "the registry document has no dist.integrity")
  | 11 =>
    (doc n v
        (dist
          [("integrity", .str ("sha256-" ++ String.ofList (base64 (bs.take 32)))),
            ("tarball", .str tar)]),
      .error token)
  | 12 =>
    (doc n v (dist [("integrity", .str (sri ++ " " ++ sri)), ("tarball", .str tar)]), .error token)
  | 13 =>
    (doc n v
        (dist
          [("integrity", .str ("sha512-" ++ String.ofList (base64Loose bs))),
            ("tarball", .str tar)]),
      .error token)
  | _ => (doc n v good, .ok (ver, "sha512:" ++ hexOf bs, tar))

/-- What every found document of an ecosystem carries: I1's version, the input's bytes, an S4 URL
under the ecosystem's archive origin, a P10 identity. -/
def foundOk (e : FvdepCore.Grow.Text.Eco) (doc : ByteArray) (ver : String)
    (d : FvdepCore.Grow.Registry.Doc) : Bool :=
  d.bytes.data == doc.data && FvdepCore.Grow.Text.isVersion ver &&
    d.tarball.startsWith (FvdepCore.Grow.Registry.archiveOrigin e) &&
    FvdepCore.Grow.Text.isUrl d.tarball &&
    FvdepCore.Package.Grammar.isArtifact d.digest

/-- Raw: `<pkg> LF <document>` (no LF: the whole input = the document, `pkg` empty), read as each
ecosystem's answer: 404 = unavailable; 200 = a found document as `foundOk` says — npm's version,
archive URL + `sha512` token its members' —; a refusal names a cause. -/
def registryRaw (input : ByteArray) : UInt8 :=
  let (pkg, doc) : String × ByteArray :=
    match input.data.toList.span (· != 10) with
    | (p, _ :: d) => ((String.fromUTF8? ⟨p.toArray⟩).getD "", ⟨d.toArray⟩)
    | (_, []) => ("", input)
  let npmOk (ver : String) (d : FvdepCore.Grow.Registry.Doc) : Bool :=
    match FvdepCore.Json.decodeLoose doc with
    | .ok (.obj ms) =>
      let ds :=
        match ms.lookup "dist" with
        | some (.obj ds) => ds
        | _ => []
      let tokens := (strMember ds "integrity").bind FvdepCore.Scan.Sri.parse
      strMember ms "name" == some pkg && strMember ms "version" == some ver &&
        strMember ds "tarball" == some d.tarball &&
        (tokens.map fun ts => ts.map fun t => (t.1, t.1 ++ ":" ++ t.2)) ==
          some [("sha512", d.digest)]
    | _ => false
  let one (e : FvdepCore.Grow.Text.Eco) : Bool :=
    match FvdepCore.Grow.Registry.answerOf ⟨e, pkg, none⟩ 404 doc with
    | .unavailable =>
      match FvdepCore.Grow.Registry.answerOf ⟨e, pkg, none⟩ 200 doc with
      | .found ver d => foundOk e doc ver d && (e != .npm || npmOk ver d)
      | .unsupported c => !c.isEmpty
      | _ => false
    | _ => false
  if [FvdepCore.Grow.Text.Eco.npm, .crates, .pypi].all one then 0
  else panic! "growth-registry: an answer disagrees with its document"

/-- Fuzz target `growth-registry` (contract U13 I2, T6): byte 0 even = raw (`registryRaw`: no
panic, no hang); odd = generated (a document built from the bytes — valid, or one fault of I2's
order built in —, printed as J prints it: `answerOf` must find exactly its version, digest +
tarball, or name exactly the fault's cause). -/
@[export fvdep_fuzz_growth_registry]
def growthRegistryTarget (b : ByteArray) : UInt8 :=
  if at0 b 0 % 2 == 0 then registryRaw (b.extract 1 b.size)
  else
    let pkg := nameOf b 1
    let (v, want) := registryDocOf b 10 pkg
    let bytes := FvdepCore.Json.print v
    match FvdepCore.Grow.Registry.answerOf ⟨.npm, pkg, none⟩ 200 bytes, want with
    | .found ver d, .ok (wv, wd, wt) =>
      if ver == wv && d.digest == wd && d.tarball == wt && d.bytes.data == bytes.data then 0
      else panic! "growth-registry: a built document read otherwise"
    | .unsupported c, .error wc =>
      if c == wc then 0 else panic! "growth-registry: a built fault named another cause"
    | _, _ => panic! "growth-registry: a built document's outcome differs"

end FvdepFuzz

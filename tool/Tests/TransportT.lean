import FvdepCore.Lifecycle.Transport

namespace TransportT

open FvdepCore FvdepCore.Ids FvdepCore.Doc FvdepCore.Lifecycle

def ver (s : String) : EntryVersion := (EntryVersion.parse s).getD ⟨0, 0, 0⟩

def enc : ModuleId := (ModuleId.parse "base64.encode").getD defaultModule

def cm : Commit := (Commit.parse (String.ofList (List.replicate 40 'a'))).getD defaultCommit

def reg (v : String) : String :=
  "FvdepProofs.Registry.Base64.Encode.V" ++
    String.ofList (v.toList.map fun c => if c == '.' then '_' else c)

def loc (v : String) : String := reg v ++ ".compatible"

/-- tester-14's variants forest: siblings 1.1.0 + 1.2.0 under 1.0.0, 1.10.0 under 1.1.0, 1.3.0
open, 1.6.0 without a locator, 2.0.0 alone. -/
def ops : List Op :=
  [⟨enc, ver "1.0.0", none⟩, ⟨enc, ver "1.1.0", some ⟨ver "1.0.0", .proven, some (loc "1.1.0")⟩⟩,
    ⟨enc, ver "1.2.0", some ⟨ver "1.0.0", .proven, some (loc "1.2.0")⟩⟩,
    ⟨enc, ver "1.3.0", some ⟨ver "1.0.0", .«open», some (loc "1.3.0")⟩⟩,
    ⟨enc, ver "1.6.0", some ⟨ver "1.0.0", .«open», none⟩⟩,
    ⟨enc, ver "1.10.0", some ⟨ver "1.1.0", .proven, some (loc "1.10.0")⟩⟩, ⟨enc, ver "2.0.0", none⟩]

def tc : String := "leanprover/lean4:v4.35.0"

def feed (os : List Op := ops) : Feed :=
  { toolchain := tc
    notices := []
    operations := os
    profiles := []
    removed := [] }

def ns : List Node := nodesOf (feed) enc

def idx : FvdepCore.Index.IndexFile :=
  ⟨tc, ops.map fun o => ⟨o.id, o.version, "", [], o.compat.map fun c => ⟨c.version, c.status, []⟩⟩,
    [], [], none⟩

def bytesOf (f : Feed) : ByteArray := (Json.print f.toJson).push 0x0A

def up (v : String) : FvdepCore.Lifecycle.Step := ⟨.up, ver v⟩

def dn (v : String) : FvdepCore.Lifecycle.Step := ⟨.down, ver v⟩

def path (u v : String) : Option (List FvdepCore.Lifecycle.Step) := transportPath ns (ver u) (ver v)

def entry (v : String) (pm : List String := ["Proof"]) (proof : String := "Proof.encode_eq") :
    FvdepCore.Manifest.Entry :=
  { decl :=
      { module := enc
        version := ver v
        shape := some .fn
        kind := .proof
        impl := some "Impl.encode"
        proof := some proof
        adapter := none }
    implModules := ["Impl"]
    proofModules := pm }

/-- T3's outcome: the descriptor's bytes as text, else the stop's code + detail. -/
def desc (e : FvdepCore.Manifest.Entry) (u : String) (o : FvdepCore.Project.FileObs) : String :=
  match descriptorOf idx cm "/t" e (ver u) o with
  | .ok d => String.fromUTF8! d.bytes
  | .error st => st.code.spelling ++ ": " ++ st.detail

def pin : String := String.ofList (List.replicate 40 'a')

def src (m : String) (b : ByteArray) (imports : List String) : FvdepCore.Oracle.Src :=
  ⟨m, b, imports⟩

def b1 : ByteArray := "one".toUTF8

def big : ByteArray := ⟨Array.replicate 1048576 0⟩

def sel (roots : List String) (srcs : List FvdepCore.Oracle.Src) : String :=
  match selection cm roots srcs with
  | .ok xs => ", ".intercalate (xs.map (·.1))
  | .error st => st.code.spelling ++ ": " ++ st.detail

def helper : String := reg "1.1.0" ++ ".Helper"

def found : List FvdepCore.Oracle.Src :=
  [src (reg "1.1.0") b1 ["Fvdep.Registry.Base64.Encode.V1_1_0", helper],
    src "Fvdep.Registry.Base64.Encode.V1_1_0" b1 [], src helper b1 []]

def d12 : Descriptor :=
  ⟨enc, ver "1.1.0", ver "1.2.0", ["Proof"], [(up "1.1.0", loc "1.1.0"), (dn "1.2.0", loc "1.2.0")]⟩

def fnText : String :=
  "import Proof\nimport " ++ reg "1.1.0" ++ "\nimport " ++ reg "1.2.0" ++ "\n\n" ++
    "theorem FvdepTransport.proof : @Eq (type_of% @_root_.Fvdep.Base64.Encode.V1_2_0.encode) " ++
    "@_root_.Impl.encode @_root_.Fvdep.Base64.Encode.V1_2_0.encode :=\n  Eq.trans " ++
    "@_root_.Proof.encode_eq (Eq.trans @_root_." ++
    loc "1.1.0" ++
    " (Eq.symm @_root_." ++
    loc "1.2.0" ++
    "))\n"

def abiText : String :=
  "import Proof\nimport " ++ reg "1.1.0" ++ "\n\ntheorem FvdepTransport.proof : @Eq (type_of% " ++
    "(@_root_.Fvdep.Abi.V1_0_0.encoder @_root_.Fvdep.Base64.Encode.V1_1_0.encode)) " ++
    "@_root_.Impl.encode (@_root_.Fvdep.Abi.V1_0_0.encoder " ++
    "@_root_.Fvdep.Base64.Encode.V1_1_0.encode) :=\n  Eq.trans @_root_.Proof.encode_eq " ++
    "(congrArg " ++
    "@_root_.Fvdep.Abi.V1_0_0.encoder (Eq.symm @_root_." ++
    loc "1.1.0" ++
    "))\n"

def d01 : Descriptor := ⟨enc, ver "1.0.0", ver "1.1.0", ["Proof"], [(dn "1.1.0", loc "1.1.0")]⟩

def cases : List (String × (Unit → Bool)) :=
  [("transport: path between siblings = up, then down", fun _ =>
      path "1.1.0" "1.2.0" == some [up "1.1.0", dn "1.2.0"]),
    ("transport: path down two steps", fun _ =>
      path "1.0.0" "1.10.0" == some [dn "1.1.0", dn "1.10.0"]),
    ("transport: path up two steps", fun _ =>
      path "1.10.0" "1.0.0" == some [up "1.10.0", up "1.1.0"]),
    ("transport: path across subtrees", fun _ =>
      path "1.10.0" "1.2.0" == some [up "1.10.0", up "1.1.0", dn "1.2.0"]),
    ("transport: path over an open edge", fun _ => path "1.0.0" "1.3.0" == some [dn "1.3.0"]),
    ("transport: a path to an ancestor stops there", fun _ =>
      path "1.10.0" "1.1.0" == some [up "1.10.0"]),
    ("transport: no path from an unlisted version to itself", fun _ =>
      path "9.0.0" "9.0.0" == none),
    ("transport: no path between trees", fun _ => path "1.0.0" "2.0.0" == none),
    ("transport: no path from an unlisted version", fun _ => path "9.0.0" "1.1.0" == none),
    ("transport: the path to itself is empty", fun _ => path "1.1.0" "1.1.0" == some []),
    ("transport: an edge to an unlisted version is none", fun _ =>
      transportPath [⟨ver "1.0.0", none⟩, ⟨ver "1.1.0", some (ver "0.9.0", .proven)⟩] (ver "1.1.0")
          (ver "1.0.0") ==
        none),
    ("transport: an edge to a higher version is none", fun _ =>
      transportPath [⟨ver "1.0.0", some (ver "1.1.0", .proven)⟩, ⟨ver "1.1.0", none⟩] (ver "1.0.0")
          (ver "1.1.0") ==
        none),
    ("transport: origin unlisted", fun _ =>
      (originStop idx cm enc (ver "9.0.0")).map (·.detail) ==
        some s!"base64.encode@9.0.0 is no operation of library commit {pin}"),
    ("transport: origin listed", fun _ => (originStop idx cm enc (ver "1.0.0")).isNone),
    ("transport: feed absent", fun _ =>
      desc (entry "1.1.0") "1.0.0" .absent ==
        s!"schema: library commit {pin} holds no lifecycle-v1.json: proof_for needs it"),
    ("transport: feed over 1 MiB", fun _ =>
      desc (entry "1.1.0") "1.0.0" .tooLarge ==
        s!"schema: library commit {pin} holds a lifecycle-v1.json over 1 MiB"),
    ("transport: feed read fault", fun _ =>
      desc (entry "1.1.0") "1.0.0" (.fault "EIO") ==
        "io: /t/lifecycle-v1.json could not be read: EIO"),
    ("transport: feed outside schema 1", fun _ =>
      (desc (entry "1.1.0") "1.0.0" (.bytes "nope".toUTF8)).startsWith
        s!"schema: library commit {pin} holds a lifecycle-v1.json outside schema 1: "),
    ("transport: feed incoherent", fun _ =>
      desc (entry "1.1.0") "1.0.0"
          (.bytes
            (bytesOf
              (feed
                (ops.map fun o =>
                  if o.version == ver "1.1.0" then
                    { o with compat := o.compat.map fun c => { c with status := .«open» } }
                  else o)))) ==
        s!"schema: library commit {pin}'s lifecycle-v1.json disagrees with its index.json"),
    ("transport: no compat chain", fun _ =>
      desc (entry "2.0.0") "1.0.0" (.bytes (bytesOf feed)) ==
        s!"schema: base64.encode: 1.0.0 and 2.0.0 share no compat chain in library commit {pin}"),
    ("transport: a step without a locator", fun _ =>
      desc (entry "1.6.0") "1.0.0" (.bytes (bytesOf feed)) ==
        s!"schema: base64.encode@1.6.0's compat has no usable theorem in library commit {pin}"),
    ("transport: a name that is not plain", fun _ =>
      desc (entry "1.2.0" (proof := "Proof.«x y»")) "1.1.0" (.bytes (bytesOf feed)) ==
        "schema: Proof.«x y» is no plain name: proof_for cannot transport it"),
    ("transport: the descriptor's bytes", fun _ =>
      desc (entry "1.2.0" ["Proof", "Aux"]) "1.1.0" (.bytes (bytesOf feed)) ==
        "{\"from\":\"1.1.0\",\"id\":\"base64.encode\",\"proof_modules\":[\"Aux\",\"Proof\"]," ++
          "\"recipe\":\"fvdep/transport/1\",\"steps\":[{\"direction\":\"up\",\"theorem\":\"" ++
          loc "1.1.0" ++
          "\",\"version\":\"1.1.0\"},{\"direction\":\"down\",\"theorem\":\"" ++
          loc "1.2.0" ++
          "\",\"version\":\"1.2.0\"}],\"to\":\"1.2.0\"}\n"),
    ("transport: the proof modules' order never reaches the descriptor", fun _ =>
      desc (entry "1.2.0" ["Proof", "Aux"]) "1.1.0" (.bytes (bytesOf feed)) ==
        desc (entry "1.2.0" ["Aux", "Proof"]) "1.1.0" (.bytes (bytesOf feed))),
    ("transport: selection keeps the library proof sources in discovery order", fun _ =>
      sel [reg "1.1.0"] found == reg "1.1.0" ++ ", " ++ helper),
    ("transport: selection lacks an imported proof module", fun _ =>
      sel [reg "1.1.0"] (found.take 2) == s!"schema: library commit {pin} lacks {helper}"),
    ("transport: selection lacks a registry module (roots first)", fun _ =>
      sel [reg "1.1.0", reg "1.2.0"] (found.take 2) ==
        s!"schema: library commit {pin} lacks {reg "1.2.0"}"),
    ("transport: selection over the file cap", fun _ =>
      sel [reg "1.1.0"] [src (reg "1.1.0") (big.push 0) []] ==
        s!"io: library commit {pin}'s {reg "1.1.0"} has 1048577 bytes, over the 1 MiB file cap"),
    ("transport: selection over the total cap", fun _ =>
      sel [reg "1.1.0"]
          ((List.range 17).map fun k =>
            src (if k == 0 then reg "1.1.0" else reg "1.1.0" ++ s!".M{k}") big []) ==
        s!"io: library commit {pin}'s transport sources pass the 16 MiB total cap"),
    ("transport: proof files without a transport = the proof files", fun _ =>
      (proofFiles [("Proof", b1)] none).map (·.1) == ["Proof.lean"]),
    ("transport: proof files with a transport", fun _ =>
      (proofFiles [("Proof", b1)] (some ⟨d12, [(reg "1.1.0", b1)]⟩)).map (·.1) ==
        ["Proof.lean", "FvdepProofs/Registry/Base64/Encode/V1_1_0.lean", ".fvdep/transport"]),
    ("transport: a transport changes the proof sources' frame", fun _ =>
      Hash.frame "fvdep/proof-sources/1" (proofFiles [("Proof", b1)] none) !=
        Hash.frame "fvdep/proof-sources/1" (proofFiles [("Proof", b1)] (some ⟨d12, []⟩))),
    ("transport: the generated fn module", fun _ =>
      transportSource d12 "Impl.encode" "Proof.encode_eq" "Fvdep.Base64.Encode.V1_2_0.encode"
          none ==
        fnText),
    ("transport: the generated abi module", fun _ =>
      transportSource d01 "Impl.encode" "Proof.encode_eq" "Fvdep.Base64.Encode.V1_1_0.encode"
          (some "Fvdep.Abi.V1_0_0.encoder") ==
        abiText),
    ("transport: no step = rfl", fun _ => chainTerm [] == "rfl"),
    ("transport: a down step before another nests in parentheses", fun _ =>
      chainTerm [(dn "1.1.0", loc "1.1.0"), (dn "1.10.0", loc "1.10.0")] ==
        "Eq.trans (Eq.symm @_root_." ++ loc "1.1.0" ++ ") (Eq.symm @_root_." ++ loc "1.10.0" ++
          ")")]

end TransportT

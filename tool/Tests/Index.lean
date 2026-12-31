import FvdepCore.Index.Doc

/-! Index regressions (contract U4 C6 + C9): the refusal the D5 walk over `indexTy` names. -/

namespace Index

open FvdepCore.Index

/-- `decodeIndex`'s rendered refusal of an index text whose one obligation holds `axioms` under
`status` (`accepted` when it decodes). -/
def refusal (axioms status : String) : String :=
  let text :=
    "{\"notices\":[],\"operations\":[{\"compat\":null,\"digest\":\"" ++
      String.ofList (List.replicate 64 'a') ++
      "\",\"id\":\"a.b\",\"obligations\":[{\"axioms\":" ++
      axioms ++
      ",\"name\":\"n\",\"status\":\"" ++
      status ++
      "\"}],\"version\":\"1.0.0\"}],\"removed\":[],\"schema\":1,\"toolchain\":\"t\"}\n"
  match decodeIndex text.toUTF8 with
  | .error e => e.render
  | .ok _ => "accepted"

/-- A schema-`n` document with one operation + one published profile row (module `m`). -/
def v2text (n : Nat) (m : String) : String :=
  let hex (c : Char) := String.ofList (List.replicate 64 c)
  "{\"notices\":[],\"operations\":[{\"compat\":null,\"digest\":\"" ++ hex 'a' ++
    "\",\"id\":\"a.b\",\"obligations\":[],\"version\":\"1.0.0\"}]," ++
    "\"profiles\":[{\"area\":\"published\",\"artifact\":\"sha256:" ++
    hex 'b' ++
    "\",\"digest\":\"" ++
    hex 'c' ++
    "\",\"id\":\"npm:fixture@1.0.0\",\"module\":\"" ++
    m ++
    "\",\"notes\":[]," ++
    "\"operations\":[{\"adapters\":{\"input\":\"A.i\",\"output\":\"A.o\",\"says\":\"s\"}," ++
    "\"api\":\"f(x)\",\"contract\":\"a.b@1.0.0\",\"deviations\":[]," ++
    "\"domain\":{\"name\":\"A.d\",\"says\":\"s\"}," ++
    "\"exact\":{\"axioms\":[],\"claim\":\"A.c\",\"status\":\"proven\"}," ++
    "\"model\":{\"name\":\"A.m\",\"says\":\"s\"},\"name\":\"f\"}],\"options\":[]," ++
    "\"runtime\":\"node 26.14.0\",\"uncovered\":[],\"version\":\"1.0.0\"}],\"removed\":[]," ++
    "\"schema\":" ++
    toString n ++
    ",\"toolchain\":\"t\"}\n"

def v2module : String := "Fvdep.Registry.Profiles.Npm.Fixture.V1_0_0"

/-- `decodeIndex`'s rendered refusal of a text (`accepted` when it decodes). -/
def v2render (t : String) : String :=
  match decodeIndex t.toUTF8 with
  | .error e => e.render
  | .ok _ => "accepted"

/-- `v2text 2 v2module` with `notices` + `removed` (JSON array texts) in place of its empty ones. -/
def v2with (notices removed : String) : String :=
  ((v2text 2 v2module).replace "{\"notices\":[]" ("{\"notices\":" ++ notices)).replace
    "\"removed\":[]" ("\"removed\":" ++ removed)

/-- U11 B1: one removed record of `id` at 0.9.0 with `kind` (a JSON array text). -/
def removedArr (id kind : String) : String :=
  "[{\"digest\":\"" ++ String.ofList (List.replicate 64 'd') ++ "\",\"id\":\"" ++ id ++
    "\",\"kind\":\"" ++
    kind ++
    "\",\"last_commit\":\"" ++
    String.ofList (List.replicate 40 'e') ++
    "\",\"toolchain\":\"t\",\"version\":\"0.9.0\"}]"

/-- U11 B1: one notice of `id` at `v` (a JSON array text). -/
def noticeArr (id : String) (v : String := "0.9.0") : String :=
  "[{\"id\":\"" ++ id ++ "\",\"reason\":\"r\",\"replacement\":null,\"version\":\"" ++ v ++ "\"}]"

def cases : List (String × (Unit → Bool)) :=
  [("index: proven + descending axioms → the descent first (C9: elements, order, then status)",
      fun _ =>
      refusal "[\"z\",\"a\"]" "proven" == "/operations/0/obligations/0/axioms/1 bad_value \"a\""),
    ("index: proven + ascending nonempty axioms → the status rule's array refusal", fun _ =>
      refusal "[\"a\"]" "proven" == "/operations/0/obligations/0/axioms bad_value [\"a\"]"),
    ("index: open + trusts name the descent too", fun _ =>
      refusal "[\"z\",\"a\"]" "trusts" == "/operations/0/obligations/0/axioms/1 bad_value \"a\"" &&
        refusal "[\"sorryAx\",\"a\"]" "open" ==
          "/operations/0/obligations/0/axioms/1 bad_value \"a\""),
    ("index: proven + equal adjacent axioms → the repeat (strictly ascending)", fun _ =>
      refusal "[\"a\",\"a\"]" "proven" == "/operations/0/obligations/0/axioms/1 bad_value \"a\""),
    ("index: proven + no axioms decodes", fun _ => refusal "[]" "proven" == "accepted"),
    ("index: a schema-2 document decodes + re-encodes byte-identical (U10 I3, I4)", fun _ =>
      match decodeIndex (v2text 2 v2module).toUTF8 with
      | .ok i =>
        i.profiles.isSome &&
          match encodeIndex i with
          | .ok b => b == (v2text 2 v2module).toUTF8
          | .error _ => false
      | .error _ => false),
    ("index: schema 3 → its bad_value; a schema-1 document with profiles → unknown_field (I4)",
      fun _ =>
      v2render (v2text 3 v2module) == "/schema bad_value 3" &&
        (v2render (v2text 1 v2module)).startsWith "/profiles unknown_field"),
    ("index: U11 B1 — a profile notice + a removed profile record decode + re-encode " ++
        "byte-identical (schema 2)",
      fun _ =>
      let t := v2with (noticeArr "npm:fixture@1.0.0") (removedArr "npm:fixture@1.0.0" "profile")
      match decodeIndex t.toUTF8 with
      | .ok i =>
        i.removed.map (·.id) == [.profile "npm:fixture@1.0.0"] &&
          i.notices.map (·.id) == [.profile "npm:fixture@1.0.0"] &&
          match encodeIndex i with
          | .ok b => b == t.toUTF8
          | .error _ => false
      | .error _ => false),
    ("index: U11 B1 — the kind selects the id's grammar; schema 1 = operation ids alone; V8 + " ++
        "V9 per class",
      fun _ =>
      let s1 (notices removed : String) : String :=
        "{\"notices\":" ++ notices ++ ",\"operations\":[],\"removed\":" ++ removed ++
          ",\"schema\":1,\"toolchain\":\"t\"}\n"
      (v2render
              (v2with (noticeArr "npm:fixture@1.0.0")
                (removedArr "npm:fixture@1.0.0" "operation"))).startsWith
          "/removed/0/id bad_value" &&
        (v2render (v2with (noticeArr "a.b") (removedArr "a.b" "profile"))).startsWith
          "/removed/0/id bad_value" &&
        (v2render (s1 (noticeArr "npm:fixture@1.0.0" "1.0.0") "[]")).startsWith
          "/notices/0/id bad_value" &&
        (v2render (s1 (noticeArr "a.b") (removedArr "a.b" "profile"))).startsWith
          "/removed/0/kind bad_value" &&
        (v2render (v2with (noticeArr "npm:fixture@1.0.0" "9.9.9") "[]")).startsWith "/notices/0" &&
        (v2render
              (v2with (noticeArr "npm:fixture@1.0.0" "1.0.0")
                (removedArr "npm:fixture@1.0.0" "profile"))).startsWith
          "/removed/0"),
    ("index: a module of another ecosystem → the row's relational refusal (I3, R3)", fun _ =>
      (v2render (v2text 2 "Fvdep.Registry.Profiles.Crates.Fixture.V1_0_0")).startsWith
        "/profiles/0 bad_value"),
    ("index: a published module under FvdepPreview → the row's relational refusal (I3, R3)",
      fun _ =>
      (v2render (v2text 2 "FvdepPreview.Registry.Profiles.Npm.Fixture.V1_0_0")).startsWith
        "/profiles/0 bad_value"),
    ("grammar: package ids (P2) — scope, variant, the first @ after the package", fun _ =>
      open FvdepCore.Package.Grammar in
        ["npm:fixture@1.0.0", "npm:@scope/pkg@1.0.0", "crates:base64@0.22.1#std",
                "cpython:base64@3.14", "npm:p@1.0.0-beta+b.1"].all
            isPackageId &&
          !(["npm:fixture", "Npm:x@1", "npm:x@1#Bad", "npm:@@1", "npm:x@", ":x@1", "npm:x@1#a--b",
                  "npm:x/y@1/2", "n_m:x@1"].any
              isPackageId)),
    ("grammar: artifact, runtime, option, names, plain names (P5, P6, P10)", fun _ =>
      open FvdepCore.Package.Grammar in
        isArtifact ("sha256:" ++ String.ofList (List.replicate 64 'a')) &&
          isArtifact ("sha512:" ++ String.ofList (List.replicate 128 'f')) &&
          !isArtifact ("sha256:" ++ String.ofList (List.replicate 64 'A')) &&
          !isArtifact ("sha384:" ++ String.ofList (List.replicate 96 'a')) &&
          isRuntime "node 26.14.0" &&
          !isRuntime "node  26" &&
          !isRuntime "Node 26" &&
          isOption "mode=a=b" &&
          !isOption "Mode=x" &&
          !isOption "mode=" &&
          !isOption "mode" &&
          isOpName "STANDARD.encode" &&
          !isOpName "1x" &&
          isDevName "unused-bits-ignored" &&
          !isDevName "a--b" &&
          !isDevName "-a" &&
          isPlainText "Fvdep.Profiles.Npm.Base64Js.V1_0_0.model" &&
          !isPlainText "a..b" &&
          !isPlainText "" &&
          keyOf "mode=a=b" == ['m', 'o', 'd', 'e']),
    ("grammar: R3 module forms (≥ 2 components, a canonical version last)", fun _ =>
      open FvdepCore.Package.Grammar in
        isProfileModule "Fvdep.Registry.Profiles.Npm.Fixture.V1_0_0" &&
          isProfileModule "FvdepPreview.Registry.Profiles.Npm.A.B.V10_0_1" &&
          !isProfileModule "Fvdep.Registry.Profiles.Npm.V1_0_0" &&
          !isProfileModule "Fvdep.Registry.Profiles.Npm.fixture.V1_0_0" &&
          !isProfileModule "Fvdep.Registry.Profiles.Npm.Fixture.V01_0_0" &&
          !isProfileModule "Fvdep.Registry.Other.Npm.Fixture.V1_0_0")]

end Index

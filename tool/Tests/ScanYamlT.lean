import FvdepCore.Scan.Yaml

namespace ScanYamlT

open FvdepCore.Scan

/-- A text's refusal by Y's reader as (line, column, cause); none when it is accepted. Line 0 = the
end of the file. -/
def refusalOf (s : String) : Option (Nat × Nat × String) :=
  match Yaml.read s.toUTF8 with
  | .error r => some (r.line, r.col, r.cause)
  | .ok _ => none

/-- A tree's nested collections (the spec's `vdepth`, written apart: tests import no audit code). -/
partial def depth : Yaml.Node → Nat
  | .seq xs => 1 + xs.foldl (fun m x => max m (depth x)) 0
  | .map kvs => 1 + kvs.foldl (fun m kv => max m (depth kv.2)) 0
  | .scalar _ _ => 0

/-- A tree's nodes (the spec's `nodes`, written apart). -/
partial def nodes : Yaml.Node → Nat
  | .seq xs => 1 + xs.foldl (fun n x => n + nodes x) 0
  | .map kvs => 1 + kvs.foldl (fun n kv => n + nodes kv.2) 0
  | .scalar _ _ => 1

/-- Trees equal: styles, texts + member order. -/
partial def same : Yaml.Node → Yaml.Node → Bool
  | .scalar s a, .scalar t b => s == t && a == b
  | .seq xs, .seq ys => xs.length == ys.length && (xs.zip ys).all fun p => same p.1 p.2
  | .map xs, .map ys =>
    xs.length == ys.length && (xs.zip ys).all fun p => p.1.1 == p.2.1 && same p.1.2 p.2.2
  | _, _ => false

/-- A plain scalar. -/
def pl (s : String) : Yaml.Node := .scalar .plain s

/-- A quoted scalar. -/
def qu (s : String) : Yaml.Node := .scalar .quoted s

/-- A block scalar. -/
def bl (s : String) : Yaml.Node := .scalar .block s

/-- The text's documents = `ds` (each a root mapping). -/
def accepts (s : String) (ds : List Yaml.Node) : Bool :=
  match Yaml.read s.toUTF8 with
  | .ok out => out.length == ds.length && (out.zip ds).all fun p => same (.map p.1) p.2
  | .error _ => false

/-- `n` copies of `c`. -/
def rep (n : Nat) (c : Char) : String := String.ofList (List.replicate n c)

/-- `a:`, then `- k<j>:` at column 3 + 4j for each j < n, then `- x`: n compact mappings, each in a
sequence (2n + 2 nested collections, 2n + 3 nodes). Five reader calls per line: `doc`'s fuel
4·|lines| + 4 ran out on such chains from n = 10 (fixed: 5·|lines| + 5). -/
def chain (n : Nat) : String :=
  "a:\n" ++
    String.join ((List.range n).map fun j => rep (2 + 4 * j) ' ' ++ "- k" ++ toString j ++ ":\n") ++
    rep (2 + 4 * n) ' ' ++
    "- x"

def pnpm : String :=
  "lockfileVersion: '9.0'\n\nsettings:\n  autoInstallPeers: true\n" ++
    "  excludeLinksFromLockfile: false\n\nimporters:\n\n  .:\n    dependencies:\n      a:\n" ++
    "        specifier: ^1.0.0\n        version: 1.0.0\n\npackages:\n\n  a@1.0.0:\n" ++
    "    resolution: {integrity: i}\n\nsnapshots:\n\n  a@1.0.0: {}\n"

def pnpmTree : Yaml.Node :=
  .map
    [("lockfileVersion", qu "9.0"),
      ("settings",
        .map [("autoInstallPeers", pl "true"), ("excludeLinksFromLockfile", pl "false")]),
      ("importers",
        .map
          [(".",
              .map
                [("dependencies",
                    .map [("a", .map [("specifier", pl "^1.0.0"), ("version", pl "1.0.0")])])])]),
      ("packages", .map [("a@1.0.0", .map [("resolution", .map [("integrity", pl "i")])])]),
      ("snapshots", .map [("a@1.0.0", .map [])])]

/-- The first malformed byte's refusal (line, column, cause). -/
def badBytes (b : ByteArray) : Option (Nat × Nat × String) :=
  match Yaml.read b with
  | .error r => some (r.line, r.col, r.cause)
  | .ok _ => none

def emoji : Char := Char.ofNat 0x1F600

def cases : List (String × (Unit → Bool)) :=
  [("scan yaml: a pnpm lock = its tree (blank lines, quoted + plain scalars, flow mappings)",
      fun _ => accepts pnpm [pnpmTree]),
    ("scan yaml: two documents = two trees (pnpm's boot + project documents: Y2)", fun _ =>
      accepts "---\nlockfileVersion: '9.0'\n---\nlockfileVersion: '9.0'\nimporters: {}\n"
        [.map [("lockfileVersion", qu "9.0")],
          .map [("lockfileVersion", qu "9.0"), ("importers", .map [])]]),
    ("scan yaml: CR LF line ends = LF ones", fun _ =>
      accepts "a: 1\r\nb:\r\n  - x\r\n  - y: z\r\n"
        [.map [("a", pl "1"), ("b", .seq [pl "x", .map [("y", pl "z")]])]]),
    ("scan yaml: block scalars chomp as YAML 1.2 §8.1.1.2 (keep at the end: no line break)",
      fun _ =>
      accepts "a: |\n  x\n\n" [.map [("a", bl "x\n")]] &&
        accepts "a: |-\n  x\n" [.map [("a", bl "x")]] &&
        accepts "a: |+\n  x" [.map [("a", bl "x")]] &&
        accepts "a: |+\n  x\n\nb: c\n" [.map [("a", bl "x\n\n"), ("b", pl "c")]]),
    ("scan yaml: flow collections; a space after [ or {, two after , or : = refused (Y4)", fun _ =>
      accepts "a: [b, {c: d}, 'e', []]\n"
          [.map [("a", .seq [pl "b", .map [("c", pl "d")], qu "e", .seq []])]] &&
        refusalOf "a: [ b]\n" == some (1, 5, "a space after \"[\"") &&
        refusalOf "a: { b: c}\n" == some (1, 5, "a space after \"{\"") &&
        refusalOf "a: [b,  c]\n" == some (1, 8, "more than one space after \",\"") &&
        refusalOf "a: {b:  c}\n" == some (1, 8, "more than one space after \":\"")),
    ("scan yaml: 31 compact mappings in sequences = depth 64, 65 nodes (the fuel regression)",
      fun _ =>
      match Yaml.read (chain 31).toUTF8 with
      | .ok [d] => depth (.map d) == 64 && nodes (.map d) == 65
      | _ => false),
    ("scan yaml: 32 = more than 64 nested collections, at the last entry's text (B2)", fun _ =>
      refusalOf (chain 32) == some (33, 129, "more than 64 nested collections")),
    ("scan yaml: an empty file or blank lines alone = an empty document at line 0 (the end)",
      fun _ =>
      refusalOf "" == some (0, 0, "an empty document") &&
        refusalOf "\n  \n" == some (0, 0, "an empty document")),
    ("scan yaml: a document that is no block mapping = refused at its first line (Y3)", fun _ =>
      refusalOf "- a\n" == some (1, 1, "a document that is no block mapping") &&
        refusalOf "a\n" == some (1, 1, "a document that is no block mapping")),
    ("scan yaml: a third document, a document end marker, content after a marker (Y2)", fun _ =>
      refusalOf "---\na: 1\n---\nb: 2\n---\nc: 3\n" == some (5, 1, "a third document") &&
        refusalOf "a: 1\n...\n" == some (2, 1, "a document end marker") &&
        refusalOf "--- a\nb: 1\n" == some (1, 4, "content after a document marker")),
    ("scan yaml: a tab in indentation, trailing whitespace + comments = refused at them (Y1)",
      fun _ =>
      refusalOf "a:\n\tb: c\n" == some (2, 1, "a tab in indentation") &&
        refusalOf "a: b \n" == some (1, 5, "trailing whitespace") &&
        refusalOf "# c\na: b\n" == some (1, 1, "a comment") &&
        refusalOf "a: b # c\n" == some (1, 5, "a comment")),
    ("scan yaml: anchors, aliases + tags = refused at the scalar's start (Y4)", fun _ =>
      refusalOf "a: &x b\n" == some (1, 4, "an anchor at the start of a plain scalar") &&
        refusalOf "a: *x\n" == some (1, 4, "an alias at the start of a plain scalar") &&
        refusalOf "a: !t b\n" == some (1, 4, "a tag at the start of a plain scalar")),
    ("scan yaml: a key repeated after decoding = refused at its second key (Y5)", fun _ =>
      refusalOf "a: 1\nb: 2\na: 3\n" == some (3, 1, "the key a repeats in its mapping") &&
        refusalOf "a: 1\n'a': 2\n" == some (2, 1, "the key a repeats in its mapping")),
    ("scan yaml: a plain key the core schema types (1, true, null) = refused (Y5)", fun _ =>
      refusalOf "1: a\n" == some (1, 1, "the plain key 1 is no string") &&
        refusalOf "true: a\n" == some (1, 1, "the plain key true is no string") &&
        refusalOf "null: a\n" == some (1, 1, "the plain key null is no string")),
    ("scan yaml: implicit keys up to 1024 UTF-16 code units, longer ones explicit alone (Y3)",
      fun _ =>
      accepts (rep 1024 'k' ++ ": v\n") [.map [(rep 1024 'k', pl "v")]] &&
        refusalOf (rep 1025 'k' ++ ": v\n") ==
          some (1, 1, "an implicit key over 1024 UTF-16 code units") &&
        accepts (rep 512 emoji ++ ": v\n") [.map [(rep 512 emoji, pl "v")]] &&
        refusalOf (rep 513 emoji ++ ": v\n") ==
          some (1, 1, "an implicit key over 1024 UTF-16 code units") &&
        accepts ("? " ++ rep 1025 'k' ++ "\n: v\n") [.map [(rep 1025 'k', pl "v")]] &&
        refusalOf "? k\n: v\n" == some (1, 1, "an explicit key of at most 1024 UTF-16 code units")),
    ("scan yaml: a scalar of 65,536 UTF-8 bytes read, one byte more refused (B2)", fun _ =>
      accepts ("a: " ++ rep 65536 'x' ++ "\n") [.map [("a", pl (rep 65536 'x'))]] &&
        refusalOf ("a: " ++ rep 65537 'x' ++ "\n") ==
          some (1, 4, "a key or scalar over 65536 bytes")),
    ("scan yaml: escapes + '' decoded, an unknown escape or an open quote refused (Y4)", fun _ =>
      accepts "a: \"x\\x41\\u00e9\\t\"\n" [.map [("a", qu "xA\u00e9\t")]] &&
        accepts "a: 'it''s'\n" [.map [("a", qu "it's")]] &&
        refusalOf "a: \"\\q\"\n" == some (1, 5, "an unsupported escape") &&
        refusalOf "a: 'b\n" == some (1, 5, "an unterminated quoted scalar")),
    ("scan yaml: a \": \" inside or a final \":\" refused, a:b = one key (Y4)", fun _ =>
      refusalOf "a: b: c\n" == some (1, 5, "a \": \" inside a plain scalar") &&
        refusalOf "a: b:\n" == some (1, 5, "a plain scalar ending with \":\"") &&
        accepts "a:b: c\n" [.map [("a:b", pl "c")]] &&
        refusalOf "a: b\nc:d\n" == some (2, 1, "a scalar where a mapping entry belongs")),
    ("scan yaml: indentation, empty values + entries, a mapping in a sequence (Y3)", fun _ =>
      refusalOf "a:\n  b: 1\n   c: 2\n" ==
          some (3, 4, "an indentation that matches no open collection") &&
        refusalOf "a:\nb: 1\n" == some (1, 1, "an empty value") &&
        refusalOf "a:\n  -\n" == some (2, 3, "an empty sequence entry") &&
        refusalOf "a:\n  - x\n  y: z\n" ==
          some (3, 3, "a mapping entry where a sequence entry belongs") &&
        refusalOf "a:\n  -  x\n" == some (2, 5, "more than one space after \"-\"")),
    ("scan yaml: a byte order mark at 1:1, a CR alone + a control character at them (Y1)", fun _ =>
      refusalOf "\uFEFFa: 1\n" == some (1, 1, "a byte order mark") &&
        refusalOf "a: 1\rb: 2\n" == some (1, 5, "a carriage return without a line feed") &&
        refusalOf "a: b\x01\n" == some (1, 5, "the character U+0001")),
    ("scan yaml: malformed UTF-8 = refused at its first bad byte (Y1)", fun _ =>
      badBytes ("a: \"".toUTF8.push 0xFF) == some (1, 5, "the bytes are not UTF-8") &&
        badBytes ("a: b\nc: \u00e9".toUTF8.push 0xC3) == some (2, 5, "the bytes are not UTF-8")),
    ("scan yaml: stages in order: lines, then the stream, then each document's entries (Y6)",
      fun _ =>
      refusalOf "a: &x b\nc: d\re\n" == some (2, 5, "a carriage return without a line feed") &&
        refusalOf "a: &x b\n...\n" == some (2, 1, "a document end marker") &&
        refusalOf "a: 1\nb: &x c\nd: 'e\n" ==
          some (2, 4, "an anchor at the start of a plain scalar"))]

end ScanYamlT

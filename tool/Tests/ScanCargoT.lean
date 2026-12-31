import FvdepCore.Scan.Cargo

namespace ScanCargoT

open FvdepCore.Scan

def reg : String := "registry+https://github.com/rust-lang/crates.io-index"

/-- 64 copies of the digit `c` (a checksum's form). -/
def sum (c : Char) : String := String.ofList (List.replicate 64 c)

/-- A `[[package]]` record: name, version, an optional source + checksum, its edge texts. -/
def pkg (name ver : String) (src ck : Option String := none) (deps : List String := []) : String :=
  "[[package]]\nname = \"" ++ name ++ "\"\nversion = \"" ++ ver ++ "\"\n" ++
    (src.map fun s => "source = \"" ++ s ++ "\"\n").getD "" ++
    (ck.map fun c => "checksum = \"" ++ c ++ "\"\n").getD "" ++
    (if deps.isEmpty then ""
    else "dependencies = [\n" ++ String.join (deps.map fun d => " \"" ++ d ++ "\",\n") ++ "]\n") ++
    "\n"

/-- A lock of `pkgs` after its first lines. -/
def lock (pkgs : List String) (head : String := "version = 4\n\n") : String :=
  head ++ String.join pkgs

def occ (n v : String) (c : Class) (ck : Option String) (direct : Bool) : Occurrence :=
  .resolved .crates n (some v) c { artifact := .checksum ck } direct

def accepts (s : String) (want : List Occurrence) : Bool :=
  match Cargo.read s.toUTF8 with
  | .ok occs => occs == want
  | .error _ => false

def refuses (s cause : String) : Bool :=
  match Cargo.read s.toUTF8 with
  | .error e => e == cause
  | .ok _ => false

def git : String := "git+https://example.org/c?rev=1#0123abc"

def unused (ck : String) : String :=
  "[[patch.unused]]\nname = \"p\"\nversion = \"1.0.0\"\nchecksum = \"" ++ ck ++ "\"\n"

def cases : List (String × (Unit → Bool)) :=
  [("scan cargo: a root's registry + git crates = direct, their edges' indirect, unreached none",
      fun _ =>
      accepts
        (lock
          [pkg "app" "0.1.0" (deps := ["b", "c"]), pkg "b" "1.0.0" reg (sum 'a') ["d"],
            pkg "c" "0.2.0" git, pkg "d" "2.0.0" reg (sum 'b'), pkg "e" "3.0.0" reg (sum 'c')])
        [occ "b" "1.0.0" .registry (sum 'a') true, occ "c" "0.2.0" .git none true,
          occ "d" "2.0.0" .registry (sum 'b') false]),
    ("scan cargo: versioned + sourced edges resolve, a git source compared without #commit (C5)",
      fun _ =>
      accepts
        (lock
          [pkg "app" "0.1.0" (deps := ["t 1.0.0", "t 2.0.0 (git+https://example.org/t)"]),
            pkg "t" "1.0.0" reg (sum 'a'), pkg "t" "2.0.0" "git+https://example.org/t#abc"])
        [occ "t" "1.0.0" .registry (sum 'a') true, occ "t" "2.0.0" .git none true]),
    ("scan cargo: a bare name over two versions = ambiguous (C5)", fun _ =>
      refuses (lock [pkg "app" "0.1.0" (deps := ["t"]), pkg "t" "1.0.0" reg, pkg "t" "2.0.0" reg])
        "/package/0/dependencies/0: ambiguous dependency t of app"),
    ("scan cargo: a bare name takes its path twin (C5)", fun _ =>
      accepts (lock [pkg "app" "0.1.0" (deps := ["t"]), pkg "t" "1.0.0" reg, pkg "t" "1.0.0"]) []),
    ("scan cargo: an edge to no package = dangling (C5)", fun _ =>
      refuses (lock [pkg "app" "0.1.0" (deps := ["x"])])
        "/package/0/dependencies/0: dangling dependency x of app"),
    ("scan cargo: an edge text outside C5's forms = refused", fun _ =>
      refuses (lock [pkg "app" "0.1.0" (deps := ["b  1.0.0"]), pkg "b" "1.0.0" reg])
        "/package/0/dependencies/0: a malformed dependency b  1.0.0 of app"),
    ("scan cargo: no version member = v1/v2, before any other member (C1, A6)", fun _ =>
      refuses (lock [pkg "app" "0.1.0"] "root = 1\n\n") "unsupported Cargo.lock version: v1/v2"),
    ("scan cargo: version 2 = unsupported (C1)", fun _ =>
      refuses (lock [pkg "app" "0.1.0"] "version = 2\n\n") "unsupported version 2"),
    ("scan cargo: a version string = unsupported, quoted (C1)", fun _ =>
      refuses (lock [] "version = \"4\"\n") "unsupported version \"4\""),
    ("scan cargo: an unknown top member = refused (C1)", fun _ =>
      refuses (lock [pkg "app" "0.1.0"] "version = 4\nroot = 1\n\n") "/root: an unknown member"),
    ("scan cargo: a package without a name = refused at it (C2)", fun _ =>
      refuses "version = 4\n\n[[package]]\nversion = \"1.0.0\"\n" "/package/0/name: missing"),
    ("scan cargo: an unsupported source = refused (C3)", fun _ =>
      refuses (lock [pkg "app" "0.1.0", pkg "b" "1.0.0" "foo+https://example.org"])
        "/package/1/source: an unsupported source foo+https://example.org"),
    ("scan cargo: a checksum other than 64 lowercase hex digits = refused (C2)", fun _ =>
      refuses (lock [pkg "app" "0.1.0", pkg "b" "1.0.0" reg (sum 'A')])
        "/package/1/checksum: not a SHA-256 (64 lowercase hex digits)"),
    ("scan cargo: a repeated identity = refused at its second record (C4)", fun _ =>
      refuses (lock [pkg "app" "0.1.0", pkg "b" "1.0.0" reg, pkg "b" "1.0.0" reg])
        "/package/2: a repeated package b 1.0.0"),
    ("scan cargo: [[patch.unused]] = validated, never an occurrence (C1)", fun _ =>
      accepts (lock [pkg "app" "0.1.0"] ++ unused (sum 'a')) [] &&
        refuses (lock [pkg "app" "0.1.0"] ++ unused "x")
          "/patch/unused/0/checksum: not a SHA-256 (64 lowercase hex digits)"),
    ("scan cargo: M's refusal = its line + column (O4)", fun _ =>
      refuses "version = 4\n[[package]\n" "line 2 column 10: expected \"]]\"")]

end ScanCargoT

import FvdepCore.Scan.Pnpm

namespace ScanPnpmT

open FvdepCore.Scan
open FvdepCore.Scan.Layout (maxIds maxEdges)

/-- A YAML text from its lines (each ended by a line break). -/
def doc (ls : List String) : String := String.join (ls.map (· ++ "\n"))

/-- The project document's first line. -/
def v9 : String := "lockfileVersion: '9.0'"

/-- A canonical sha1 SRI (20 zero bytes), built from parts (stage `secrets`). -/
def sha1 : String := "sha" ++ "1-" ++ String.ofList (List.replicate 27 'A') ++ "="

/-- The sha1 SRI's tokens. -/
def toks : List (String × String) := (Sri.parse sha1).getD []

/-- Package `n`'s tarball resolution line. -/
def tar (n : String) : String := "    resolution: {tarball: https://example.org/" ++ n ++ ".tgz}"

/-- An occurrence of class `c` (no integrity recorded: no SRI token, comparable). -/
def occ (n v : String) (direct : Bool) (c : Class := .registry) (f : Facts := .sri true []) :
    Occurrence := .resolved .npm n (some v) c { artifact := f } direct

def accepts (s : String) (want : List Occurrence) : Bool :=
  match FvdepCore.Scan.Pnpm.read s.toUTF8 with
  | .ok occs => occs == want
  | .error _ => false

def refuses (s cause : String) : Bool :=
  match FvdepCore.Scan.Pnpm.read s.toUTF8 with
  | .error e => e == cause
  | .ok _ => false

/-- One importer depending on `a@1.0.0` (integrity `sha1`), `settings` lines after the version. -/
def base (settings : List String := []) : String :=
  doc
    ([v9] ++ settings ++
      ["importers:", "  .:", "    dependencies:", "      a: {specifier: ^1.0.0, version: 1.0.0}",
        "packages:", "  a@1.0.0:", "    resolution: {integrity: " ++ sha1 ++ "}", "snapshots:",
        "  a@1.0.0: {}"])

/-- A boot document: one config dependency `cfg@1.0.0`. -/
def boot : List String :=
  [v9, "importers:", "  .:", "    configDependencies:",
    "      cfg: {specifier: 1.0.0, version: 1.0.0}", "packages:", "  cfg@1.0.0:", tar "cfg",
    "snapshots:", "  cfg@1.0.0: {}"]

/-- B3: one document's counts after `n0` identities + `e0` references, or its refusal. -/
def counts (s : String) (isBoot : Bool) (n0 e0 : Nat) : Except String (Nat × Nat) :=
  match Yaml.read s.toUTF8 with
  | .ok [d] => (Pnpm.docOf isBoot n0 e0 d).map fun r => (r.1, r.2.1)
  | _ => .error "not one document"

def countsAre (s : String) (isBoot : Bool) (n0 e0 n e : Nat) : Bool :=
  match counts s isBoot n0 e0 with
  | .ok r => r == (n, e)
  | .error _ => false

def countsRefuse (s : String) (isBoot : Bool) (n0 e0 : Nat) (cause : String) : Bool :=
  match counts s isBoot n0 e0 with
  | .error c => c == cause
  | .ok _ => false

def cases : List (String × (Unit → Bool)) :=
  [("scan pnpm: lockfileVersion first, the string 9.0 alone (N1, A6)", fun _ =>
      refuses (doc ["importers: {}", "packages: {}", "snapshots: {}"])
          "/lockfileVersion: missing" &&
        refuses (doc ["lockfileVersion: 9.0", "importers: {}"]) "unsupported lockfileVersion 9.0" &&
        refuses (doc ["lockfileVersion: '6.0'", "x: 1"]) "unsupported lockfileVersion 6.0" &&
        refuses (doc ["x: 1", v9]) "/x: an unknown member"),
    ("scan pnpm: a boot document validated + reported nowhere (N1)", fun _ =>
      accepts
          (doc
            (["---"] ++ boot ++
              ["---", v9, "importers:", "  .: {}", "packages: {}", "snapshots: {}"]))
          [] &&
        refuses (doc ["---", v9, "importers:", "  x: {}", "---", v9, "importers:", "  .: {}"])
          "boot document: /importers: the boot document holds importer . alone" &&
        refuses (doc ["---", v9, "---", v9, "importers:", "  .: {}"])
          "boot document: /importers: missing"),
    ("scan pnpm: an importer's target direct, a peer group's dependency indirect (N5, L5)", fun _ =>
      accepts
        (doc
          [v9, "importers:", "  .:", "    dependencies:",
            "      a: {specifier: ^1.0.0, version: 1.0.0(b@2.0.0)}", "packages:", "  a@1.0.0:",
            tar "a", "  b@2.0.0:", tar "b", "snapshots:", "  a@1.0.0(b@2.0.0):",
            "    dependencies:", "      b: 2.0.0", "  b@2.0.0: {}"])
        [occ "a" "1.0.0" true, occ "b" "2.0.0" false]),
    ("scan pnpm: link references accepted, none a row; every importer a root (N6, L3)", fun _ =>
      accepts
          (doc
            [v9, "importers:", "  .:", "    dependencies:",
              "      w: {specifier: workspace:*, version: link:packages/w}",
              "      t: {specifier: link:../t, version: link:../t}", "  packages/w:",
              "    dependencies:", "      c: {specifier: ^3.0.0, version: 3.0.0}", "packages:",
              "  c@3.0.0:", tar "c", "snapshots:", "  c@3.0.0: {}"])
          [occ "c" "3.0.0" true] &&
        accepts
          (doc
            [v9, "importers:", "  packages/a:", "    dependencies:",
              "      b: {specifier: workspace:*, version: link:../b}", "  packages/b:",
              "    dependencies:", "      c: {specifier: ^3.0.0, version: 3.0.0}", "packages:",
              "  c@3.0.0:", tar "c", "snapshots:", "  c@3.0.0: {}"])
          [occ "c" "3.0.0" true] &&
        accepts
          (doc
            [v9, "importers:", "  .:", "    dependencies:",
              "      abs: {specifier: link:/abs, version: link:/abs}", "packages: {}",
              "snapshots: {}"])
          []),
    ("scan pnpm: classes by resolution + key version, a local tree no row (N4, L2)", fun _ =>
      accepts
        (doc
          [v9, "importers:", "  .:", "    dependencies:",
            "      d: {specifier: file:d, version: file:d}",
            "      g: {specifier: github:o/g, version: git+https://github.com/o/g.git#abc}",
            "      node: {specifier: runtime:20.0.0, version: runtime:20.0.0}",
            "      f: {specifier: file:f.tgz, version: file:f.tgz}",
            "      u: {specifier: https://example.org/u.tgz, version: https://example.org/u.tgz}",
            "      h: {specifier: github:o/h, version: https://codeload.github.com/o/h/tar.gz/abc}",
            "      r: {specifier: 1.0.0, version: 1.0.0}",
            "      z: {specifier: 2.0.0, version: 2.0.0}", "packages:", "  d@file:d:",
            "    resolution: {type: directory, directory: d}", "    version: 0.0.0",
            "  g@git+https://github.com/o/g.git#abc:",
            "    resolution: {type: git, repo: https://github.com/o/g.git, commit: abc}",
            "    version: 1.0.0", "  node@runtime:20.0.0:",
            "    resolution: {type: variations, variants: []}", "    version: 20.0.0",
            "  f@file:f.tgz:", "    resolution: {tarball: file:f.tgz}", "    version: 1.0.0",
            "  u@https://example.org/u.tgz:", tar "u", "    version: 1.0.0",
            "  h@https://codeload.github.com/o/h/tar.gz/abc:",
            "    resolution: {tarball: https://codeload.github.com/o/h/tar.gz/abc," ++
              " gitHosted: true}",
            "    version: 1.0.0", "  r@1.0.0:",
            "    resolution: {tarball: https://example.org/r.tgz, revision: 2}", "  z@2.0.0:",
            "    resolution: {tarball: https://example.org/z.tgz, revision: 0}", "snapshots:",
            "  d@file:d: {}", "  g@git+https://github.com/o/g.git#abc: {}",
            "  node@runtime:20.0.0: {}", "  f@file:f.tgz: {}", "  u@https://example.org/u.tgz: {}",
            "  h@https://codeload.github.com/o/h/tar.gz/abc: {}", "  r@1.0.0: {}", "  z@2.0.0: {}"])
        [occ "g" "1.0.0" true .git, occ "node" "20.0.0" true .runtime, occ "f" "1.0.0" true .file,
          occ "u" "1.0.0" true .url, occ "h" "1.0.0" true .git, occ "r" "1.0.0" true .patched,
          occ "z" "2.0.0" true]),
    ("scan pnpm: a patch group = patched over an archive, a local tree stays a root (N5, L2, L3)",
      fun _ =>
      accepts
          (doc
            [v9, "importers:", "  .:", "    dependencies:",
              "      p: {specifier: 1.0.0, version: 1.0.0(patch_hash=abc)}",
              "      q: {specifier: file:q, version: file:q(patch_hash=def)}", "packages:",
              "  p@1.0.0:", tar "p", "  q@file:q:",
              "    resolution: {type: directory, directory: q}", "    version: 0.0.0", "snapshots:",
              "  p@1.0.0(patch_hash=abc): {}", "  q@file:q(patch_hash=def):", "    dependencies:",
              "      p: 1.0.0(patch_hash=abc)"])
          [occ "p" "1.0.0" true .patched] &&
        accepts
          (doc
            [v9, "importers:", "  .:", "    dependencies:",
              "      q: {specifier: file:q, version: file:q(patch_hash=def)}", "packages:",
              "  p@1.0.0:", tar "p", "  q@file:q:",
              "    resolution: {type: directory, directory: q}", "    version: 0.0.0", "snapshots:",
              "  p@1.0.0: {}", "  q@file:q(patch_hash=def):", "    dependencies:",
              "      p: 1.0.0"])
          [occ "p" "1.0.0" true]),
    ("scan pnpm: an integrity's tokens, an integrityTarget makes none comparable (K4)", fun _ =>
      accepts (base) [occ "a" "1.0.0" true .registry (.sri true toks)] &&
        accepts (base ["settings:", "  integrityTarget: tarball"])
          [occ "a" "1.0.0" true .registry (.sri false toks)] &&
        refuses (doc [v9, "packages:", "  a@1.0.0:", "    resolution: {integrity: md5-AAAA}"])
          "/packages/a@1.0.0/resolution/integrity: not an SRI integrity"),
    ("scan pnpm: references name snapshots, packages + snapshots pair up (N5, N6)", fun _ =>
      refuses
          (doc
            [v9, "importers:", "  .:", "    dependencies:",
              "      x: {specifier: '1', version: 1.0.0}", "packages: {}", "snapshots: {}"])
          "dangling reference 1.0.0 at /importers/./dependencies/x" &&
        refuses (doc [v9, "importers: {}", "packages: {}", "snapshots:", "  z@1.0.0: {}"])
          "/snapshots/z@1.0.0: no packages entry z@1.0.0" &&
        refuses (doc [v9, "importers: {}", "packages:", "  y@1.0.0:", tar "y", "snapshots: {}"])
          "/packages/y@1.0.0: no snapshot" &&
        refuses
          (doc
            [v9, "importers: {}", "packages:", "  a@1.0.0:", tar "a", "snapshots:",
              "  a@1.0.0b@2.0.0): {}"])
          "/snapshots/a@1.0.0b@2.0.0): unbalanced groups"),
    ("scan pnpm: keys, names, versions, resolutions + importer ids (N2–N4)", fun _ =>
      refuses (doc [v9, "packages:", "  '@s@1.0.0':", tar "s"])
          "/packages/@s@1.0.0: a key outside the form <name>@<version>" &&
        refuses (doc [v9, "packages:", "  a@1.0.0:", tar "a", "    name: b"])
          "/packages/a@1.0.0/name: differs from the key" &&
        refuses (doc [v9, "packages:", "  u@https://example.org/u.tgz:", tar "u"])
          "/packages/u@https://example.org/u.tgz/version: missing" &&
        refuses (doc [v9, "packages:", "  a@npm:1.0.0:", tar "a", "    version: 1.0.0"])
          "/packages/a@npm:1.0.0/resolution: a package from a named registry" &&
        refuses (doc [v9, "packages:", "  a@1.0.0:", "    resolution: {type: crate, id: a}"])
          "/packages/a@1.0.0/resolution: unsupported resolution type crate" &&
        refuses (doc [v9, "importers:", "  packages/./w: {}"])
          "/importers/packages/./w: an importer id outside the form"),
    ("scan pnpm: B3 counts each document's snapshots + references, at the caps (B3)", fun _ =>
      countsAre (base) false 0 0 1 1 && countsAre (doc boot) true 0 0 1 1 &&
        countsAre (base) false (maxIds - 1) (maxEdges - 1) maxIds maxEdges &&
        countsRefuse (base) false maxIds 0 "more than 262144 identities" &&
        countsRefuse (base) false 0 maxEdges "more than 1048576 edges")]

end ScanPnpmT

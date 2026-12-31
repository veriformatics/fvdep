import FvdepCore.Scan.Npm

namespace ScanNpmT

open FvdepCore.Scan

/-- A lock of `lockfileVersion` `v` over the `packages` members `ps` + extra top members
(each led by `,`). -/
def doc (ps : List String) (v : String := "3") (extra : String := "") : String :=
  "{\"lockfileVersion\":" ++ v ++ extra ++ ",\"packages\":{" ++ ",".intercalate ps ++ "}}"

/-- A `packages` member: the key + its object. -/
def m (key obj : String) : String := "\"" ++ key ++ "\":" ++ obj

/-- An occurrence of class `c` (no integrity recorded: no SRI token). -/
def occ (n v : String) (direct : Bool) (c : Class := .registry) : Occurrence :=
  .resolved .npm n (some v) c { artifact := .sri true [] } direct

def accepts (s : String) (want : List Occurrence) : Bool :=
  match FvdepCore.Scan.Npm.read s.toUTF8 with
  | .ok occs => occs == want
  | .error _ => false

def refuses (s cause : String) : Bool :=
  match FvdepCore.Scan.Npm.read s.toUTF8 with
  | .error e => e == cause
  | .ok _ => false

/-- A canonical sha1 SRI (20 zero bytes), built from parts (stage `secrets`). -/
def sha1 : String := "sha" ++ "1-" ++ String.ofList (List.replicate 27 'A') ++ "="

/-- A version-1 install entry with extra members (each led by `,`). -/
def v1 (extra : String := "") : String := "{\"version\":\"1\"" ++ extra ++ "}"

def cases : List (String × (Unit → Bool)) :=
  [("scan npm: an empty packages = no rows, a nonempty one needs \"\" (P1)", fun _ =>
      accepts (doc []) [] &&
        refuses (doc [m "node_modules/a" (v1)]) "/packages: no root entry \"\""),
    ("scan npm: lockfileVersion first, 2 or 3 (P1, A6)", fun _ =>
      refuses "{\"packages\":{},\"lockfileVersion\":1}" "unsupported lockfileVersion 1" &&
        refuses "{\"packages\":{}}" "/lockfileVersion: missing" &&
        refuses (doc [] "\"3\"") "unsupported lockfileVersion \"3\"" &&
        refuses "{\"lockfileVersion\":4,\"x\":1}" "unsupported lockfileVersion 4"),
    ("scan npm: v2's legacy dependencies ignored, v3's refused (P1)", fun _ =>
      accepts (doc [] "2" ",\"dependencies\":{}") [] &&
        refuses (doc [] "3" ",\"dependencies\":{}") "/dependencies: an unknown member"),
    ("scan npm: direct + indirect through the walk, a nested copy first (P5, L5)", fun _ =>
      accepts
        (doc
          [m "" "{\"dependencies\":{\"a\":\"^1\",\"b\":\"^1\"}}",
            m "node_modules/a" "{\"version\":\"1.0.0\",\"dependencies\":{\"b\":\"^2\"}}",
            m "node_modules/a/node_modules/b" "{\"version\":\"2.0.0\"}",
            m "node_modules/b" "{\"version\":\"1.0.0\"}"])
        [occ "a" "1.0.0" true, occ "b" "2.0.0" false, occ "b" "1.0.0" true]),
    ("scan npm: the walk climbs past a missing ancestor key, an unreached entry no row (P5)",
      fun _ =>
      accepts
        (doc
          [m "" "{\"dependencies\":{\"c\":\"^1\"}}",
            m "node_modules/a/node_modules/b"
              "{\"version\":\"1.0.0\",\"dependencies\":{\"c\":\"^1\"}}",
            m "node_modules/c" "{\"version\":\"1.0.0\"}"])
        [occ "c" "1.0.0" true]),
    ("scan npm: a link resolves to its workspace, the workspace a root (P4, P5, L3)", fun _ =>
      accepts
          (doc
            [m "" "{\"dependencies\":{\"w\":\"*\"}}", m "node_modules/c" "{\"version\":\"3.0.0\"}",
              m "node_modules/w" "{\"resolved\":\"packages/w\",\"link\":true}",
              m "packages/w"
                "{\"name\":\"w\",\"version\":\"0.0.1\",\"dependencies\":{\"c\":\"^3\"}}"])
          [occ "c" "3.0.0" true] &&
        refuses
          (doc
            [m "" "{}", m "node_modules/c" "{\"version\":\"3.0.0\"}",
              m "node_modules/w" "{\"resolved\":\"node_modules/c\",\"link\":true}"])
          "/packages/node_modules/w/resolved: a link to node_modules/c, which is no local entry"),
    ("scan npm: walk parents — a hop's trie parent though no key, a local one's nearest key (P5)",
      fun _ =>
      accepts
        (doc
          [m "" "{\"dependencies\":{\"q\":\"1\"}}",
            m "a/b/c" "{\"optionalDependencies\":{\"y\":\"1\"}}",
            m "a/b/node_modules/y" "{\"version\":\"5\"}",
            m "node_modules/p/node_modules/q" "{\"version\":\"2\",\"dependencies\":{\"r\":\"1\"}}",
            m "node_modules/p/node_modules/r" "{\"version\":\"3\"}", m "node_modules/q" (v1),
            m "node_modules/y" "{\"version\":\"6\"}"])
        [occ "q" "1" true, occ "y" "6" true]),
    ("scan npm: a non-root's devDependencies make no edge (P5)", fun _ =>
      accepts
        (doc
          [m "" "{\"dependencies\":{\"p\":\"1\"}}",
            m "node_modules/p" (v1 ",\"devDependencies\":{\"q\":\"1\"}"), m "node_modules/q" (v1)])
        [occ "p" "1" true]),
    ("scan npm: a root's registry-spec misses = unresolved, in decoded order (L6)", fun _ =>
      accepts
          (doc
            [m "" "{\"dependencies\":{\"x\":\"^2.0.0\"},\"devDependencies\":{\"y\":\"latest\"}}"])
          [.unresolved .npm "x" "^2.0.0", .unresolved .npm "y" "latest"] &&
        accepts (doc [m "" "{\"dependencies\":{\"x\":\"^1\"},\"devDependencies\":{\"x\":\"^1\"}}"])
          [.unresolved .npm "x" "^1"]),
    ("scan npm: a root's other misses refused (P5)", fun _ =>
      refuses (doc [m "" "{\"dependencies\":{\"x\":\"user/repo\"}}"])
          "unresolved dependency x of \"\": a non-registry spec user/repo" &&
        refuses (doc [m "" "{\"dependencies\":{\"x\":\"^1\"},\"devDependencies\":{\"x\":\"^2\"}}"])
          "x: two root groups with different specs and no install"),
    ("scan npm: a non-root's prod miss refused, its optional + peer misses permitted (P5)", fun _ =>
      refuses
          (doc
            [m "" "{\"dependencies\":{\"a\":\"^1\"}}",
              m "node_modules/a" "{\"version\":\"1.0.0\",\"dependencies\":{\"x\":\"^1\"}}"])
          "unresolved dependency x of node_modules/a" &&
        accepts
          (doc
            [m "" "{\"dependencies\":{\"a\":\"^1\"}}",
              m "node_modules/a"
                ("{\"version\":\"1.0.0\",\"dependencies\":{\"x\":\"^1\"}," ++
                  "\"optionalDependencies\":{\"x\":\"^1\"},\"peerDependencies\":{\"y\":\"^1\"}}")])
          [occ "a" "1.0.0" true]),
    ("scan npm: classes by resolved + inBundle, an alias's real name (P4)", fun _ =>
      accepts
          (doc
            [m ""
                ("{\"dependencies\":{\"b\":\"1\",\"f\":\"1\",\"g\":\"1\",\"r\":\"1\"," ++
                  "\"s\":\"1\",\"u\":\"1\",\"x\":\"1\"}}"),
              m "node_modules/b" (v1 ",\"inBundle\":true,\"resolved\":\"ftp://x\""),
              m "node_modules/f" (v1 ",\"resolved\":\"file:f.tgz\""),
              m "node_modules/g" (v1 ",\"resolved\":\"git+https://example.org/g.git\""),
              m "node_modules/r" (v1),
              m "node_modules/s" (v1 ",\"resolved\":\"https://registry.npmjs.org/s/-/s-1.tgz\""),
              m "node_modules/u" (v1 ",\"resolved\":\"https://example.org/u.tgz\""),
              m "node_modules/x" (v1 ",\"name\":\"real\"")])
          [occ "b" "1" true .bundled, occ "f" "1" true .file, occ "g" "1" true .git,
            occ "r" "1" true, occ "s" "1" true, occ "u" "1" true .url, occ "real" "1" true] &&
        refuses (doc [m "" "{}", m "node_modules/a" (v1 ",\"resolved\":\"ftp://x\"")])
          "/packages/node_modules/a/resolved: an unsupported resolved ftp://x"),
    ("scan npm: keys + names outside P2 + P5, a version required + nonempty (P2–P4)", fun _ =>
      refuses (doc [m "" "{}", m "node_modules/@s" (v1)])
          "/packages/node_modules/@s: a key outside the form" &&
        refuses (doc [m "" "{}", m "a/../b" "{}"]) "/packages/a/../b: a key outside the form" &&
        refuses (doc [m "" "{\"dependencies\":{\"a/b\":\"1\"}}"])
          "/packages//dependencies/a/b: not a package name" &&
        refuses (doc [m "" "{}", m "node_modules/a" "{}"])
          "/packages/node_modules/a/version: missing" &&
        refuses (doc [m "" "{}", m "node_modules/a" "{\"version\":\"\"}"])
          "/packages/node_modules/a/version: empty"),
    ("scan npm: an integrity's SRI checked on every entry (K4)", fun _ =>
      accepts (doc [m "" ("{\"integrity\":\"" ++ sha1 ++ "\"}")]) [] &&
        refuses (doc [m "" "{\"integrity\":\"md5-AAAA\"}"])
          "/packages//integrity: not an SRI integrity" &&
        refuses
          (doc
            [m "" "{}", m "node_modules/w" "{\"resolved\":\"w\",\"link\":true,\"integrity\":\"x\"}",
              m "w" "{}"])
          "/packages/node_modules/w/integrity: not an SRI integrity")]

end ScanNpmT

import FvdepCore.Grow.Classify
import FvdepCore.Grow.Delta

namespace GrowDeltaT

open FvdepCore.Grow

/-- Text as bytes (UTF-8). -/
def u (s : String) : List UInt8 := s.toUTF8.data.toList

def zeros : String := String.ofList (List.replicate 40 '0')

def oidA : String := "a15902a6b8008130567fd3ea3f994db65c7a0f86"

def oidB : String := "78981922613b2afb6025042ff6bd878ac1994e85"

/-- One record as git prints it under `-z`: the header, NUL, the path, NUL. -/
def recB (m1 m2 o1 o2 st : String) (path : List UInt8) : List UInt8 :=
  u (":" ++ m1 ++ " " ++ m2 ++ " " ++ o1 ++ " " ++ o2 ++ " " ++ st) ++ [0] ++ path ++ [0]

def addR (p : String) (mode : String := "100644") : List UInt8 :=
  recB "000000" mode zeros oidA "A" (u p)

def delR (p : String) : List UInt8 := recB "100644" "000000" oidA zeros "D" (u p)

def modR (p : String) (m1 : String := "100644") (m2 : String := m1) : List UInt8 :=
  recB m1 m2 oidA oidB "M" (u p)

def bs (xs : List (List UInt8)) : ByteArray := ⟨xs.flatten.toArray⟩

/-- The rule over a whole output: `some none` = every record allowed, `some (some t)` = the stop
text, `none` = unreadable. -/
def verdict (xs : List (List UInt8)) : Option (Option String) :=
  (Delta.read (bs xs)).map fun rs => (Delta.first rs).map Delta.text

def stop (p : String) : Option (Option String) :=
  some (some ("the draft changes " ++ p ++ " outside the growth file set"))

/-- git 2.53.0's bytes as measured on vflab (eight of its records, in its order). -/
def measured : String :=
  ":000000 100644 0000000000000000000000000000000000000000 " ++
    "a15902a6b8008130567fd3ea3f994db65c7a0f86 A\x00.gitmodules\x00" ++
    ":100644 100644 78981922613b2afb6025042ff6bd878ac1994e85 " ++
    "422c2b7ab3b3c668038da977e4e93a5fc623169c M\x00Fvdep/A.lean\x00" ++
    ":100755 100644 d905d9da82c97264ab6f4920e20242e088850ce9 " ++
    "d905d9da82c97264ab6f4920e20242e088850ce9 M\x00Fvdep/Exec.lean\x00" ++
    ":100644 120000 6a69f92020f5df77af6e8813ff1232493383b708 " ++
    "8a4496fe7eefad517eaae6a72a45d90198c1f089 T\x00Fvdep/T.lean\x00" ++
    ":100644 160000 01058d844a98d293a3b03a8615a34700e4ed2be3 " ++
    "2926b5fe7205844c51683d69fff5463b3f029120 T\x00Fvdep/gl\x00" ++
    ":000000 100644 0000000000000000000000000000000000000000 " ++
    "bec81d2b1ca4cdf376a684e3483bcfd13965916e A\x00Fvdep/new\nline.lean\x00" ++
    ":000000 100644 0000000000000000000000000000000000000000 " ++
    "4ae8ef021bf6fcfff43a13be5abfa52bb6fb5dbc A\x00Fvdep/ü.lean\x00" ++
    ":100644 000000 587be6b4c3f93f93c489c0111bba5596147a26cb " ++
    "0000000000000000000000000000000000000000 D\x00tests/a-first.py\x00"

def cases : List (String × (Unit → Bool)) :=
  [("grow delta: git 2.53.0's measured diff-tree -z --raw bytes = 8 records in its order; the " ++
        "first refused = .gitmodules (G3)",
      fun _ =>
      let paths :=
        [".gitmodules", "Fvdep/A.lean", "Fvdep/Exec.lean", "Fvdep/T.lean", "Fvdep/gl",
          "Fvdep/new\nline.lean", "Fvdep/ü.lean", "tests/a-first.py"]
      let dsts := ["100644", "100644", "100644", "120000", "160000", "100644", "100644", "000000"]
      let last := u "587be6b4c3f93f93c489c0111bba5596147a26cb"
      match Delta.read ⟨(u measured).toArray⟩ with
      | some rs =>
        rs.map (·.status) == [65, 77, 77, 84, 84, 65, 65, 68] && rs.map (·.path) == paths.map u &&
          rs.map (·.dst) == dsts.map u &&
          (rs.map (·.srcOid)).getLast? == some last &&
          Delta.first rs == some (u ".gitmodules") &&
          Delta.first (rs.drop 1) == some (u "Fvdep/Exec.lean")
      | none => false),
    ("grow delta: an empty diff = no record, nothing refused (G3)", fun _ =>
      Delta.read ByteArray.empty == some [] && verdict [] == some none),
    ("grow delta: additions of regular files at every M1 file + below every M1 directory, " ++
        "modifications keeping 100644 or 100755 = allowed (G3, M1)",
      fun _ =>
      let adds : List String :=
        ["Fvdep.lean", "FvdepPreview.lean", "FvdepProofs.lean", "tools/trees.lock", "index.json",
          "lifecycle-v1.json", "docs/library.md", "docs/dependencies.md", "Fvdep/A/B.lean",
          "FvdepPreview/X.lean", "FvdepProofs/Y.lean", "profiles/npm/pkg/1.0.0/adapter.mjs",
          "profiles/npm/@s/p/1.0.0/a.js", "profiles/crates/either/1.19.0/src/main.rs",
          "profiles/pypi/pyjwt/2.15.1/adapter.py"]
      let mods := [modR "Fvdep/C.lean", modR "profiles/npm/pkg/1.0.0/run.sh" "100755"]
      verdict (adds.map addR ++ mods) == some none),
    ("grow delta: a deletion, a link, a gitlink, a new executable, a mode change either way, a " ++
        "type change, a link or gitlink edit, an addition from a nonempty side, a status letter " ++
        "its modes do not fit = the growth stop naming it (G3)",
      fun _ =>
      [([delR "Fvdep/A.lean"], "Fvdep/A.lean"), ([addR "Fvdep/L.lean" "120000"], "Fvdep/L.lean"),
            ([addR "Fvdep/G" "160000"], "Fvdep/G"),
            ([addR "profiles/npm/p/bin.js" "100755"], "profiles/npm/p/bin.js"),
            ([modR "Fvdep/A.lean" "100644" "100755"], "Fvdep/A.lean"),
            ([modR "Fvdep/A.lean" "100755" "100644"], "Fvdep/A.lean"),
            ([recB "100644" "120000" oidA oidB "T" (u "Fvdep/T.lean")], "Fvdep/T.lean"),
            ([modR "Fvdep/L.lean" "120000"], "Fvdep/L.lean"),
            ([modR "Fvdep/G" "160000"], "Fvdep/G"),
            ([recB "100644" "100644" oidA oidB "A" (u "Fvdep/A.lean")], "Fvdep/A.lean"),
            ([recB "000000" "100644" zeros oidA "T" (u "Fvdep/A.lean")], "Fvdep/A.lean"),
            ([recB "000000" "100644" zeros oidA "M" (u "Fvdep/A.lean")], "Fvdep/A.lean"),
            ([recB "100644" "100644" oidA oidB "T" (u "Fvdep/A.lean")], "Fvdep/A.lean")].all
        fun (xs, p) => verdict xs == stop p),
    ("grow delta: paths outside M1 — a sibling name, a file named like a directory, a longer " ++
        "name, a directory outside the three ecosystems', the gate's files — = the growth stop " ++
        "(M1)",
      fun _ =>
      ["FvdepX/A.lean", "Fvdep", "Fvdep.lean.bak", "profiles/npmx/a.js", "profiles/gem/a.rb",
            "profiles/npm", "profiles/crates", "profiles/a.py", "tools/trees.lockx",
            "tools/gate.sh", "docs/other.md", "docs", "index.json/x", "lean-toolchain",
            "lakefile.lean", ".github/workflows/gate.yml", "tests/new-check.py"].all
        fun p => verdict [addR p] == stop p),
    ("grow delta: U5b L4's plain shape — a dot-led, '..' or empty component, a path past 4,096 " ++
        "bytes or 32 components, bytes that are no UTF-8 text = the growth stop; at the caps = " ++
        "allowed (M1)",
      fun _ =>
      let long := "Fvdep/" ++ String.ofList (List.replicate 4090 'a')
      let deep := "/".intercalate ("Fvdep" :: List.replicate 31 "a")
      let bad := recB "000000" "100644" zeros oidA "A" (u "Fvdep/" ++ [255] ++ u ".lean")
      let refused :=
        ["Fvdep/.hidden.lean", "Fvdep/a/../b.lean", "Fvdep//b.lean", long ++ "b", deep ++ "/b"]
      long.utf8ByteSize == 4096 && refused.all (fun p => verdict [addR p] == stop p) &&
        verdict [addR long] == some none &&
        verdict [addR deep] == some none &&
        verdict [bad] == stop "Fvdep/�.lean"),
    ("grow delta: the first refused record in git's order is named; allowed records before it " ++
        "pass (G3)",
      fun _ =>
      let first := [addR "Fvdep/A.lean", addR "tests/a-first.py", addR "tests/z-last.py"]
      verdict first == stop "tests/a-first.py" &&
        verdict [addR "Fvdep/A.lean", delR "Fvdep/B.lean", addR "tests/a.py"] ==
          stop "Fvdep/B.lean"),
    ("grow delta: bytes outside git's layout = unreadable — no final NUL, a lone header, an " ++
        "uppercase or SHA-256 object name, a 7-digit or non-octal mode, a status R, R100, X or " ++
        "U, an empty path, a byte after the last NUL, a leading space, another lead byte or " ++
        "separator (G3)",
      fun _ =>
      let ok := addR "Fvdep/A.lean"
      let p := u "Fvdep/A.lean"
      let sha256 := oidA ++ String.ofList (List.replicate 24 'a')
      let zeros64 := zeros ++ String.ofList (List.replicate 24 '0')
      [ok.dropLast, u (":000000 100644 " ++ zeros ++ " " ++ oidA ++ " A") ++ [0],
            recB "000000" "100644" zeros oidA.toUpper "A" p,
            recB "000000" "100644" zeros64 sha256 "A" p, recB "0000000" "100644" zeros oidA "A" p,
            recB "000000" "100648" zeros oidA "A" p, recB "100644" "100644" oidA oidB "R" p,
            recB "100644" "100644" oidA oidB "R100" p ++ u "Fvdep/B.lean" ++ [0],
            recB "100644" "100644" oidA oidB "X" p, recB "100644" "100644" oidA oidB "U" p,
            recB "000000" "100644" zeros oidA "A" [], ok ++ [10], [0], u " " ++ ok,
            u ";" ++ ok.drop 1,
            u (":000000\t100644 " ++ zeros ++ " " ++ oidA ++ " A") ++ [0] ++ p ++ [0],
            u (":000000 100644 " ++ zeros ++ " " ++ oidA ++ "\tA") ++ [0] ++ p ++ [0],
            recB "100649" "100644" oidA oidB "M" p,
            recB "100644" "100644" oidA.toUpper oidB "M" p].all
        fun x => (Delta.read (bs [x])).isNone),
    ("grow delta: the stop texts of tester-16's delta matrix + a line feed in a path through " ++
        "A5's stop line, §1-escaped (G3, R2 (0))",
      fun _ =>
      let matrix :=
        ["Fvdep/Version.lean", "Fvdep/AuxLink.lean", "tests/new-check.py",
          "profiles/npm/fixture/bin.js", "Fvdep/Foreign", "tests/a-first.py"]
      matrix.all
          (fun p =>
            Delta.text (u p) == "the draft changes " ++ p ++ " outside the growth file set") &&
        Classify.stopText (Delta.text (u "Fvdep/new\nline.lean")) ==
          "the draft changes Fvdep/new\\nline.lean outside the growth file set")]

end GrowDeltaT

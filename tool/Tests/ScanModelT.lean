import FvdepCore.Scan.Graph
import FvdepCore.Scan.Rows
import FvdepCore.Scan.Sri
import FvdepCore.Workflow.Report

namespace ScanModelT

open FvdepCore.Scan FvdepCore.Index

/-- `n` copies of the lowercase hex digit `c`. -/
def hexN (c : Char) (n : Nat) : String := String.ofList (List.replicate n c)

def sha512A : String := hexN 'a' 128

def artA : String := "sha512:" ++ sha512A

def rt : String := "runtime node 26.14.0"

/-- A profile row (contract `base64.encode`@1.0.0): `nops` operations, each with its exact claim's
status + one deviation witness per status in `wit`. -/
def prof (id : String) (area : Area := .published) (v : FvdepCore.Ids.EntryVersion := ⟨1, 0, 0⟩)
    (art : String := artA) (opts : List String := []) (exact : Status := .proven)
    (wit : List Status := []) (nops : Nat := 1) : Option ProfileRow := do
  let m ← FvdepCore.Ids.ModuleId.parse "base64.encode"
  let op : OpRow :=
    ⟨"apply", "apply(x)", (m, ⟨1, 0, 0⟩), "M.model", "a port", "M.domain", "every byte list",
      "M.input", "M.output", "bytes as is", ⟨"M.exact", exact, []⟩,
      wit.map fun s => ⟨"variant", "alternate", ⟨"M.witness", s, []⟩⟩⟩
  return ⟨area, id, v, "Fvdep.Registry.Profiles.Npm.X.V1_0_0", "d", art, "node 26.14.0", opts, [],
      List.replicate nops op, ["other", "spare"]⟩

/-- K over the current rows of `ps` (index order) + the notices `ns`. -/
def cls (ps : List (Option ProfileRow)) (o : Occurrence) (ns : List Notice := []) : Verdict :=
  classify (cands (FvdepCore.Workflow.Report.currentRows true (ps.filterMap id)) ns) o

def occ (eco : Eco) (pkg ver : String) (f : Facts) (c : Class := .registry)
    (runtime : Option String := none) (options : Option (List String) := none)
    (alt : Bool := false) : Occurrence :=
  .resolved eco pkg (some ver) c ⟨f, runtime, options, alt⟩ true

def js : Option ProfileRow := prof "npm:base64-js@1.5.1"

def held : Facts := .sri true [("sha512", sha512A)]

def jsOcc (f : Facts := held) (runtime : Option String := none)
    (options : Option (List String) := none) (alt : Bool := false) : Occurrence :=
  occ .npm "base64-js" "1.5.1" f (runtime := runtime) (options := options) (alt := alt)

def cond (assumes : List String) (ops : Nat × Nat := (1, 3)) : Verdict :=
  { coverage := .conditional, operations := some ops, assumes }

/-- `"A" × k` + the base64 padding of a zero-filled digest. -/
def zeros (k : Nat) (pad : String) : String := String.ofList (List.replicate k 'A') ++ pad

/-- A row of `o` in `pnpm-lock.yaml`, no candidate. -/
def rowOf0 (o : Occurrence) : Row := rowOf (classify []) "pnpm-lock.yaml" o

def res (pkg : String) (ver : Option String) (direct : Bool) (c : Class := .registry) :
    Occurrence := .resolved .npm pkg ver c {} direct

def key (r : Row) : String × String × Bool := (r.package, r.subject.text, r.direct)

/-- Interface §6's object of a url row + an unresolved row of `c` (keys ascending). -/
def urlText : String :=
  "{\"assumes\":[],\"coverage\":\"not_covered\",\"ecosystem\":\"npm\",\"lockfile\":" ++
    "\"pnpm-lock.yaml\",\"operations\":null,\"package\":\"c\",\"range\":null," ++
    "\"resolved\":\"1.0\",\"scope\":\"direct\",\"suggestions\":[]}"

def unresolvedText : String :=
  "{\"assumes\":[],\"coverage\":\"unresolved\",\"ecosystem\":\"npm\",\"lockfile\":" ++
    "\"pnpm-lock.yaml\",\"operations\":null,\"package\":\"c\",\"range\":\"^1\"," ++
    "\"resolved\":null,\"scope\":\"direct\",\"suggestions\":[]}"

def cases : List (String × (Unit → Bool)) :=
  [("scan model: an artifact held, no runtime recorded = conditional 1/3, runtime assumed", fun _ =>
      cls [js] (jsOcc) == cond [rt]),
    ("scan model: no artifact fact = the artifact, then the runtime assumed (K3)", fun _ =>
      cls [js] (jsOcc (.sri true [])) == cond ["artifact " ++ artA, rt] &&
        cls [js] (jsOcc .unrecorded) == cond ["artifact " ++ artA, rt]),
    ("scan model: SRI sha512 digests — all, some, none equal; no sha512; not comparable (K4)",
      fun _ =>
      let other := ("sha512", hexN 'b' 128)
      let s256 := ("sha256", hexN 'c' 64)
      cls [js] (jsOcc (.sri true [("sha512", sha512A), s256, ("sha512", sha512A)])) == cond [rt] &&
        cls [js] (jsOcc (.sri true [other, ("sha512", sha512A)])) ==
          cond ["artifact " ++ artA, rt] &&
        cls [js] (jsOcc (.sri true [other])) == { coverage := .notCovered } &&
        cls [js] (jsOcc (.sri true [s256])) == cond ["artifact " ++ artA, rt] &&
        cls [js] (jsOcc (.sri false [("sha512", sha512A)])) == cond ["artifact " ++ artA, rt]),
    ("scan model: every fact held = covered, no assumption (K5 through K8's seam)", fun _ =>
      cls [js] (jsOcc (runtime := some "node 26.14.0")) ==
          { coverage := .covered, operations := some (1, 3) } &&
        cls [js] (jsOcc (runtime := some "node 26.14.0") (alt := true)) ==
          { coverage := .covered, operations := some (1, 3) }),
    ("scan model: a recorded runtime or option set that differs = not covered (K3's seam)", fun _ =>
      let o := prof "npm:base64-js@1.5.1" (opts := ["mode=x"])
      cls [js] (jsOcc (runtime := some "node 22.0.0")) == { coverage := .notCovered } &&
        cls [o] (jsOcc (options := some ["mode=y"])) == { coverage := .notCovered } &&
        cls [o] (jsOcc (options := some ["mode=x"])) == cond [rt] &&
        cls [o] (jsOcc) == cond [rt, "option mode=x"]),
    ("scan model: a better class beats a lesser id; within a class the least id (K5)", fun _ =>
      let a := prof "npm:base64-js@1.5.1" (opts := ["mode=x"])
      let b := prof "npm:base64-js@1.5.1#alt" (nops := 2)
      cls [a, b] (jsOcc (runtime := some "node 26.14.0")) ==
          { coverage := .covered, operations := some (2, 4) } &&
        cls [js, b] (jsOcc) == cond [rt]),
    ("scan model: a published conditional beats a preview; a preview alone = preview (K5)", fun _ =>
      let p := prof "npm:base64-js@1.5.1#p" .preview
      cls [js, p] (jsOcc) == cond [rt] &&
        cls [p] (jsOcc) == { coverage := .preview, assumes := [rt] }),
    ("scan model: a published row with an unproven claim or witness is no candidate (K1)", fun _ =>
      let pv := prof "npm:base64-js@1.5.1" .preview ⟨1, 1, 0⟩
      cls [prof "npm:base64-js@1.5.1" (exact := .open)] (jsOcc) == { coverage := .notCovered } &&
        cls [prof "npm:base64-js@1.5.1" (wit := [.proven, .trusts])] (jsOcc) ==
          { coverage := .notCovered } &&
        cls [prof "npm:base64-js@1.5.1" (exact := .open), pv] (jsOcc) ==
          { coverage := .preview, assumes := [rt] }),
    ("scan model: a retracted row (its own id or a listed contract) is no candidate (K1)", fun _ =>
      match FvdepCore.Ids.ModuleId.parse "base64.encode" with
      | some m =>
        cls [js] (jsOcc) [⟨.profile "npm:base64-js@1.5.1", ⟨1, 0, 0⟩, "r", none⟩] ==
            { coverage := .notCovered } &&
          cls [js] (jsOcc) [⟨.operation m, ⟨1, 0, 0⟩, "r", none⟩] == { coverage := .notCovered } &&
          cls [js] (jsOcc) [⟨.profile "npm:base64-js@1.5.1", ⟨2, 0, 0⟩, "r", none⟩] == cond [rt]
      | none => false),
    ("scan model: suggestions = other versions' published rows, ascending, once (K6)", fun _ =>
      let ps :=
        [prof "npm:base64-js@1.4.0", prof "npm:base64-js@1.5.0" (art := "sha512:" ++ hexN 'b' 128),
          js, prof "npm:base64-js@1.6.0" .preview]
      cls ps (occ .npm "base64-js" "1.5.0" held) ==
        { coverage := .notCovered
          suggestions := ["npm:base64-js@1.4.0@1.0.0", "npm:base64-js@1.5.1@1.0.0"] }),
    ("scan model: another class, lake, no locked version, unresolved (K2, K7)", fun _ =>
      cls [js] (occ .npm "base64-js" "1.5.1" held .url) == { coverage := .notCovered } &&
        cls [prof "lake:base64-js@1.5.1"] (occ .lake "base64-js" "1.5.1" held) ==
          { coverage := .notCovered } &&
        cls [js] (.resolved .npm "base64-js" none .registry {} true) ==
          { coverage := .notCovered } &&
        cls [js] (.unresolved .npm "base64-js" "^1.5.0") == { coverage := .unresolved }),
    ("scan model: uv archives — one digest, two, another, an unhashed archive, none (K4 F4)",
      fun _ =>
      let a := hexN 'a' 64
      let p := prof "pypi:pkg@1.0.0" (art := "sha256:" ++ a)
      let t := "artifact sha256:" ++ a ++ " (one of the locked archives)"
      let v := fun hs => cls [p] (occ .pypi "pkg" "1.0.0" (.archives hs))
      v [some a, some a] == cond [rt] && v [some a, some (hexN 'b' 64)] == cond [t, rt] &&
        v [some (hexN 'b' 64)] == { coverage := .notCovered } &&
        v [some a, none] == cond [t, rt] &&
        v [] == cond [t, rt]),
    ("scan model: a crate checksum — equal, different, absent (K4 F3)", fun _ =>
      let b := hexN 'b' 64
      let p := prof "crates:base64@0.22.1" (art := "sha256:" ++ b)
      let v := fun f => cls [p] (occ .crates "base64" "0.22.1" f)
      v (.checksum (some b)) == cond [rt] &&
        v (.checksum (some (hexN 'c' 64))) == { coverage := .notCovered } &&
        v (.checksum none) == cond ["artifact sha256:" ++ b, rt]),
    ("scan model: an identity with alternatives assumes the environment's selection (K3)", fun _ =>
      cls [js] (jsOcc (alt := true)) == cond [rt, "environment selects base64-js 1.5.1"]),
    ("scan model: SRI syntax — algorithms, padding, canonical tails, separators (K4)", fun _ =>
      let t512 := "sha512-" ++ zeros 86 "=="
      Sri.parse t512 == some [("sha512", hexN '0' 128)] &&
        Sri.parse ("sha256-" ++ zeros 43 "=" ++ " " ++ t512) ==
          some [("sha256", hexN '0' 64), ("sha512", hexN '0' 128)] &&
        Sri.parse ("sha1-" ++ zeros 27 "=") == some [("sha1", hexN '0' 40)] &&
        Sri.parse ("sha512-" ++ zeros 85 "B==") == none &&
        Sri.parse ("sha512-" ++ zeros 86 "") == none &&
        Sri.parse ("sha1024-" ++ zeros 86 "==") == none &&
        Sri.parse (t512 ++ "\t" ++ t512) == none &&
        Sri.parse "" == none),
    ("scan model: a root's targets direct, the rest reached indirect, unreached none (L5)", fun _ =>
      let g : Lock :=
        ⟨.npm,
          #[⟨"root", none, .localTree, {}, [1]⟩, ⟨"a", some "1", .registry, {}, [2]⟩,
            ⟨"b", some "1", .registry, {}, []⟩, ⟨"c", some "1", .registry, {}, [2]⟩,
            ⟨"ws", none, .localTree, {}, []⟩]⟩
      g.occurrences == [res "a" (some "1") true, res "b" (some "1") false]),
    ("scan model: a row direct + the same row indirect = one direct row (L8)", fun _ =>
      (rows (classify []) "f" [res "a" (some "1") false, res "a" (some "1") true]).map key ==
          [("a", "1", true)] &&
        (rows (classify []) "f" [res "a" (some "1") false, res "a" (some "1") false]).map key ==
          [("a", "1", false)]),
    ("scan model: L8's order — scope, package, kind, version or range, class", fun _ =>
      (rows (classify []) "f"
              [res "b" (some "1.0.0") false, res "a" (some "2.0.0") false,
                res "a" (some "1.0.0") true, .unresolved .npm "a" "^1.0.0", res "a" none true,
                res "c" (some "1.0.0") true .url, res "a" (some "0.9.0") true .git]).map
          key ==
        [("a", "0.9.0", true), ("a", "1.0.0", true), ("a", "", true), ("a", "^1.0.0", true),
          ("c", "1.0.0", true), ("a", "2.0.0", false), ("b", "1.0.0", false)]),
    ("scan model: two classes with equal JSON objects stay two rows, by class name (L8)", fun _ =>
      (rows (classify []) "f" [res "c" (some "1") true .url, res "c" (some "1") true .file]).map
          (·.subject.clsText) ==
        ["file", "url"]),
    ("scan model: a row's J text = interface §6's object, keys ascending (O2)", fun _ =>
      (FvdepCore.Json.print (rowOf0 (res "c" (some "1.0") true .url)).json).data.toList ==
          urlText.toUTF8.data.toList &&
        (FvdepCore.Json.print (rowOf0 (.unresolved .npm "c" "^1")).json).data.toList ==
          unresolvedText.toUTF8.data.toList),
    ("scan model: B4 — a string past 64 KiB, then an integer outside J, then 64 MiB", fun _ =>
      let big := String.ofList (List.replicate 65537 'x')
      let fits := String.ofList (List.replicate 65536 'x')
      let wide : Row :=
        ⟨.npm, "a", .resolved (some "1") .registry, true,
          { coverage := .covered, operations := some (2 ^ 53, 1) }, "f"⟩
      let r := rowOf0 (res "a" (some "1") true)
      budget [] == none && budget [r] == none &&
        budget [rowOf0 (res fits (some "1") true)] == none &&
        budget [rowOf0 (res big (some "1") true)] == some .string &&
        budget [r, wide] == some .int &&
        budget [wide, rowOf0 (res big (some "1") true)] == some .string &&
        !passesCap (reportCap - 1 - (FvdepCore.Json.print r.json).size) [r] &&
        passesCap (reportCap - (FvdepCore.Json.print r.json).size) [r])]

end ScanModelT

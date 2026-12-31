import FvdepIO.Grow

namespace GrowIOT

open FvdepCore

def g (gs : IO.Ref FvdepIO.Grow.State) (e : Grow.Eff) : IO Grow.Response := do
  FvdepIO.Grow.perform gs (← IO.mkRef ({} : FvdepIO.Admit.State)) e

def modeOf (p : String) : IO String := do
  let o ← IO.Process.output { cmd := "stat", args := #["-c", "%a", p] }
  return o.stdout.trimAscii.toString

/-- The built `fvdep-grow` under `timeout 20` (a blocked run = exit 124) with `FVDEP_GROWTH_STATE`
= `root`: its exit, stdout + stderr. -/
def runGrow (root : String) (args : List String) : IO (UInt32 × String × String) := do
  let o ←
    IO.Process.output
        { cmd := "timeout"
          args := #["20", ".lake/build/bin/fvdep-grow"] ++ args.toArray
          env := #[("FVDEP_GROWTH_STATE", some root)] }
  return (o.exitCode, o.stdout, o.stderr)

/-- POSIX seconds by `date +%s` (a clock apart from the shipped one). -/
def dateNow : IO Nat := do
  let o ← IO.Process.output { cmd := "date", args := #["+%s"] }
  return o.stdout.trimAscii.toString.toNat?.getD 0

/-- The fake curl of the I7 case: logs its argv, its exec environment's keys, its process group +
pid per call, answers the window or a count by the URL, prints status 200. -/
def fakeCurl : String :=
  "#!/bin/sh\nd=$(dirname \"$0\")\nn=$(ls \"$d\" | grep -c '^argv[.]')\n" ++
    "printf '%s\\n' \"$@\" > \"$d/argv.$n\"\n" ++
    "tr '\\0' '\\n' < /proc/$$/environ | cut -d= -f1 | sort > \"$d/env.$n\"\n" ++
    "awk '{print $5}' /proc/$$/stat > \"$d/pgrp.$n\"\necho $$ > \"$d/pid.$n\"\n" ++
    "out=''; prev=''\nfor a in \"$@\"; do [ \"$prev\" = --output ] && out=$a; prev=$a; done\n" ++
    "case $a in\n*last-week) printf '%s' " ++
    "'{\"downloads\":1,\"end\":\"2026-07-13\",\"start\":\"2026-07-07\"}' > \"$out\";;\n" ++
    "*/nobody) ;;\n*) printf '%s' " ++
    "'{\"downloads\":5,\"end\":\"2026-07-13\",\"package\":\"single\",\"start\":\"2026-07-07\"}'" ++
    " > \"$out\";;\nesac\nprintf 200\n"

/-- `fvdep-dev grow --now 1800000000` (the shipped plan + interpreter, every clock read answered:
no UTC day's end near) under `timeout 20`, `FVDEP_GROWTH_STATE` = `root`, `PATH` = `path`: its
exit, stdout + stderr. -/
def runDev (root path : String) (args : List String) : IO (UInt32 × String × String) := do
  let o ←
    IO.Process.output
        { cmd := "timeout"
          args :=
            #["20", ".lake/build/bin/fvdep-dev", "grow", "--now", "1800000000"] ++ args.toArray
          env := #[("FVDEP_GROWTH_STATE", some root), ("PATH", some path)] }
  return (o.exitCode, o.stdout, o.stderr)

/-- A fake git printing `blank` LFs, then `fatal: late` + LF on stderr; exit 128. -/
def fakeGitErr (blank : Nat) : String :=
  "#!/bin/sh\nhead -c " ++ toString blank ++ " /dev/zero | tr '\\0' '\\n' >&2\n" ++
    "printf 'fatal: late\\n' >&2\nexit 128\n"

/-- The fake git of the G1 case: logs its argv + its whole environment (sorted), then exits 1
printing nothing (rev-parse's answer for no main). -/
def fakeGit : String :=
  "#!/bin/sh\nd=$(dirname \"$0\")\nn=$(ls \"$d\" | grep -c '^gargv[.]')\n" ++
    "printf '%s\\n' \"$@\" > \"$d/gargv.$n\"\n" ++
    "tr '\\0' '\\n' < /proc/$$/environ | sort > \"$d/genv.$n\"\nexit 1\n"

/-- A test-only `LD_PRELOAD` library: a stat at a name below a directory descriptor (`fstatat`,
`fstatat64`, `__fxstatat`, `__fxstatat64`: the toolchain's headers compile `fstatat` to
`__fxstatat`) on the name `FVDEP_TEST_GONE` answers `ENOENT` (an entry gone since `readdir`), every
other call the real one. -/
def goneC : String :=
  "#define _GNU_SOURCE\n#include <dlfcn.h>\n#include <errno.h>\n#include <stdlib.h>\n" ++
    "#include <string.h>\nstatic int gone(const char *n) {\n" ++
    "  const char *g = getenv(\"FVDEP_TEST_GONE\");\n" ++
    "  return g != NULL && n != NULL && strcmp(g, n) == 0;\n}\n" ++
    "static void *next(const char *sym) {\n  void *p = dlvsym(RTLD_NEXT, sym, \"GLIBC_2.4\");\n" ++
    "  return p != NULL ? p : dlsym(RTLD_NEXT, sym);\n}\n" ++
    "typedef int (*at4)(int, const char *, void *, int);\n" ++
    "typedef int (*at5)(int, int, const char *, void *, int);\n" ++
    "static int four(const char *sym, int d, const char *n, void *s, int f) {\n" ++
    "  if (gone(n)) {\n    errno = ENOENT;\n    return -1;\n  }\n  at4 real;\n" ++
    "  *(void **)&real = next(sym);\n  if (real == NULL) {\n    errno = ENOSYS;\n" ++
    "    return -1;\n  }\n  return real(d, n, s, f);\n}\n" ++
    "static int five(const char *sym, int v, int d, const char *n, void *s, int f) {\n" ++
    "  if (gone(n)) {\n    errno = ENOENT;\n    return -1;\n  }\n  at5 real;\n" ++
    "  *(void **)&real = next(sym);\n  if (real == NULL) {\n    errno = ENOSYS;\n" ++
    "    return -1;\n  }\n  return real(v, d, n, s, f);\n}\n" ++
    "int fstatat(int d, const char *n, void *s, int f) {\n" ++
    "  return four(\"fstatat\", d, n, s, f);\n}\n" ++
    "int fstatat64(int d, const char *n, void *s, int f) {\n" ++
    "  return four(\"fstatat64\", d, n, s, f);\n}\n" ++
    "int __fxstatat(int v, int d, const char *n, void *s, int f) {\n" ++
    "  return five(\"__fxstatat\", v, d, n, s, f);\n}\n" ++
    "int __fxstatat64(int v, int d, const char *n, void *s, int f) {\n" ++
    "  return five(\"__fxstatat64\", v, d, n, s, f);\n}\n"

def ioCases : List (String × IO Bool) :=
  [("grow io: F1 — statvfs of a real directory = stat -f's free blocks × their size (within " ++
        "16 MiB of the readings around it; three tries); an absent path = a fault",
      do
      let d ← IO.FS.createTempDir
      let figure : IO (Option Nat) := do
        match ← FvdepIO.Grow.free d.toString with
        | .free (.ok f) =>
          pure (some f)
        | _ =>
          pure none
      -- the gate's parallel stages share the unit's /tmp: stat -f's figure is judged against the
      -- readings before + after it, up to three tries
      let within : IO Bool := do
        let f1 ← figure
        let st ← IO.Process.output { cmd := "stat", args := #["-f", "-c", "%a %S", d.toString] }
        let f2 ← figure
        let want :=
          match st.stdout.trimAscii.toString.splitOn " " with
          | [a, s] => a.toNat?.getD 0 * s.toNat?.getD 0
          | _ => 0
        match f1, f2 with
        | some a, some b =>
          pure
              (decide (0 < a) && decide (min a b ≤ want + 16777216) &&
                decide (want ≤ max a b + 16777216))
        | _, _ =>
          pure false
      let ok ← (List.range 3).anyM fun _ => within
      let absent ←
        match ← FvdepIO.Grow.free (d / "none").toString with
        | .free (.error _) =>
          pure true
        | _ =>
          pure false
      IO.FS.removeDirAll d
      return ok && absent),
    ("grow io: A2 + F3 — stage = a plain name under stage/ (0700) with its .owner held (a " ++
        "second take = busy); the sweep keeps it; unstage removes it; the sweep removes a dead " ++
        "staging, keeps a dot-led name",
      do
      let d ← IO.FS.createTempDir
      let gs ← IO.mkRef ({} : FvdepIO.Grow.State)
      let r := d.toString
      let u ←
        match ← g gs (.stage r) with
        | .staged (.ok u) =>
          pure u
        | _ =>
          pure ""
      let dir := r ++ "/stage/" ++ u
      let held ←
        match ← FvdepIO.Grow.lock (← IO.mkRef ({} : FvdepIO.Grow.State)) (dir ++ "/.owner") with
        | .lock .busy =>
          pure true
        | _ =>
          pure false
      let m1 ← modeOf (r ++ "/stage")
      let m2 ← modeOf dir
      discard <| g gs (.sweep r)
      let kept ← System.FilePath.isDir dir
      discard <| g gs (.unstage dir)
      let gone := !(← System.FilePath.pathExists dir)
      let pruned := !(← (d / "stage").pathExists)
      IO.FS.createDirAll (d / "stage" / "dead")
      IO.FS.writeFile (d / "stage" / "dead" / ".owner") ""
      IO.FS.createDirAll (d / "stage" / ".tmp")
      IO.FS.writeFile (d / "stage" / ".tmp" / ".owner") ""
      discard <| g gs (.sweep r)
      let dead := !(← System.FilePath.pathExists (d / "stage" / "dead"))
      let dot ← System.FilePath.isDir (d / "stage" / ".tmp")
      IO.FS.removeDirAll d
      return u != "" && !u.startsWith "." && held && m1 == "700" && m2 == "700" && kept && gone &&
          pruned &&
          dead &&
          dot),
    ("grow io: A5 + F3 — admitDir = a plain <n>-… name under admit/ (0700), its .owner held; " ++
        "reclaim removes attempt n's dead directories alone (11-…, a held one kept); unstage " ++
        "removes it, admit/ kept",
      do
      let d ← IO.FS.createTempDir
      let gs ← IO.mkRef ({} : FvdepIO.Grow.State)
      let r := d.toString
      let u ←
        match ← g gs (.admitDir r 1) with
        | .staged (.ok u) =>
          pure u
        | _ =>
          pure ""
      let dir := r ++ "/admit/" ++ u
      let held ←
        match ← FvdepIO.Grow.lock (← IO.mkRef ({} : FvdepIO.Grow.State)) (dir ++ "/.owner") with
        | .lock .busy =>
          pure true
        | _ =>
          pure false
      let m1 ← modeOf (r ++ "/admit")
      let m2 ← modeOf dir
      IO.FS.createDirAll (d / "admit" / "1-dead")
      IO.FS.writeFile (d / "admit" / "1-dead" / ".owner") ""
      IO.FS.createDirAll (d / "admit" / "11-dead")
      IO.FS.writeFile (d / "admit" / "11-dead" / ".owner") ""
      discard <| g gs (.reclaim r 1)
      let dead := !(← System.FilePath.pathExists (d / "admit" / "1-dead"))
      let other ← System.FilePath.isDir (d / "admit" / "11-dead")
      let kept ← System.FilePath.isDir dir
      discard <| g gs (.unstage dir)
      let gone := !(← System.FilePath.pathExists dir)
      let admitKept ← System.FilePath.isDir (d / "admit")
      IO.FS.removeDirAll d
      return u.startsWith "1-" && u.length > 2 && held && m1 == "700" && m2 == "700" && dead &&
          other &&
          kept &&
          gone &&
          admitKept),
    ("grow io: A5 — admitCache d = the admission's cache root: dest names d (destOf + the " ++
        "admission's route), not FVDEP_CACHE; the base read's run directory under d",
      do
      let d ← IO.FS.createTempDir
      let gs ← IO.mkRef ({} : FvdepIO.Grow.State)
      let as ← IO.mkRef ({} : FvdepIO.Admit.State)
      let c := (d / "cache").toString
      discard <| FvdepIO.Grow.perform gs as (.admitCache c)
      let got ← FvdepIO.Admit.destOf (← as.get) d.toString
      let routed ← FvdepIO.Admit.perform as (.dest d.toString)
      discard <| FvdepIO.Admit.perform as (.base (d / "absent").toString "HEAD")
      let run := (← as.get).run.map fun r => r.dir.toString.startsWith (c ++ "/runs/")
      FvdepIO.Admit.cleanup as
      let want := (← IO.FS.realPath d).toString ++ "/cache"
      IO.FS.removeDirAll d
      let ok :=
        match got with
        | .ok dst => dst.cache.head? == some want
        | .error _ => false
      let ok2 :=
        match routed with
        | .dest (.ok dst) => dst.cache.head? == some want
        | _ => false
      return ok && ok2 && run == some true),
    ("grow io: A5 — the admission's tools run under the admission's cache root (a root below a " ++
        "file = its failure, naming the root)",
      do
      let d ← IO.FS.createTempDir
      IO.FS.writeFile (d / "f") ""
      let root := (d / "f" / "cache").toString
      let gs ← IO.mkRef ({} : FvdepIO.Grow.State)
      let as ← IO.mkRef ({} : FvdepIO.Admit.State)
      discard <| FvdepIO.Grow.perform gs as (.admitCache root)
      let why ←
        tryCatch
            (do
              match ← FvdepIO.Admit.perform as .tools with
              | .tools (.error k) =>
                pure k.detail
              | _ =>
                pure "")
            fun e => pure (toString e)
      FvdepIO.Admit.cleanup as
      IO.FS.removeDirAll d
      return (why.splitOn (d / "f").toString).length > 1),
    ("grow io: A2 — publish creates rankings/ (0750) + the file (0644); present = read back, " ++
        "nothing written (the same mtime)",
      do
      let d ← IO.FS.createTempDir
      let rd := (d / "rankings").toString
      let b := "abc\n".toUTF8
      let c1 ←
        match ← FvdepIO.Grow.publish rd "x.json" b with
        | .published .created =>
          pure true
        | _ =>
          pure false
      let md ← modeOf rd
      let mf ← modeOf (rd ++ "/x.json")
      let t1 ← (System.FilePath.mk (rd ++ "/x.json")).metadata
      IO.sleep 20
      let c2 ←
        match ← FvdepIO.Grow.publish rd "x.json" b with
        | .published (.present (.bytes b')) =>
          pure (b'.data == b.data)
        | _ =>
          pure false
      let t2 ← (System.FilePath.mk (rd ++ "/x.json")).metadata
      IO.FS.removeDirAll d
      return c1 && c2 && md == "750" && mf == "644" && t1.modified.sec == t2.modified.sec &&
          t1.modified.nsec == t2.modified.nsec),
    ("grow io: I7 — the built fvdep-grow rank through a fake curl first on PATH: the exact " ++
        "argv per request, the environment LANG + PATH alone, its own process group; the " ++
        "snapshot 0644 under rankings/ (0750), the staging + stage/ removed",
      do
      let d ← IO.FS.createTempDir
      let bin := d / "bin"
      IO.FS.createDirAll bin
      IO.FS.writeFile (bin / "curl") fakeCurl
      IO.setAccessRights (bin / "curl")
          { user := { read := true, write := true, execution := true } }
      IO.FS.writeFile (d / "names") "single\n"
      let root := (d / "g").toString
      let path := bin.toString ++ ":" ++ ((← IO.getEnv "PATH").getD "/usr/bin:/bin")
      let o ←
        IO.Process.output
            { cmd := "timeout"
              args :=
                #["20", ".lake/build/bin/fvdep-grow", "rank", "--candidates",
                  (d / "names").toString]
              env := #[("FVDEP_GROWTH_STATE", some root), ("PATH", some path)] }
      let argv ← IO.FS.readFile (bin / "argv.0")
      let env ← IO.FS.readFile (bin / "env.0")
      let pg ← IO.FS.readFile (bin / "pgrp.0")
      let pid ← IO.FS.readFile (bin / "pid.0")
      let ls := argv.splitOn "\n"
      let out := ls.getD 16 ""
      let wurl := "https://api.npmjs.org/downloads/point/last-week"
      let expect :=
        ["-q", "--silent", "--show-error", "--globoff", "--proto", "=https", "--tlsv1.2",
          "--max-redirs", "0", "--max-filesize", "1048576", "--max-time", "60", "--user-agent",
          "package-growth-client/1", "--output"]
      let snaps ← (System.FilePath.mk (root ++ "/rankings")).readDir
      let mf ←
        match snaps.toList with
        | [e] =>
          modeOf e.path.toString
        | _ =>
          pure ""
      let md ← modeOf (root ++ "/rankings")
      let staged := !(← (System.FilePath.mk (root ++ "/stage")).pathExists)
      IO.FS.removeDirAll d
      return o.exitCode == 0 &&
          o.stdout.startsWith
            "Ranked 1 npm packages by downloads 2026-07-07..2026-07-13 (snapshot " &&
          ls.take 16 == expect &&
          out.startsWith (root ++ "/stage/") &&
          out.endsWith "/answer" &&
          ls.drop 17 == ["--write-out", "%{http_code}", wurl, ""] &&
          env == "LANG\nPATH\n" &&
          pg.trimAscii.toString == pid.trimAscii.toString &&
          mf == "644" &&
          md == "750" &&
          staged),
    ("grow io: I7 — each request's earlier answer removed first: a 200 without a body reads " ++
        "as empty bytes (never the window's answer)",
      do
      let d ← IO.FS.createTempDir
      let bin := d / "bin"
      IO.FS.createDirAll bin
      IO.FS.writeFile (bin / "curl") fakeCurl
      IO.setAccessRights (bin / "curl")
          { user := { read := true, write := true, execution := true } }
      IO.FS.writeFile (d / "names") "nobody\n"
      let root := (d / "g").toString
      let path := bin.toString ++ ":" ++ ((← IO.getEnv "PATH").getD "/usr/bin:/bin")
      let o ←
        IO.Process.output
            { cmd := "timeout"
              args :=
                #["20", ".lake/build/bin/fvdep-grow", "rank", "--candidates",
                  (d / "names").toString]
              env := #[("FVDEP_GROWTH_STATE", some root), ("PATH", some path)] }
      IO.FS.removeDirAll d
      return o.exitCode == 2 && o.stdout.isEmpty &&
          o.stderr ==
            "fetch: https://api.npmjs.org/downloads/point/2026-07-07:2026-07-13/nobody: " ++
              "the answer is outside fvdep's JSON profile\n"),
    ("grow io: S3 — a lock file created empty + held; a second take = busy; released, taken " ++
        "again; a directory at the path = a fault",
      do
      let d ← IO.FS.createTempDir
      let gs ← IO.mkRef ({} : FvdepIO.Grow.State)
      let p := (d / ".fvdep-grow.lock").toString
      let r1 ← g gs (.lock p)
      let r2 ← g gs (.lock p)
      let u1 ← g gs (.unlock p)
      let r3 ← g gs (.lock p)
      let size := (← (System.FilePath.mk p).metadata).byteSize
      FvdepIO.Grow.cleanup gs
      let q := (d / "dir.lock").toString
      IO.FS.createDir q
      let r4 ← g gs (.lock q)
      IO.FS.removeDirAll d
      return size == 0 &&
          match r1, r2, u1, r3, r4 with
          | .lock .held, .lock .busy, .written (.ok ()), .lock .held, .lock (.fault _) => true
          | _, _, _, _, _ => false),
    ("grow io: S1 + F2 + B6 — the root's kinds, created 0750 (again = a fault), state.json " ++
        "replaced 0644, the dev clock's list (the last repeating)",
      do
      let d ← IO.FS.createTempDir
      let gs ← IO.mkRef ({ times := some [5, 7] } : FvdepIO.Grow.State)
      let root := (d / "state").toString
      let k0 ← g gs (.examine root)
      let m1 ← g gs (.mkroot root)
      let m2 ← g gs (.mkroot root)
      let k1 ← g gs (.examine root)
      let rootMode ← modeOf root
      let p ← g gs (.putState root "{}\n".toUTF8)
      let bytes ← IO.FS.readBinFile (System.FilePath.mk root / "state.json")
      let fileMode ← modeOf (root ++ "/state.json")
      let k2 ← g gs (.examine (root ++ "/state.json"))
      IO.FS.createDirAll (d / "elsewhere")
      discard <|
          IO.Process.output
            { cmd := "ln", args := #["-s", (d / "elsewhere").toString, (d / "link").toString] }
      let k3 ← g gs (.examine (d / "link").toString)
      let c1 ← g gs .now
      let c2 ← g gs .now
      let c3 ← g gs .now
      IO.FS.removeDirAll d
      return rootMode == "750" && fileMode == "644" && bytes == "{}\n".toUTF8 &&
          match k0, m1, m2, k1, p, k2, k3, c1, c2, c3 with
          | .examine .absent, .written (.ok ()), .written (.error _), .examine .dir,
            .written (.ok ()), .examine .other, .examine .other, .now 5, .now 7, .now 7 => true
          | _, _, _, _, _, _, _, _, _, _ => false),
    ("grow io: S1 — fvdep-grow queue add over a root that is a link to a directory or a regular " ++
        "file = `io: <root> is not a directory`, exit 2, stdout empty; the target + the file kept",
      do
      let d ← IO.FS.createTempDir
      IO.FS.createDirAll (d / "target")
      discard <|
          IO.Process.output
            { cmd := "ln", args := #["-s", (d / "target").toString, (d / "link").toString] }
      IO.FS.writeFile (d / "file") "x"
      let link := (d / "link").toString
      let file := (d / "file").toString
      let (c1, o1, e1) ← runGrow link ["queue", "add", "npm:a"]
      let (c2, o2, e2) ← runGrow file ["queue", "add", "npm:a"]
      let inTarget ← (d / "target").readDir
      let kept ← IO.FS.readFile (d / "file")
      IO.FS.removeDirAll d
      return c1 == 2 && o1 == "" && e1 == s!"io: {link} is not a directory\n" && c2 == 2 &&
          o2 == "" &&
          e2 == s!"io: {file} is not a directory\n" &&
          inTarget.isEmpty &&
          kept == "x"),
    ("grow io: S3 — a FIFO at the state lock = `io: <lock> could not be locked: the lock file " ++
        "is not a regular file`, exit 2, no state written (the run never blocks on it)",
      do
      let d ← IO.FS.createTempDir
      let root := (d / "state").toString
      IO.FS.createDir root
      let lock := root ++ "/.fvdep-grow.lock"
      discard <| IO.Process.output { cmd := "mkfifo", args := #[lock] }
      let (c, o, e) ← runGrow root ["queue", "add", "npm:a"]
      let wrote ← (System.FilePath.mk root / "state.json").pathExists
      IO.FS.removeDirAll d
      return c == 2 && o == "" &&
          e == s!"io: {lock} could not be locked: the lock file is not a regular file\n" &&
          !wrote),
    ("grow io: B6 — the shipped clock = POSIX seconds: a queue entry's `added` lies between " ++
        "`date +%s` before + after the run",
      do
      let d ← IO.FS.createTempDir
      let root := (d / "state").toString
      let t0 ← dateNow
      let (c, _, _) ← runGrow root ["queue", "add", "npm:a"]
      let t1 ← dateNow
      let bytes ← IO.FS.readBinFile (System.FilePath.mk root / "state.json")
      IO.FS.removeDirAll d
      return c == 0 && 0 < t0 &&
          match Grow.decodeState bytes with
          | .ok st => st.queue.any fun e => t0 ≤ e.added && e.added ≤ t1
          | .error _ => false),
    ("grow io: C5 — a root naming an LF + an ESC = one stderr line, its controls escaped (§1)", do
      let d ← IO.FS.createTempDir
      let file := (d / ("a\nb" ++ String.singleton (Char.ofNat 27))).toString
      IO.FS.writeFile file "x"
      let (c, o, e) ← runGrow file ["queue", "add", "npm:a"]
      IO.FS.removeDirAll d
      return c == 2 && o == "" && e == s!"io: {d.toString}/a\\nb\\u001B is not a directory\n"),
    ("grow io: G1 + G2 — fvdep-dev grow next (the shipped plan + interpreter) through a fake " ++
        "git first on PATH: rev-parse's exact argv (hooks off, the repository named), the whole " ++
        "environment (U5b L3's local list + GIT_NO_REPLACE_OBJECTS=1); exit 1 + nothing printed " ++
        "= no main",
      do
      let d ← IO.FS.createTempDir
      let bin := d / "bin"
      IO.FS.createDirAll bin
      IO.FS.writeFile (bin / "git") fakeGit
      IO.setAccessRights (bin / "git")
          { user := { read := true, write := true, execution := true } }
      let root := (d / "g").toString
      let path := bin.toString ++ ":" ++ ((← IO.getEnv "PATH").getD "/usr/bin:/bin")
      let (q, _, _) ← runDev root path ["queue", "add", "npm:a"]
      let (c, o, e) ← runDev root path ["next"]
      let argv ← IO.FS.readFile (bin / "gargv.0")
      let genv ← IO.FS.readFile (bin / "genv.0")
      let more ← (bin / "gargv.1").pathExists
      IO.FS.removeDirAll d
      return q == 0 && c == 2 && o.isEmpty &&
          e == "the growth repository has no main: push main first\n" &&
          argv.splitOn "\n" ==
            ["-c", "core.hooksPath=/dev/null", "--git-dir=" ++ root ++ "/repo.git", "rev-parse",
              "--verify", "--quiet", "--end-of-options", "refs/heads/main^{commit}", ""] &&
          genv.splitOn "\n" ==
            ["GIT_ASKPASS=", "GIT_CONFIG_GLOBAL=/dev/null", "GIT_CONFIG_NOSYSTEM=1",
              "GIT_NO_REPLACE_OBJECTS=1", "GIT_TERMINAL_PROMPT=0", "HOME=" ++ root ++ "/repo.git",
              "LC_ALL=C", "PATH=" ++ path, "SSH_ASKPASS=", ""] &&
          !more),
    ("grow io: G2 — git's stderr: its first 4 KiB kept, its first nonblank line named; 4,096 " ++
        "LFs first = none (git's exit), 4,095 LFs + fatal: late = the cut line f",
      do
      let d ← IO.FS.createTempDir
      let bin := d / "bin"
      IO.FS.createDirAll bin
      let root := (d / "g").toString
      let path := bin.toString ++ ":" ++ ((← IO.getEnv "PATH").getD "/usr/bin:/bin")
      let (q, _, _) ← runDev root path ["queue", "add", "npm:a"]
      let after (blank : Nat) : IO (UInt32 × String × String) := do
        IO.FS.writeFile (bin / "git") (fakeGitErr blank)
        IO.setAccessRights (bin / "git")
            { user := { read := true, write := true, execution := true } }
        runDev root path ["next"]
      let r0 ← after 0
      let r1 ← after 4095
      let r2 ← after 4096
      IO.FS.removeDirAll d
      let rd (why : String) : String :=
        "io: the growth repository " ++ root ++ "/repo.git could not be read: " ++ why ++ "\n"
      return q == 0 && r0 == (2, "", rd "fatal: late") && r1 == (2, "", rd "f") &&
          r2 == (2, "", rd "git exited with 128")),
    ("grow io: F3 — unstage removes stage/ once it leaves it empty; a second staging keeps it; " ++
        "a stage after the prune creates it again",
      do
      let d ← IO.FS.createTempDir
      let gs ← IO.mkRef ({} : FvdepIO.Grow.State)
      let r := d.toString
      let nameOf (x : Grow.Response) : String :=
        match x with
        | .staged (.ok u) => u
        | _ => ""
      let u1 := nameOf (← g gs (.stage r))
      let u2 := nameOf (← g gs (.stage r))
      discard <| g gs (.unstage (r ++ "/stage/" ++ u1))
      let kept ← (d / "stage").isDir
      discard <| g gs (.unstage (r ++ "/stage/" ++ u2))
      let pruned := !(← (d / "stage").pathExists)
      let u3 := nameOf (← g gs (.stage r))
      let again ← (d / "stage" / u3).isDir
      discard <| g gs (.unstage (r ++ "/stage/" ++ u3))
      let pruned2 := !(← (d / "stage").pathExists)
      IO.FS.removeDirAll d
      return u1 != "" && u2 != "" && u1 != u2 && kept && pruned && u3 != "" && again && pruned2),
    ("grow io: F3 — a try whose dot-led directory meets stage/'s removal (ENOENT) answers none; " ++
        "another fault answers its text",
      do
      let d ← IO.FS.createTempDir
      let gs ← IO.mkRef ({} : FvdepIO.Grow.State)
      let sdir := (d / "stage").toString
      let gone ← FvdepIO.Grow.stageIn gs sdir fun p => throw (IO.Error.noFileOrDirectory p 2 "gone")
      let denied ←
        FvdepIO.Grow.stageIn gs sdir fun p => throw (IO.Error.permissionDenied (some p) 13 "no")
      IO.FS.removeDirAll d
      return gone.isNone &&
          match denied with
          | some (.staged (.error _)) => true
          | _ => false),
    ("grow io: F3 — stage tries again while stage/ vanishes: 16 tries, the first answer kept; " ++
        "none in all 16 = the error naming it",
      do
      let n ← IO.mkRef 0
      let once (k : Nat) : IO (Option Grow.Response) := do
        n.modify (· + 1)
        return if (← n.get) < k then none else some (.staged (.ok "x"))
      let a ← FvdepIO.Grow.retry "/g/stage" (once 16)
      let c1 ← n.get
      n.set 0
      let b ← FvdepIO.Grow.retry "/g/stage" (once 17)
      let c2 ← n.get
      return c1 == 16 && c2 == 16 &&
          (match a with
          | .staged (.ok "x") => true
          | _ => false) &&
          match b with
          | .staged (.error e) => e == "/g/stage was removed under each of 16 tries"
          | _ => false),
    ("grow io: F3 — a listing = each entry's name (bytes), its type without following + its " ++
        "size; a component that is a link or a file = not a directory; absent = absent; " ++
        "past the cap = over",
      do
      let d ← IO.FS.createTempDir
      let root := d.toString
      IO.FS.createDirAll (d / "attempts" / "1" / "inputs" / "d")
      IO.FS.writeFile (d / "attempts" / "1" / "inputs" / "a") "abc"
      let sh (c : String) : IO Unit :=
        discard <| IO.Process.output { cmd := "sh", args := #["-c", c] }
      sh
          ("cd '" ++ root ++ "/attempts/1/inputs' && ln -s a l && mkfifo p && " ++
            ": > \"$(printf '\\377A')\"")
      sh ("cd '" ++ root ++ "/attempts' && ln -s 1 link && : > file")
      let gs ← IO.mkRef ({} : FvdepIO.Grow.State)
      let lst (rel : List String) (cap : Nat) : IO Grow.Listing := do
        match ← g gs (.list root rel cap) with
        | .listed l =>
          pure l
        | _ =>
          pure (.fault "another kind")
      let es ← lst ["attempts", "1", "inputs"] 4096
      let ok :=
        match es with
        | .entries xs =>
            let ys := xs.mergeSort fun x y => decide (x.name ≤ y.name)
            ys.map (fun e => (e.name, e.kind)) ==
              [([97], .regular), ([100], .directory), ([108], .link), ([112], .fifo),
                ([0xff, 0x41], .regular)] &&
            (ys.find? (·.name == [97])).map (·.bytes) == some 3
        | _ => false
      let viaLink ← lst ["attempts", "link", "inputs"] 4096
      let viaFile ← lst ["attempts", "file", "x"] 4096
      let atFile ← lst ["attempts", "file"] 4096
      let gone ← lst ["attempts", "9", "inputs"] 4096
      let past ← lst ["attempts", "1", "inputs"] 4
      let top ← lst [] 4096
      -- a name that is no UTF-8 text: IO.FS.removeDirAll reads names as text + misses it
      discard <| IO.Process.output { cmd := "rm", args := #["-rf", root] }
      let isNotDir (l : Grow.Listing) : Bool :=
        match l with
        | .notDir => true
        | _ => false
      return ok && isNotDir viaLink && isNotDir viaFile && isNotDir atFile &&
          (match gone with
          | .absent => true
          | _ => false) &&
          (match past with
          | .over => true
          | _ => false) &&
          match top with
          | .entries [e] =>
            e.name == [97, 116, 116, 101, 109, 112, 116, 115] && e.kind == .directory
          | _ => false),
    ("grow io: C4 — fvdep-grow status: an absent root = its line, exit 0, nothing created; an " ++
        "empty root = the report, the tree unchanged (no lock file, no stage/)",
      do
      let d ← IO.FS.createTempDir
      let absent := (d / "none").toString
      let (c1, o1, e1) ← runGrow absent ["status"]
      let made ← (d / "none").pathExists
      let (c2, o2, e2) ← runGrow d.toString ["status"]
      let entries ← d.readDir
      IO.FS.removeDirAll d
      return c1 == 0 && o1 == "no growth state at " ++ absent ++ "\n" && e1 == "" && !made &&
          c2 == 0 &&
          o2.startsWith "budget 0/480 minutes today\nno growth repository at " &&
          e2 == "" &&
          entries.size == 0),
    ("grow io: F3 — an entry gone between readdir + its fstatat is left out + the listing goes " ++
        "on (fvdep-grow status under an LD_PRELOAD fstatat answering ENOENT for one name)",
      do
      let d ← IO.FS.createTempDir
      let root := (d / "g").toString
      IO.FS.createDirAll (d / "g" / "attempts" / "7")
      IO.FS.createDirAll (d / "g" / "attempts" / "8")
      IO.FS.writeFile (d / "gone.c") goneC
      let so := (d / "gone.so").toString
      let cc ←
        IO.Process.output
            { cmd := "gcc"
              args := #["-shared", "-fPIC", "-o", so, (d / "gone.c").toString] }
      let status (gone : Option String) : IO (UInt32 × String × String) := do
        let o ←
          IO.Process.output
              { cmd := "timeout"
                args := #["20", ".lake/build/bin/fvdep-grow", "status"]
                env :=
                  #[("FVDEP_GROWTH_STATE", some root), ("LD_PRELOAD", some so),
                    ("FVDEP_TEST_GONE", gone)] }
        return (o.exitCode, o.stdout, o.stderr)
      let (c0, o0, e0) ← status none
      let (c1, o1, e1) ← status (some "7")
      discard <| IO.Process.output { cmd := "rm", args := #["-rf", d.toString] }
      let has (o s : String) : Bool := (o.splitOn s).length > 1
      let o7 := "orphan " ++ root ++ "/attempts/7\n"
      let o8 := "orphan " ++ root ++ "/attempts/8\n"
      return cc.exitCode == 0 && c0 == 0 && e0 == "" && has o0 o7 && has o0 o8 && c1 == 0 &&
          e1 == "" &&
          !has o1 o7 &&
          has o1 o8)]

/-- `sh -c cmd` (a fixture step): its exit code. -/
def shell (cmd : String) : IO UInt32 := do
  let o ← IO.Process.output { cmd := "sh", args := #["-c", cmd] }
  return o.exitCode

/-- Whether something lies at `p`, a final link included (never followed). -/
def present (p : String) : IO Bool := do
  return (← shell s!"test -e '{p}' || test -L '{p}'") == 0

def okW : Grow.Response → Bool
  | .written (.ok ()) => true
  | _ => false

def errW : Grow.Response → Bool
  | .written (.error _) => true
  | _ => false

/-- A3's file effects (U13-P4b): `remove`, `mkdirs` + `put` on real directories. -/
def startIoCases : List (String × IO Bool) :=
  [("grow io: A3 — remove: an absent path = nothing; a regular file unlinked; a directory " ++
        "removed whole, a link inside removed itself (its target kept)",
      do
      let d ← IO.FS.createTempDir
      let t ← IO.FS.createTempDir
      let r := d.toString
      let _ ←
        shell
            (s!"mkdir -p '{r}/attempts/1/inputs' && echo x > '{r}/attempts/1/inputs/old' && " ++
              s!"echo k > '{t}/keep' && ln -s '{t}' '{r}/attempts/1/lnk' && echo f > '{r}/file'")
      let a ← FvdepIO.Grow.remove r ["attempts", "9"]
      let b ← FvdepIO.Grow.remove r ["attempts", "1"]
      let c ← FvdepIO.Grow.remove r ["file"]
      let gone1 ← present s!"{r}/attempts/1"
      let kept ← present s!"{r}/attempts"
      let goneF ← present s!"{r}/file"
      let target ← present s!"{t}/keep"
      IO.FS.removeDirAll d
      IO.FS.removeDirAll t
      return okW a && okW b && okW c && !gone1 && kept && !goneF && target),
    ("grow io: A3 — remove never follows a link: a link on the way, a link or a FIFO at the " ++
        "end = a fault, nothing removed",
      do
      let d ← IO.FS.createTempDir
      let t ← IO.FS.createTempDir
      let r := d.toString
      let _ ←
        shell
            (s!"mkdir -p '{t}/1' && echo k > '{t}/1/keep' && ln -s '{t}' '{r}/attempts' && " ++
              s!"ln -s '{t}' '{r}/end' && mkfifo '{r}/fifo'")
      let a ← FvdepIO.Grow.remove r ["attempts", "1"]
      let b ← FvdepIO.Grow.remove r ["end"]
      let c ← FvdepIO.Grow.remove r ["fifo"]
      let keep ← present s!"{t}/1/keep"
      let link ← present s!"{r}/end"
      let fifo ← present s!"{r}/fifo"
      IO.FS.removeDirAll d
      IO.FS.removeDirAll t
      return errW a && errW b && errW c && keep && link && fifo),
    ("grow io: A3 — mkdir: each absent component created mode 0700 (the umask's 0755 " ++
        "tightened), a present one kept; a link or a file on the way = a fault, nothing made",
      do
      let d ← IO.FS.createTempDir
      let t ← IO.FS.createTempDir
      let r := d.toString
      let _ ← shell s!"mkdir -m 755 '{r}/p' && ln -s '{t}' '{r}/l' && echo f > '{r}/f'"
      let a ← FvdepIO.Grow.mkdirs r ["a", "b", "c"]
      let b ← FvdepIO.Grow.mkdirs r ["p", "q"]
      let c ← FvdepIO.Grow.mkdirs r ["l", "x"]
      let e ← FvdepIO.Grow.mkdirs r ["f", "x"]
      let modes ← ["a", "a/b", "a/b/c", "p", "p/q"].mapM fun s => modeOf s!"{r}/{s}"
      let through ← present s!"{t}/x"
      IO.FS.removeDirAll d
      IO.FS.removeDirAll t
      return okW a && okW b && errW c && errW e && !through &&
          modes == ["700", "700", "700", "755", "700"]),
    ("grow io: A3 — put: the bytes at <root>/<rel>/<name>, mode 0600 (the umask's 0644 " ++
        "tightened); a second put replaces them whole, no temporary file left",
      do
      let d ← IO.FS.createTempDir
      let r := d.toString
      let a ← FvdepIO.Grow.mkdirs r ["i"]
      let b ← FvdepIO.Grow.put r ["i"] "n" "first".toUTF8
      let m1 ← modeOf s!"{r}/i/n"
      let c ← FvdepIO.Grow.put r ["i"] "n" "2nd".toUTF8
      let m2 ← modeOf s!"{r}/i/n"
      let got ← IO.FS.readBinFile s!"{r}/i/n"
      let names ← (System.FilePath.mk s!"{r}/i").readDir
      IO.FS.removeDirAll d
      return okW a && okW b && okW c && m1 == "600" && m2 == "600" &&
          got.data == "2nd".toUTF8.data &&
          names.size == 1)]

end GrowIOT

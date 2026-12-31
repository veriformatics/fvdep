import FvdepIO.Tools
import Tests.Basic

/-! ## U5 K6 + T1: the manifest + fingerprint records (canonical intake), K2's ownership rule,
the cache shim (`c/fvdep_cache.c`) -/

namespace Cache

open FvdepCore.Build

/-- JSON's hard cases: escapes, control characters, non-ASCII, the metadata names. -/
def strs : Array String :=
  #["", "a", "Fvdep.A.B", "\"", "\\", "\n\t", "é∀", "\x01", "/", "x y", "manifest.json", "used",
    "𝔽"]

def nats : Array Nat := #[0, 1, 7, 4096, 9007199254740991]

/-- One draw from `xs` (nonempty) + the next state. -/
def pick {α : Type} [Inhabited α] (xs : Array α) (s : UInt64) : α × UInt64 :=
  let (r, s) := splitmix s
  (xs[(r % xs.size.toUInt64).toNat]!, s)

/-- A manifest from state `s`: every string + number drawn from the pools (within J's bounds). -/
def genManifest (s : UInt64) : Manifest × UInt64 :=
  Id.run do
    let mut s := s
    let mut draw : Array String := #[]
    for _ in [0:12] do
      let (x, s') := pick strs s
      draw := draw.push x
      s := s'
    let (n1, s1) := pick nats s
    let (n2, s2) := pick nats s1
    let (k, s3) := splitmix s2
    let imports :=
      (List.range (k % 4).toNat).map fun i =>
        { module := draw[i]!
          isPublic := i % 2 == 0
          isMeta := i % 3 == 0
          all := i == 1
          key := draw[i + 1]! : Import }
    let arts :=
      (List.range ((k >>> 8) % 4).toNat).map fun i =>
        { path := draw[i + 4]!, size := if i == 0 then n2 else i, sha256 := draw[i + 5]! : FileRec }
    let recipe : Recipe :=
      { id := draw[0]!
        release := draw[1]!
        fingerprint := draw[2]!
        argv := [draw[3]!, draw[4]!]
        leanPath := [draw[5]!]
        env := [(draw[6]!, draw[7]!)]
        options := [draw[8]!]
        threads := n1 }
    let input : KeyInput :=
      { recipe
        module := draw[9]!
        path := draw[10]!
        source := draw[11]!
        imports }
    return ({ schema := n1 % 3, input, artifacts := arts }, s3)

def sample : Manifest := (genManifest 7).1

def cases : List (String × (Unit → Bool)) :=
  [("cache: 500 generated manifests read back from their canonical text (manifestOf ∘ " ++
        "manifestText)",
      fun _ =>
      (List.range 500).foldl
          (fun (acc : Bool × UInt64) _ =>
            let (m, s) := genManifest acc.2
            (acc.1 && manifestOf (manifestText m) == some m, s))
          (true, 0x5EEDCAC4E0000001) |>.1),
    ("cache: a manifest spelled another way, with a member added or dropped, is no manifest",
      fun _ =>
      let t := FvdepCore.Index.Command.textOfBytes (manifestText sample)
      let spaced := (t.replace "\":" "\": ").toUTF8
      let ms :=
        match manifestValue sample with
        | .obj ms => ms
        | _ => []
      let added := FvdepCore.Json.print (.obj (ms ++ [("zzz", .str "x")]))
      let dropped := FvdepCore.Json.print (.obj (ms.filter (·.1 != "schema")))
      (manifestOf spaced).isNone && (manifestOf added).isNone && (manifestOf dropped).isNone &&
        (manifestOf (manifestText sample)).isSome),
    ("cache: the fingerprint record reads back; another spelling or schema does not", fun _ =>
      let f : Fingerprint :=
        { release := "4.35.0+eb6c"
          value := "ab"
          stamp := { files := 15284, bytes := 2859424511, sec := 1791823296, nsec := 7 } }
      let t := FvdepCore.Index.Command.textOfBytes (fingerprintRecord f)
      fingerprintOf (fingerprintRecord f) == some f &&
        (fingerprintOf (t.replace "\"schema\":1" "\"schema\":2").toUTF8).isNone &&
        (fingerprintOf (t ++ "\n").toUTF8).isNone),
    ("cache: the fingerprint's list is order-free (sorted by path)", fun _ =>
      let a : FileRec := { path := "lib/lean/Init.olean", size := 3, sha256 := "a" }
      let b : FileRec := { path := "bin/lean", size := 9, sha256 := "b" }
      fingerprintText [a, b] == fingerprintText [b, a]),
    ("cache: Init, Std, Lean + Lake modules are the toolchain's, every other the library's",
      fun _ =>
      ["Init", "Init.Data.List", "Std.Data", "Lean", "Lake.Build"].all toolchainModule &&
        !["Fvdep.Base64", "Initial", "LeanX.Y", "Fvdep.Init"].any toolchainModule)]

/-- K3 fixtures: the cache key of a module `mod` (the recipe of `e`) + a fill writing its entry into
the shared root — valid, or (`bad n` for the n-th call) an artifact whose digest disagrees with its
manifest: a fill whose entry does not validate; `fills` counts the calls. -/
def entryFill (e : FvdepIO.Cache.Env) (mod : String) (bad : Nat → Bool) (fills : IO.Ref Nat) :
    String × IO (Except FvdepIO.Cache.Failure Unit) :=
  let input : KeyInput :=
    { recipe := e.recipe
      module := mod
      path := mod.replace "." "/" ++ ".lean"
      source := FvdepIO.Hash.sha256Hex "x".toUTF8
      imports := [] }
  let key := keyOf FvdepIO.Hash.sha256Hex input
  (key, do
    let n ← fills.modifyGet fun n => (n, n + 1)
    let entry := e.entries / key
    IO.FS.createDirAll entry
    IO.FS.writeFile (entry / "M.olean") (if bad n then "bad" else "olean")
    IO.FS.writeFile (entry / "used") ""
    IO.FS.writeBinFile (entry / "manifest.json")
        (manifestText
          { schema := 1
            input
            artifacts :=
              [{ path := "M.olean", size := 5, sha256 := FvdepIO.Hash.sha256Hex "olean".toUTF8 }] })
    return .ok ())

def ioCases : List (String × IO Bool) :=
  [("cache: link + touch refuse an interior NUL (EINVAL)", do
      return (← FvdepIO.Cache.link "a\x00b" "c") matches .error 22 &&
          (← FvdepIO.Cache.link "a" "c\x00d") matches .error 22 &&
          (← FvdepIO.Cache.touch "a\x00b") matches .error 22),
    ("cache: touch stamps a file now; link gives its bytes a second name", do
      let dir ← IO.FS.createTempDir
      try
        let f := dir / "used"
        IO.FS.writeFile f "x"
        let old := (← f.metadata).modified
        IO.sleep 20
        let touched ← FvdepIO.Cache.touch f.toString
        let now := (← f.metadata).modified
        let linked ← FvdepIO.Cache.link f.toString (dir / "second").toString
        let again ← FvdepIO.Cache.link f.toString (dir / "second").toString
        return touched matches .ok () &&
            (old.sec < now.sec || (old.sec == now.sec && old.nsec < now.nsec)) &&
            linked matches .ok () &&
            again matches .error 17 &&
            (← IO.FS.readFile (dir / "second")) == "x"
      finally
        IO.FS.removeDirAll dir),
    ("cache: T1's record is believed while the toolchain's stamp holds, recomputed once it " ++
        "moves; " ++
        "a link in the toolchain refused",
      do
      let dir ← IO.FS.createTempDir
      try
        let sys := dir / "sys"
        let cache := dir / "cache"
        IO.FS.createDirAll (sys / "bin")
        IO.FS.createDirAll (sys / "lib" / "lean" / "Init")
        let files :=
          [("bin/lean", "lean"), ("bin/leanexport", "leanexport"),
            ("lib/lean/Init/Core.olean", "olean")]
        for (p, t) in files do
          IO.FS.writeFile (sys / p) t
        let want :=
          FvdepIO.Hash.sha256Hex
            (fingerprintText
              (files.map fun (p, t) =>
                { path := p, size := t.utf8ByteSize, sha256 := FvdepIO.Hash.sha256Hex t.toUTF8 }))
        let first ← FvdepIO.Toolchain.fingerprint cache sys
        let record := cache / "toolchains" / "v1" / (FvdepIO.Toolchain.release ++ ".json")
        let some f := fingerprintOf (← IO.FS.readBinFile record)
          | return false
        IO.FS.writeBinFile record (fingerprintRecord { f with value := "planted" })
        let believed ← FvdepIO.Toolchain.fingerprint cache sys
        IO.FS.writeFile (sys / "lib" / "lean" / "Init" / "Core.olean") "olean, rebuilt"
        let moved ← FvdepIO.Toolchain.fingerprint cache sys
        discard <|
            IO.Process.output
              { cmd := "ln",
                args :=
                  #["-s", "Core.olean", (sys / "lib" / "lean" / "Init" / "L.olean").toString] }
        let linked ← FvdepIO.Toolchain.fingerprint cache sys
        let ok (r : Except String String) (v : String) : Bool :=
          match r with
          | .ok w => w == v
          | .error _ => false
        return ok first want && ok believed "planted" &&
            (match moved with
            | .ok v => v != want && v != "planted"
            | .error _ => false) &&
            linked matches .error _
      finally
        IO.FS.removeDirAll dir),
    ("cache: K3 a command that missed an entry takes it under LOCK_SH once another command's " ++
        "fill made it valid, that command's pin still live (one fill, no wait for the unpin)",
      do
      let dir ← IO.FS.createTempDir
      try
        let root := dir / "cache"
        let limits : CacheLimits := { lockWait := 60 }
        let reader ← FvdepIO.Tools.env root (dir / "r0") limits
        let winner ← FvdepIO.Tools.env root (dir / "r1") limits
        let late ← FvdepIO.Tools.env root (dir / "r2") limits
        let input : KeyInput :=
          { recipe := winner.recipe
            module := "Wait.M"
            path := "Wait/M.lean"
            source := FvdepIO.Hash.sha256Hex "x".toUTF8
            imports := [] }
        let key := keyOf FvdepIO.Hash.sha256Hex input
        let fills ← IO.mkRef 0
        let fill (e : FvdepIO.Cache.Env) : IO (Except FvdepIO.Cache.Failure Unit) := do
          fills.modify (· + 1)
          let entry := e.entries / key
          IO.FS.createDirAll entry
          IO.FS.writeFile (entry / "M.olean") "olean"
          IO.FS.writeFile (entry / "used") ""
          IO.FS.writeBinFile (entry / "manifest.json")
              (manifestText
                { schema := 1
                  input
                  artifacts :=
                    [{ path := "M.olean", size := 5,
                       sha256 := FvdepIO.Hash.sha256Hex "olean".toUTF8 }] })
          return .ok ()
        -- Another command mid-check holds LOCK_SH ⇒ the late command misses, finds LOCK_EX taken +
        -- starts its wait before any fill (the state a near-simultaneous miss leaves it in).
        let h0 ← FvdepIO.Cache.handle reader key
        h0.lock (exclusive := false)
        let waiting ← IO.asTask (prio := .dedicated) (FvdepIO.Cache.resolve late key (fill late))
        let mut n := 0
        repeat
          if !(← late.handles.get).isEmpty || n ≥ 200 then
            break
          IO.sleep 10
          n := n + 1
        IO.sleep 300
        h0.unlock
        -- The winner misses, fills + keeps its pin (no `unpinAll` before the late command ends).
        let first ← FvdepIO.Cache.resolve winner key (fill winner)
        let second ← IO.ofExcept (← IO.wait waiting)
        FvdepIO.Cache.unpinAll winner
        FvdepIO.Cache.unpinAll late
        FvdepIO.Cache.unpinAll reader
        -- The late command's poll can land between `h0.unlock` + the winner's LOCK_EX: then it
        -- fills + the winner reuses. Either way: one fill, the other a reuse, within `lockWait`.
        let shared :=
          match first, second with
          | .ok (.built, _), .ok (.reused, _) => true
          | .ok (.reused, _), .ok (.built, _) => true
          | _, _ => false
        return shared && (← fills.get) == 1
      finally
        IO.FS.removeDirAll dir),
    ("cache: K3 a miss takes a valid entry another command pins at its first poll (LOCK_SH " ++
        "beside the pin, no wait for LOCK_EX)",
      do
      let dir ← IO.FS.createTempDir
      try
        let root := dir / "cache"
        let owner ← FvdepIO.Tools.env root (dir / "r1") { lockWait := 60 }
        let late ← FvdepIO.Tools.env root (dir / "r2") { lockWait := 60 }
        let fills ← IO.mkRef 0
        let (key, fill) := entryFill owner "Pin.M" (fun _ => false) fills
        let first ← FvdepIO.Cache.resolve owner key fill
        let h ← FvdepIO.Cache.handle late key
        let t0 ← IO.monoMsNow
        -- A wait for LOCK_EX ends at the deadline alone: the owner keeps its pin.
        let r ← FvdepIO.Cache.await late key h (t0 + 60000)
        let dt := (← IO.monoMsNow) - t0
        FvdepIO.Cache.unpinAll owner
        FvdepIO.Cache.unpinAll late
        let built :=
          match first with
          | .ok (.built, _) => true
          | _ => false
        return built && (r.bind id).isSome && dt < 30000 && (← fills.get) == 1
      finally
        IO.FS.removeDirAll dir),
    ("cache: K3 an entry that does not validate under the LOCK_SH taken after its fill (a lost " ++
        "handoff) resolves once more: the second fill pins a valid entry",
      do
      let dir ← IO.FS.createTempDir
      try
        let e ← FvdepIO.Tools.env (dir / "cache") (dir / "r1") { lockWait := 2 }
        let fills ← IO.mkRef 0
        let (key, fill) := entryFill e "Lost.Once" (· == 0) fills
        let r ← FvdepIO.Cache.resolve e key fill
        FvdepIO.Cache.unpinAll e
        let built :=
          match r with
          | .ok (.built, _) => true
          | _ => false
        return built && (← fills.get) == 2
      finally
        IO.FS.removeDirAll dir),
    ("cache: K3 two lost handoffs = io naming the entry, its pin released (another command " ++
        "takes LOCK_EX at once)",
      do
      let dir ← IO.FS.createTempDir
      try
        let root := dir / "cache"
        let e ← FvdepIO.Tools.env root (dir / "r1") { lockWait := 2 }
        let other ← FvdepIO.Tools.env root (dir / "r2") { lockWait := 2 }
        let fills ← IO.mkRef 0
        let (key, fill) := entryFill e "Lost.Twice" (fun _ => true) fills
        let r ← FvdepIO.Cache.resolve e key fill
        let h ← FvdepIO.Cache.handle other key
        let free ← h.tryLock (exclusive := true)
        FvdepIO.Cache.unpinAll other
        FvdepIO.Cache.unpinAll e
        let named :=
          match r with
          | .error f => f.detail == s!"entry {key} did not validate after its fill, twice"
          | _ => false
        return named && free && (← fills.get) == 2
      finally
        IO.FS.removeDirAll dir),
    ("cache: K3 the reader's LOCK_SH waits within lockWait (a stopped LOCK_EX holder = io, " ++
        "never a stall)",
      do
      let dir ← IO.FS.createTempDir
      try
        let root := dir / "cache"
        let holder ← FvdepIO.Tools.env root (dir / "r1") { lockWait := 1 }
        let late ← FvdepIO.Tools.env root (dir / "r2") { lockWait := 1 }
        let fills ← IO.mkRef 0
        let (key, fill) := entryFill late "Hung.M" (fun _ => false) fills
        let h0 ← FvdepIO.Cache.handle holder key
        h0.lock (exclusive := true)
        let t ← IO.asTask (prio := .dedicated) (FvdepIO.Cache.resolve late key fill)
        -- A stall never ends: a loaded host only takes longer.
        let finished ← within 600 (IO.hasFinished t)
        h0.unlock
        let r ← IO.wait t
        FvdepIO.Cache.unpinAll late
        FvdepIO.Cache.unpinAll holder
        let held :=
          match r with
          | .ok (.error f) => f.detail == s!"the lock of entry {key} stayed held past 1 s"
          | _ => false
        return finished && held && (← fills.get) == 0
      finally
        IO.FS.removeDirAll dir)]

end Cache

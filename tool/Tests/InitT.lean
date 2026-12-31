import FvdepCore.Workflow.Init
import Tests.StatusT

namespace InitT

open FvdepCore

/-- `fvdep init` over scripted answers: the working directory `/p`, the guard's answer, Q2's
observation of `fvdep.toml`, the head snapshot, the replace's result. -/
def initRun (a : FvdepCore.Workflow.Init.Args) (guard : FvdepCore.Workflow.GuardObs := .held)
    (toml : Project.FileObs := .absent)
    (snap : Except FvdepCore.Library.Refusal Oracle.Snap := .ok (CheckT.snapOf .empty))
    (rep : Except String Unit := .ok ())
    (cache : Except String FvdepCore.Admit.Dest := .ok ⟨"/p", ["/c"]⟩) :
    List String × Option UInt32 :=
  StatusT.trace
    (fun
      | .project _ => .project (.ancestors [("/p", .absent), ("/", .absent)])
      | .workflow (.guard _) => .workflow (.guard guard)
      | .workflow (.dest _) => .workflow (.dest cache)
      | .file _ _ _ => .file toml
      | .snapshot _ _ => .snapshot snap
      | .replace _ _ => .replace rep
      | _ => .done)
    20 (FvdepCore.Workflow.Init.plan {} a)

def exists' : List String × Option UInt32 :=
  (["guard:/p", "read:fvdep.toml", "err:fvdep.toml already exists in /p.\n"], some 2)

def cases : List (String × (Unit → Bool)) :=
  [("init: a fresh head + an absent fvdep.toml = one replace, then the created line (U8 I1)",
      fun _ =>
      initRun {} ==
          (["guard:/p", "read:fvdep.toml", "replace", "out:Created fvdep.toml (proof required)\n"],
            some 0) &&
        initRun { development := true } ==
          (["guard:/p", "read:fvdep.toml", "replace",
              "out:Created fvdep.toml (development: test evidence accepted, never delivered)\n"],
            some 0)),
    ("init: the bytes = U3 T's canonical text of (the head, the policy, no module) (U8 I1)",
      fun _ =>
      match Ids.Commit.parse CheckT.pin with
      | none => false
      | some c =>
        FvdepCore.Manifest.printText ⟨c, .development, []⟩ ==
          "schema = 1\n\n[library]\ncommit = \"" ++ CheckT.pin ++
            "\"\n\n[policy]\nproof = \"development\"\n"),
    ("init: any entry at fvdep.toml = I1's refusal under the guard, no fetch, no replace (U8 I1)",
      fun _ =>
      initRun {} (toml := .bytes .empty) == exists' && initRun {} (toml := .tooLarge) == exists' &&
        initRun {} (toml := .nonregular .link) == exists' &&
        initRun {} (toml := .nonregular .fifo) == exists' &&
        initRun {} (toml := .fault "EIO") ==
          (["guard:/p", "read:fvdep.toml", "err:infra io: /p/fvdep.toml could not be read: EIO\n"],
            some 2)),
    ("init: a cache at or below fvdep.toml's or fvdep.lock's path = io before the fetch, no " ++
        "replace; a cache elsewhere in the directory = the created run (U8 I1, W1)",
      fun _ =>
      let at' (c f : String) : List String × Option UInt32 :=
        (["guard:/p", "read:fvdep.toml",
            "err:infra io: the cache directory " ++ c ++ " lies at the path of /p/" ++ f ++ "\n"],
          some 2)
      initRun {} (cache := .ok ⟨"/p", ["/p/fvdep.toml"]⟩) == at' "/p/fvdep.toml" "fvdep.toml" &&
        initRun {} (cache := .ok ⟨"/p", ["/c", "/p/fvdep.toml/library/v1"]⟩) ==
          at' "/p/fvdep.toml/library/v1" "fvdep.toml" &&
        initRun {} (cache := .ok ⟨"/p", ["/p/fvdep.lock"]⟩) == at' "/p/fvdep.lock" "fvdep.lock" &&
        initRun {} (cache := .ok ⟨"/p", ["/c", "/p/fvdep.lock/library"]⟩) ==
          at' "/p/fvdep.lock/library" "fvdep.lock" &&
        initRun {} (cache := .ok ⟨"/p", ["/p/cache", "/p/fvdep.tomlx", "/p/fvdep.lockx"]⟩) ==
          (["guard:/p", "read:fvdep.toml", "replace", "out:Created fvdep.toml (proof required)\n"],
            some 0) &&
        initRun {} (cache := .error "no cache") ==
          (["guard:/p", "read:fvdep.toml", "err:infra io: no cache\n"], some 2)),
    ("init: K1's refusal before any project file is read (U8 I1, K1)", fun _ =>
      initRun {} (guard := .busy) ==
        (["guard:/p", "err:" ++ FvdepCore.Workflow.Lock.busyLine ++ "\n"], some 2)),
    ("init: the head must be fresh — L6's fallback, a head never fetched, a failed fetch, " ++
        "another toolchain = their lines, exit 2, no replace (U8 I1)",
      fun _ =>
      let n := "Fetch failed: x. Last successful fetch: 2026-12-01T00:00:00Z."
      initRun {} (snap := .ok { CheckT.snapOf .empty with notice := some n }) ==
          (["guard:/p", "read:fvdep.toml", "err:" ++ n ++ "\n"], some 2) &&
        initRun {} (snap := .error (.never "x")) ==
          (["guard:/p", "read:fvdep.toml", "err:Fetch failed: x. Last successful fetch: never.\n"],
            some 2) &&
        initRun {} (snap := .error (.failed "x")) ==
          (["guard:/p", "read:fvdep.toml", "err:Fetch failed: x.\n"], some 2) &&
        (initRun {} (snap := .ok { CheckT.snapOf .empty with toolchain := "lean4:v0".toUTF8 })).2 ==
          some 2),
    ("init: a failed replace = §2's commit line, exit 2 (U8 I1, W1)", fun _ =>
      initRun {} (rep := .error "boom") ==
        (["guard:/p", "read:fvdep.toml", "replace",
            "err:Could not finish writing fvdep.toml: boom. " ++
              "Run \"fvdep status\" to see the state.\n"],
          some 2))]

end InitT

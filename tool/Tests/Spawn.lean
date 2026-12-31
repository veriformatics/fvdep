import FvdepIO.Spawn

/-! ## U5 R2 + R8: the spawn shim's own refusals (`c/fvdep_spawn.c`; signal 0 sends nothing) -/

namespace Spawn

def ioCases : List (String × IO Bool) :=
  [("spawn: kill refuses pid 0 (the caller's group) + -1 (every process it may signal): EINVAL", do
      let own ← IO.Process.getPID
      return (← FvdepIO.Spawn.kill 0 0) matches .error 22 &&
          (← FvdepIO.Spawn.kill 0xFFFFFFFF 0) matches .error 22 &&
          (← FvdepIO.Spawn.kill own 0) matches .ok ()),
    ("spawn: a string with an interior NUL is refused (EINVAL) before any spawn", do
      return (← FvdepIO.Spawn.bwrap "/nonexistent" #["bwrap", "a\x00b"]) matches .error 22 &&
          (← FvdepIO.Spawn.bwrap "/nonexistent\x00x" #["bwrap"]) matches .error 22 &&
          (← FvdepIO.Spawn.spawn #["/nonexistent\x00x"] "" "") matches .error 22 &&
          (← FvdepIO.Spawn.spawn #["true"] "" "out\x00x") matches .error 22 &&
          (← FvdepIO.Spawn.spawn #["true"] "in\x00x" "") matches .error 22 &&
          (← FvdepIO.Spawn.spawn #["/nonexistent"] "" "") matches .error 2)]

end Spawn

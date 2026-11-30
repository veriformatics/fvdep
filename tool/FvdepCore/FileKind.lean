/-! A file's type as `fstat` reports it + `openat`'s answer (U5 S1's snapshot, U8 Q2's project-file
reader): a leaf module, so the plan's types (`FvdepCore.Project.FileObs`) can name it. -/

namespace FvdepCore.Phase

/-- A path component's file type as `fstat` reports it. -/
inductive Kind where
  | directory
  | regular
  | fifo
  | socket
  | charDevice
  | blockDevice
  | link
  | other (mode : Nat)
  deriving DecidableEq, Repr

/-- Linux's `st_mode & S_IFMT` values (`<sys/stat.h>`). -/
def Kind.ofMode : Nat → Kind
  | 0o040000 => .directory
  | 0o100000 => .regular
  | 0o010000 => .fifo
  | 0o140000 => .socket
  | 0o020000 => .charDevice
  | 0o060000 => .blockDevice
  | 0o120000 => .link
  | m => .other m

/-- What `openat` + `fstat` answered for one path component (S1). -/
inductive Opened where
  | error (errno : Nat)
  | file (kind : Kind) (size : Nat)
  deriving DecidableEq, Repr

end FvdepCore.Phase

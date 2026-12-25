import FvdepCore.Judge.Graph
import FvdepCore.Judge.Kernel

/-! U7 V (contract `docs/contracts/U7-judge.md` V1–V3): the verification profile `verification` —
compiled-in data the judge runs under (kernels + their pins, the allowlist, the step limits, W,
G5's reviewed opaque names) + its persisted form (V2) + K4's pin check. Pure. Its deadlines + W =
Q1's rule over Q1 + Q2's measured union; V3's freeze records the whole value; the pins + the
fingerprint = the release's own bytes (contract K4). -/

namespace FvdepCore.Judge

open FvdepCore.Evidence FvdepCore.Json FvdepCore.Sandbox

/-- V1: one kernel's pin + invocation (its argv = K1's for `threads`). -/
structure VKernel where
  sha256 : String
  deadline : Nat
  threads : Nat
  deriving DecidableEq, Repr

/-- V1: the shared package the kernel phase runs through: its release tag, that tag's commit + the
package's own digest of its runtime sources. -/
structure VPackage where
  tag : String
  commit : String
  sources : String
  deriving DecidableEq, Repr

/-- V1: the verification profile; its kernels = U2's `kernels`, one entry each by construction. -/
structure VProfile where
  id : String
  toolchain : String
  githash : String
  fingerprint : String
  exportFormat : String
  allowlist : List String
  implementationFreeze : String
  lean : VKernel
  conLeche : VKernel
  nanoda : VKernel
  step : Limits
  opaques : List Lean.Name
  work : Nat
  sufficient : Nat
  recheck : VPackage
  canaries : String
  deriving DecidableEq, Repr

def VProfile.kernel (p : VProfile) : Kernel → VKernel
  | .lean => p.lean
  | .conLeche => p.conLeche
  | .nanoda => p.nanoda

/-- K1: a kernel step's limits = the profile's step limits under that kernel's own deadline. -/
def VProfile.limits (p : VProfile) (k : Kernel) : Limits :=
  { p.step with deadline := (p.kernel k).deadline }

/-- V1's id (V3: the freeze record names it; a change of the frozen content = a new id). -/
def verificationId : String := "fvdep/verification/5"

/-- V1: the deadlines + W = Q1's rule over Q1 + Q2's union (contract Q: the launch cases' +
admission's measured maxima × 10, deadlines floored at 60 s); `sufficient` = the largest proven
sufficient budget (X10) of those same runs' exports, a measure no judge reads; `recheck` =
the pinned `fvaRecheck` (`tool/lake-manifest.json`'s entry: `lake test`); `canaries` = the SHA-256
of `tests/canaries/MANIFEST.tsv` (C1's inputs, their pins + expected vectors); the pins + the
fingerprint = the release's (contract K4). -/
def verification : VProfile :=
  { id := verificationId
    toolchain := "v4.37.1"
    githash := "6be762c4573d467cf3159beda61a8e74cc269a36"
    fingerprint := "d6ee3fd1c7c12ed735596ce837f62b5ef982ddf6f4512c7bf7978c9d9dd90bbd"
    exportFormat := "3.1.0"
    allowlist := ["propext", "Classical.choice", "Quot.sound"]
    implementationFreeze := "0abf6abd27453f68"
    lean := ⟨"437c52be453b0bd769f2c9f852f4a8f1668888a8e7c50b063722e534c5993dd0", 158, 1⟩
    conLeche := ⟨"4f427da707e247bb9fc63e67ec92fdde3dd73a172d3945af84bec56485324f06", 125, 2⟩
    nanoda := ⟨"5c34d6124b19dfd23c7d0377b520893cf8adec5c23fa0c809dde9e38eb201ffe", 96, 2⟩
    step := {}
    opaques := [`String.Internal.append]
    work := 22195480
    sufficient := 273005242976
    recheck :=
      ⟨"fvaRecheck-v0.1.0", "af4583eee2591adbda7794cf6c71b8ab7078f5de",
        "00bd0ed6640964901b4404e1c27ff5c9a908d6acb25310b9fa1a6acbb56c7c6f"⟩
    canaries := "e63b13b0ad1803ae0456a0aeaf781be5907c05a66839e9b148125031b7e4b682" }

/-- K4: the pins hold — T1's toolchain fingerprint, then each kernel binary's SHA-256 (hex; `none` =
D3's stub: its own pin skipped) = the profile's; else the first mismatch (infrastructure
`tool_missing`). -/
def pinCheck (p : VProfile) (fingerprint : String) (digest : Kernel → Option String) :
    Option String :=
  if fingerprint != p.fingerprint then
    some
      s!"the toolchain fingerprint is {fingerprint}; the verification profile pins {p.fingerprint}"
  else
    kernels.findSome? fun k =>
      match digest k with
      | some d =>
        if d != (p.kernel k).sha256 then
          some
            (s!"the kernel binary bin/{kernelBin k} has SHA-256 {d}; the verification profile " ++
              s!"pins {(p.kernel k).sha256}")
        else none
      | none => none

/-- U2's view of the profile: its id + allowlist (E1's `Profile`). -/
def VProfile.evidence (p : VProfile) : Profile := ⟨p.id, p.allowlist⟩

/-- V2: the persisted form (schema 2, canonical J: members in byte order); each kernel's path +
argv, NanoDa's config + G1's roots print from the definitions the steps run. -/
def VProfile.toJson (p : VProfile) : Value :=
  let strs (xs : List String) : Value := .arr (xs.map .str)
  let kernelJson (k : Kernel) : Value :=
    .obj
      [("argv", strs (kernelArgv (p.kernel k).threads k)), ("deadline", .int (p.kernel k).deadline),
        ("name", .str (kernelName k)), ("path", .str ("bin/" ++ kernelBin k)),
        ("sha256", .str (p.kernel k).sha256), ("threads", .int (p.kernel k).threads)]
  .obj
    [("allowlist", strs p.allowlist), ("canaries", .str p.canaries),
      ("exportFormat", .str p.exportFormat), ("fingerprint", .str p.fingerprint), ("id", .str p.id),
      ("implementationProfile",
        .obj [("freeze", .str p.implementationFreeze), ("id", .str FvdepCore.Profile.profileId)]),
      ("kernels", .arr (kernels.map kernelJson)),
      ("nanoda", nanodaValue p.allowlist p.nanoda.threads),
      ("opaques", strs (p.opaques.map toString)),
      ("recheck",
        .obj
          [("commit", .str p.recheck.commit), ("sources", .str p.recheck.sources),
            ("tag", .str p.recheck.tag)]),
      ("roots", strs (mandatory.map toString)), ("schema", .int 2),
      ("step",
        .obj
          [("diagnosticBytes", .int p.step.diagnosticBytes), ("fileBytes", .int p.step.fileCap),
            ("frameBytes", .int p.step.frameBytes), ("tmpBytes", .int p.step.tmpBytes),
            ("workBytes", .int p.step.workBytes)]),
      ("sufficient", .int p.sufficient),
      ("toolchain", .obj [("githash", .str p.githash), ("release", .str p.toolchain)]),
      ("work", .int p.work)]

/-- V2: `docs/verification-profile.json`'s bytes = the persisted form + LF. -/
def VProfile.text (p : VProfile) : ByteArray := (print p.toJson).push 0x0A

end FvdepCore.Judge

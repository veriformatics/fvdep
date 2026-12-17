import FvdepCore.Scan.Cargo
import FvdepCore.Scan.Lake
import FvdepCore.Scan.Npm
import FvdepCore.Scan.Pnpm
import FvdepCore.Scan.Rows
import FvdepCore.Scan.Uv

/-! Fuzz targets `scan-cargo`, `scan-uv`, `scan-lake`, `scan-npm` + `scan-pnpm` (contract U12 Q3): a
lock file's bytes through its shipped reader. An accepted file's occurrences are resolved identities
of the reader's ecosystem, none of class `local` (F2 alone: also L6's unresolved ones), + their rows
strictly ascend (L8's `Row.before`); a violation panics. The proofs cover acceptance + the
occurrences; a campaign covers what they leave out (time, stack + memory of the compiled code). -/

namespace FvdepFuzz

open FvdepCore.Scan

/-- Each adjacent pair strictly ascending. -/
def strictly : List Row → Bool
  | a :: b :: r => a.before b && strictly (b :: r)
  | _ => true

/-- Q3's invariant over an accepted file's occurrences (`unres`: L6's unresolved ones allowed). -/
def scanHolds (eco : Eco) (file : String) (occs : List Occurrence) (unres : Bool := false) : Bool :=
  occs.all
      (fun o =>
        match o with
        | .resolved e _ _ c _ _ => e == eco && c != .localTree
        | .unresolved e _ _ => unres && e == eco) &&
    strictly (rows (classify []) file occs)

/-- One reader's result: a refusal passes, an accepted file holds Q3's invariant. -/
def scanTarget (eco : Eco) (file : String) (r : Except String (List Occurrence))
    (unres : Bool := false) : UInt8 :=
  match r with
  | .error _ => 0
  | .ok occs =>
    if scanHolds eco file occs unres then 0 else panic! "scan: an accepted file breaks Q3"

@[export fvdep_fuzz_scan_cargo]
def scanCargoTarget (b : ByteArray) : UInt8 := scanTarget .crates "Cargo.lock" (Cargo.read b)

@[export fvdep_fuzz_scan_uv]
def scanUvTarget (b : ByteArray) : UInt8 := scanTarget .pypi "uv.lock" (Uv.read b)

@[export fvdep_fuzz_scan_lake]
def scanLakeTarget (b : ByteArray) : UInt8 := scanTarget .lake "lake-manifest.json" (Lake.read b)

@[export fvdep_fuzz_scan_npm]
def scanNpmTarget (b : ByteArray) : UInt8 := scanTarget .npm "package-lock.json" (Npm.read b) true

@[export fvdep_fuzz_scan_pnpm]
def scanPnpmTarget (b : ByteArray) : UInt8 := scanTarget .npm "pnpm-lock.yaml" (Pnpm.read b)

end FvdepFuzz

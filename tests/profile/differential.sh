#!/usr/bin/env bash
# U6 P3 + P4 (Q1): the parse's fidelity evidence — `fvdep-dev profile differential` over the witness
# corpus + the boundary fixtures (tests/profile/differential/): the child's trees + grammar order vs
# the frontend's; the library hop's module (`Fvdep.Trial`, importing `Std.Data.HashSet`) compiled
# into a temporary search path first. Exit 0 = every module `same`.
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
cd -- "$root"
dev=$root/tool/.lake/build/bin/fvdep-dev
lib=$(mktemp -d)
trap 'rm -rf "$lib"' EXIT
mkdir -p "$lib/Fvdep"
printf 'import Std.Data.HashSet\n\ndef Fvdep.Trial.sample : Nat := 1\n' >"$lib/Fvdep/Trial.lean"
# From the repository root: elan picks the toolchain by `lean-toolchain` (a CI runner has no default).
lean -R "$lib" -o "$lib/Fvdep/Trial.olean" "$lib/Fvdep/Trial.lean"
# One process per module: an imported environment stays mapped for the process's life, and a module
# imported twice in one process is copied to the heap (~0.8 GB per file).
rc=0
for file in tests/profile/witness/*.lean tests/profile/differential/*.lean; do
    "$dev" profile differential --lib=Fvdep.Trial=Std.Data.HashSet "--path=$lib" "$file" || rc=1
done
exit $rc

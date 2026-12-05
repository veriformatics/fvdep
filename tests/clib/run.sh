#!/usr/bin/env bash
# U9 `fvdep build-lib` end to end: tester-12's blind suite (tests/clib/run.py: the C ABI through a
# host harness, the crossed refusals, O2's cuts, Q's reader + the plan's scripted branches through
# `fvdep-dev clib qualify|plan`). Its steps run fvdep-step ⇒ a PID namespace of the job's own
# (pidns-check). FVDEP_CLIB_JOBS = cases at once (default 3); FVDEP_CLIB_COLD=1 = no cache seed.
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
cd -- "$root"
bash tools/pidns-check.sh || exit 2
mkdir -p tests/clib/.runs
build_log=$root/tests/clib/.runs/build.log
if ! (cd tool && lake build «fvdep-dev» «fvdep-step» «fvdep-parse» «fvdep-cli») >"$build_log" 2>&1; then
  tail -n 60 "$build_log" >&2
  exit 2
fi
export FVDEP_BIN=${FVDEP_BIN:-$root/tool/.lake/build/bin/fvdep}
export FVDEP_DEV=${FVDEP_DEV:-$root/tool/.lake/build/bin/fvdep-dev}
exec python3 -I tests/clib/run.py "$@"

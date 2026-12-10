#!/usr/bin/env bash
# Stage `profile-check` (docs/contracts/U10-profiles.md H2): every launch profile entry against its package
# through the shipped CLI (tests/profile-check/run.py: its arguments). Its adapter + sample steps run
# fvdep-step ⇒ a PID namespace of the job's own (pidns-check).
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
cd -- "$root"
bash tools/pidns-check.sh || exit 2
mkdir -p .gate
build_log=$root/.gate/profile-check-build.log
if ! { (cd tool && lake build «fvdep-cli» «fvdep-step» «fvdep-parse») && lake build Fvdep FvdepPreview; } \
    >"$build_log" 2>&1; then
    tail -n 60 "$build_log" >&2
    exit 2
fi
exec python3 -I tests/profile-check/run.py "$@"

#!/usr/bin/env bash
# Stage `clib` (docs/contracts/U9-clib.md G1–G3 + G5): the four launch base64 C libraries through the
# shipped CLI, then each example binding over them (tests/bindings/run.py: its arguments). Its
# `fvdep` commands run fvdep-step ⇒ a PID namespace of the job's own (pidns-check).
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
cd -- "$root"
bash tools/pidns-check.sh || exit 2
mkdir -p .gate
build_log=$root/.gate/bindings-build.log
if ! (cd tool && lake build «fvdep-cli» «fvdep-step» «fvdep-parse») >"$build_log" 2>&1; then
    tail -n 60 "$build_log" >&2
    exit 2
fi
exec python3 -I tests/bindings/run.py "$@"

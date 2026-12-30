#!/usr/bin/env bash
# Stage `wasm-suite` (contract docs/contracts/U21-wasm.md N2 to N4, C4): `fvdep build-wasm` through the shipped CLI on real
# projects, then the files that it wrote in Node, in the oldest Node that is supported, in Chrome + Firefox where the
# host has them, under a TypeScript compiler (tests/wasm/run.py: its arguments). Its steps run fvdep-step => a PID
# namespace of the job's own (pidns-check). FVDEP_WASM_JOBS = cases at once (default 3).
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
cd -- "$root"
bash tools/pidns-check.sh || exit 2
mkdir -p .gate
build_log=$root/.gate/wasm-suite-build.log
if ! { bash tools/fetch-tools.sh node node-oldest typescript &&
    (cd tool && lake build «fvdep-cli» «fvdep-step» «fvdep-parse»); } >"$build_log" 2>&1; then
    tail -n 60 "$build_log" >&2
    exit 2
fi
exec python3 -I tests/wasm/run.py --fvdep "$root/tool/.lake/build/bin/fvdep" "$@"

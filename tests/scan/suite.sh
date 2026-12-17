#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")/../.." && pwd)
opts=()
if [[ -n ${FVDEP_SCAN_CASE:-} ]]; then
  opts+=(--only "$FVDEP_SCAN_CASE")
fi
exec python3 -I "$root/tests/scan/run.py" --fvdep "$root/tool/.lake/build/bin/fvdep" \
  --jobs "${FVDEP_SCAN_JOBS:-4}" "${opts[@]}"

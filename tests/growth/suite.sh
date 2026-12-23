#!/usr/bin/env bash
# U13 growth suite; run.py checks the PID namespace before admission cases.
set -euo pipefail
cd "$(dirname -- "$0")/../.."
args=(--grow tool/.lake/build/bin/fvdep-grow --dev tool/.lake/build/bin/fvdep-dev
      --fvdep tool/.lake/build/bin/fvdep --jobs "${FVDEP_GROWTH_JOBS:-4}")
if [[ -n "${FVDEP_GROWTH_CASE:-}" ]]; then
    args+=(--only "$FVDEP_GROWTH_CASE")
fi
exec python3 -I tests/growth/run.py "${args[@]}"

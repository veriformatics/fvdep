#!/usr/bin/env bash
# U11's blind suite (tester-14; contract docs/contracts/U11-updates.md Q1): tests/updates/run.py over
# its groups (every case merged). Its proof cases run fvdep-step ⇒ run.py refuses a host PID
# namespace (tools/pidns-check.sh). FVDEP_UPDATES_CASE = a substring of the case ids;
# FVDEP_UPDATES_JOBS = cases at once (1–4, default 4).
set -uo pipefail
cd "$(dirname "$0")/../.." || exit 2
merged=(feed. profile. history.profile- fetch. status. outdated. project. diff. transport. upgrade.)
args=(--fvdep tool/.lake/build/bin/fvdep --dev tool/.lake/build/bin/fvdep-dev
    --jobs "${FVDEP_UPDATES_JOBS:-4}")
if [[ -n "${FVDEP_UPDATES_CASE:-}" ]]; then
    exec python3 -I tests/updates/run.py "${args[@]}" --only "$FVDEP_UPDATES_CASE"
fi
only=()
for group in "${merged[@]}"; do only+=(--only "$group"); done
exec python3 -I tests/updates/run.py "${args[@]}" "${only[@]}"

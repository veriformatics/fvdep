#!/usr/bin/env bash
# U11's blind suite (tester-14; contract docs/contracts/U11-updates.md Q1): tests/updates/run.py over
# its merged groups (U11-B: `feed.`; U11-C: `profile.` + `history.profile-`; U11-D1: `fetch.`; U11-D2:
# `status.` but pin-development, schema3-pin-refused + simulated-toolchain-migration; U11-E1:
# `outdated.` + project.outdated-options; U11-E2: `diff.`; U11-F2: `transport.`; U11-G1: `upgrade.`
# + project.upgrade-duplicate + status.schema3-pin-refused + status.simulated-toolchain-migration;
# U11-G2: project.buildlib-duplicate, project.buildlib-relative-out + status.pin-development = every
# case of the suite, so its groups stand whole: `status.` + `project.`). Its
# proof cases run fvdep-step ⇒ run.py refuses a host PID namespace (tools/pidns-check.sh).
# FVDEP_UPDATES_CASE = a substring of the case ids (merged or not); FVDEP_UPDATES_JOBS = cases at
# once (1–4, default 4).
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

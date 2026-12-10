#!/usr/bin/env bash
# U10's blind suite (tester-13; contract docs/contracts/U10-profiles.md T): tests/profiles/run.py over
# its merged groups (U10-C1: `schema.`; U10-C3: `index.` + `history.`; U10-D: `admit.`; U10-F1:
# `list.` + `show.`; each later unit adds the groups it turns green) + merged case ids (`exact`: a
# group's cases merged ahead of the rest; U10-F1: `show`'s two `target.` cases). Its admission,
# oracle + check cases run fvdep-step ⇒ run.py refuses a host PID namespace (tools/pidns-check.sh).
# FVDEP_PROFILES_CASE = a substring of the case ids (merged or not); FVDEP_PROFILES_JOBS = cases at once
# (1–4, default 4).
set -uo pipefail
cd "$(dirname "$0")/../.." || exit 2
merged=(schema. index. history. admit. list. show. oracle. check. profile.)
exact=(target.show-malformed-variant target.show-malformed-version target.oracle-no-entry-version
  target.oracle-no-entry-version-plain target.oracle-malformed-scope
  target.check-empty-argv target.check-malformed target.check-duplicate-project)
args=(--fvdep tool/.lake/build/bin/fvdep --dev tool/.lake/build/bin/fvdep-dev
    --jobs "${FVDEP_PROFILES_JOBS:-4}")
if [[ -n "${FVDEP_PROFILES_CASE:-}" ]]; then
    exec python3 -I tests/profiles/run.py "${args[@]}" --only "$FVDEP_PROFILES_CASE"
fi
only=()
for group in "${merged[@]}"; do only+=(--only "$group"); done
for id in "${exact[@]}"; do only+=(--exact "$id"); done
exec python3 -I tests/profiles/run.py "${args[@]}" "${only[@]}"

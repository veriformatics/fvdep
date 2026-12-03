#!/usr/bin/env bash
# U8 `fvdep check` end to end: MAIN's cases (tests/workflow/cases.py) + tester-11's blind residue
# suite (tests/workflow/run.py) over its merged groups (U8-B4b: `check.`, U8-C1: `lock.`, U8-C2:
# `status.`, U8-D1: `init.`, U8-E: `adapter.`; each later unit adds the groups it turns green). Its steps run fvdep-step ⇒ a PID namespace of the job's own (pidns-check).
# FVDEP_WORKFLOW_MAIN = a prefix of MAIN's case ids, FVDEP_WORKFLOW_CASE = a prefix of tester-11's
# (merged or not); either set to `-` runs none of its side; FVDEP_WORKFLOW_JOBS = MAIN's cases at
# once (default 2).
set -uo pipefail
cd "$(dirname "$0")/../.." || exit 2
bash tools/pidns-check.sh || exit 2
export FVDEP_BIN="${FVDEP_BIN:-$PWD/tool/.lake/build/bin/fvdep}"
merged=(check. lock. status. init. adapter.)
main="${FVDEP_WORKFLOW_MAIN:-}" blind="${FVDEP_WORKFLOW_CASE:-}"
unset FVDEP_WORKFLOW_CASE
rc=0
if [[ "$main" != - ]]; then
    FVDEP_WORKFLOW_MAIN=$main python3 -I tests/workflow/cases.py || rc=1
fi
if [[ "$blind" != - ]]; then
    for group in "${merged[@]}"; do
        [[ -n "$blind" ]] && group=$blind
        FVDEP_WORKFLOW_CASE=$group python3 -I tests/workflow/run.py || rc=1
        [[ -n "$blind" ]] && break
    done
fi
exit "$rc"

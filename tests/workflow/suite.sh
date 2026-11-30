#!/usr/bin/env bash
# U8 `fvdep check` end to end (tests/workflow/cases.py: MAIN's cases). Its steps run fvdep-step
# ⇒ a PID namespace of the job's own (pidns-check). FVDEP_WORKFLOW_MAIN = a case-id prefix,
# FVDEP_WORKFLOW_JOBS = cases at once (default 2).
set -uo pipefail
cd "$(dirname "$0")/../.." || exit 2
bash tools/pidns-check.sh || exit 2
exec python3 -I tests/workflow/cases.py

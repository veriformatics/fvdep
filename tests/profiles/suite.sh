#!/usr/bin/env bash
# U10's blind suite (tester-13; contract docs/contracts/U10-profiles.md T): tests/profiles/run.py over
# its merged groups (U10-C1: `schema.`; each later unit adds the groups it turns green) + merged case
# ids (`exact`: U10-C2's `index.` refusals; the group's acceptance cases wait for U10-C3). Its admission,
# oracle + check cases run fvdep-step ⇒ run.py refuses a host PID namespace (tools/pidns-check.sh).
# FVDEP_PROFILES_CASE = a substring of the case ids (merged or not); FVDEP_PROFILES_JOBS = cases at once
# (1–4, default 4).
set -uo pipefail
cd "$(dirname "$0")/../.." || exit 2
merged=(schema.)
exact=(
    index.algebra-byte
    index.algebra-origin
    index.areas-identity
    index.areas-inventory
    index.areas-overlap
    index.artifact
    index.claim-duplicated
    index.claim-type
    index.closure-import
    index.closure-published-preview
    index.closure-unversioned
    index.constant-kind
    index.constant-level
    index.constant-name
    index.constant-opaque-reachable
    index.contract-missing
    index.deviations-32
    index.empty-first-preview
    index.empty-published
    index.entry-not-regular
    index.first-record
    index.first-rule
    index.id
    index.model-arity
    index.model-unservable
    index.module-area
    index.module-ecosystem
    index.module-id-same-id
    index.module-id-same-module
    index.module-twice
    index.module-version
    index.operation-name
    index.options-order
    index.preview-not-entry-file
    index.registry-entry-form
    index.registry-preview
    index.registry-published
    index.spec-arity
    index.spec-not-in-closure
    index.statement-alias
    index.statement-holder
    index.statement-let
    index.statement-reversed
    index.statement-witness-prefix
    index.statement-wrong-uncurry2
    index.text-control
    index.type-behaviour
    index.type-domain
    index.type-guard
    index.type-input
    index.type-output
    index.type-samples
    index.type-witness
    index.unlisted-preview
    index.unlisted-published
    index.version-area-collision
)
args=(--fvdep tool/.lake/build/bin/fvdep --dev tool/.lake/build/bin/fvdep-dev
    --jobs "${FVDEP_PROFILES_JOBS:-4}")
if [[ -n "${FVDEP_PROFILES_CASE:-}" ]]; then
    exec python3 -I tests/profiles/run.py "${args[@]}" --only "$FVDEP_PROFILES_CASE"
fi
only=()
for group in "${merged[@]}"; do only+=(--only "$group"); done
for id in "${exact[@]}"; do only+=(--exact "$id"); done
exec python3 -I tests/profiles/run.py "${args[@]}" "${only[@]}"

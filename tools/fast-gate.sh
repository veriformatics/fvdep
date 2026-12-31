#!/usr/bin/env bash
# Iteration gate: FAST_STAGES from tools/gate.sh — the independent checks beside the incremental
# Lean build, then the stages that consume it, at once. Never the claim: the stages it skips (the
# registry minus FAST_STAGES) run in tools/gate.sh alone and are printed. Each stage's row lands in
# the step ledger (kind `fast`). rc 0 iff every selected stage returned 0 + the ledger took every
# row. Run on vflab: tools/vflab-run bash tools/fast-gate.sh
set -uo pipefail

root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd -- "$root" || exit 1
# shellcheck source=tools/gate.sh
source tools/gate.sh
registry_ok || exit 2
knobs_ok || exit 2
host_lock || exit 2
start="$(stamp)"
ledger_begin fast

# Checks that build + run no fvdep code run beside `lean-build`; every other selected stage runs
# after it (gate.sh `run_stages`: at once once it is green): a stage running its own `lake build`
# beside `lean-build` races its relink (its driver then finds no binary) ⇒ a stage runs beside it
# only when listed here.
independent=" imports preview spec shell python mutants secrets privacy fanout vendor deps renovate meta page page-browser probe-harness "
# A suite's green verdict stands while its inputs are unchanged (gate.sh `suite`).
export FVDEP_REUSE=1
parallel=()
sequential=()
for name in $FAST_STAGES; do
    if [[ "$independent" == *" $name "* ]]; then parallel+=("$name"); else sequential+=("$name"); fi
done
[[ "${sequential[0]:-}" == lean-build ]] || {
    printf 'fast-gate: lean-build must lead the sequential stages (FAST_STAGES order)\n' >&2
    exit 2
}

# Their output, where gate.sh's `pool` leaves its stages' (outlives a killed run); beside each its seconds.
log="${ledger%/*}/out"
mkdir -p -- "$log"
pids=()
for name in "${parallel[@]}"; do
    ledger_start "$name"
    (
        t0="$(stamp)"
        ("${name//-/_}") >"$log/$name" 2>&1
        rc=$?
        elapsed "$t0" >"$log/$name.time"
        exit $rc
    ) &
    pids+=($!)
done

stage lean-build lean_build
# The independent stages end before the pool starts: its `wait -n` must see its own stages alone.
for i in "${!parallel[@]}"; do
    wait "${pids[$i]}"
    rc=$?
    printf '\n=== %s ===\n' "${parallel[$i]}"
    cat "$log/${parallel[$i]}"
    took="$(cat "$log/${parallel[$i]}.time")"
    ledger_end "${parallel[$i]}" "$rc" "$took"
    report "${parallel[$i]}" "$rc" "$took"
done
run_stages "${sequential[@]:1}"
[[ $ledger_ok -eq 1 ]] || failed+=(ledger)

skipped="$(awk -v fast=" $FAST_STAGES " 'NF && index(fast, " " $1 " ") == 0 { s = s (s == "" ? "" : " ") $1 } END { printf "%s", s }' <<<"$STAGES")"
printf '\n=== fast gate ===\nselected: %s\nskipped (tools/gate.sh alone): %s\n' "$FAST_STAGES" "$skipped"
if [[ ${#failed[@]} -ne 0 ]]; then
    printf 'FAILED: %s\nfast-gate rc=1 %ss\n' "${failed[*]}" "$(elapsed "$start")"
    exit 1
fi
printf 'fast-gate rc=0 %ss\n' "$(elapsed "$start")"

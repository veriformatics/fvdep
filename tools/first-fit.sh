# Sourced by tools/gate.sh (its run phase) + tools/gate-probe.sh (its launch): one pool, first-fit.
# shellcheck shell=bash

# Runs every ITEM's job: at most JOBS at once, their weights (the caller's associative array
# `fit_weight`; GiB, 1 when unlisted) summed within BUDGET, an item over it alone. START ITEM leaves one
# background job (`$!`); an item starts as soon as it fits, in the given order; END ITEM RC runs in this
# shell as each ends. The caller has no other background job (bash ≥ 5.1: `wait -n -p`).
first_fit() { # JOBS BUDGET START END ITEM…
    local jobs="$1" budget="$2" start="$3" end="$4" todo=("${@:5}") next=() item w p rc used=0
    local -A running=()
    while [[ ${#todo[@]} -gt 0 || ${#running[@]} -gt 0 ]]; do
        next=()
        for item in "${todo[@]}"; do
            w="${fit_weight[$item]:-1}"
            if [[ ${#running[@]} -eq 0 ]] || ((${#running[@]} < jobs && used + w <= budget)); then
                "$start" "$item"
                running[$!]="$item"
                used=$((used + w))
            else
                next+=("$item")
            fi
        done
        todo=("${next[@]}")
        wait -n -p p
        rc=$?
        item="${running[$p]}"
        unset "running[$p]"
        used=$((used - ${fit_weight[$item]:-1}))
        "$end" "$item" "$rc"
    done
}

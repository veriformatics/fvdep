# Sourced by tools/gate.sh (its run phase) + tools/gate-probe.sh (its launch): one pool, first-fit.
# shellcheck shell=bash

# Now, this cgroup's running time, the idle time of the host's CPUs (µs); nothing where one cannot be read.
cpu_times() {
    local now="${EPOCHREALTIME/[.,]/}" cg
    cg="/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup 2>/dev/null)/cpu.stat"
    awk -v now="$now" '$1 == "usage_usec" { used = $2 } $1 == "cpu" { idle = ($5 + $6) * 10000; seen = 1 }
        END { if (used != "" && seen) printf "%s %s %.0f\n", now, used, idle }' "$cg" /proc/stat 2>/dev/null
}

# The CPUs that this run could use since the last look (`cpus`: rounded, at least 1; 0 = not known yet): what its
# cgroup ran + what stood idle. Every CPU on a host of its own, its share beside other tenants' jobs. Looks less than
# 5 s apart change nothing. (No process substitution: `wait -n` would return it as a job.)
cpus=0 look_now=""
cpu_look() {
    local now used idle="" took
    read -r now used idle <<<"$(cpu_times)"
    [[ -n $idle ]] || return 0
    if [[ -n $look_now ]]; then
        took=$((now - look_now))
        ((took >= 5000000)) || return 0
        cpus=$(((used - look_used + idle - look_idle + took / 2) / took))
        ((cpus > 0)) || cpus=1
    fi
    look_now="$now" look_used="$used" look_idle="$idle"
}
cpu_look

# Runs every ITEM's job: at most JOBS at once, their weights (the caller's associative array
# `fit_weight`; GiB, 1 when unlisted) summed within BUDGET, an item over it alone. With `fit_cpus` = 1 no
# more of them than `cpus` either, looked at again every `fit_tick` s. START ITEM leaves one
# background job (`$!`); an item starts as soon as it fits, in the given order; END ITEM RC runs in this
# shell as each ends. The caller has no other background job (bash ≥ 5.1: `wait -n -p`) + is no subshell
# (there `wait -n` loses a job that ends beside another).
fit_cpus="" fit_tick=30
first_fit() { # JOBS BUDGET START END ITEM…
    local jobs="$1" budget="$2" start="$3" end="$4" todo=("${@:5}") next=() item w p rc used=0 limit tick=""
    local -A running=()
    while [[ ${#todo[@]} -gt 0 || ${#running[@]} -gt 0 ]]; do
        limit="$jobs"
        if [[ $fit_cpus == 1 ]]; then
            cpu_look
            ((cpus == 0 || cpus >= jobs)) || limit="$cpus"
        fi
        next=()
        for item in "${todo[@]}"; do
            w="${fit_weight[$item]:-1}"
            if [[ ${#running[@]} -eq 0 ]] || ((${#running[@]} < limit && used + w <= budget)); then
                "$start" "$item"
                running[$!]="$item"
                used=$((used + w))
            else
                next+=("$item")
            fi
        done
        todo=("${next[@]}")
        if [[ -z $tick && ${#todo[@]} -gt 0 && $limit -lt $jobs ]]; then
            sleep "$fit_tick" &
            tick=$!
        fi
        wait -n -p p
        rc=$?
        if [[ $p == "$tick" ]]; then
            tick=""
            continue
        fi
        item="${running[$p]}"
        unset "running[$p]"
        used=$((used - ${fit_weight[$item]:-1}))
        "$end" "$item" "$rc"
    done
    [[ -z $tick ]] || { kill "$tick" && wait "$tick"; } 2>/dev/null
    return 0
}

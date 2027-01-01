#!/usr/bin/env bash
# Probes every purpose-built check of the gate (gate stage `probes`; contract U1 P1): in a scratch
# copy of the worktree the check passes (control), fails once its bad input is planted — for the
# named cause, matched in its output — and passes again once the copy is restored byte for byte.
# A check that cannot fail and a clean tree print the same green. Run on vflab:
# tools/vflab-run bash tools/gate-probe.sh (tools/vflab-run's own behaviour is qualified from the
# desktop: tools/vflab-run-probe.sh). Prints one PROBE line each; exit status = probes that failed.
# Check + plant functions run indirectly, through probe().
# shellcheck disable=SC2329
set -uo pipefail

root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd -- "$root" || exit 1

# FVDEP_PROBE_PART = k/N: part k of N (CI's probes jobs; tools/gate.sh holds N = PROBE_PARTS) =
# the probes whose launch position `part_of` gives k — a snake over the launch order (longest
# first), so each part takes every N-th of the long ones: disjoint + total by construction. Unset =
# every probe. Read once + unset: no check a probe runs inherits it (tools/gate.sh refuses it
# outside --shard probes). FVDEP_PROBE_LIST=1 prints `<part> <name>` per probe in launch order (the
# part's alone when FVDEP_PROBE_PART is set; `-` without it) + exits, running nothing (`fanout`).
# FVDEP_PROBE_SELFTEST=1 runs the harness's own checks (stage `probe-harness`: `selftest` below) +
# exits, running no probe.
part="${FVDEP_PROBE_PART:-}" list="${FVDEP_PROBE_LIST:-}" selftest="${FVDEP_PROBE_SELFTEST:-}"
unset FVDEP_PROBE_PART FVDEP_PROBE_LIST FVDEP_PROBE_SELFTEST
part_k=0 part_n=0
if [[ -n $part ]]; then
    if [[ $part =~ ^([1-9][0-9]*)/([1-9][0-9]*)$ ]] && ((BASH_REMATCH[1] <= BASH_REMATCH[2])); then
        part_k="${BASH_REMATCH[1]}" part_n="${BASH_REMATCH[2]}"
    else
        printf 'gate-probe: FVDEP_PROBE_PART=%s: want k/N with 1 ≤ k ≤ N\n' "$part" >&2
        exit 2
    fi
fi
# Launch position (0-based) → part (1-based) of N: rows of N, every other row reversed.
part_of() { # POSITION N
    local row=$(($1 / $2)) col=$(($1 % $2))
    if ((row % 2 == 0)); then echo $((col + 1)); else echo $(($2 - col)); fi
}

# A keyed stage (gate.sh `suite`) in a copy reuses the tree's green verdict for an identical input
# closure: control + restored = the tree's closure, so the planted run alone executes; a plant
# outside the stage's key would reuse a green there too, which fails the probe.
export FVDEP_REUSE=1

# lean-style probes share the gate tree's lean-fmt build (tools/lean-style.sh FVDEP_LEAN_FMT).
[[ -n $list || -n $selftest ]] || (cd tools/lean-fmt && lake build «lean-fmt» >/dev/null 2>&1) || {
    printf 'gate-probe: lean-fmt does not build\n' >&2
    exit 1
}
export FVDEP_LEAN_FMT="$root/tools/lean-fmt/.lake/packages/lean-fmt/.lake/build/bin/lean-fmt"

# The page's probes run the gate tree's pinned Node (tools/gate.sh `with_node`).
[[ -n $list || -n $selftest ]] || bash tools/fetch-tools.sh node >/dev/null || {
    printf 'gate-probe: the pinned Node does not install\n' >&2
    exit 1
}
export FVDEP_NODE="$root/.tools/node/bin/node"

# Scratch copies live beside the tree (ignored .gate/), on its filesystem: the tool downloads are
# hardlinked into them, which fails across filesystems.
scratch="$(mktemp -d -p "$root/.gate" probe.XXXXXX 2>/dev/null || { mkdir -p "$root/.gate" && mktemp -d -p "$root/.gate" probe.XXXXXX; })"
export TMPDIR="$scratch"

# The tree's ignored directories a copy takes (no probe writes the tree's: each restore takes them
# afresh from there): pinned tools (binaries copied: probes corrupt them; downloads hardlinked: only
# ever replaced whole) so tool stages run offline; unless the probe runs no Lean (with_build=0: 750
# MB less per copy, measured), the Lake build caches so Lean plants rebuild incrementally — minus
# each `.lake/config` (Lake's elaborated lakefile: it bakes `__dir__`, so a copy would link the
# tree's files), which Lake re-elaborates in the copy; a suite probe (with_suites=1) also the test
# packages' builds, so its planted + restored runs rebuild incrementally.
taken() {
    local d
    for d in .tools/bin .tools/cache; do [[ -d "$root/$d" ]] && printf '%s\n' "$d"; done
    [[ "${with_build:-1}" == 1 ]] || return 0
    for d in .lake tool/.lake steps/.lake; do [[ -d "$root/$d" ]] && printf '%s\n' "$d"; done
    [[ "${with_suites:-0}" == 1 ]] || return 0
    for d in tests/codec/.lake tests/manifest/.lake tests/library/.lake tests/library/conformance/.lake \
        tests/sha256/.build tests/sys/.lake tests/sys/.build; do
        [[ -d "$root/$d" ]] && printf '%s\n' "$d"
    done
    return 0
}

# DIR's `taken` directories made the tree's, each `.lake/config` dropped: copied when absent (`cp`
# outpaces rsync on a first copy), else synced (a restore rewrites what the run changed alone).
take() { # DIR
    local d
    while read -r d; do
        if [[ ! -d "$1/$d" ]]; then
            mkdir -p "$(dirname -- "$1/$d")"
            if [[ "$d" == .tools/cache ]]; then cp -al "$root/$d" "$1/$d"; else cp -a "$root/$d" "$1/$d"; fi
            [[ "$d" != *.lake ]] || rm -rf "$1/$d/config"
        elif [[ "$d" == .tools/cache ]]; then
            rsync -a --delete --link-dest="$root/$d" "$root/$d/" "$1/$d/"
        elif [[ "$d" == *.lake ]]; then
            rsync -a --delete --exclude=/config --delete-excluded "$root/$d/" "$1/$d/"
        else
            rsync -a --delete "$root/$d/" "$1/$d/"
        fi
    done < <(taken)
}

# A git-tracked scratch copy of the worktree (the checks read `git ls-files`: `add -f` keeps the
# tracked files an ignore pattern matches, e.g. fixtures under a `.lake/`, so every closure key in a
# copy = the tree's) + its `taken` directories + the keyed stages' green marks (FVDEP_REUSE above).
# Git's auto maintenance stays off in a copy (its `.git/config`: the plants' commits + every restore
# inherit it): a copy holds ≈ 6,300 loose objects, past `gc.auto`'s estimate once its `objects/17`
# holds > 27, so a commit would start a detached `gc --auto` packing + pruning while run_probe's
# rsyncs copy `.git` ⇒ a restored copy missing objects (`not a tree object`).
copy() {
    local dir
    dir="$(mktemp -d)"
    git ls-files -co --exclude-standard -z | tar --null -T - -cf - | tar -C "$dir" -xf -
    git -C "$dir" init -q && git -C "$dir" config gc.auto 0 && git -C "$dir" config maintenance.auto false &&
        git -C "$dir" add -A -f &&
        git -C "$dir" -c user.name=probe -c user.email=probe@invalid commit -q -m probe
    take "$dir"
    if compgen -G "$root/.gate/*.green" >/dev/null; then
        mkdir -p "$dir/.gate" && cp "$root"/.gate/*.green "$dir/.gate/"
    fi
    printf '%s' "$dir"
}

# probe NAME PLANT EXPECT CHECK… — CHECK passes on a fresh copy, fails after PLANT with EXPECT in
# its output, passes again after the copy is restored byte for byte (its own files + git from a
# pristine copy, its `taken` directories from the tree). `probe` queues; `launch` (after the last
# declaration) runs the queue in the background as gate.sh runs its stages (tools/first-fit.sh, its
# `gate_jobs` + `gate_budget`; each owns its copy), `first` before the rest: the stage lasts at least
# its longest probe, so a long one started late sets the tail (the index probes spread out: they share
# one lock). Results print in declaration order once all finish.
results="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
n=0
# Every line of an expectation names the planted run's cause (a combined plant: one line per check).
names_all() {
    local e
    while IFS= read -r e; do
        grep -q -F -- "$e" "$2" || return 1
    done <<<"$1"
}
run_probe() {
    local name="$1" plant="$2" expect="${3//$'\n'/ + }" lines="$3" dir pristine control planted
    local restored t took skip synced resynced
    shift 3
    # Wall-clock per phase (whole seconds; this background subshell's own SECONDS).
    SECONDS=0
    t=()
    dir="$(copy)"
    pristine="$(mktemp -d)"
    mapfile -t skip < <(taken | sed 's|^|--exclude=/|')
    # A failed rsync (copy or restore) fails the probe, its own lines shown: a partial pristine copy or
    # restore would otherwise pass for the check's verdict.
    rsync -a "${skip[@]}" "$dir/" "$pristine/" >"$pristine.sync" 2>&1
    synced=$?
    t+=("$SECONDS")
    (cd -- "$dir" && "$@") >"$pristine.control" 2>&1
    control=$?
    t+=("$SECONDS")
    (cd -- "$dir" && "$plant") >/dev/null 2>&1
    (cd -- "$dir" && "$@") >"$pristine.planted" 2>&1
    planted=$?
    t+=("$SECONDS")
    # --ignore-times: rsync's quick check (size + mtime) keeps a planted file of the pristine size
    # written in the same second (a planted branch ref: the restored HEAD then named a deleted
    # commit), so every file is rewritten.
    rsync -a --delete --ignore-times "${skip[@]}" "$pristine/" "$dir/" >>"$pristine.sync" 2>&1
    resynced=$?
    take "$dir"
    (cd -- "$dir" && "$@") >"$pristine.restored" 2>&1
    restored=$?
    took="${SECONDS}s (copy ${t[0]}, control $((t[1] - t[0])), planted $((t[2] - t[1])), restored $((SECONDS - t[2])))"
    if [[ $synced -eq 0 && $resynced -eq 0 && $control -eq 0 && $planted -ne 0 && $restored -eq 0 ]] &&
        names_all "$lines" "$pristine.planted"; then
        printf 'PROBE %s: fired (control 0, planted %d naming "%s", restored 0) %s\n' \
            "$name" "$planted" "$expect" "$took"
    else
        printf 'PROBE %s: FAILED (control %d, planted %d, restored %d; want 0, ≠0 naming "%s", 0) %s\n' \
            "$name" "$control" "$planted" "$restored" "$expect" "$took"
        ((synced == 0 && resynced == 0)) || printf '    rsync: copy rc %d, restore rc %d\n' "$synced" "$resynced"
        sed 's/^/    rsync: /' "$pristine.sync" | tail -n 10
        sed 's/^/    control: /' "$pristine.control" | tail -n 10
        sed 's/^/    planted: /' "$pristine.planted" | tail -n 20
        sed 's/^/    restored: /' "$pristine.restored" | tail -n 10
        # a suite's failing cases sit far above its stage's tail: name them (a flake stays traceable)
        for run in control restored; do
            command grep -E '^FAIL ' "$pristine.$run" | head -n 8 | sed "s/^/    $run FAIL: /"
        done
    fi
    rm -rf -- "$dir" "$pristine" "$pristine".{sync,control,planted,restored}
}

# The pool's limits + the stages' weights = tools/gate.sh's. A probe weighs (GiB) as the heaviest stage
# its check runs through that file: the GATE_WEIGHTS entries among the words after `source tools/gate.sh`
# in the check's arguments + in the functions they name; 1 = none. Its planted run alone executes the
# stage (control + restored reuse the tree's verdict).
{
    read -r jobs
    read -r budget
    read -r stage_weights
} < <(bash -c 'source tools/gate.sh; printf "%s\n%s\n%s\n" "$(gate_jobs)" "$(gate_budget)" "$GATE_WEIGHTS"')
# shellcheck source=tools/first-fit.sh
source tools/first-fit.sh
weight_of() { # CHECK…
    local text="$*" word w max=1
    for word in "$@"; do
        if [[ $word =~ ^[a-z_][a-z0-9_]*$ ]] && declare -F "$word" >/dev/null; then
            text+=" $(declare -f "$word")"
        fi
    done
    [[ $text == *"source tools/gate.sh"* ]] || text=""
    text=" $(tr -s "[:space:];|&()'\"" ' ' <<<"${text#*source tools/gate.sh}") "
    for w in $stage_weights; do
        word="${w%=*}"
        if [[ $text == *" ${word//-/_} "* ]] && ((${w#*=} > max)); then max="${w#*=}"; fi
    done
    printf '%s' "$max"
}

# The harness's own checks (stage `probe-harness`), on the functions above: (1) a copy holds no pack
# under a global `gc.auto` of 1 with maintenance in the foreground (a commit that would pack does so
# before copy() returns, so only the copy's own settings keep it loose); (2) a restore whose rsync fails
# fails its probe: a toy probe whose plant leaves a directory the restore cannot delete (mode 0000),
# its check reading README.md alone, reads FAILED with a nonzero restore rc; (3) the pool holds jobs +
# weights: over six toy items (one above the budget) no more than the jobs run at once, their weights
# stay within the budget unless one item runs alone, + two do overlap; (4) a check's weight = its stage's
# GATE_WEIGHTS entry, read through a function + through `bash -c`; 1 for a stage without one; (5) the CPUs of
# a look = what the run used + what stood idle since the last one, + the pool runs no more items than that,
# more once there are more, over times that the check writes itself.
selftest_check() { cat README.md >/dev/null; }
selftest_plant() { mkdir -p selftest/locked && touch selftest/locked/f && chmod 0000 selftest/locked && rm README.md; }
selftest_start() { # ITEM
    printf '+ %s\n' "${fit_weight[$1]:-1}" >>"$log"
    sleep 0.2 &
}
selftest_end() { printf -- '- %s\n' "${fit_weight[$1]:-1}" >>"$log"; }
selftest_pool() {
    local log="$scratch/selftest.pool"
    local -A fit_weight=([a]=3 [b]=9 [c]=2 [e]=4)
    first_fit 3 6 selftest_start selftest_end a b c d e f
    awk '$1 == "+" { n++; w += $2; if (n > 3 || (w > 6 && n > 1)) bad = 1; if (n > 1) shared = 1 }
        $1 == "-" { n--; w -= $2 } END { exit bad || !shared || NR != 12 }' "$log"
}
selftest_looks() { # ROW…: seconds, CPU seconds used, idle CPU seconds — one per look; after the last: unreadable
    awk '{ print $1 "000000", $2 "00000", $3 "00000" }' <<<"$(printf '%s\n' "$@")" >"$times"
    look_now="" cpus=0
}
selftest_most() { awk '$1 == "+" && ++n > max { max = n } $1 == "-" { n-- } END { print max }' "$log"; }
selftest_cpus() { # sets `said`; in this shell: in a subshell `wait -n` loses a job (bash 5.3)
    local times="$scratch/selftest.times" log="$scratch/selftest.cpus" fit_cpus=1 fit_tick=0.1
    local -A fit_weight=()
    cpu_times() { sed -n 1p "$times" && sed -i 1d "$times"; }
    said=""
    # Used + idle in tenths of a CPU second: 1.4 CPUs, 2.0 + 0.6, none, a look 1 s later, 8 since the one before it.
    selftest_looks "0 0 0" "10 140 0" "20 340 60" "30 340 60" "31 740 60" "40 1140 60"
    for _ in 1 2 3 4 5 6 7; do cpu_look && said+="$cpus "; done
    selftest_looks "0 0 0" "10 10 0"
    cpu_look
    : >"$log"
    first_fit 3 6 selftest_start selftest_end a b c d
    said+="+ $(selftest_most) "
    selftest_looks "0 0 0" "10 10 0" "20 310 0"
    cpu_look
    : >"$log"
    first_fit 3 6 selftest_start selftest_end a b c d
    said+="$(selftest_most)"
    # shellcheck source=tools/first-fit.sh
    source tools/first-fit.sh # its own cpu_times again
}
selftest_weighed() { bash -c 'source tools/gate.sh; coverage'; }
selftest() {
    local cfg dir out said tmp want rc=0
    with_build=0
    cfg="$scratch/selftest.gitconfig"
    printf '[gc]\n\tauto = 1\n\tautoDetach = false\n[maintenance]\n\tautoDetach = false\n' >"$cfg"
    dir="$(GIT_CONFIG_GLOBAL="$cfg" copy)"
    if grep -qx 'packs: 0' <<<"$(git -C "$dir" count-objects -v)"; then
        printf 'SELFTEST copy: no auto maintenance (no pack)\n'
    else
        printf "SELFTEST copy: FAILED: a probe copy runs git's auto maintenance (its objects packed)\n"
        rc=1
    fi
    rm -rf -- "$dir"
    tmp="$(mktemp -d)"
    out="$(TMPDIR="$tmp" run_probe selftest selftest_plant "No such file or directory" selftest_check 2>&1)"
    chmod -R u+rwx -- "$tmp" && rm -rf -- "$tmp"
    if [[ $out == 'PROBE selftest: FAILED'* && $out == *'rsync: copy rc 0, restore rc '[1-9]* ]]; then
        printf 'SELFTEST restore: a failed restore fails its probe\n'
    else
        printf 'SELFTEST restore: FAILED: a failed restore passed its probe\n'
        printf '%s\n' "$out" | head -n 12 | sed 's/^/    /'
        rc=1
    fi
    if selftest_pool; then
        printf 'SELFTEST pool: jobs + weights held\n'
    else
        printf 'SELFTEST pool: FAILED: the pool passes its jobs or its memory budget\n'
        rc=1
    fi
    want="0 1 3 1 1 8 8 + 1 3"
    selftest_cpus
    if [[ $said == "$want" ]]; then
        printf 'SELFTEST cpus: the pool runs as many items as there are CPUs for it\n'
    else
        printf 'SELFTEST cpus: FAILED: the CPUs of seven looks + the most items at once: %s, want %s\n' "$said" "$want"
        rc=1
    fi
    want="$(tr ' ' '\n' <<<"$stage_weights" | sed -n 's/^coverage=//p')"
    out="$(weight_of selftest_weighed) $(weight_of bash -c 'source tools/gate.sh; coverage') $(weight_of bash -c 'source tools/gate.sh; spec')"
    if [[ $want -gt 1 && $out == "$want $want 1" ]]; then
        printf "SELFTEST weights: a check weighs its stage's GATE_WEIGHTS entry\n"
    else
        printf 'SELFTEST weights: FAILED: a check weighs %s, want %s\n' "$out" "$want $want 1"
        rc=1
    fi
    return "$rc"
}
if [[ -n $selftest ]]; then
    selftest
    exit
fi

queued=()
suites_of=()
builds_of=()
declare -A fit_weight=()
probe() {
    # FVDEP_PROBE = a name prefix: a narrowed run queues the matching probes alone (iteration; the
    # gate's `probes` stage leaves it unset + runs every probe).
    [[ -z "${FVDEP_PROBE:-}" || "$1" == "$FVDEP_PROBE"* ]] || return 0
    n=$((n + 1))
    printf -v 'queued[n]' '%q ' "$@"
    suites_of[n]="${with_suites:-0}"
    builds_of[n]="${with_build:-1}"
    [[ -n $list ]] || fit_weight[$n]="$(weight_of "${@:4}")"
}
first=(coverage clib profile-check vendor-upstream coverage-extra-reach index-replay coverage-extra-root lean-fmt
    coverage-step admit clib-sanitize lean-style coverage-step-binding clib-native sys-suite
    index-registry fast-gate cli index-drift manifest-suite codec-suite library-conformance)
launch() {
    local i name pos=0 order=() mine=() seen=" "
    for name in "${first[@]}"; do
        for i in "${!queued[@]}"; do
            [[ "${queued[i]%% *}" == "$name" ]] && order+=("$i") && seen+="$i "
        done
    done
    for i in "${!queued[@]}"; do
        [[ "$seen" == *" $i "* ]] || order+=("$i")
    done
    for i in "${order[@]}"; do
        if ((part_n == 0)); then
            mine+=("$i")
            [[ -z $list ]] || printf -- '- %s\n' "${queued[i]%% *}"
        elif (("$(part_of "$pos" "$part_n")" == part_k)); then
            mine+=("$i")
            [[ -z $list ]] || printf '%d %s\n' "$part_k" "${queued[i]%% *}"
        fi
        pos=$((pos + 1))
    done
    [[ -z $list ]] || exit 0
    ((part_n == 0)) || printf 'gate-probe: part %d/%d: %d of %d probes\n' "$part_k" "$part_n" \
        "${#mine[@]}" "${#order[@]}"
    n="${#mine[@]}"
    first_fit "$jobs" "$budget" probe_start : "${mine[@]}"
}
probe_start() { # INDEX
    with_suites="${suites_of[$1]}" with_build="${builds_of[$1]}" eval "run_probe ${queued[$1]}" \
        >"$results/$(printf '%03d' "$1")" 2>&1 &
}

plant_marker() { touch .planted; }

# A gate main() over planted stages; `.planted` switches each scenario's bad case on.
run_main() { # STAGES-text FUNCTIONS-text ARGS…
    local stages="$1" fns="$2"
    shift 2
    bash -c 'source tools/gate.sh
STAGES="$1"
GATE_FIRST="" GATE_WEIGHTS=""
eval "$2"
shift 2
main "$@"' _ "$stages" "$fns" "$@" 2>&1
}

# G1: a failing stage among passing ones → every stage runs, rc 1, the failure named.
aggregate() {
    local out rc
    out="$(run_main $'\nok-stage probe\nmid-stage probe\nlate-stage probe\n' \
        'ok_stage() { return 0; }; mid_stage() { [[ ! -e .planted ]] || return 3; }; late_stage() { return 0; }' \
        --shard probe)"
    rc=$?
    printf '%s\n' "$out"
    [[ $rc -eq 0 ]] && return 0
    [[ $rc -eq 1 && "$out" == *"mid-stage rc=3"* && "$out" == *"late-stage rc=0"* &&
        "$out" == *"FAILED: mid-stage"* && "$out" == *"gate rc=1"* ]] && return 1
    return 0
}
with_build=0 probe gate-aggregate plant_marker "FAILED: mid-stage" aggregate

# G1: a stage that exits its process cannot end the run; several failures are all named.
exits() {
    local out rc
    out="$(run_main $'\nfirst probe\nleaver probe\nsecond probe\nlast probe\n' \
        'first() { [[ ! -e .planted ]] || return 4; }; leaver() { [[ ! -e .planted ]] || exit 9; }; second() { return 0; }; last() { [[ ! -e .planted ]] || return 5; }' \
        --shard probe)"
    rc=$?
    printf '%s\n' "$out"
    [[ $rc -eq 0 ]] && return 0
    [[ $rc -eq 1 && "$out" == *"leaver rc=9"* && "$out" == *"second rc=0"* &&
        "$out" == *"FAILED: first leaver last"* ]] && return 1
    return 0
}
with_build=0 probe gate-stage-exit plant_marker "FAILED: first leaver last" exits

# G1/G2: an invalid registry (undefined function, duplicate, shardless) fails before any stage
# runs, rc 2.
registry() {
    local out rc stages=$'\nok-stage probe\n'
    if [[ -e .planted ]]; then
        stages=$'\nok-stage probe\nghost-stage probe\nok-stage probe\nlonely\n'
    fi
    out="$(run_main "$stages" 'ok_stage() { return 0; }; lonely() { return 0; }')"
    rc=$?
    printf '%s\n' "$out"
    [[ $rc -eq 0 ]] && return 0
    [[ $rc -eq 2 && "$out" != *"=== "* ]] && return 2
    return 0
}
with_build=0 probe gate-registry plant_marker "has no function ghost_stage" registry

# G1: a run-phase knob naming no stage or a weight that is no whole GiB fails before any stage
# runs, rc 2.
weights() {
    local out rc knobs='GATE_FIRST=ok-stage GATE_WEIGHTS=ok-stage=2'
    [[ -e .planted ]] && knobs='GATE_FIRST=ghost-stage GATE_WEIGHTS="ghost-stage=2 ok-stage=0"'
    out="$(run_main $'\nok-stage probe\n' "ok_stage() { return 0; }; $knobs" --shard probe)"
    rc=$?
    printf '%s\n' "$out"
    [[ $rc -eq 0 ]] && return 0
    [[ $rc -eq 2 && "$out" != *"=== "* && "$out" == *"GATE_FIRST names no stage ghost-stage"* &&
        "$out" == *"entry ok-stage=0 is not"* ]] && return 2
    return 0
}
with_build=0 probe gate-weights plant_marker "GATE_WEIGHTS entry ghost-stage=2 is not <stage>=<GiB>" weights

# G1: a run-phase knob that is not a positive integer (stages at once, memory GiB) fails before any
# stage runs, rc 2 (control: both set).
knobs() {
    local out rc knobs='FVDEP_GATE_JOBS=2 FVDEP_GATE_MEMORY=1'
    [[ -e .planted ]] && knobs='FVDEP_GATE_JOBS=0 FVDEP_GATE_MEMORY=1'
    out="$(run_main $'\nok-stage probe\n' "ok_stage() { return 0; }; $knobs" --shard probe)"
    rc=$?
    printf '%s\n' "$out"
    [[ $rc -eq 0 ]] && return 0
    [[ $rc -eq 2 && "$out" != *"=== "* ]] && return 2
    return 0
}
with_build=0 probe gate-knobs plant_marker "FVDEP_GATE_JOBS + FVDEP_GATE_MEMORY (GiB) must be positive integers" knobs

# A probe part outside `--shard probes` (control: unset) or out of range there (control: 3/3)
# fails before any stage runs, rc 2: a stray part would pass a `probes` stage on a fraction of them.
part_knob() { # SHARD BAD-VALUE GOOD-VALUE (empty = unset)
    local out rc value="$3" stages=$'\nok-stage '"$1"$'\n'
    [[ -e .planted ]] && value="$2"
    if [[ -n $value ]]; then
        out="$(export FVDEP_PROBE_PART="$value"; run_main "$stages" "ok_stage() { return 0; }" --shard "$1")"
    else
        out="$(unset FVDEP_PROBE_PART; run_main "$stages" "ok_stage() { return 0; }" --shard "$1")"
    fi
    rc=$?
    printf '%s\n' "$out"
    [[ $rc -eq 0 ]] && return 0
    [[ $rc -eq 2 && "$out" != *"=== "* ]] && return 2
    return 0
}
part_shard() { part_knob lean 1/3 ""; }
with_build=0 probe gate-part-shard plant_marker "FVDEP_PROBE_PART=1/3: want k/3" part_shard
part_range() { part_knob probes 4/3 3/3; }
with_build=0 probe gate-part-range plant_marker "FVDEP_PROBE_PART=4/3: want k/3" part_range

# G2: an unknown shard → rc 2, no stage runs (control: a real shard).
usage() {
    local out rc shard=probe
    [[ -e .planted ]] && shard=nonesuch
    out="$(run_main $'\nok-stage probe\n' 'ok_stage() { return 0; }' --shard "$shard")"
    rc=$?
    printf '%s\n' "$out"
    [[ $rc -eq 0 ]] && return 0
    [[ $rc -eq 2 && "$out" != *"=== "* ]] && return 2
    return 0
}
with_build=0 probe gate-usage plant_marker "usage: tools/gate.sh" usage

# G5: each stage's verdict + wall-clock is final in the step ledger as it ends (a red row
# `unclassified`; tree = the graded file set, an untracked file included); an unwritable ledger
# fails the run, named.
plant_ledger() { rm -rf .gate && mkdir -p .gate/ledger.tsv; }
ledger_rows() {
    local out rc tree want
    printf 'untracked\n' >probe-untracked
    out="$(run_main $'\nok-stage probe\nred-stage probe\n' \
        'ok_stage() { return 0; }; red_stage() { return 3; }' --shard probe)"
    rc=$?
    printf '%s\n' "$out"
    git add -A && tree="$(git write-tree)" || return 1
    want="$tree"$'\tshard:probe\tok-stage\tgreen\t-\n'"$tree"$'\tshard:probe\tred-stage\tred\tunclassified'
    [[ $rc -eq 1 && "$out" == *"FAILED: red-stage"* && "$out" != *ledger* &&
        "$tree" != "$(git rev-parse 'HEAD^{tree}')" &&
        "$(head -n 1 .gate/ledger.tsv)" == $'date\ttree\tkind\tstep\tseconds\tverdict\tclass' &&
        "$(tail -n +2 .gate/ledger.tsv | cut -f2-4,6,7)" == "$want" ]] &&
        awk -F'\t' 'NR > 1 && !(NF == 7 && $1 ~ /^[0-9-]+T[0-9:]+Z$/ && $5 ~ /^[0-9]+\.[0-9]$/) {
            bad = 1 } END { exit bad }' .gate/ledger.tsv
}
with_build=0 probe gate-ledger plant_ledger "ledger: cannot append" ledger_rows

# G5: a gate killed mid-stage (SIGKILL: an OOM kill, a timeout, a lost connection end it no softer)
# leaves the row of the stage it stopped, which tools/gate-ledger.sh lists as unclassified + classifies;
# the stage ended before it keeps its verdict. The plant = a gate that writes no row at a stage's start.
# shellcheck disable=SC2016  # tools/gate.sh's own text
plant_ledger_start() { sed -i 's/^    ledger_start "$name"$/    :/; s/^    ledger_start "$1"$/    :/' tools/gate.sh; }
ledger_killed() {
    local i reds line
    rm -rf .gate
    # shellcheck disable=SC2016  # evaluated inside the run
    run_main $'\nok-stage probe\nstuck-stage probe\n' \
        'ok_stage() { return 0; }; stuck_stage() { printf "%s\n" "$BASHPID" >.gate/stuck; exec sleep 60; }
        FVDEP_GATE_JOBS=1; mkdir -p .gate; printf "%s\n" "$BASHPID" >.gate/pid' --shard probe >/dev/null &
    for ((i = 0; i < 300; i++)); do
        [[ -s .gate/stuck ]] && break
        sleep 0.1
    done
    kill -KILL "$(cat .gate/pid)" "$(cat .gate/stuck)"
    wait
    reds="$(bash tools/gate-ledger.sh)"
    printf 'after the kill, gate-ledger.sh lists: %s\n' "${reds:-no interrupted stage}"
    line="${reds%%:*}"
    [[ "$reds" == *$'\tstuck-stage\t-\tstarted\tunclassified' && "$reds" != *$'\n'* ]] || return 1
    awk -F'\t' '$4 == "ok-stage" && $6 == "green" && $7 == "-" { ok = 1 } END { exit !ok }' .gate/ledger.tsv || return 1
    bash tools/gate-ledger.sh classify "$line" gate && [[ -z "$(bash tools/gate-ledger.sh)" &&
        "$(bash tools/gate-ledger.sh summary)" == *$'\nstuck-stage\t1\t1\t0\t1\t0\t0\t0\t0.0\t0.0\t0.0'* ]]
}
with_build=0 probe gate-ledger-killed plant_ledger_start "lists: no interrupted stage" ledger_killed

# G5: what a stage said is on disk while the run goes on: a killed gate has not printed the block of a red
# stage that waits for the stage before it. The plant = a pool that keeps the output in a temporary directory.
# shellcheck disable=SC2016  # tools/gate.sh's own text
plant_output_lost() { sed -i 's|^    mkdir -p -- "$out"$|    out="$(mktemp -d)"|' tools/gate.sh; }
output_kept() {
    local i said
    rm -rf .gate && mkdir .gate
    # shellcheck disable=SC2016  # evaluated inside the run
    run_main $'\nstuck-stage probe\nred-stage probe\n' \
        'red_stage() { echo "why it is red"; return 1; }
        stuck_stage() { echo "as far as it came"; printf "%s\n" "$BASHPID" >.gate/stuck; exec sleep 60; }
        FVDEP_GATE_JOBS=2 FVDEP_GATE_MEMORY=2; printf "%s\n" "$BASHPID" >.gate/pid' --shard probe >.gate/said &
    for ((i = 0; i < 300; i++)); do
        [[ -s .gate/stuck ]] && grep -q $'\tred-stage\t.*\tred\t' .gate/ledger.tsv && break
        sleep 0.1
    done
    kill -KILL "$(cat .gate/pid)" "$(cat .gate/stuck)"
    wait
    grep 'why it is red' .gate/said && return 1
    said="$(cat .gate/out/stuck-stage .gate/out/red-stage 2>/dev/null)"
    printf 'after the kill, .gate/out holds: %s\n' "${said:-nothing}"
    [[ "$said" == $'as far as it came\nwhy it is red' ]]
}
with_build=0 probe gate-output-kept plant_output_lost "holds: nothing" output_kept

# G5: no place for the stages' output → each stage red, by name. The plant = a pool that gives up there: a
# green run in which no stage ran.
# shellcheck disable=SC2016  # tools/gate.sh's own text
plant_output_return() { sed -i 's|^    mkdir -p -- "$out"$|& \|\| return 1|' tools/gate.sh; }
output_blocked() {
    local out rc
    mkdir -p .gate && rm -rf .gate/out && : >.gate/out
    out="$(run_main $'\nok-stage probe\nmid-stage probe\n' 'ok_stage() { :; }; mid_stage() { :; }' --shard probe)"
    rc=$?
    rm -f .gate/out
    printf '%s\n' "$out"
    [[ $rc -eq 1 && "$out" == *$'\nFAILED: ok-stage mid-stage\n'* ]]
}
with_build=0 probe gate-output-blocked plant_output_return "gate rc=0" output_blocked

# G5: a stage that prints as it runs (here: any after a red build) leaves no file, an earlier run's included: a
# reader would take it for this run's. The plant = a start that leaves it.
# shellcheck disable=SC2016  # tools/gate.sh's own text
plant_output_stale() { sed -i '/^    rm -f -- "${ledger%\/\*}\/out\/$1"{,.time} /d' tools/gate.sh; }
output_stale() {
    local out left
    mkdir -p .gate/out && printf 'an earlier run\n' >.gate/out/late-stage
    out="$(run_main $'\nlean-build probe\nlate-stage probe\n' \
        'lean_build() { return 1; }; late_stage() { echo "this run"; }' --shard probe)"
    left="$(cat .gate/out/late-stage 2>/dev/null)"
    rm -f .gate/out/late-stage
    printf '%s\n.gate/out holds: %s\n' "$out" "${left:-nothing}"
    [[ "$out" == *$'\nthis run\nlate-stage rc=0'* && -z "$left" ]]
}
with_build=0 probe gate-output-stale plant_output_stale "holds: an earlier run" output_stale

# G7: two gates started at once on a host with vflab's workspace directory run one after the other: both
# green, the second says it waits. The plant = a gate that takes no lock (their stages overlap).
plant_host_lock() { sed -i 's/^    host_lock || exit 2$/    :/' tools/gate.sh; }
host_locked() {
    local h i out
    h="$(mktemp -d)" && mkdir -p "$h/gate/ws"
    for i in 1 2; do
        # shellcheck disable=SC2016  # evaluated inside the run
        (export HOME="$h" && unset FVDEP_GATE_HELD && run_main $'\nmarked-stage probe\n' \
            'marked_stage() { mkdir "$HOME/one" || { echo "two gates at once"; return 9; }; sleep 2; rmdir "$HOME/one"; }' \
            --shard probe) >"$h/$i" &
    done
    wait
    out="$(cat "$h/1" "$h/2")"
    rm -rf "$h"
    printf '%s\n' "$out"
    [[ "$(grep -c '^gate rc=0 ' <<<"$out")" == 2 && "$(grep -c 'waiting for it$' <<<"$out")" == 1 ]]
}
with_build=0 probe gate-host-lock plant_host_lock "two gates at once" host_locked

# tree-clean: a stage that writes into the graded file set fails the run, the file named; a stage
# writing an ignored path does not.
tree_written() {
    run_main $'\nwriter probe\ntree-clean probe\n' \
        'writer() { mkdir -p .gate; printf x >.gate/ignored-output; [[ ! -e .planted ]] || printf x >probe-written.txt; }' \
        --shard probe
}
with_build=0 probe tree-clean plant_marker "probe-written.txt" tree_written

# probe-harness: copy() without its maintenance settings, run_probe blind to the restore's rsync status
# (the gc-race unit's two fixes reverted in the copy's harness), every check weighing 1 + a pool blind to
# its memory budget + to the CPUs it gets → each named.
probe_harness_stage() { bash -c 'source tools/gate.sh; probe_harness'; }
plant_probe_harness() {
    # shellcheck disable=SC2016  # the plant's sed patterns name the harness's literal $dir + $?
    sed -i -e 's/ && git -C "\$dir" config gc\.auto 0 && git -C "\$dir" config maintenance\.auto false//' \
        -e 's/^    resynced=\$?$/    resynced=0/' -e 's/^    printf .%s. "\$max"$/    printf 1/' tools/gate-probe.sh
    sed -i -e 's/ && used + w <= budget))/))/' -e 's/^            cpu_look$/            :/' tools/first-fit.sh
}
with_build=0 probe probe-harness plant_probe_harness \
    $'a probe copy runs git\'s auto maintenance\na failed restore passed its probe\nthe pool passes its jobs or its memory budget\nitems at once: 0 1 3 1 1 8 8 + 3 3, want\na check weighs 1 1 1, want' probe_harness_stage

# G3: a stage whose pinned tool has no lock line fails; a changed cached tool binary is not used:
# fetch-tools reinstalls it from the verified download (the planted case fails if corrupt bytes
# survive).
shell_stage() { bash -c 'source tools/gate.sh; shell'; }
plant_no_shellcheck() { sed -i '/^shellcheck /d' tools/tools.lock; }
with_build=0 probe gate-missing-tool plant_no_shellcheck "no pinned tool matches linux-x86_64 shellcheck" shell_stage
cached_tool() {
    local before after recorded
    bash tools/fetch-tools.sh zizmor >/dev/null || return 1
    if [[ -e .planted ]]; then
        printf 'corrupt' >>.tools/bin/zizmor
        before="$(sha256sum .tools/bin/zizmor | cut -d' ' -f1)"
        bash tools/fetch-tools.sh zizmor >/dev/null || return 1
        after="$(sha256sum .tools/bin/zizmor | cut -d' ' -f1)"
        recorded="$(awk '{ print $3 }' .tools/bin/.zizmor.stamp)"
        if [[ "$after" != "$before" && "$after" == "$recorded" ]]; then
            printf 'corrupt cached binary replaced\n'
            return 1
        fi
    fi
    return 0
}
with_build=0 probe tool-identity plant_marker "corrupt cached binary replaced" cached_tool
# shellcheck disable=SC2016  # the planted script's `$1` is literal on purpose
plant_shell() { printf '#!/usr/bin/env bash\necho $1\n' >tools/probe-unquoted.sh; }
with_build=0 probe shellcheck plant_shell "SC2086" shell_stage

# python: both pinned scanners fire inside unannotated helpers; a missing config stays red.
python_stage() { bash -c 'source tools/gate.sh; python'; }
plant_python_lint() {
    printf 'def lint_probe():\n    return ruff_probe_missing_name\n' >tools/python-probe.py
}
plant_python_type() {
    printf 'import importlib.util\ndef type_probe():\n    spec = importlib.util.spec_from_file_location("probe", "probe.py")\n    return spec.loader\n' >tools/python-probe.py
}
plant_python_warning() {
    printf 'def warning_probe():\n    try:\n        int("invalid")\n    except (ValueError, UnicodeError):\n        pass\n' >tools/python-probe.py
}
plant_python_config() { plant_python_type; rm pyrefly.toml; }
plant_python_ruff_missing() { sed -i '/^ruff /d' tools/tools.lock; }
plant_python_pyrefly_missing() { sed -i '/^pyrefly /d' tools/tools.lock; }
with_build=0 probe python-ruff plant_python_lint "F821" python_stage
with_build=0 probe python-pyrefly plant_python_type "[missing-attribute]" python_stage
with_build=0 probe python-warning plant_python_warning "[unreachable-except-clause]" python_stage
with_build=0 probe python-config plant_python_config "pyrefly.toml" python_stage
with_build=0 probe python-ruff-missing plant_python_ruff_missing "no pinned tool matches linux-x86_64 ruff" python_stage
with_build=0 probe python-pyrefly-missing plant_python_pyrefly_missing "no pinned tool matches linux-x86_64 pyrefly" python_stage

# mutants: a mutant's anchor drifted in the runner's core + a credit script whose table is renamed →
# the script, the mutant + the file named; the script without a table named.
plant_mutant_drift() {
    sed -i 's/^  | \.roBind s d => \["--ro-bind", s, d\]$/  | .roBind src d => ["--ro-bind", src, d]/' tool/FvdepCore/Sandbox.lean
    sed -i 's/^MUTANTS = \[$/TABLE = [/' tests/library/mutants.py
}
with_build=0 probe mutants plant_mutant_drift \
    "tests/isolation/mutants.py: ROBIND: tool/FvdepCore/Sandbox.lean: anchor found 0 times
tests/library/mutants.py: no table MUTANTS to check" bash -c 'source tools/gate.sh; mutants'

# secrets: a planted credential-shaped token in an untracked file.
secrets_stage() { bash -c 'source tools/gate.sh; secrets'; }
# The token is derived at run time: a literal here would itself be a finding in this script.
plant_secret() {
    printf 'token = "ghp_%s"\n' "$(printf probe | sha256sum | head -c 36)" >probe-config.toml
}
with_build=0 probe secrets plant_secret "probe-config.toml" secrets_stage

# privacy: a label of the denylist in a committed file (another case) + in that commit's message → both
# named, by the stage + by tools/ci-gate.sh before any push, the label itself never printed; a host
# without a denylist = SKIP by name. The label is composed at run time: a literal here would be a hit.
privacy_label="$(printf 'Personal%s' Label)"
plant_label() {
    printf 'a note\nby %s\n' "${privacy_label^^}" >probe-note.txt
    git add probe-note.txt
    git -c user.name=probe -c user.email=probe@invalid commit -q -m "note of $privacy_label"
}
privacy_stage() {
    local out stage gate
    mkdir -p .gate && printf '# probe\n%s\n' "$privacy_label" >.gate/labels
    out="$(FVDEP_PRIVATE_LABELS="$PWD/.gate/none" bash -c 'source tools/gate.sh; privacy')" &&
        [[ $out == 'privacy: SKIP: no denylist on this host'* ]] || { printf 'no SKIP: %s\n' "$out"; return 1; }
    out="$(export FVDEP_PRIVATE_LABELS="$PWD/.gate/labels"
        bash -c 'source tools/gate.sh; privacy' 2>&1; printf 'stage rc %d\n' $?
        bash -c 'source tools/ci-gate.sh; ci_ready' 2>&1; printf 'ci_ready rc %d\n' $?)"
    printf '%s\n' "$out"
    [[ ${out,,} == *"${privacy_label,,}"* ]] || printf 'the label stays unprinted\n'
    stage="$(grep -c '^stage rc 0$' <<<"$out")" gate="$(grep -c '^ci_ready rc 0$' <<<"$out")"
    [[ $stage$gate == 11 ]]
}
with_build=0 probe privacy plant_label "privacy: probe-note.txt:2
privacy: commit 
ci-gate: nothing pushed (privacy check rc 1)
the label stays unprinted" privacy_stage

# vulns: an unlisted lockfile; a listed lockfile that does not exist; a listed lockfile pinning a
# package with published advisories (osv.dev).
vulns_stage() { bash -c 'source tools/gate.sh; vulns'; }
plant_unlisted() { mkdir -p probe && printf '# probe\n' >probe/Cargo.lock; }
plant_missing() { printf 'probe/uv.lock\n' >>tools/lockfiles.txt; }
plant_vulnerable() {
    mkdir -p probe
    cat >probe/package-lock.json <<'JSON'
{
  "name": "probe",
  "version": "1.0.0",
  "lockfileVersion": 3,
  "requires": true,
  "packages": {
    "": { "name": "probe", "version": "1.0.0", "dependencies": { "lodash": "4.17.15" } },
    "node_modules/lodash": {
      "version": "4.17.15",
      "resolved": "https://registry.npmjs.org/lodash/-/lodash-4.17.15.tgz",
      "integrity": "sha512-8xOcRHvCjnocdS5cpwXQXVzmmh5e5+saE2QGoeQmbKmRS6J3VQppPOIt0MpmE+O2jZlvQ+dANzPyUFWSjw+B54ug=="
    }
  }
}
JSON
    printf 'probe/package-lock.json\n' >>tools/lockfiles.txt
}
with_build=0 probe vulns-unlisted plant_unlisted "probe/Cargo.lock: lockfile not listed" vulns_stage
with_build=0 probe vulns-missing plant_missing "probe/uv.lock does not exist" vulns_stage
with_build=0 probe vulns-advisory plant_vulnerable "lodash" vulns_stage
# A vendored commit OSV lists as affected (libxml2 6c128fd5, OSS-Fuzz git ranges).
plant_vendor_vulnerable() {
    sed -i 's/"commit": "f557259007db9933442dde10aa995c1b00bd3446"/"commit": "6c128fd58a0e4641c23a345d413672494622db1b"/' \
        vendor/hacl-star/lock.json
}
with_build=0 probe vulns-vendor plant_vendor_vulnerable "OSV lists" vulns_stage

# workflows: zizmor + actionlint each fire on a planted defect.
workflows_stage() { bash -c 'source tools/gate.sh; workflows'; }
plant_zizmor() { sed -i '/^          persist-credentials: false$/d' .github/workflows/gate.yml; }
plant_actionlint() { sed -i 's/^    runs-on: ubuntu-26.04$/    runs-on: ubuntu-26.04\n    timeout-minutes: soon/' .github/workflows/codeql.yml; }
with_build=0 probe workflows-zizmor plant_zizmor "artipacked" workflows_stage
with_build=0 probe workflows-actionlint plant_actionlint "timeout-minutes" workflows_stage

# imports: a library module importing `Lean`; a tool module importing a foreign package; preview:
# a library module importing the preview tree.
plant_lib_import() { sed -i '1i import Lean' Fvdep/Version.lean; }
plant_tool_import() { sed -i '1i import Mathlib' tool/FvdepCore/Cli.lean; }
plant_preview() { sed -i '1i import FvdepPreview' Fvdep.lean; }
with_build=0 probe imports-library plant_lib_import "Fvdep/Version.lean:1: import Lean" bash tools/check-imports.sh imports
with_build=0 probe imports-tool plant_tool_import "tool/FvdepCore/Cli.lean:1: import Mathlib" bash tools/check-imports.sh imports
# The audit tree reaches the build through the ledger alone: a shipped module + the test driver
# importing it.
plant_audit_shipped() { sed -i '1i import FvdepAudit.Json.Spec' tool/FvdepCore/Json.lean; }
plant_audit_test() { sed -i '1i import FvdepAudit.Json.Spec' tool/Tests.lean; }
with_build=0 probe imports-audit-shipped plant_audit_shipped "tool/FvdepCore/Json.lean:1: import FvdepAudit.Json.Spec" \
    bash tools/check-imports.sh imports
with_build=0 probe imports-audit-test plant_audit_test "tool/Tests.lean:1: import FvdepAudit.Json.Spec" \
    bash tools/check-imports.sh imports
# The dev driver library (U3 F6) never enters a shipped module.
plant_dev_shipped() { sed -i '1i import FvdepDev.Sys' tool/FvdepIO/Run.lean; }
with_build=0 probe imports-dev-shipped plant_dev_shipped "tool/FvdepIO/Run.lean:1: import FvdepDev.Sys" \
    bash tools/check-imports.sh imports
with_build=0 probe preview plant_preview "Fvdep.lean:1: import FvdepPreview" bash tools/check-imports.sh preview
# A module whose name only starts like an allowed root (the `\.`-in-awk-v regression).
plant_prefix() { sed -i '1i import FvdepPlanted' FvdepPreview.lean; }
with_build=0 probe imports-prefix plant_prefix "FvdepPreview.lean:1: import FvdepPlanted" bash tools/check-imports.sh imports
plant_preview_proofs() { sed -i '1i import FvdepProofs' FvdepPreview.lean; }
with_build=0 probe imports-preview-proofs plant_preview_proofs "FvdepPreview.lean:1: import FvdepProofs" \
    bash tools/check-imports.sh imports
plant_proofs_outside() { sed -i '1i import Mathlib' FvdepProofs.lean; }
with_build=0 probe imports-proofs plant_proofs_outside "FvdepProofs.lean:1: import Mathlib" \
    bash tools/check-imports.sh imports

# lean-style: a tab in a Lean source; a misformatted declaration lean-fmt would rewrite + an import
# out of byte order in another file (a lint finding), named in the same run.
plant_tab() { printf '\t-- tab\n' >>Fvdep/Version.lean; }
plant_misformat() {
    printf '\ndef probeFormat(x:Nat):Nat:=x+1\n' >>Fvdep/Version.lean
    sed -i -e '/^import Fvdep\.Registry\.Notices$/d' \
        -e 's/^import Fvdep\.Registry\.Removed$/&\nimport Fvdep.Registry.Notices/' Fvdep.lean
}
lean_style_stage() { bash -c 'source tools/gate.sh; lean_style'; }
probe lean-style plant_tab ": tab" lean_style_stage
probe lean-fmt plant_misformat "Version.lean
FMT005" lean_style_stage

# fanout: a missing shard; a disabled gate step; a masked one; SHARD unbound; fail-fast on.
fanout_stage() { bash -c 'source tools/gate.sh; fanout'; }
plant_matrix() {
    sed -i 's/^\( *shard: \)\[.*\]$/\1[lean, checks]/' .github/workflows/gate.yml
}
with_build=0 probe fanout-shards plant_matrix "matrix shards" fanout_stage
plant_disabled() {
    sed -i 's/^\(      - name: Run the gate shard\)$/\1\n        if: false/' .github/workflows/gate.yml
}
with_build=0 probe fanout-disabled plant_disabled "unconditional, unmasked" fanout_stage
plant_masked() {
    sed -i 's/^\(      - name: Run the gate shard\)$/\1\n        continue-on-error: true/' .github/workflows/gate.yml
}
with_build=0 probe fanout-masked plant_masked "unconditional, unmasked" fanout_stage
# shellcheck disable=SC2016  # the workflow's expression is literal on purpose
plant_unbound() { sed -i '/^      SHARD: \${{ matrix.shard }}$/d' .github/workflows/gate.yml; }
with_build=0 probe fanout-unbound plant_unbound "SHARD bound" fanout_stage
plant_failfast() { sed -i 's/^      fail-fast: false$/      fail-fast: true/' .github/workflows/gate.yml; }
with_build=0 probe fanout-failfast plant_failfast "fail-fast false" fanout_stage
# fanout, job `probes`: its probes step removed → the job no longer runs the probes shard.
plant_probes_job() { sed -i '/^        run: bash tools\/gate.sh --shard probes$/d' .github/workflows/gate.yml; }
with_build=0 probe fanout-probes-job plant_probes_job "job probes needs gate" fanout_stage
# fanout, the probe parts: a part dropped from the probes matrix; a part excluded from it; a shard
# excluded from the gate matrix; a part function that leaves the first probe in no part.
plant_parts() { sed -i 's/^        part: \[1, 2, 3\]$/        part: [1, 2]/' .github/workflows/gate.yml; }
with_build=0 probe fanout-parts plant_parts "its 3 parts" fanout_stage
plant_part_exclude() {
    sed -i 's/^\(        part: \[1, 2, 3\]\)$/\1\n        exclude:\n          - part: 2/' .github/workflows/gate.yml
}
with_build=0 probe fanout-part-exclude plant_part_exclude "matrix part = 1..3" fanout_stage
plant_shard_exclude() {
    sed -i 's/^\(        shard: \[.*\]\)$/\1\n        exclude:\n          - shard: oracle/' .github/workflows/gate.yml
}
with_build=0 probe fanout-shard-exclude plant_shard_exclude "no include/exclude" fanout_stage
# shellcheck disable=SC2016
plant_part_of() { sed -i '/^part_of() {/a\    (($1 == 0)) && { echo 0; return; }' tools/gate-probe.sh; }
with_build=0 probe fanout-partition plant_part_of "do not hold every probe exactly once" fanout_stage

# marks: a keyed stage's green mark from another input closure → `marks` refuses it, named (the
# probes job's input: the run shards' marks).
plant_stale_mark() { printf 'stale\n' >.gate/index.green; }
with_build=0 probe marks plant_stale_mark "marks: index holds a mark of another input closure" \
    bash -c 'source tools/gate.sh; marks'

# deps: a pinned tool without a dependency-table row.
plant_tool() {
    printf 'planted 1.0.0 linux-x86_64 %064d https://github.com/planted/planted/releases/download/v1.0.0/planted.tar.gz\n' 0 \
        >>tools/tools.lock
}
with_build=0 probe deps plant_tool "planted has no row" python3 -I tools/check-deps.py
plant_vendor_upstream() {
    sed -i 's#"upstream": "https://github.com/hacl-star/hacl-star"#"upstream": "https://github.com/planted/vendored"#' \
        vendor/hacl-star/lock.json
}
with_build=0 probe deps-vendor plant_vendor_upstream "planted/vendored has no row" python3 -I tools/check-deps.py
plant_afl_upstream() { sed -i 's#github.com/AFLplusplus/AFLplusplus/#github.com/planted/fuzzer/#' tools/afl.lock; }
with_build=0 probe deps-afl plant_afl_upstream "planted/fuzzer has no row" python3 -I tools/check-deps.py

# vendor: one changed byte, a locked file missing, an unlocked file beside the locked ones.
vendor_stage() { bash -c 'source tools/gate.sh; vendor'; }
plant_vendor_byte() { printf 'x' >>vendor/hacl-star/dist/gcc-compatible/Hacl_Hash_SHA2.h; }
plant_vendor_missing() { rm vendor/hacl-star/dist/LICENSE.txt; }
plant_vendor_extra() { printf 'int planted;\n' >vendor/hacl-star/dist/gcc-compatible/planted.c; }
with_build=0 probe vendor-byte plant_vendor_byte "Hacl_Hash_SHA2.h sha256 differs" vendor_stage
with_build=0 probe vendor-missing plant_vendor_missing "dist/LICENSE.txt missing" vendor_stage
with_build=0 probe vendor-extra plant_vendor_extra "planted.c not in" vendor_stage
# vendor-upstream: a commit-only bump to d826c0c9 (its Hacl_Hash_SHA2.c predates the locked one).
plant_vendor_commit() {
    sed -i 's/"commit": "f557259007db9933442dde10aa995c1b00bd3446"/"commit": "d826c0c9fb494f9476aa3449d7a62412fb5be7d6"/' \
        vendor/hacl-star/lock.json
}
with_build=0 probe vendor-upstream plant_vendor_commit "no longer yields the locked bytes" \
    bash -c 'source tools/gate.sh; vendor_upstream'

# renovate: a manager that stops matching; a half-applied version bump; a greedy Lake manager that
# fuses two packages into one match (the two-package fixture catches it).
plant_manager() { sed -i 's/leanprover\/lean4:v(?<currentValue>/leanprover\/lean5:v(?<currentValue>/' renovate.json; }
with_build=0 probe renovate-extract plant_manager "lean-toolchain: extracted" python3 -I tools/check-renovate.py
plant_halfbump() { sed -i 's/^\(zizmor\) \([0-9.]*\) /\1 99.0.0 /' tools/tools.lock; }
with_build=0 probe renovate-repin plant_halfbump "re-pin with tools/pin-tool.sh zizmor 99.0.0" \
    python3 -I tools/check-renovate.py
plant_lake_manager() { sed -i 's/\*?\\"name\\"/*\\"name\\"/' renovate.json; }
with_build=0 probe renovate-lake plant_lake_manager "tests/renovate/lake-manifest.json: extracted" \
    python3 -I tools/check-renovate.py
plant_vendor_manager() { sed -i 's/\\"commit\\"/\\"comit\\"/' renovate.json; }
with_build=0 probe renovate-vendor plant_vendor_manager "vendor/hacl-star/lock.json: extracted" \
    python3 -I tools/check-renovate.py
plant_afl_manager() { sed -i 's/) source /) sauce /' renovate.json; }
with_build=0 probe renovate-afl plant_afl_manager "tools/afl.lock: extracted" python3 -I tools/check-renovate.py
plant_afl_halfbump() { sed -i -E 's/^(\S+) \S+ source /\1 9.99c source /' tools/afl.lock; }
with_build=0 probe renovate-afl-repin plant_afl_halfbump "re-pin with tools/fuzz.sh pin 9.99c" \
    python3 -I tools/check-renovate.py

# meta: version disagreement; an unquoted rule `paths:` entry; one matching no file; a Lake target
# the gate never builds; the library's option list differing between the root lakefile +
# `FvdepCore.Build`.
meta_stage() { bash -c 'source tools/gate.sh; meta'; }
plant_version() {
    sed -i 's/^def version : String := ".*"$/def version : String := "9.9.9"/' Fvdep/Version.lean
}
with_build=0 probe meta-version plant_version 'version "9.9.9" !=' meta_stage
plant_rule() {
    mkdir -p .claude/rules
    printf -- '---\npaths:\n  - Fvdep/**\n---\n\n# planted\n' >.claude/rules/planted.md
}
with_build=0 probe meta-frontmatter plant_rule "paths entry is not a quoted glob" meta_stage
plant_glob() {
    mkdir -p .claude/rules
    printf -- '---\npaths:\n  - "Fvdep/Planted/**"\n---\n\n# planted\n' >.claude/rules/planted.md
}
with_build=0 probe meta-globs plant_glob 'paths entry "Fvdep/Planted/**" matches no file' meta_stage
plant_target() {
    printf '\nlean_lib FvdepPlanted\n' >>lakefile.lean
    printf '\nlean_lib StepsPlanted\n' >>steps/lakefile.lean
}
with_build=0 probe meta-targets plant_target "FvdepPlanted
StepsPlanted" meta_stage
plant_options() { sed -i 's/, ("warningAsError", "true")//' tool/FvdepCore/Build.lean; }
with_build=0 probe meta-options plant_options "!= FvdepCore.Build.libraryOptions" meta_stage

# unchanged: a recorded digest of one 1.0.0 surface planted → that case fails, named (one case, no step).
plant_unchanged() { sed -i '/ show\.semver\.parse\/json$/s/^......../00000000/' tests/unchanged/expected.sha256; }
probe unchanged plant_unchanged "FAIL show.semver.parse" \
    env FVDEP_UNCHANGED_CASE=show.semver.parse bash -c 'source tools/gate.sh; unchanged'

# statements-suite: a case that wants another obligation fails, named (one case, no build).
plant_statements_case() { sed -i 's/"oneResult"/"oneResults"/' tests/statements/contracts.py; }
probe statements-suite plant_statements_case "FAIL form.versions" \
    env FVDEP_STATEMENTS_CASE=form.versions bash -c 'source tools/gate.sh; statements_suite'

# lean-test: the committed verification profile differs by one byte → the case reading it fails,
# named (one case: no rebuild).
plant_lean_test() { printf ' ' >>docs/verification-profile.json; }
probe lean-test plant_lean_test "FAIL judge V2: " \
    env FVDEP_TEST_ONLY="judge V2: " bash -c 'source tools/gate.sh; lean_test'

# spec: a spec missing its Phase section.
plant_spec() { sed -i '/^## Phase/,$d' .agent/spec.md; }
with_build=0 probe spec plant_spec "spec-lint:" bash -c 'source tools/gate.sh; spec'

# coverage: docs/verification.md one byte off the ledger's rendering → the `doc` finding.
plant_doc_drift() { sed -i '1s/^/x/' docs/verification.md; }
probe coverage plant_doc_drift "ledger: root: doc:" bash -c 'source tools/gate.sh; coverage'

# coverage, L7's claim side: a claim-side definition's body edited, every term + proof beside it
# unchanged → the statements resting on it render another hash.
plant_claim_side() {
    sed -i '/^def KernelSpec /{n;s/:= \(.*\)$/:= (fun x => x) (\1)/}' tool/FvdepCore/Evidence.lean
}
probe coverage-claim-side plant_claim_side "ledger: root: doc:" bash -c 'source tools/gate.sh; coverage'

# coverage, U6 Q2's freeze: a table atom added under the same profile id → the `freeze` finding.
plant_freeze() {
    sed -i 's/rule "Lean.Parser.Command.open" \["open"\],/rule "Lean.Parser.Command.open" ["open", "probe"],/' \
        tool/FvdepCore/Profile/Table.lean
    # U7 V3 (one coverage run, both freezes): a K2 text drifts under the verification profile's id
    sed -i 's/^def nanodaReject : String := "Error: export file declares unpermitted axiom"$/def nanodaReject : String := "Error: export file declares unpermitted axiom!"/' \
        tool/FvdepCore/Judge/Kernel.lean
    # U7 B·T T2 (the same coverage run): an id renamed in `fvdep trust`'s shipped reasons
    sed -i 's/^    ("os", /    ("os-probe", /' tool/FvdepCore/Trust.lean
    # U9 S9 (the same coverage run): a byte appended to an embedded shim source alone — fires only
    # where Lake rebuilds `FvdepCore.CLib.Shim` from `c/clib/` (`FvdepShim`'s `needs`) + the
    # coverage key holds `c/clib/`
    printf '/* probe */\n' >>c/clib/fvdep_stub.c
    # U21 W6 (the same coverage run): the same for the WebAssembly runtime's `c/wasm/`
    # (`FvdepWasm`'s `needs`)
    printf '/* probe */\n' >>c/wasm/memory.c
}
probe coverage-freeze plant_freeze \
    $'ledger: profile: freeze:\nledger: verification: freeze:\nledger: trust: ids:\nledger: clib: freeze: ../docs/clib-freeze.txt records\nledger: wasm: freeze: ../docs/wasm-freeze.txt records' \
    bash -c 'source tools/gate.sh; coverage'

# fvdep-ledger, a frozen identity's claim entry naming no constant (a claim renamed away would drop
# out of its digest unseen) → its own finding before any digest; the record print alone (seconds).
plant_freeze_claims() {
    sed -i 's/CLibClaims\.clibPinExact\]/CLibClaims.clibPinExactX]/' tool/FvdepLedger/Freeze.lean
}
probe ledger-freeze-claims plant_freeze_claims \
    'ledger: clib: freeze: claims FvdepLedger.Rows.CLibClaims.clibPinExactX name no constant' \
    bash -c 'cd tool && lake build -q FvdepLedger && lake exe fvdep-ledger --cfreeze-print'

# V3 over the shared package (U7 K6): a body of `fvaRecheck` changed where Lake built it, its names,
# tag + commit kept, every proof beside it green → the verification digest is no longer the record's.
plant_recheck() {
    sed -i 's|s!"fvaRecheck/|s!"fvaRecheck-probe/|' \
        tool/.lake/packages/fvaRecheck/fvaRecheck/FvaRecheck/Run.lean
}
probe ledger-recheck-freeze plant_recheck '> fvdep/verification/' \
    bash -c 'cd tool && lake build -q FvdepLedger && lake exe fvdep-ledger --vfreeze-print | diff ../docs/verification-freeze.txt -'

# coverage, extra roots: a further executable's entry not shaped `fun a => interpreter (plan a)`
# (one root per shipped executable, U2 L1 + L4; the helper's root bent to `Cli.plan`) → the `root`
# finding naming it.
# shellcheck disable=SC2016  # Lean's double-backtick names are literal on purpose
plant_extra_root() {
    sed -i 's/^      \[{  main := ``FvdepIO.Step.main$/      [{  main := ``Cli.plan/' \
        tool/FvdepLedger/Rows.lean
}
probe coverage-extra-root plant_extra_root 'FvdepCore.Cli.plan is not `fun a =>' \
    bash -c 'source tools/gate.sh; coverage'

# coverage, extra roots' reach: a definition an extra root alone reaches, outside every row's
# subject (U2 L2 over every root), + one reached through a partial definition's body alone → the
# `uncovered` finding naming each.
# shellcheck disable=SC2016  # Lean's double-backtick names are literal on purpose
plant_extra_reach() {
    printf '\n%s\n%s\n%s\n%s\n\n%s\n' \
        'def probeHidden (args : List String) : List String := "probe" :: args' \
        'partial def probeLoop (args : List String) : List String :=' \
        '  if args.length < 2 then probeHidden args else probeLoop args.tail' \
        'def probePlan (args : List String) := FvdepCore.Cli.plan (probeLoop args)' \
        'def probeMain (args : List String) : IO UInt32 := FvdepIO.execute (probePlan args)' \
        >>tool/Main.lean
    # The extra roots list's close (before the next field, `steps`), whichever root is last: an
    # anchor on the last entry's text went stale when a root was appended (a silent non-plant).
    perl -0pi -e 's/ \}\]\n    steps :=/ },\n        { main := ``probeMain, interpreter := ``FvdepIO.execute, plan := ``probePlan }]\n    steps :=/' \
        tool/FvdepLedger/Rows.lean
}
probe coverage-extra-reach plant_extra_reach \
    $'uncovered: probePlan: reachable\nuncovered: probeHidden: reachable' \
    bash -c 'source tools/gate.sh; coverage'

# coverage, sandbox steps (U2 L1 + L2 + L4: a step's program = shipped source), one plant per check,
# combined into two probes (each coverage run = the checker's ≈ 5 GiB environment + the replay: one
# probe per check took CI's lean shard past 40 min): an instance of a step's class outside every row
# (the `Int` conversions' row dropped) → `uncovered`; a listed class that is no class of the step's
# modules → `step`; `noCaller "step"` on a subject outside every step's reach → `nocaller`; `call` =
# the function itself (not the driver's definition naming it) → `step`; then a driver no root
# reaches + `embedded` of another type → `step` each (an `embedded` that does not decode leaves the
# module checks unrun: `call` stays in the first group).
# shellcheck disable=SC2016  # Lean's double-backtick names are literal on purpose
plant_step_instance() {
    # The row's name wherever the formatter breaks the list's lines (a line-start anchor moves
    # with every row added before it).
    perl -0pi -e 's/\bwireNativeIntRow,\s+//' tool/FvdepLedger/Rows.lean
}
# shellcheck disable=SC2016
plant_step_driver() {
    sed -i 's/^      \[{  driver := ``FvdepCore.Oracle.Driver.driverText$/      [{  driver := ``FvdepCore.Oracle.Wire.answer/' \
        tool/FvdepLedger/Rows.lean
}
# shellcheck disable=SC2016
plant_step_class() {
    sed -i 's/^            \[``FvdepCore.Oracle.Wire.Native, /            [``FvdepCore.Protocol.Val, ``FvdepCore.Oracle.Wire.Native, /' \
        tool/FvdepLedger/Rows.lean
}
# shellcheck disable=SC2016
plant_step_nocaller() {
    perl -0pi -e 's/(subject := ``FvdepCore\.Oracle\.Driver\.driverText\n    path := \[\]\n    noCaller := )"support"/$1"step"/' \
        tool/FvdepLedger/Rows.lean
}

# shellcheck disable=SC2016
plant_step_embedded() {
    sed -i 's/^          embedded := ``FvdepCore.Oracle.Driver.embedded$/          embedded := ``FvdepCore.Oracle.Driver.typesText/' \
        tool/FvdepLedger/Rows.lean
}
# shellcheck disable=SC2016
plant_step_call() {
    sed -i 's/^          call := ``FvdepCore.Oracle.Driver.call$/          call := ``FvdepCore.Oracle.Wire.answer/' \
        tool/FvdepLedger/Rows.lean
}
# + U27 L1 (the same run): a function that ships as its C loses its statement.
# shellcheck disable=SC2016
plant_step_statement() {
    perl -0pi -e 's/\(``WasmNumberClaims\.imulExact,\s+``FvdepAudit\.Wasm\.Number\.Proof\.imul_exact\),\s+//' \
        tool/FvdepLedger/Rows.lean
}
plant_step() {
    plant_step_instance && plant_step_class && plant_step_nocaller && plant_step_call && plant_step_statement
}
probe coverage-step plant_step $'uncovered: FvdepCore.Oracle.Wire.intNative: reachable\nFvdepCore.Protocol.Val: no class of the step\'s modules\nstep: FvdepCore.Oracle.Driver.driverText inside no step\'s modules\nFvdepCore.Oracle.Driver.driverText never reads FvdepCore.Oracle.Wire.answer\nemitted: FvdepCore.Wasm.Number.imul: in no statement' \
    bash -c 'source tools/gate.sh; coverage'
plant_step_binding() { plant_step_driver && plant_step_embedded; }
probe coverage-step-binding plant_step_binding $'FvdepCore.Oracle.Wire.answer: no root reaches the step\'s driver\nFvdepCore.Oracle.Driver.typesText: not a List (Lean.Name × String) definition' \
    bash -c 'source tools/gate.sh; coverage'

# ledger-suite: a negative case whose expected rc is flipped fails the suite, named (one case).
plant_case_flip() {
    awk -F'\t' -v OFS='\t' '$1 == "T5" { $4 = 0 } 1' tests/ledger/cases.tsv >cases.tmp &&
        mv cases.tmp tests/ledger/cases.tsv
}
probe ledger-suite plant_case_flip "FAIL T5" \
    env FVDEP_LEDGER_ONLY=T5 bash -c 'source tools/gate.sh; ledger_suite'

# codec-suite + manifest-suite: a driver harness answering one case wrong fails it, named (stage
# function, one case; codec's S cases run whole).
plant_codec_harness() { sed -i 's/toString maxDepth$/toString (maxDepth + 1)/' tests/codec/CodecHarness.lean; }
with_suites=1 probe codec-suite plant_codec_harness "FAIL J.limits" \
    env FVDEP_CODEC_CASE=J.limits bash -c 'source tools/gate.sh; codec_suite'
plant_manifest_driver() { sed -i 's/toJson maxBytes)\]$/toJson (maxBytes + 1))]/' tests/manifest/Driver.lean; }
with_suites=1 probe manifest-suite plant_manifest_driver "FAIL T.maxBytes" \
    env FVDEP_MANIFEST_CASE=T.maxBytes bash -c 'source tools/gate.sh; manifest_suite'

# library-suite: its reference encoder dropping the padding fails the 1-byte encodings, named (the
# RFC 4648 vectors are literals: a reference plant reaches the exhaustive + generated cases alone).
plant_library_reference() {
    sed -i 's/^    chars += \["="\] \* ((-len(chars)) % 4)$/    chars += []/' tests/library/reference.py
}
with_suites=1 probe library-suite plant_library_reference "FAIL A.b64.exhaustive.1.encode" \
    env FVDEP_LIBRARY_CASE=A.b64.exhaustive.1.encode bash -c 'source tools/gate.sh; library_suite'

# library-suite's conformance trial (contract U4 A8): an axiom in a trial proof fails its build
# (Conformance.Audit), named.
plant_conformance_axiom() {
    sed -i 's/^  funext encode_list$/  (fun _ => funext encode_list) trialPlant/
s/^theorem encode_eq /axiom trialPlant : True\n\n&/' \
        tests/library/conformance/Conformance/Proof/Encode.lean
}
with_suites=1 probe library-conformance plant_conformance_axiom "encode_eq rests on" \
    env FVDEP_LIBRARY_CASE=A.b64.vector.0.std.encode bash -c 'source tools/gate.sh; library_suite'

# index-suite: a decode case expecting a refusal of a valid index fails, named (one dev-driver case:
# no fixture library is built).
plant_index_case() {
    sed -i 's/^    case("roundtrip.full", base)$/    case("roundtrip.full", base, "planted")/' \
        tests/index/driver_cases.py
}
with_suites=1 probe index-suite plant_index_case "FAIL C11.roundtrip.full" \
    env FVDEP_INDEX_CASE=C11.roundtrip.full bash -c 'source tools/gate.sh; index_suite'

# fuzz-replay: the json target panics on one committed input ⇒ the replay aborts naming it (the
# harness's LEAN_ABORT_ON_PANIC turns a Lean panic into the abort the engine counts).
plant_fuzz_panic() {
    sed -i 's/^  | .ok v =>$/  | .ok v => if v == .str "fvdep-probe" then panic! "planted" else/' \
        tool/FvdepFuzz/Json.lean
    printf '"fvdep-probe"' >tests/fuzz/json-decode/probe-planted
}
probe fuzz-replay plant_fuzz_panic "probe-planted" \
    env FVDEP_FUZZ_TARGET=json-decode bash -c 'source tools/gate.sh; fuzz_replay'

# fuzz-replay: an input past the replay's per-input CPU bound fails, named (the harness spins 1.5 s of
# CPU on one committed input before the target runs: the bound belongs to the replay).
plant_fuzz_slow() {
    sed -i 's|^#include <string.h>$|#include <string.h>\n#include <time.h>|' tests/fuzz/lean.c
    sed -i 's|^    input = data;$|    if (size == 10 \&\& memcmp(data, "probe-slow", 10) == 0) {\n        struct timespec a, b;\n        clock_gettime(CLOCK_PROCESS_CPUTIME_ID, \&a);\n        do clock_gettime(CLOCK_PROCESS_CPUTIME_ID, \&b);\n        while ((b.tv_sec - a.tv_sec) * 1000 + (b.tv_nsec - a.tv_nsec) / 1000000 < 1500);\n    }\n    input = data;|' tests/fuzz/lean.c
    printf 'probe-slow' >tests/fuzz/json-decode/probe-slow
}
probe fuzz-replay-bound plant_fuzz_slow "rc 3 at tests/fuzz/json-decode/probe-slow
past the replay bound of 1000 ms" env FVDEP_FUZZ_TARGET=json-decode bash -c 'source tools/gate.sh; fuzz_replay'

# fuzz-replay: an input that blocks (no CPU spent) past the replay's wall bound fails, named (the
# harness sleeps 5 s on one committed input; the plant lowers the wall bound's 60 s floor to 2 s).
plant_fuzz_block() {
    sed -i 's|^    double wall = bound \* 10 < 60000 ? 60000 : bound \* 10;$|    double wall = 2000;|' tests/fuzz/replay.c
    sed -i 's|^#include <string.h>$|#include <string.h>\n#include <unistd.h>|' tests/fuzz/lean.c
    sed -i 's|^    input = data;$|    if (size == 11 \&\& memcmp(data, "probe-block", 11) == 0) sleep(5);\n    input = data;|' tests/fuzz/lean.c
    printf 'probe-block' >tests/fuzz/json-decode/probe-block
}
probe fuzz-replay-wall plant_fuzz_block "rc 3 at tests/fuzz/json-decode/probe-block
past the replay's wall bound of 2000 ms" env FVDEP_FUZZ_TARGET=json-decode bash -c 'source tools/gate.sh; fuzz_replay'

# sys-suite: the dev driver naming one op's record wrong fails that op's records case, named.
plant_sys_driver() { sed -i 's/report "syncdir"/report "syncDir"/' tool/FvdepDev/Sys.lean; }
with_suites=1 probe sys-suite plant_sys_driver "FAIL F.records.syncdir" \
    env FVDEP_SYS_CASE=F.records.syncdir bash -c 'source tools/gate.sh; sys_suite'

# sandbox-suite: a D2 case expecting another code for a child's SIGTERM fails, named (one case).
plant_sandbox_case() {
    sed -i 's/signal.SIGTERM)"), "exited 143")/signal.SIGTERM)"), "exited 144")/' tests/sandbox/run.py
}
probe sandbox-suite plant_sandbox_case "FAIL R.signal" \
    env FVDEP_SANDBOX_CASE=R.signal bash -c 'source tools/gate.sh; sandbox_suite'

# oracle-suite: a help case expecting another exit code fails, named (one case, no fixture build).
plant_oracle_case() {
    sed -i 's/result = c.unread_input(\[str(BIN), \*spell\]).code(0)/result = c.unread_input([str(BIN), *spell]).code(1)/' \
        tests/oracle/protocol_cases.py
}
probe oracle-suite plant_oracle_case "FAIL O.help" \
    env FVDEP_ORACLE_CASE=O.help bash -c 'source tools/gate.sh; oracle_suite'

# judge-suite: a case expecting another verdict line fails, named (one case: semver.parse, the
# fastest).
plant_judge_case() {
    sed -i "s/PROVEN \$id@1.0.0 \$impl/PROVEN \$id@9.9.9 \$impl/" tests/judge/run.sh
}
probe judge-suite plant_judge_case "FAIL E.fn.parse" \
    env FVDEP_JUDGE_CASE=E.fn.parse bash -c 'source tools/gate.sh; judge_suite'

# workflow-suite: a case expecting another refusal line fails, named (one case, no build).
plant_workflow_case() {
    sed -i 's/is not a module of fvdep.toml\\n/is no module of fvdep.toml\\n/' tests/workflow/cases.py
}
probe workflow-suite plant_workflow_case "FAIL W.absent" \
    env FVDEP_WORKFLOW_MAIN=W.absent FVDEP_WORKFLOW_CASE=- bash -c 'source tools/gate.sh; workflow_suite'
# workflow-suite-blind: tester-11's merged groups run (MAIN's side off): a flipped expected code
# fails its case, named.
plant_workflow_blind() {
    sed -i 's/^    check_early(ctx, "no_project")\.line(MISSING, error=True)$/    check_early(ctx, "io").line(MISSING, error=True)/' \
        tests/workflow/run.py
}
probe workflow-suite-blind plant_workflow_blind "FAIL check.no-project.search" \
    env FVDEP_WORKFLOW_MAIN=- bash -c 'source tools/gate.sh; workflow_suite'

# profiles-suite: a merged schema case expecting another pointer fails, named (one case, decode only).
plant_profiles_case() {
    sed -i 's#refused: duplicate_key /profiles/0/area#refused: duplicate_key /profiles/0/areas#' \
        tests/profiles/schema_cases.py
}
probe profiles-suite plant_profiles_case "FAIL schema.duplicate-key" \
    env FVDEP_PROFILES_CASE=schema.duplicate-key bash -c 'source tools/gate.sh; profiles_suite'

# updates-suite: a merged feed case expecting another result line fails, named (one case: one small
# fixture library's index build).
plant_updates_case() {
    sed -i 's#\.code(0)\.stdout("index\.json is current")#.code(0).stdout("index.json is old")#' \
        tests/updates/cases_feed.py
}
probe updates-suite plant_updates_case "FAIL feed.check-current" \
    env FVDEP_UPDATES_CASE=feed.check-current bash -c 'source tools/gate.sh; updates_suite'

# scan-suite: the no-lock-file case expecting another tail fails, named (one case, no build).
plant_scan_case() {
    sed -i 's#uv\.lock or lake-manifest\.json\."#uv.lock or lake.json."#' tests/scan/command_cases.py
}
probe scan-suite plant_scan_case "FAIL errors.no-lockfile" \
    env FVDEP_SCAN_CASE=errors.no-lockfile bash -c 'source tools/gate.sh; scan_suite'

# growth-suite: the schema-first case expecting another cause fails, named (one case, no build).
plant_growth_case() {
    sed -i 's#^    state_refusal(c, end, names="/attempts/0/end bad_value")$#    state_refusal(c, end, names="/attempts/0/ending bad_value")#' \
        tests/growth/state_cases.py
}
probe growth-suite plant_growth_case "FAIL codec.end-at-member" \
    env FVDEP_GROWTH_CASE=codec.end-at-member bash -c 'source tools/gate.sh; growth_suite'

# clib-suite: the no-project case expecting another line fails, named (one case, no build).
plant_clib_case() {
    sed -i "s/^NO_PROJECT = 'No fvdep.toml found/NO_PROJECT = 'No fvdep.toml here/" tests/clib/run.py
}
probe clib-suite plant_clib_case "FAIL usage.no-project" \
    env FVDEP_CLIB_CASE=usage.no-project bash -c 'source tools/gate.sh; clib_suite'

# clib: the Python binding reads a rejection as another status (its module's REJECTED = 4) → its
# boundary tests + a decoder's protocol replies fail, named (the Python binding alone: no tree; the
# copy builds G1's four libraries: lock + build-lib).
plant_clib_binding() {
    sed -i 's/^REJECTED = 1$/REJECTED = 4/' examples/bindings/python/fvdep_base64.py
}
probe clib plant_clib_binding "FAIL python boundary
FAIL python protocol base64_decode" \
    env FVDEP_CLIB_BINDINGS=python bash -c 'source tools/gate.sh; clib'

# clib-sanitize: the shim's dispatcher keeps SIGSYS blocked + the c-shim harness's reference reads
# '-' as '+' → the C host's signals check + the corpus (at the input holding '+') fail, each named
# (one lane run in the copy: the closure's phase check + the sanitized builds).
plant_clib_sanitize() {
    sed -i 's/^         sigdelset(set, FVDEP_SIGSYS) == 0;$/         1;/' c/clib/fvdep_shim.c
    sed -i "s/if (c == '+') return 62;/if (c == '-') return 62;/" tests/fuzz/c_shim.c
}
probe clib-sanitize plant_clib_sanitize "FAIL signals
FAIL c-shim corpus at tests/fuzz/c-shim/alphabet-62-63" bash -c 'source tools/gate.sh; clib_sanitize'

# clib-native: the native manifest's leanc digest planted (all zeros) → --check names the
# difference (the planted run traces the recipe in the copy: strace).
plant_clib_native() {
    local z=0000000000000000000000000000000000000000000000000000000000000000
    sed -i -E "s/(⟨\"bin\/leanc\", \")[0-9a-f]{64}/\1$z/" tool/FvdepCore/CLib/Native.lean
}
probe clib-native plant_clib_native \
    "differs: ('bin/leanc', '0000000000000000000000000000000000000000000000000000000000000000', 365)" \
    bash -c 'source tools/gate.sh; clib_native'

# profile-check: the base64-js harness answers one input (the empty byte string) differently → that
# entry's MODEL DIFFERS line, the entry unchanged (E2 coherent; one entry: FVDEP_PROFILE_CHECK_ENTRY).
plant_profile_differs() {
    sed -i "s/    return { ok: unitsOf(lib.fromByteArray(bytes)) }/    return { ok: unitsOf(bytes.length === 0 ? 'A' : lib.fromByteArray(bytes)) }/" \
        profiles/npm/base64-js/1.5.1/adapter.js
}
probe profile-check plant_profile_differs "MODEL DIFFERS npm:base64-js@1.5.1@1.0.0 fromByteArray" \
    env FVDEP_PROFILE_CHECK_ENTRY=npm:base64-js@1.5.1@1.0.0 bash -c 'source tools/gate.sh; profile_check'

# profile-check-runtime: the npm harnesses expect another architecture → it refuses before any reply,
# fvdep's adapter fault (exit 2) names the entry.
plant_profile_runtime() {
    sed -i "s/process.arch !== 'x64'/process.arch !== 'arm64'/" profiles/npm/protocol.js
}
probe profile-check-runtime plant_profile_runtime "FAIL npm:semver@7.7.3@1.0.0: exit 2" \
    env FVDEP_PROFILE_CHECK_ENTRY=npm:semver@7.7.3@1.0.0 bash -c 'source tools/gate.sh; profile_check'

# profile-check-list: an entry left out of the stage's list → named before any run.
plant_profile_list() {
    sed -i '/^npm:semver@7.7.3@1.0.0	/d' tests/profile-check/entries.tsv
}
probe profile-check-list plant_profile_list \
    "FAIL npm:semver@7.7.3@1.0.0 is not listed in tests/profile-check/entries.tsv" \
    env FVDEP_PROFILE_CHECK_ENTRY=npm:base64-js@1.5.1@1.0.0 bash -c 'source tools/gate.sh; profile_check'

# clib-abi: a storage size, a prototype + a constant planted in c/clib/fvdep_glibc.h at once → each
# row named by its failed assertion (host gcc alone: no build).
plant_clib_abi() {
    sed -i -e 's/char bytes\[40\]/char bytes[41]/' \
        -e 's/X(int, pthread_cond_signal, (FVDEP_COND \*))/X(int, pthread_cond_signal, (FVDEP_MUTEX *))/' \
        -e 's/^#define FVDEP_SIGPIPE 13$/#define FVDEP_SIGPIPE 14/' c/clib/fvdep_glibc.h
}
with_build=0 probe clib-abi plant_clib_abi "size of fvdep_pthread_mutex_t
prototype of pthread_cond_signal
constant FVDEP_SIGPIPE" bash -c 'source tools/gate.sh; clib_abi'

# wasm-runtime: a wrong sign in the numbers + a refusal without its mark in the entry → each lane that
# must see one, by name. wasm-functions: a function that the lanes ran, not in the table.
plant_wasm_runtime() {
    sed -i 's/fv_num_ilow(fv_negative(a), /fv_num_ilow(false, /' c/wasm/number.c
    sed -i 's/refuses && lean_is_scalar(result)/refuses \&\& 0/' c/wasm/entry.c
}
with_build=0 probe wasm-runtime plant_wasm_runtime "FAIL lane:
FAIL int8_of_int: case
FAIL plain: FAIL int8_of_int in plain.wasm
FAIL checked: FAIL int8_of_int in checked.wasm
FAIL face: FAIL a refusal
FAIL functions: FAIL int8_of_int in cover.wasm" bash -c 'source tools/gate.sh; wasm_runtime'
plant_wasm_functions() { sed -i '/^lean_nat_gcd\t/d' c/wasm/functions.tsv; }
with_build=0 probe wasm-functions plant_wasm_functions "FAIL functions: functions.tsv is not what the lanes ran" \
    python3 -I tests/wasm-runtime/run.py --only functions

# wasm-suite: the no-project case expecting another line fails, named (one case, no project, no build). That its cases
# find a faulty loader = its own case `N3.faults`, in each run.
plant_wasm_case() { sed -i 's/No fvdep.toml found/No manifest found/' tests/wasm/suite.py; }
probe wasm-suite plant_wasm_case "FAIL E.project" \
    env FVDEP_WASM_CASE=E.project bash -c 'source tools/gate.sh; wasm_suite'

# packages: a packer that lets an archive out without one of its files → the case of its read-back, named (that case needs no
# fvdep). packages-notice: a copyright line gone. That the suite finds a wrong line of the glue = tests/packages/mutants.py.
plant_packages() { sed -i 's/^    if left:$/    if False:/' packages/pack.py; }
with_build=0 probe packages plant_packages "FAIL K3.ignore" \
    env FVDEP_PACKAGES_CASE=K3.ignore bash -c 'source tools/gate.sh; packages'
plant_packages_notice() { sed -i '/^Copyright (c) 2014 Parikshit Khanna/d' packages/NOTICE.md; }
with_build=0 probe packages-notice plant_packages_notice "notice: packages/NOTICE.md differs" \
    python3 -I packages/notice.py
# packages-released (contract U29 C1): a version that npm holds, made here with other contents (a tarball of a package.json);
# a contract version that a package names, retracted; a package that npm holds, missing there by README.md.
packages_released() {
    local at directory rc
    at="$(mktemp -d)"
    mkdir "$at/package"
    for directory in base64 regexp-escape; do
        printf '{"name":"@veriformatics/%s","version":"9.9.9"}\n' "$directory" >"$at/package/package.json"
        tar -czf "$at/veriformatics-$directory-9.9.9.tgz" -C "$at" package/package.json
    done
    python3 -I tests/packages/projects.py --release --released "$at"
    rc=$?
    rm -rf "$at"
    return "$rc"
}
plant_packages_released() {
    printf '@veriformatics/base64\t9.9.9\t0\tsha512-0\t0\n' >>packages/released.tsv
    sed -i 's/"notices":\[\]/"notices":[{"id":"regexp.escape","reason":"planted","replacement":null,"version":"2.0.0"}]/' lifecycle-v1.json
    # shellcheck disable=SC2016  # README.md's own text
    printf '\nThese packages are not on npm yet: `@veriformatics/base64`.\n' >>README.md
}
with_build=0 probe packages-released plant_packages_released \
    "FAIL C1.base64: npm holds @veriformatics/base64@9.9.9 with other contents
FAIL C1.regexp-escape: regexp.escape@2.0.0 is retracted (planted): the package needs a version without it
FAIL C1.readme: packages that README.md calls not on npm yet: missing [], extra ['@veriformatics/base64']" packages_released
# packages-stage (contract U29 R4): one tarball more than the tests ran over; npm = a stand-in that says what it is asked.
packages_stage() {
    local at rc sums
    at="$(mktemp -d)"
    mkdir "$at/bin" "$at/dist"
    printf '#!/bin/sh\necho "npm $*"\n' >"$at/bin/npm"
    chmod +x "$at/bin/npm"
    printf 1 >"$at/dist/veriformatics-base64-1.0.0.tgz"
    sums="$(sha256sum "$at"/dist/*.tgz)"
    [[ ! -e .planted ]] || printf 2 >"$at/dist/veriformatics-more-1.0.0.tgz"
    SUMS="$sums" PATH="$at/bin:$PATH" bash tools/stage-packages.sh "$at/dist" base64 2>&1
    rc=$?
    rm -rf "$at"
    return "$rc"
}
with_build=0 probe packages-stage plant_marker "does not hold exactly the tarballs that were tested" packages_stage

# verification-canaries: a bad control expecting acceptance fails, named (one case).
plant_canary_case() {
    sed -i 's/^\(raw\/bad\/002_badDef\.ndjson\t[0-9a-f]*\t\).*/\1accept accept accept/' \
        tests/canaries/MANIFEST.tsv
}
probe verification-canaries plant_canary_case "FAIL raw/bad/002_badDef.ndjson" \
    env FVDEP_CANARY_CASE=raw/bad/002_badDef.ndjson bash -c 'source tools/gate.sh; verification_canaries'

# admit: a launch entry's mapped theorem replaced by a forged one of its type (a metaprogram adds it
# under `debug.skipKernelTC`: S, G + A pass) → the entry refused by the kernels, named.
plant_admit_forged() {
    cat >FvdepProofs/Probe.lean <<'EOF'
import Fvdep.Base64.Encode.V1_0_0
import Lean

open Lean Elab Term Meta in
set_option debug.skipKernelTC true in
run_elab
  addDecl (.thmDecl
    { name := `FvdepProofs.Probe.bits, levelParams := []
      type := mkConst ``Fvdep.Base64.Encode.V1_0_0.bits, value := mkConst ``True.intro })
EOF
    sed -i -e 's/^import FvdepProofs\.Base64\.Encode\.V1_0_0$/&\nimport FvdepProofs.Probe/' \
        -e 's/FvdepProofs\.Base64\.Encode\.V1_0_0\.bits)/FvdepProofs.Probe.bits)/' \
        FvdepProofs/Registry/Base64/Encode/V1_0_0.lean
}
probe admit plant_admit_forged "REFUSED base64.encode@1.0.0: kernel lean rejected the proof" \
    bash -c 'source tools/gate.sh; admit'

# profile-suite: a usage case expecting the outcome of a run fails, named (one case, no launch).
plant_profile_case() {
    sed -i 's/        r.usage("profile check", "--role")/        r.code(0)/' tests/profile/boundary_cases.py
}
probe profile-suite plant_profile_case "FAIL usage.empty" \
    env FVDEP_PROFILE_CASE=usage.empty bash -c 'source tools/gate.sh; profile_suite'

# profile-witness: the fixtures holding `decreasing_by` removed leave the targets they alone cover
# uncovered, named (U6 Q).
plant_witness_fixture() { rm tests/profile/witness/Termination.lean tests/profile/witness/Brief.lean; }
probe profile-witness plant_witness_fixture $'uncovered\trule\tLean.Parser.Termination.decreasingBy' \
    bash -c 'source tools/gate.sh; profile_witness'

# profile-witness, P4's pinned scoped namespaces: one dropped from `scopedNamespaces` → the live set
# differs, named (the scoped part alone).
plant_scoped() { sed -i 's/, \["Std", "WP"\]\]$/]/' tool/FvdepCore/Profile/Table.lean; }
probe profile-scoped plant_scoped "differ scoped live-only [Std.WP] pinned-only []" \
    env FVDEP_WITNESS_PART=scoped bash -c 'source tools/gate.sh; profile_witness'

# isolation: a case expecting another environment inside the step fails, named (one case).
plant_isolation_case() { sed -i 's/"HOME,LC_ALL,PATH,PWD,TMPDIR"/"HOME,LC_ALL,PATH,TMPDIR"/' tests/isolation/run.py; }
probe isolation plant_isolation_case "FAIL G1.env" \
    env FVDEP_ISOLATION_CASE=G1.env bash -c 'source tools/gate.sh; isolation'

# isolation's containment check: a job that sees kthreadd (= the host's PID namespace) refuses
# before it builds or runs a step (tools/pidns-check.sh, the default proc root planted + the
# GitHub runner's pass dropped: a CI copy runs the check itself).
# shellcheck disable=SC2016  # the script's own parameters are literal on purpose
plant_isolation_pidns() {
    mkdir -p .planted-proc/1 .planted-proc/2 && echo flock >.planted-proc/1/comm &&
        echo kthreadd >.planted-proc/2/comm &&
        sed -i -e 's|^proc="${1:-/proc}"$|proc="${1:-$PWD/.planted-proc}"|' -e '/GITHUB_ACTIONS/d' \
            tools/pidns-check.sh
}
probe isolation-pidns plant_isolation_pidns "shares the host's PID namespace" \
    env FVDEP_ISOLATION_CASE=G1.env bash -c 'source tools/gate.sh; isolation'

# acceptance: a merged case whose expectation no longer holds fails the stage, named.
plant_acceptance() {
    sed -i '0,/ctx.call("--version").code(0)/s//ctx.call("--version").code(3)/' \
        tests/acceptance/test_invocation.py
}
probe acceptance plant_acceptance "FAIL invocation.version:" \
    env FVDEP_ACCEPTANCE_CASE=invocation.version bash -c 'source tools/gate.sh; acceptance'

# acceptance-library-1 + -2: the library-building cases = two stages (run.py's halves); a merged
# case of each half whose expectation no longer holds fails its stage, named (each keyed probe shows
# its stage's key covers the planted file).
plant_acceptance_library_1() {
    sed -i 's/assert "REFUSED " in result.stdout, result.stdout/assert "NEVER " in result.stdout, result.stdout/' \
        tests/acceptance/test_library.py
}
probe acceptance-library-1 plant_acceptance_library_1 "FAIL library.admit-mutated-published:" \
    env FVDEP_ACCEPTANCE_LIBRARY_CASE=library.admit-mutated-published \
    bash -c 'source tools/gate.sh; acceptance_library_1'
# (half 2's plant = `library.index-drift`, two `fvdep index` runs: a full admission per run made the
# probe ≈ 17 min on vflab.)
plant_acceptance_library_2() {
    sed -i '/^def index_drift/,/^$/ s/differs from the library\\n"$/differs from the planted\\n"/' \
        tests/acceptance/test_library.py
}
probe acceptance-library-2 plant_acceptance_library_2 "FAIL library.index-drift:" \
    env FVDEP_ACCEPTANCE_LIBRARY_CASE=library.index-drift \
    bash -c 'source tools/gate.sh; acceptance_library_2'

# codec-suite's frozen inventories (expected values change only by their own unit): one expected
# value flipped → the freeze guard names the breach before any case runs.
plant_frozen() { # FILE
    awk -F'\t' -v OFS='\t' 'NR == 2 { $NF = (substr($NF, 1, 1) == "0" ? "1" : "0") substr($NF, 2) } 1' \
        "$1" >frozen.tmp && mv frozen.tmp "$1"
}
plant_frozen_jh() { plant_frozen tests/codec/FROZEN-JH.tsv; }
plant_frozen_jhd() { plant_frozen tests/codec/FROZEN-JHD.tsv; }
with_build=0 probe codec-freeze-jh plant_frozen_jh "B2-2 breach" python3 -I tests/codec/freeze_jh.py
with_build=0 probe codec-freeze-jhd plant_frozen_jhd "B3-2 breach" python3 -I tests/codec/freeze_jhd.py

# cli: the built binary passes; the same binary with another version line fails. The wrapper answers
# `--version` once planted + hands every other line to the build: no usage text is written twice.
versioned_binary() {
    cat >probe-fvdep <<SH
#!/bin/bash
[[ -e "$PWD/.planted" && "\$*" == --version ]] && exec printf 'fvdep 0.0.0-planted\n'
exec "$PWD/tool/.lake/build/bin/fvdep" "\$@"
SH
    chmod +x probe-fvdep
    bash tests/cli/smoke.sh ./probe-fvdep
}
probe cli plant_marker "FAIL --version" versioned_binary

# Compiler options: `autoImplicit` off rejects an implicit variable, `warningAsError` turns a lint
# into a failure, `linter.extra.dupNamespace` rejects a repeated namespace; each plant compiles
# once its owning option is removed (the option, not something else, rejects it).
owned() { # OPTION PLANT-LINE
    local option="$1" line="$2"
    lake build Fvdep >/dev/null 2>&1 || return 0
    [[ -e .planted ]] || return 0
    printf '\n%s\n' "$line" >>Fvdep/Version.lean
    lake build Fvdep >build.log 2>&1 && return 0
    sed -i "s/⟨\`$option, [a-z]*⟩, //; s/, ⟨\`$option, [a-z]*⟩//" lakefile.lean
    lake build Fvdep >/dev/null 2>&1 || return 0
    printf 'rejected only while %s is set\n' "$option"
    return 1
}
implicit() { owned autoImplicit 'def probeImplicit (x : α) : α := x'; }
probe option-autoImplicit plant_marker "rejected only while autoImplicit is set" implicit
warning() { owned warningAsError 'def probeWarning (x : Nat) : Nat := 0'; }
probe option-warningAsError plant_marker "rejected only while warningAsError is set" warning
dupns() { owned linter.extra.dupNamespace 'def Fvdep.Fvdep.probeDup : Nat := 0'; }
probe option-dupNamespace plant_marker "rejected only while linter.extra.dupNamespace is set" dupns

# What lean-build reads after its builds: a literal past 2^64 left inline (closed-term extraction off,
# as before Lean moved such a literal into an _init_ function) → named with its function; a library
# module that Lean compiled with a panic (an `_unsafe_rec` beside a definition breaks its C emitter),
# built by the plant itself → named with the panic, out of the log that Lake replays; a trace as Lake
# writes it for artifacts out of its cache, Lean's words lost → named; a word more behind what a fixture
# must say → named.
plant_compiled() {
    printf '\n%s\n%s\n' 'set_option compiler.extract_closed false in' \
        'def probeLiteral (n : Nat) : Bool := n == 18446744073709551616' >>tool/Main.lean
    printf '\n%s\n\n%s\n\n%s\n' 'def probeStep (n : Nat) : Nat := n' \
        'unsafe def probeStep._unsafe_rec (n : Nat) : Nat := n + 1' \
        'def probePlan (args : List String) : Nat := probeStep args.length' >>FvdepPreview.lean
    # Replayed, never built by the check: a build that fails here takes its plant away.
    lake build FvdepPreview || git checkout -q -- FvdepPreview.lean
    sed -i '1s/"synthetic": false/"synthetic": true/' .lake/build/lib/lean/Fvdep/Version.trace
    sed -i 's/ORACLE_HASH_DECIMAL=[0-9]*/&\\nplanted/' tool/.lake/build/lib/lean/FvdepLedgerFixtures/DocHashOracle.trace
}
probe literals plant_compiled \
    $'literals: Main.c: lp_fvdeptool_probeLiteral parses a decimal literal\nReplayed FvdepPreview\ntraces: FvdepPreview.lean: Lean said while it compiled it: stderr: | PANIC at \ntraces: Fvdep/Version.lean: its artifacts came from a cache\ntraces: tool/FvdepLedgerFixtures/DocHashOracle.lean: Lean said while it compiled it: ' \
    bash -c 'source tools/gate.sh; lean_build'

# lean-build names every module of a package: one outside every library = Lake's error.
plant_orphan() { printf 'def probeOrphan : Nat := 0\n' >FvdepOrphan.lean; }
probe module-orphan plant_orphan 'FvdepOrphan' bash -c 'source tools/gate.sh; build_all . "${ROOT_TARGETS[@]}"'
# A space in a file name makes two targets, each a module that exists.
plant_spaced() { printf 'def probeSpaced : Nat := 0\n' >'Fvdep/Version Fvdep.lean'; }
with_build=0 probe module-name plant_spaced 'Fvdep/Version Fvdep.lean: no plain module name' \
    python3 -I tools/check-traces.py --modules .

# lean-build's source rule: a local csimp theorem (no entry for the ledger to read), an initializer
# command behind another, a `where` declaration under the name whose code the compiler takes first.
plant_source() { sed -i "0,/^def /s//$1\ndef /" "tool/FvdepCore/${2:-Cli}.lean"; }
# + the same in a module that ships as its C alone (no program imports it).
plant_source_attribute() {
    plant_source '@[local csimp]\ntheorem planted : @id = @id := rfl\n' &&
        plant_source '@[local csimp]\ntheorem planted : @id = @id := rfl\n' Wasm/Number
}
plant_source_command() { plant_source 'open Nat in initialize planted : Nat ← pure 1\n'; }
plant_source_name() { plant_source 'def planted (n : Nat) : Nat := n\nwhere\n  _unsafe_rec (n : Nat) : Nat := 0\n'; }
probe source-attribute plant_source_attribute \
    $'attribute local csimp\nledger: FvdepCore.Cli: source: line\nledger: FvdepCore.Wasm.Number: source: line' \
    bash -c 'source tools/gate.sh; source_rule'
probe source-command plant_source_command 'command initialize' bash -c 'source tools/gate.sh; source_rule'
probe source-name plant_source_name 'name _unsafe_rec' bash -c 'source tools/gate.sh; source_rule'

# ci-gate: a run whose shard job was skipped is not green (fixtures of `gh run view --json jobs`).
ci_verdict() {
    local doc missing
    doc='{"jobs":[{"name":"gate (lean)","conclusion":"success"},{"name":"gate (checks)","conclusion":"success"}]}'
    [[ -e .planted ]] && doc='{"jobs":[{"name":"gate (lean)","conclusion":"success"},{"name":"gate (checks)","conclusion":"skipped"}]}'
    missing="$(bash -c 'source tools/ci-gate.sh; ci_missing "$1" lean checks' _ "$doc")" || return 1
    [[ -z "$missing" ]] && return 0
    printf 'not green: %s\n' "$missing"
    return 1
}
with_build=0 probe ci-verdict plant_marker "not green: checks" ci_verdict

# ci-gate: the probes shard = its PROBE_PARTS jobs (`ci_jobs`): a run missing one part's job is not
# green, named (control: every `ci_jobs` job a success).
ci_parts() {
    local doc missing
    mapfile -t names < <(bash -c 'source tools/gate.sh; ci_jobs')
    [[ -e .planted ]] && mapfile -t names < <(printf '%s\n' "${names[@]}" | grep -v -x -F 'probes 2/3')
    doc="$(printf '%s\n' "${names[@]}" | jq -R '{name: "gate (\(.))", conclusion: "success"}' | jq -s '{jobs: .}')"
    missing="$(bash -c 'source tools/gate.sh; source tools/ci-gate.sh; mapfile -t j < <(ci_jobs); ci_missing "$1" "${j[@]}"' _ "$doc")" || return 1
    [[ -z "$missing" ]] && return 0
    printf 'not green: %s\n' "$missing"
    return 1
}
with_build=0 probe ci-parts plant_marker "not green: probes 2/3" ci_parts

# ci-gate: a watch that ends early (a transient API error) is no verdict — `ci_await` watches again
# until the run reports completed (control: a stub `gh` whose first watch fails like an HTTP 502);
# a run never completed within the deadline = no verdict, named (plant).
ci_wait() {
    local bin rc
    bin="$(mktemp -d)"
    cat >"$bin/gh" <<'STUB'
#!/usr/bin/env bash
case "$1 $2" in
"run watch")
    n="$(cat "$GH_STUB/watches" 2>/dev/null || echo 0)"
    echo $((n + 1)) >"$GH_STUB/watches"
    [[ "$n" -ge 1 ]] || {
        echo 'failed to get jobs: HTTP 502: Server Error' >&2
        exit 1
    }
    [[ -e "$GH_STUB/never" ]] || : >"$GH_STUB/done"
    ;;
"run view") if [[ -e "$GH_STUB/done" ]]; then echo completed; else echo in_progress; fi ;;
esac
STUB
    chmod +x "$bin/gh"
    [[ -e .planted ]] && : >"$bin/never"
    GH_STUB="$bin" PATH="$bin:$PATH" bash -c 'source tools/ci-gate.sh; ci_await 1 4 1' 2>"$bin/err"
    rc=$?
    command grep -h 'did not complete' "$bin/err"
    rm -rf "$bin"
    return "$rc"
}
with_build=0 probe ci-await plant_marker "did not complete within 4 s" ci_wait

# ci-gate: a run one list omits is still found — `run_id` reads the repository's run list, then the
# workflow's (control: a stub `gh` whose repository list is empty + whose workflow list holds the
# run, as on U8-D3a's push); a run neither list holds = no id, named (plant: the workflow's list
# answers GitHub's error document + a failure, as for a workflow main does not hold: no id either).
ci_lookup() {
    local bin id
    bin="$(mktemp -d)"
    cat >"$bin/gh" <<'STUB'
#!/usr/bin/env bash
[[ "$1" == api ]] || exit 1
doc='{"workflow_runs":[]}'
case "$2" in
*/actions/workflows/gate.yml/runs*)
    [[ ! -e "$GH_STUB/never" ]] || { printf '{"message":"Not Found","status":"404"}'; exit 1; }
    doc='{"workflow_runs":[{"id":7,"path":".github/workflows/gate.yml"}]}'
    ;;
esac
jq -r "$4" <<<"$doc"
STUB
    chmod +x "$bin/gh"
    [[ -e .planted ]] && : >"$bin/never"
    id="$(GH_STUB="$bin" PATH="$bin:$PATH" bash -c 'source tools/ci-gate.sh; run_id gate abc ci/x 2')"
    rm -rf "$bin"
    [[ "$id" == 7 ]] && return 0
    printf 'no gate run listed (got "%s")\n' "$id"
    return 1
}
with_build=0 probe ci-lookup plant_marker 'no gate run listed (got "")' ci_lookup

# ci-gate --commit (contract U29 R2, C2): a commit of main whose jobs all succeeded, its codeql run too, no open alert = green
# (control: a stub `gh`); a job short, a red codeql run + an open alert → each named, red; no run for the commit → no verdict.
ci_of_commit() {
    local bin rc
    bin="$(mktemp -d)"
    cat >"$bin/gh" <<'STUB'
#!/usr/bin/env bash
case "$*" in
"api repos/{owner}/{repo}/actions/runs?head_sha=$SHA&branch=main&per_page=100 "*)
    doc='{"workflow_runs":[{"id":7,"path":".github/workflows/gate.yml"},{"id":8,"path":".github/workflows/codeql.yml"}]}'
    [[ $PLANT != none ]] || doc='{"workflow_runs":[]}'
    jq -r "$4" <<<"$doc"
    ;;
"api repos/{owner}/{repo}/actions/workflows/"*) jq -r "$4" <<<'{"workflow_runs":[]}' ;;
"api repos/{owner}/{repo}/code-scanning/alerts?ref=refs/heads/main&"*) if [[ $PLANT == red ]]; then echo 1; else echo 0; fi ;;
"run watch "*) ;;
"run view 7 --json status "* | "run view 8 --json status "*) echo completed ;;
"run view 8 --json conclusion "*) if [[ $PLANT == red ]]; then echo failure; else echo success; fi ;;
"run view 7 --json headSha,conclusion,jobs")
    cd "$OLDPWD" && bash -c 'source tools/gate.sh; ci_jobs' | jq -R '{name: "gate (\(.))", conclusion: "success"}' |
        jq -s --arg sha "$SHA" --arg plant "$PLANT" '{headSha: $sha, conclusion: "success",
            jobs: map(select($plant != "red" or .name != "gate (steps)"))}'
    ;;
*) exit 1 ;;
esac
STUB
    chmod +x "$bin/gh"
    SHA=0123456789012345678901234567890123456789 OLDPWD="$PWD" PLANT="$1" PATH="$bin:$PATH" \
        bash tools/ci-gate.sh --commit 0123456789012345678901234567890123456789 2>&1
    rc=$?
    rm -rf "$bin"
    return "$rc"
}
ci_commit_red() { if [[ -e .planted ]]; then ci_of_commit red; else ci_of_commit ''; fi; }
ci_commit_none() { if [[ -e .planted ]]; then ci_of_commit none; else ci_of_commit ''; fi; }
with_build=0 probe ci-commit plant_marker "shards without a successful job: steps; run commit
codeql not success: 1; open alerts 1" ci_commit_red
with_build=0 probe ci-commit-none plant_marker "no gate (none) or codeql (none) run for 0123456 on main" ci_commit_none

# ci-gate: a red weekly fuzz campaign on main without a ruling row in tests/fuzz/RUNS.tsv refuses the
# CI gate, named — `fuzz_watch` over a stub `gh` serving the run list (control: the committed
# ledger's runs, each with its own conclusion, a green run, a red run on another branch + one in
# progress; plant: one more red run on main).
ci_fuzz_doc() { # EXTRA-RUN-OBJECT…
    {
        git show HEAD:tests/fuzz/RUNS.tsv | grep -E $'^[0-9]+\t' |
            jq -c -R 'split("\t") | {id: (.[0] | tonumber), head_branch: "main", status: "completed",
                conclusion: .[1]}'
        printf '%s\n' '{"id":1,"head_branch":"main","status":"completed","conclusion":"success"}' \
            '{"id":2,"head_branch":"ci/fuzz-x","status":"completed","conclusion":"failure"}' \
            '{"id":3,"head_branch":"main","status":"in_progress","conclusion":null}' "$@"
    } | jq -s '{total_count: length, workflow_runs: map(. + {event: "schedule", created_at: "2026-12-16T04:41:00Z", head_sha: "0123456789abcdef"})}'
}
# DIR/gh serves DIR/doc for the run list's exact call alone (any other call fails); while
# DIR/unreadable exists, it succeeds with an empty reply.
ci_fuzz_stub() {
    cat >"$1/gh" <<'STUB'
#!/usr/bin/env bash
[[ "$*" == "api --paginate repos/{owner}/{repo}/actions/workflows/fuzz.yml/runs?branch=main&per_page=100" ]] || exit 1
[[ -e "$GH_STUB/unreadable" ]] && exit 0
cat "$GH_STUB/doc"
STUB
    chmod +x "$1/gh"
}
ci_fuzz() {
    local bin rc
    bin="$(mktemp -d)"
    if [[ -e .planted ]]; then
        ci_fuzz_doc '{"id":999,"head_branch":"main","status":"completed","conclusion":"failure"}' >"$bin/doc"
    else
        ci_fuzz_doc >"$bin/doc"
    fi
    ci_fuzz_stub "$bin"
    GH_STUB="$bin" PATH="$bin:$PATH" bash -c 'source tools/ci-gate.sh; fuzz_watch'
    rc=$?
    rm -rf "$bin"
    return "$rc"
}
with_build=0 probe ci-fuzz-watch plant_marker "without a ruling in tests/fuzz/RUNS.tsv
999 failure schedule" ci_fuzz

# ci-gate: a reply that is no complete run list is no verdict, never clean (plant: the stub `gh`
# succeeds with an empty reply).
ci_fuzz_unreadable() {
    local bin rc
    bin="$(mktemp -d)"
    ci_fuzz_doc >"$bin/doc"
    [[ -e .planted ]] && : >"$bin/unreadable"
    ci_fuzz_stub "$bin"
    GH_STUB="$bin" PATH="$bin:$PATH" bash -c 'source tools/ci-gate.sh; fuzz_watch'
    rc=$?
    rm -rf "$bin"
    return "$rc"
}
with_build=0 probe ci-fuzz-unreadable plant_marker "no fuzz.yml run list
is unreadable; no verdict on the weekly campaigns" ci_fuzz_unreadable

# ci-gate: a ledger row outside its format (run id, conclusion, a nonempty ruling) is no ruling + no
# verdict (plant: a row holding an id + its conclusion alone).
plant_runs_row() { printf '123\tfailure\t\n' >>tests/fuzz/RUNS.tsv; }
with_build=0 probe ci-fuzz-ledger plant_runs_row "a row outside its format: 123" ci_fuzz

# ci-gate: a ruling holds for its run's own conclusion alone (plant: the first row's conclusion
# changed in the working ledger; the run list keeps the committed one).
plant_runs_conclusion() {
    awk -F'\t' -v OFS='\t' '!done && /^[0-9]/ { $2 = ($2 == "cancelled" ? "failure" : "cancelled"); done = 1 } 1' \
        tests/fuzz/RUNS.tsv >tests/fuzz/RUNS.tsv.new && mv tests/fuzz/RUNS.tsv.new tests/fuzz/RUNS.tsv
}
with_build=0 probe ci-fuzz-conclusion plant_runs_conclusion "without a ruling in tests/fuzz/RUNS.tsv
44313306105 failure schedule" ci_fuzz

# ci-gate: a run list holding fewer runs than its total_count (a page lost) is no verdict (plant:
# total_count + 1).
ci_fuzz_count() {
    local bin rc
    bin="$(mktemp -d)"
    if [[ -e .planted ]]; then ci_fuzz_doc | jq '.total_count += 1' >"$bin/doc"; else ci_fuzz_doc >"$bin/doc"; fi
    ci_fuzz_stub "$bin"
    GH_STUB="$bin" PATH="$bin:$PATH" bash -c 'source tools/ci-gate.sh; fuzz_watch'
    rc=$?
    rm -rf "$bin"
    return "$rc"
}
with_build=0 probe ci-fuzz-count plant_marker "the run list holds
is unreadable; no verdict on the weekly campaigns" ci_fuzz_count

# fetch-tools: a download failing with a status outside curl's own transient set (CI 46561048325's
# 618) is retried past a burst (control: the first 4 requests fail — 3 retries' whole window —, the
# next serves the pinned bytes); a status that persists past the retries fails, named (plant).
fetch_retry() {
    local dir pid rc
    dir="$(mktemp -d)"
    mkdir -p "$dir/tools"
    cp tools/fetch-tools.sh "$dir/tools/"
    printf '#!/bin/sh\necho probe\n' >"$dir/served"
    [[ -e .planted ]] && : >"$dir/always"
    python3 -I - "$dir" <<'PY' &
import http.server
import os
import sys

d = sys.argv[1]


class H(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        hits = os.path.join(d, "hits")
        n = int(open(hits).read()) if os.path.exists(hits) else 0
        open(hits, "w").write(str(n + 1))
        if n < 4 or os.path.exists(os.path.join(d, "always")):
            self.send_response(618, "Nonstandard")
            self.end_headers()
            return
        body = open(os.path.join(d, "served"), "rb").read()
        self.send_response(200)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, *args):
        pass


s = http.server.HTTPServer(("127.0.0.1", 0), H)
open(os.path.join(d, "port.tmp"), "w").write(str(s.server_port))
os.rename(os.path.join(d, "port.tmp"), os.path.join(d, "port"))
s.serve_forever()
PY
    pid=$!
    for _ in $(seq 200); do
        [[ -e "$dir/port" ]] && break
        sleep 0.05
    done
    printf 'fakebin 1.0 linux-%s %s http://127.0.0.1:%s/fakebin-1.0\n' "$(uname -m)" \
        "$(sha256sum "$dir/served" | cut -d' ' -f1)" "$(cat "$dir/port")" >"$dir/tools/tools.lock"
    bash "$dir/tools/fetch-tools.sh" fakebin 2>&1
    rc=$?
    kill "$pid" 2>/dev/null
    wait "$pid" 2>/dev/null
    rm -rf "$dir"
    return "$rc"
}
with_build=0 probe fetch-retry plant_marker "returned error: 618" fetch_retry

# fetch-tools: a wheel (a ZIP) installs as its members, its version's `+` spelled `%2B` in its URL
# (control); without the ZIP branch tar refuses the file (plant).
fetch_zip() {
    local dir served rc
    dir="$(mktemp -d)"
    served="$dir/served"
    mkdir -p "$dir/tools" "$served/pkg" "$served/pkg-1.0.dist-info"
    cp tools/fetch-tools.sh "$dir/tools/"
    : >"$dir/tools/tools.lock"
    printf 'x = 1\n' >"$served/pkg/mod.py"
    printf 'Name: pkg\n' >"$served/pkg-1.0.dist-info/METADATA"
    (cd "$served" && python3 -I -m zipfile -c "$dir/pkg-1.0+b.1-py3-none-any.whl" pkg pkg-1.0.dist-info)
    printf 'pkg 1.0+b.1 linux-%s %s file://%s/pkg-1.0%%2Bb.1-py3-none-any.whl\n' "$(uname -m)" \
        "$(sha256sum "$dir/pkg-1.0+b.1-py3-none-any.whl" | cut -d' ' -f1)" "$dir" >"$dir/tools/trees.lock"
    bash "$dir/tools/fetch-tools.sh" pkg 2>&1 && diff -r "$served" "$dir/.tools/pkg"
    rc=$?
    rm -rf "$dir"
    return "$rc"
}
plant_fetch_zip() { sed -i 's/^        \*\.whl | \*\.zip)/        *.none)/' tools/fetch-tools.sh; }
with_build=0 probe fetch-zip plant_fetch_zip "not look like a tar archive" fetch_zip

# fast gate: a failing background stage (deps: a pin without a row) fails the fast gate, named.
probe fast-gate plant_tool "FAILED: deps" bash tools/fast-gate.sh

# fast gate: a build-consuming stage ahead of lean-build in FAST_STAGES (it would run before the
# build) → exit 2 before any stage runs.
plant_fast_order() { sed -i "/^FAST_STAGES=/s/ lean-build lean-style / lean-style lean-build /" tools/gate.sh; }
probe fast-gate-order plant_fast_order "lean-build must lead" bash tools/fast-gate.sh

# index (C7): the committed index.json one byte off the library → drift; a theorem forged in
# FvdepProofs (kernel check skipped at elaboration) → the kernel replay rejects its module; a
# registry list in a form fvdep cannot read → that refusal. A planted run builds the library afresh
# (≈ 3 GB peak on the launch library) ⇒ a run that executes holds one lock across these probes (CI
# runners: 16 GB); a control or restored run (closure = the tree's) reuses the verdict without it
# (waiting there idles a probe slot for another probe's whole planted run).
index_stage() {
    bash -c 'source tools/gate.sh
[[ "$(cat .gate/index.green 2>/dev/null)" == "$(index_key)" ]] || { exec 9>"$1" && flock 9; } || exit 2
index' _ "$scratch/index.lock"
}
plant_index_drift() { printf ' ' >>index.json; }
probe index-drift plant_index_drift "index.json differs from the library" index_stage
# U11 A6: the committed feed one byte off.
plant_index_lifecycle() { printf ' ' >>lifecycle-v1.json; }
probe index-lifecycle plant_index_lifecycle "lifecycle-v1.json differs from the library" index_stage
plant_index_forged() {
    cat >FvdepProofs/Probe.lean <<'EOF'
import Lean
set_option debug.skipKernelTC true
open Lean Elab Command in
run_cmd liftCoreM <| addDecl (.thmDecl {
  name := `FvdepProofs.Probe.forged
  levelParams := []
  type := mkConst ``False
  value := mkConst ``True.intro
})
EOF
    printf 'import FvdepProofs.Probe\n' >>FvdepProofs.lean
}
probe index-replay plant_index_forged "Kernel replay rejected FvdepProofs.Probe: " index_stage
# `List.reverse` before `profiles`' value: its list stays on the `:=` line or the next ones.
plant_index_form() {
    sed -i 's/^\(def profiles : [^=]*\) :=/\1 := List.reverse/' Fvdep/Registry.lean
}
probe index-registry plant_index_form \
    "The registry uses a form fvdep cannot read: Fvdep.Registry.profiles." index_stage

# statements (contract U14 G1), one run: an obligation that says less than "exactly when" (its proof changed with
# it: the build stays green), the heading of the program above a definition of the statement, the heading below a
# definition of the program, a part of a statement without its proof; then made versions + needs with every other
# fault that the check knows (tests/statements/planted/) → each named. Then the record + the sentences: a word of the
# committed record, a piece of a sentence.
statements_stage() {
    bash -c 'source tools/gate.sh; (cd steps && lake build -q Statements statements) && statements'
}
plant_statements() {
    sed -i 's/Correct f ↔ f = encodeUrl$/f = encodeUrl → Correct f/' Fvdep/Base64/EncodeUrl/V1_1_0.lean
    sed -i 's/oneResult := fun _ => encoder_iff$/oneResult := fun _ => encoder_iff.mpr/' \
        FvdepProofs/Base64/EncodeUrl/V1_1_0.lean
    sed -i -e '/^\/-! ## The simplest program -\/$/d' \
        -e 's#^/-- §22.2.5.1.1: how a character is written#/-! \#\# The simplest program -/\n\n&#' \
        Fvdep/Regexp/Escape/V1_1_0.lean
    sed -i -e '/^\/-! ## The simplest program -\/$/d' \
        -e 's#^def pre : #/-! \#\# The simplest program -/\n\n&#' Fvdep/Semver/Compare/V1_1_0.lean
    sed -i '/^theorem build_identifiers/,/:= by decide$/d' steps/Statements/Semver.lean
    cp tests/statements/planted/Library.lean Fvdep/Planted.lean
    cp tests/statements/planted/Needs.lean steps/Statements/Planted.lean
    printf 'import Statements.Planted\n' >>steps/Statements.lean
    # The last entry of the operations list, whichever it is.
    sed -i -e '1i import Fvdep.Planted' -e '/^def modules /,/\]$/s/\.entry\]$/& ++ Fvdep.Planted.entries/' \
        Fvdep/Registry.lean
}
probe statements plant_statements \
    "base64.encode_url@1.1.0: Fvdep.Base64.EncodeUrl.V1_1_0.oneResult is not: a program is correct exactly when
regexp.escape@1.1.0: the statement uses Fvdep.Regexp.Escape.V1_1_0.written, which stands below the heading
semver.compare@1.1.0: Fvdep.Semver.Compare.V1_1_0.ident stands above the heading of the program
Fvdep.Semver.Parse.V1_1_0.IsVersion: no proof that it needs part 3 (weaker)
planted.no-statement@1.0.0: no statement Fvdep.Planted.NoStatement.Correct
planted.no-statement@1.0.0: Fvdep.Planted has no heading
planted.no-predicate@1.0.0: Fvdep.Planted.NoPredicate.Correct is no statement about one program
planted.another-type@1.0.0: Fvdep.Planted.AnotherType.Correct is about another type than
planted.no-obligation@1.0.0: no obligation Fvdep.Planted.NoObligation.oneResult
planted.no-obligation@1.0.0: Fvdep.Planted.NoObligation.oneResult is not among the obligations
planted.uses-program@1.0.0: the statement uses Fvdep.Planted.UsesProgram.f, the simplest program
planted.uses-program@1.0.0: Fvdep.Planted.UsesProgram.CorrectBytes is there, but the entry has no ABI shape
Statements.Planted.first: no way to show
Statements.Planted.second: an axiom outside the standard three
Fvdep.Planted.UsesProgram.Correct: no proof that it needs part 2 (weaker)" statements_stage
plant_sentences() {
    sed -i 's/"change": "weaker"/"change": "weaken"/' steps/records/statements.json
    sed -i 's/^lean = "| .num a, .num b => a < b"$/lean = "| .num a, .num b => a ≤ b"/' \
        steps/sentences/Fvdep.Semver.Compare.V1_1_0.toml
}
probe statements-sentences plant_sentences "records/statements.json is not the export of this tree
Fvdep.Semver.Compare.V1_1_0.LowerIdent: the pieces are not the definition" statements_stage

# steps (contract U15 G3), one step each (FVDEP_STEPS_ONLY): a program that no longer gives the contract's result (the
# URL-safe encoder with the standard alphabet; its proof stays) → the judge refuses it, named; one digit of a digest
# in the committed record → that row, named. Then the form of the series, all at once + without Lean: a file beside
# the places of the series, a program that no series names, a contract version whose series file is gone, a slug that
# names another program.
plant_steps_swap() {
    sed -i '/^def encodeUrl : /s/ url$/ standard/' steps/Steps/Base64/Encode/Groups.lean
}
probe steps-swap plant_steps_swap "FAIL base64.encode_url@1.1.0/groups: exit 1, not_proven" \
    env FVDEP_STEPS_ONLY=base64.encode_url@1.1.0/groups bash -c 'source tools/gate.sh; steps'
plant_steps_record() {
    python3 -I - <<'EOF'
import json
import pathlib

p = pathlib.Path("steps/records/proven.json")
text = p.read_text()
old = json.loads(text)["steps"]["semver.compare@1.1.0/fields"]["digests"]["solution_export"]
p.write_text(text.replace(old, ("1" if old[0] == "0" else "0") + old[1:]))
EOF
}
probe steps-record plant_steps_record \
    "FAIL proven.json semver.compare@1.1.0/fields: another digests.solution_export" \
    env FVDEP_STEPS_ONLY=semver.compare@1.1.0/fields bash -c 'source tools/gate.sh; steps'
plant_steps_series() {
    touch steps/series/stray.toml steps/series/semver.compare/draft.toml
    cp steps/Steps/Semver/Compare/Fields.lean steps/Steps/Semver/Compare/Planted.lean
    rm steps/series/base64.encode_url/1.1.0.toml
    sed -i 's/^module = "Steps.Semver.Parse.OnePass"$/module = "Steps.Semver.Parse.Fused"/' steps/series/semver.parse/1.1.0.toml
}
with_build=0 probe steps-series plant_steps_series "series/stray.toml: no <operation>/<version>.toml
series/semver.compare/draft.toml: no <operation>/<version>.toml
Steps.Semver.Compare.Planted: a program that no series names
base64.encode_url@1.1.0: a contract version without a series
semver.parse@1.1.0 step 3: onepass names a program" python3 -I steps/series.py

# page (contract U16 G2): two programs changed places in the measuring program's table → it is no longer the series';
# one pass gone from a cell of the record → that cell, named.
page_stage() { bash -c 'source tools/gate.sh; page'; }
plant_steps_arms() {
    sed -i -e 's/^\(.*encode@1\.1\.0\/table", \)Steps\.Base64\.Encode\.Table\./\1Steps.Base64.Encode.PLANTED./' \
        -e 's/^\(.*encode@1\.1\.0\/tasks", \)Steps\.Base64\.Encode\.Tasks\./\1Steps.Base64.Encode.Table./' \
        -e 's/PLANTED/Tasks/' steps/Bench/Arms.lean
}
with_build=0 probe steps-arms plant_steps_arms "FAIL Bench/Arms.lean: not the programs of the series files" page_stage
plant_steps_times() {
    python3 -I - <<'EOF'
import sys

sys.path.insert(0, "steps")
import measure
import speed

record = speed.load()
record["times"]["regexp.escape@1.1.0/onepass prose-300000"].pop()
speed.RECORD.write_text(measure.rendered(record), encoding="utf-8")
EOF
}
with_build=0 probe steps-times plant_steps_times \
    "FAIL measured: regexp.escape@1.1.0/onepass prose-300000: 7 passes, not 8" page_stage

# page + page-browser (contract U17 G3): a sentence changed without its data → the drift; a step's proven row gone, a
# program changed under its row → both keys; an inline style → the rule it breaks; the motion without the frames in
# which a line glides → that case. The last one where a Chrome must be (CI): elsewhere stage page-browser may skip.
plant_page_data() { sed -i '0,/^says = "/s//says = "Planted: /' steps/sentences/Fvdep.Base64.Encode.V1_1_0.toml; }
with_build=0 probe page-data plant_page_data "FAIL page: page/data.js is not made from the files of this tree" page_stage
plant_page_proof() {
    python3 -I - <<'EOF'
import json
from pathlib import Path

path = Path("steps/records/proven.json")
record = json.loads(path.read_text(encoding="utf-8"))
del record["steps"]["base64.encode@1.1.0/groups"]
path.write_text(json.dumps(record), encoding="utf-8")
EOF
    printf '\n-- planted\n' >>steps/Steps/Semver/Compare/Fields.lean
}
with_build=0 probe page-proof plant_page_proof "FAIL page: base64.encode@1.1.0/groups: no proven row
FAIL page: semver.compare@1.1.0/fields: its proven row is not for the files of this tree" page_stage
plant_page_inline() { sed -i 's/<main /<main style="color: red" /' steps/page/index.html; }
with_build=0 probe page-inline plant_page_inline "FAIL page.files.policy: index.html holds a style attribute" page_stage
page_motion_stage() { bash -c 'source tools/gate.sh; FVDEP_PAGE_CASE=motion.glide page_browser'; }
plant_page_motion() { sed -i 's/const gliding = (p) => .*/const gliding = (p) => (p < 1 ? 0 : 1);/' steps/page/stage.js; }
[[ -z "${CI:-}" ]] || with_build=0 probe page-motion plant_page_motion "FAIL page.motion.glide: no line glides" page_motion_stage

# index-history (C7 + C9 `history`): each history breach fails the stage, named; every control run
# is the copy's root commit (no committed index.json, or an unchanged one) and passes.
history_stage() { bash -c 'source tools/gate.sh; index_history'; }
hist_d() { local s=''; for _ in {1..64}; do s+="$1"; done; printf '%s' "$s"; }
hist_op() { printf '{"compat":null,"digest":"%s","id":"base64.encode","obligations":[],"version":"1.0.0"}' "$1"; }
hist_notice() { printf '{"id":"base64.encode","reason":"%s","replacement":null,"version":"1.0.0"}' "$1"; }
hist_record() { # LAST_COMMIT TOOLCHAIN
    printf '{"digest":"%s","id":"base64.encode","kind":"operation","last_commit":"%s","toolchain":"%s","version":"1.0.0"}' \
        "$(hist_d 1)" "$1" "$2"
}
hist_index() { # OPERATIONS REMOVED NOTICES TOOLCHAIN
    printf '{"notices":[%s],"operations":[%s],"removed":[%s],"schema":1,"toolchain":"%s"}\n' "$3" "$1" "$2" \
        "$4" >index.json
}
hist_commit() { git add index.json && git -c user.name=probe -c user.email=probe@invalid commit -q -m "$1"; }
hist_tc=$(<lean-toolchain)
plant_history_digest() {
    hist_index "$(hist_op "$(hist_d 1)")" "" "" "$hist_tc" && hist_commit base &&
        hist_index "$(hist_op "$(hist_d 3)")" "" "" "$hist_tc"
}
plant_history_vanished() {
    hist_index "$(hist_op "$(hist_d 1)")" "" "" "$hist_tc" && hist_commit base && hist_index "" "" "" "$hist_tc"
}
plant_history_toolchain() {
    hist_index "$(hist_op "$(hist_d 1)")" "" "" "$hist_tc" && hist_commit base &&
        hist_index "" "$(hist_record "$(git rev-parse HEAD)" "$hist_tc")" "$(hist_notice r)" "$hist_tc"
}
plant_history_last() {
    hist_index "$(hist_op "$(hist_d 1)")" "" "" "$hist_tc" && hist_commit base &&
        hist_index "" "$(hist_record "$(printf '0%.0s' {1..40})" "$hist_tc")" "$(hist_notice r)" \
            leanprover/lean4:v9.9.9
}
plant_history_notice() {
    hist_index "$(hist_op "$(hist_d 1)")" "" "$(hist_notice first)" "$hist_tc" && hist_commit base &&
        hist_index "$(hist_op "$(hist_d 1)")" "" "$(hist_notice edited)" "$hist_tc"
}
plant_history_diverge() {
    local base left right tree head
    hist_index "$(hist_op "$(hist_d 1)")" "" "" "$hist_tc" && hist_commit base && base="$(git rev-parse HEAD)" &&
        hist_index "$(hist_op "$(hist_d 1)")" "" "$(hist_notice left)" "$hist_tc" && hist_commit left &&
        left="$(git rev-parse HEAD)" && git checkout -q "$base" &&
        hist_index "$(hist_op "$(hist_d 1)")" "" "$(hist_notice right)" "$hist_tc" && hist_commit right &&
        right="$(git rev-parse HEAD)" && git checkout -q "$left" && tree="$(git write-tree)" &&
        head="$(git -c user.name=probe -c user.email=probe@invalid commit-tree "$tree" -p "$left" -p "$right" -m merge)" &&
        git reset -q --hard "$head"
}
plant_history_shallow() { git rev-parse HEAD >.git/shallow; }
probe index-history-digest plant_history_digest "changed its digest" history_stage
probe index-history-vanished plant_history_vanished "base64.encode@1.0.0 vanished" history_stage
probe index-history-toolchain plant_history_toolchain "was removed without a toolchain change" history_stage
probe index-history-last plant_history_last "the removal names lastCommit" history_stage
probe index-history-notice plant_history_notice "the notices do not extend this commit's" history_stage
probe index-history-diverge plant_history_diverge "the parents' notices diverge" history_stage
probe index-history-shallow plant_history_shallow "shallow repository" history_stage

launch
cat "$results"/*
missed="$(cat "$results"/* | grep -c '^PROBE .*: FAILED')"
# A probe job that died before printing its line counts as failed.
reported="$(cat "$results"/* | grep -c '^PROBE ')"
if [[ $reported -ne $n ]]; then
    printf 'gate-probe: %d of %d probes printed no result\n' $((n - reported)) "$n"
    missed=$((missed + n - reported))
fi
printf 'gate-probe: %d probe(s) failed\n' "$missed"
exit "$missed"

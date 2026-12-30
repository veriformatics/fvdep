#!/usr/bin/env bash
# U7 Part B G (contract docs/contracts/U7-judge.md, stage `admit`): `fvdep admit` end to end —
# `admit.launch` = the repo root admits exactly the library (stdout = each operation's
# `ADMITTED <id>@<version>` line in registry order, then the profiles' lines — contract U10 B2: each
# published entry's `ADMITTED`, each preview's `PREVIEW` + what is left open (every claim proven, or no
# operation left) —, nothing else, exit 0;
# stderr holds the scope line);
# `admit.proof-failures` = a copy whose proof build fails each way B6 names (a header that does not
# parse, an import of a proof module Σ lacks, an import cycle, an importer of a failed module, a
# compile error under one proof registry): each module fails alone, so only `semver.parse` is
# refused (`proof build failed (<its compile's reason>)`), the others admitted, exit 1;
# `admit.cache-inside` + `admit.cache-beside` + `admit.cache-linked` = B10 (a relative cache inside
# `<dir>` refused, an absent one beside it passed, a cache subtree linked into it refused);
# `admit.base-unknown` = B9 (`--base` naming no commit);
# `admit.candidate` = B5's oracle (`fvdep-dev admit . --candidate` vs `index.json`);
# `admit.request-cap` = B4a's request cap (`fvdep-dev admit . --limit requestBytes=1024`);
# `admit.controls` = B·G's controls over fixture libraries (`controls.py`; one alone:
# `--case admit.control.<id>`). The cases
# run at once, the two admissions on one fresh FVDEP_CACHE outside every library (the fills are
# shared, K3). `--case <name>` runs one. Its steps run fvdep-step ⇒ a PID namespace of the job's own
# (pidns-check).
set -uo pipefail
cd "$(dirname "$0")/../.." || exit 2
bash tools/pidns-check.sh || exit 2
bin=$PWD/tool/.lake/build/bin/fvdep
dev=$PWD/tool/.lake/build/bin/fvdep-dev
only=""
[ "${1:-}" = "--case" ] && only="${2:-}"
cache=$(mktemp -d); logs=$(mktemp -d)
trap 'rm -rf "$cache" "$logs"' EXIT
scope='^Admitted scope: library snapshot [0-9a-f]{64}, verification profile fvdep/verification/[0-9]+; '
scope+='checked = each entry'"'"'s statement closure; not published, not delivered; trusted base: '
scope+='fvdep trust$'
ops=(base64.encode base64.decode base64.encode_url base64.decode_url semver.parse semver.compare
    regexp.escape)
admitted() { # VERSION OP…: the lines, as EREs
    local version=$1
    shift
    printf "ADMITTED %s@$version\n" "$@" | sed 's/\./\\./g'
}
# The later versions of the operations, registry order.
later() {
    admitted 1.1.0 "${ops[@]}"
    admitted 2.0.0 regexp.escape
}
# The profiles' lines (U10 B2: the published entries, then the previews, registry order each).
profiles() {
    printf '%s\n' 'ADMITTED crates:base64@0\.22\.1@1\.0\.0' 'ADMITTED cpython:base64@3\.14@1\.0\.0' \
        'ADMITTED npm:base64-js@1\.5\.1@1\.0\.0' 'ADMITTED npm:base64-js@1\.5\.1@1\.2\.0' \
        'ADMITTED npm:semver@7\.7\.3@1\.0\.0' 'ADMITTED npm:semver@7\.8\.6@1\.0\.0' \
        'ADMITTED npm:escape-string-regexp@5\.0\.0@1\.0\.0' 'ADMITTED pypi:pyjwt@2\.15\.1@1\.0\.0' \
        'ADMITTED crates:semver@1\.0\.28@1\.0\.0' \
        'PREVIEW npm:base64-js@1\.5\.1@1\.1\.0: every claim proven' \
        'PREVIEW npm:base64-js@1\.5\.1@1\.3\.0: no operations'
}
# One case's verdict: exit RC, stdout = WANT (each line an ERE, anchored), the scope line on stderr.
judge() { # NAME RC WANT START
    local name=$1 want_rc=$2 want=$3 s=$4 rc
    rc=$(cat "$logs/$name.rc")
    if [ "$rc" = "$want_rc" ] &&
        [ "$(wc -l <"$logs/$name.out")" = "$(printf '%s\n' "$want" | wc -l)" ] &&
        paste -d '\n' <(printf '%s\n' "$want") "$logs/$name.out" | awk 'NR % 2 { re = $0; next }
            $0 !~ "^" re "$" { bad = 1 } END { exit bad }' &&
        command grep -qE "$scope" "$logs/$name.err"; then
        echo "PASS admit.$name $(( $(date +%s) - s ))s"
        return 0
    fi
    echo "FAIL admit.$name rc=$rc (want $want_rc)"
    sed 's/^/  stdout: /' "$logs/$name.out"
    tail -n 12 "$logs/$name.err" | sed 's/^/  stderr: /'
    return 1
}
launch() {
    local s
    s=$(date +%s)
    FVDEP_CACHE=$cache "$bin" admit . >"$logs/launch.out" 2>"$logs/launch.err"
    echo $? >"$logs/launch.rc"
    judge launch 0 "$(admitted 1.0.0 "${ops[@]}"; later; profiles)" "$s"
}
proof_failures() {
    local s lib=$logs/lib bad
    s=$(date +%s)
    if ! { mkdir -p "$lib" &&
        git ls-files -z -co --exclude-standard -- lean-toolchain 'Fvdep*' |
        xargs -0 cp --parents -t "$lib"; }; then
        echo "FAIL admit.proof-failures: the fixture copy failed"
        return 1
    fi
    bad=$lib/FvdepProofs/Bad
    mkdir -p "$bad"
    printf 'import "FvdepProofs"\n' >"$bad/Header.lean"
    printf 'import FvdepProofs.Bad.Nope\n' >"$bad/Missing.lean"
    printf 'import FvdepProofs.Bad.CycleB\n' >"$bad/CycleA.lean"
    printf 'import FvdepProofs.Bad.CycleA\n' >"$bad/CycleB.lean"
    printf 'import FvdepProofs.Bad.Header\n' >"$bad/Inherit.lean"
    printf 'theorem FvdepProofs.Bad.no : 1 = 2 := rfl\n' >"$bad/Compile.lean"
    sed -i '1a import FvdepProofs.Bad.Compile' "$lib/FvdepProofs/Registry/Semver/Parse/V1_0_0.lean"
    FVDEP_CACHE=$cache "$bin" admit "$lib" >"$logs/proof-failures.out" 2>"$logs/proof-failures.err"
    echo $? >"$logs/proof-failures.rc"
    judge proof-failures 1 "$(admitted 1.0.0 "${ops[@]:0:4}")
REFUSED semver\.parse@1\.0\.0: proof build failed \(FvdepProofs/Bad/Compile\.lean:[0-9]+: .+\)
$(admitted 1.0.0 "${ops[@]:5}"; later; profiles)" "$s"
}
# B10: a relative FVDEP_CACHE resolving inside `<dir>` (here `<dir>` = the working directory) →
# exit 2 + the overlap line alone, nothing created (refused before any effect).
cache_inside() {
    local s lib=$logs/inside want rc
    s=$(date +%s)
    mkdir -p "$lib"
    want="the cache directory $(realpath -m "$lib/.cache") overlaps the library $(realpath "$lib")"
    (cd "$lib" && FVDEP_CACHE=.cache "$bin" admit .) >"$logs/inside.out" 2>"$logs/inside.err"
    rc=$?
    if [ "$rc" = 2 ] && [ ! -s "$logs/inside.out" ] && [ "$(cat "$logs/inside.err")" = "$want" ] &&
        [ -z "$(find "$lib" -mindepth 1 -print -quit)" ]; then
        echo "PASS admit.cache-inside $(( $(date +%s) - s ))s"
        return 0
    fi
    echo "FAIL admit.cache-inside rc=$rc (want 2 + \"$want\", nothing created)"
    sed 's/^/  stderr: /' "$logs/inside.err" | head -n 4
    find "$lib" -mindepth 1 | head -n 4 | sed 's/^/  created: /'
    return 1
}
# B10: an absent cache beside `<dir>` (its nearest existing ancestor holds `<dir>`) is where the
# cache will be, no overlap ⇒ the run passes B10 (T1 then creates the cache; the empty library
# stops later, exit 2, never on the overlap line).
cache_beside() {
    local s top=$logs/beside rc
    s=$(date +%s)
    mkdir -p "$top/lib"
    FVDEP_CACHE=$top/cache "$bin" admit "$top/lib" >"$logs/beside.out" 2>"$logs/beside.err"
    rc=$?
    if [ "$rc" = 2 ] && ! command grep -q 'overlaps the library' "$logs/beside.err" &&
        [ -d "$top/cache" ] && [ -z "$(find "$top/lib" -mindepth 1 -print -quit)" ]; then
        echo "PASS admit.cache-beside $(( $(date +%s) - s ))s"
        return 0
    fi
    echo "FAIL admit.cache-beside rc=$rc (want 2, no overlap line, the cache created beside)"
    sed 's/^/  stderr: /' "$logs/beside.err" | head -n 4
    return 1
}
# B10: each write-bearing subtree of the cache, linked into `<dir>`, + a linked parent whose subtree
# does not exist yet (`<link>:<rest>`) → exit 2 + the overlap line naming the directory a command would
# write, nothing created there.
cache_linked() {
    local s sub rest top rc want i=0 bad=0
    s=$(date +%s)
    for sub in runs build/v1/entries build/v1/tmp build/v1/locks toolchains/v1 helper library/v2 \
        verdict/v1 build:v1/entries build/v1:entries toolchains:v1 library:v2 verdict:v1; do
        i=$((i + 1))
        top=$logs/linked-$i rest=
        [[ $sub != *:* ]] || rest=/${sub#*:}
        sub=${sub%%:*}
        mkdir -p "$top/lib/store" "$(dirname "$top/cache/$sub")"
        ln -s "$top/lib/store" "$top/cache/$sub"
        want="the cache directory $(realpath "$top/lib/store")$rest overlaps the library $(realpath "$top/lib")"
        FVDEP_CACHE=$top/cache "$bin" admit "$top/lib" >"$top/out" 2>"$top/err"
        rc=$?
        if [ "$rc" != 2 ] || [ -s "$top/out" ] || [ "$(cat "$top/err")" != "$want" ] ||
            [ -n "$(find "$top/lib/store" -mindepth 1 -print -quit)" ]; then
            echo "FAIL admit.cache-linked $sub$rest: rc=$rc (want 2 + \"$want\", nothing created)"
            sed 's/^/  stderr: /' "$top/err" | head -n 4
            bad=1
        fi
    done
    [ "$bad" = 0 ] && echo "PASS admit.cache-linked $(( $(date +%s) - s ))s"
    return "$bad"
}
# B9: `--base` naming no commit of `<dir>` (the repo root: the top of its git work tree) → exit 2 +
# the usage line alone, before T1 (B9's one-line git reads: `--show-toplevel`, the shallow check,
# the revision).
base_unknown() {
    local s rc want='--base nosuchrev names no commit of .'
    s=$(date +%s)
    FVDEP_CACHE=$cache "$bin" admit . --base nosuchrev >"$logs/base.out" 2>"$logs/base.err"
    rc=$?
    if [ "$rc" = 2 ] && [ ! -s "$logs/base.out" ] && [ "$(cat "$logs/base.err")" = "$want" ]; then
        echo "PASS admit.base-unknown $(( $(date +%s) - s ))s"
        return 0
    fi
    echo "FAIL admit.base-unknown rc=$rc (want 2 + \"$want\")"
    sed 's/^/  stderr: /' "$logs/base.err" | head -n 4
    return 1
}
# B5's oracle: the candidate index the shipped plan's global stage builds (`fvdep-dev admit .
# --candidate`) = the committed `index.json` on the toolchain, notices, removed records + each
# operation's (id, version, digest) (`candidate.py`; statuses excluded: provisional in phase 1).
candidate() {
    local s rc
    s=$(date +%s)
    FVDEP_CACHE=$cache "$dev" admit . --candidate >"$logs/cand.out" 2>"$logs/cand.err"
    rc=$?
    if [ "$rc" = 0 ] &&
        python3 -I tests/admit/candidate.py "$logs/cand.out" index.json >"$logs/cand.cmp"; then
        echo "PASS admit.candidate $(( $(date +%s) - s ))s"
        return 0
    fi
    echo "FAIL admit.candidate rc=$rc (want 0 + index.json's toolchain, notices, removed, ops)"
    sed 's/^/  /' "$logs/cand.cmp" 2>/dev/null | head -n 6
    tail -n 6 "$logs/cand.err" | sed 's/^/  stderr: /'
    return 1
}
# B4a: the observation's request past its cap (here 1,024 bytes through the dev seam's limit
# override; T's default = 32 MiB, the library's request 437,576 bytes at 16 entries) = `infra io` before the
# step is staged, stdout empty, that one stderr line.
request_cap() {
    local s rc want='infra io: the observation request passes 1024 bytes'
    s=$(date +%s)
    FVDEP_CACHE=$cache "$dev" admit . --limit requestBytes=1024 >"$logs/request-cap.out" \
        2>"$logs/request-cap.err"
    rc=$?
    if [ "$rc" = 2 ] && [ ! -s "$logs/request-cap.out" ] &&
        [ "$(cat "$logs/request-cap.err")" = "$want" ]; then
        echo "PASS admit.request-cap $(( $(date +%s) - s ))s"
        return 0
    fi
    echo "FAIL admit.request-cap rc=$rc (want 2 + \"$want\", stdout empty)"
    sed 's/^/  stdout: /' "$logs/request-cap.out" | head -n 4
    tail -n 6 "$logs/request-cap.err" | sed 's/^/  stderr: /'
    return 1
}
# B·G's controls: one small fixture library per control (`controls.py`, 4 at once), the stage's
# cache shared (T1's toolchain record computed once).
controls() {
    local sel=()
    if [ -n "$only" ] && [ "$only" != "admit.controls" ]; then
        sel=(--case "$only")
    fi
    python3 -I tests/admit/controls.py "$bin" "$cache" --jobs 4 "${sel[@]}"
}
# The cases, in report order (each = a function above, its name with `_` for `-`).
cases=(launch proof-failures cache-inside cache-beside cache-linked base-unknown candidate request-cap
    controls)
pids=()
for c in "${cases[@]}"; do
    if [ -z "$only" ] || [ "$only" = "admit.$c" ] ||
        { [ "$c" = controls ] && [[ "$only" == admit.control.* ]]; }; then
        "${c//-/_}" >"$logs/$c.verdict" 2>&1 &
        pids+=("$c:$!")
    fi
done
if [ "${#pids[@]}" = 0 ]; then
    echo "admit: no case named $only" >&2
    exit 2
fi
fails=0
for p in "${pids[@]}"; do
    wait "${p#*:}" || fails=$((fails + 1))
    cat "$logs/${p%%:*}.verdict"
done
echo "admit: $(( ${#pids[@]} - fails ))/${#pids[@]} passed"
[ "$fails" = 0 ]

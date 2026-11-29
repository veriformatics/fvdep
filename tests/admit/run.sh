#!/usr/bin/env bash
# U7 Part B G (contract docs/contracts/U7-judge.md, stage `admit`): `fvdep admit` end to end —
# `admit.launch` = the repo root admits exactly the launch library (stdout = the six
# `ADMITTED <id>@1.0.0` lines in registry order, nothing else, exit 0; stderr holds the scope line);
# `admit.proof-failures` = a copy whose proof build fails each way B6 names (a header that does not
# parse, an import of a proof module Σ lacks, an import cycle, an importer of a failed module, a
# compile error under one proof registry): each module fails alone, so only `semver.parse` is
# refused (`proof build failed (<its compile's reason>)`), the other five admitted, exit 1;
# `admit.cache-inside` + `admit.cache-beside` = B10 (a relative cache inside `<dir>` refused, an
# absent one beside it passed); `admit.base-unknown` = B9 (`--base` naming no commit). The cases
# run at once, the two admissions on one fresh FVDEP_CACHE outside every library (the fills are
# shared, K3). `--case <name>` runs one. Its steps run fvdep-step ⇒ a PID namespace of the job's own
# (pidns-check).
set -uo pipefail
cd "$(dirname "$0")/../.." || exit 2
bash tools/pidns-check.sh || exit 2
bin=$PWD/tool/.lake/build/bin/fvdep
only=""
[ "${1:-}" = "--case" ] && only="${2:-}"
cache=$(mktemp -d); logs=$(mktemp -d)
trap 'rm -rf "$cache" "$logs"' EXIT
scope='^Admitted scope: library snapshot [0-9a-f]{64}, verification profile fvdep/verification/1; '
scope+='checked = each entry'"'"'s statement closure; not published, not delivered; trusted base: '
scope+='fvdep trust$'
admitted() { printf 'ADMITTED %s@1.0.0\n' "$@"; }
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
    judge launch 0 "$(admitted base64.encode base64.decode base64.encode_url base64.decode_url \
        semver.parse semver.compare | sed 's/\./\\./g')" "$s"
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
    judge proof-failures 1 "$(admitted base64.encode base64.decode base64.encode_url \
        base64.decode_url | sed 's/\./\\./g')
REFUSED semver\.parse@1\.0\.0: proof build failed \(FvdepProofs/Bad/Compile\.lean:[0-9]+: .+\)
ADMITTED semver\.compare@1\.0\.0" "$s"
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
# The cases, in report order (each = a function above, its name with `_` for `-`).
cases=(launch proof-failures cache-inside cache-beside base-unknown)
pids=()
for c in "${cases[@]}"; do
    if [ -z "$only" ] || [ "$only" = "admit.$c" ]; then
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

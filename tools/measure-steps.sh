#!/usr/bin/env bash
# Measures the steps on a GitHub-hosted runner (docs/contracts/U16-measurement.md M6–M8, H2), one attempt after the
# other, and writes steps/records/measured.json from the first one that counts: at most three for one tree (a void one
# = the control program's times drifted). Run from the desktop: bash tools/measure-steps.sh [--check] <tree-ish>
#   --check = every program once on each of its cases, unscored: before a tree's first attempt.
# Each attempt's raw record stays under .gate/measure/<tree>/; an attempt without a record (a wrong answer, a crash, a
# program past 60 s, a lost runner) counts too + stops here: its cause comes first.
# Exit: 0 = the record is written, 1 = none, 2 = usage, 125 = nothing ran.
set -uo pipefail

root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd -- "$root" || exit 2
mode=run
if [[ "${1:-}" == --check ]]; then mode=check && shift; fi
if [[ $# -ne 1 ]] || ! tree="$(git rev-parse --verify --quiet "$1^{tree}")"; then
    printf 'usage: tools/measure-steps.sh [--check] <tree-ish>\n' >&2
    exit 2
fi
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
cat >"$tmp/$mode.sh" <<EOF
set -uo pipefail
(cd steps && lake build -q bench) || exit 1
python3 -I steps/measure.py $mode /tmp/measure
rc=\$?
[ ! -f /tmp/measure/attempt.json ] || gzip -9 -n -c /tmp/measure/attempt.json | base64 -w 240 | sed 's/^/REC /'
exit "\$rc"
EOF

hosted() { # its status = the script's
    FVDEP_HOSTED_LANE=measure bash tools/hosted-run.sh "$tmp/$mode.sh" "$tree" >"$tmp/out" 2>"$tmp/err"
    local rc=$?
    sed '/^REC /d' "$tmp/out"
    cat -- "$tmp/err" >&2
    return "$rc"
}

if [[ $mode == check ]]; then
    hosted
    exit
fi
out=".gate/measure/$tree"
mkdir -p -- "$out"
for n in 1 2 3; do
    [[ ! -f "$out/$n.json" ]] || continue
    hosted
    rc=$?
    run="$(sed -n 's/^hosted-run: run \([0-9]*\),.*/\1/p' "$tmp/err")"
    [[ -n $run ]] || exit 125
    if [[ $rc == 0 || $rc == 3 ]]; then
        sed -n 's/^REC //p' "$tmp/out" | base64 -d | gunzip >"$out/$n.json" || exit 1
    else
        why="$(sed -n 's/^measure: no record: //p' "$tmp/out" | tail -n 1)"
        python3 -I -c 'import json, sys
print(json.dumps({"result": "no record: " + sys.argv[2], "run": {"id": sys.argv[1], "url": sys.argv[3] + sys.argv[1]}}))' \
            "$run" "${why:-exit $rc}" "https://github.com/veriformatics/fvdep/actions/runs/" >"$out/$n.json"
        exit 1
    fi
    if [[ $rc == 0 ]]; then
        python3 -I steps/measure.py record "$out"/*.json
        exit
    fi
done
printf 'measure-steps: three attempts, none of them counts: rule the protocol again\n' >&2
exit 1

#!/usr/bin/env bash
# Probes tools/hosted-run.sh from the desktop on the real host (GitHub; contract U1 C5): a passing
# script → exit 0 + its output alone on stdout; a failing one → its own exit status + output; an
# untracked file of the checkout reaches the run; a tree with a personal label → 125, the place named,
# nothing pushed; each run's branch is gone after it. Prints PROBE lines; exit = failures.
# The tests run through check().
# shellcheck disable=SC2329
set -uo pipefail

root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd -- "$root" || exit 1
tmp="$(mktemp -d)" missed=0
note="hosted-run-probe-note.txt"
trap 'rm -rf -- "$tmp" "${root:?}/$note"' EXIT

check() { # NAME DETAIL TEST…
    local name="$1" detail="$2"
    shift 2
    if "$@"; then
        printf 'PROBE %s: held (%s)\n' "$name" "$detail"
    else
        printf 'PROBE %s: FAILED (%s)\n' "$name" "$detail"
        missed=$((missed + 1))
    fi
}
# LANE's branch is gone; `refused`: + the run ended 125 naming WHERE.
gone() { [[ -z "$(git ls-remote origin "refs/heads/ci/dev-$1")" ]]; }
both_gone() { gone probe-pass && gone probe-fail; }
refused() { # RC ERR WHERE
    [[ $1 -eq 125 ]] && grep -q -F -- "$3" "$2" && grep -q 'nothing pushed' "$2" && gone probe-label
}

printf 'reached\n' >"$note"
printf 'echo out; echo err >&2; cat %s; lean --version | cut -d" " -f1\n' "$note" >"$tmp/pass.sh"
printf 'echo before; exit 7\n' >"$tmp/fail.sh"
FVDEP_HOSTED_LANE=probe-pass tools/hosted-run.sh "$tmp/pass.sh" >"$tmp/pass.out" 2>"$tmp/pass.err" &
pass=$!
FVDEP_HOSTED_LANE=probe-fail tools/hosted-run.sh "$tmp/fail.sh" >"$tmp/fail.out" 2>"$tmp/fail.err"
rc=$?
check failing-script "rc $rc, want 7; stdout: $(tr '\n' '|' <"$tmp/fail.out")" \
    test "$rc|$(cat "$tmp/fail.out")" = "7|before"
wait "$pass"
rc=$?
check passing-script "rc $rc, want 0; stdout: $(tr '\n' '|' <"$tmp/pass.out")" \
    test "$rc|$(tr '\n' '|' <"$tmp/pass.out")" = "0|out|err|reached|Lean|"
check branch-deleted "both branches" both_gone

# Composed at run time: a literal would itself be a hit in this file.
label="$(printf 'Hosted%s' Mark)"
printf '%s\n' "$label" >"$tmp/labels"
printf 'a line\nby %s\n' "${label^^}" >"$note"
FVDEP_PRIVATE_LABELS="$tmp/labels" FVDEP_HOSTED_LANE=probe-label tools/hosted-run.sh "$tmp/pass.sh" \
    >"$tmp/label.out" 2>"$tmp/label.err"
rc=$?
check label-refused "rc $rc, want 125; $(tail -n 1 "$tmp/label.err")" \
    refused "$rc" "$tmp/label.err" "privacy: $note:2"
FVDEP_PRIVATE_LABELS="$tmp/none" FVDEP_HOSTED_LANE=probe-label tools/hosted-run.sh "$tmp/pass.sh" \
    >/dev/null 2>"$tmp/none.err"
rc=$?
check no-denylist-refused "rc $rc, want 125; $(tail -n 1 "$tmp/none.err")" \
    refused "$rc" "$tmp/none.err" "no denylist on this host"
[[ $missed -eq 0 ]] || tail -n 5 "$tmp"/*.err
printf 'hosted-run-probe: %d probe(s) failed\n' "$missed"
exit "$missed"

#!/usr/bin/env bash
# Runs a script on a GitHub-hosted runner, beside tools/vflab-run (`.claude/rules/gate.md`): iteration +
# measurements that wait for vflab's slice. One commit on origin/main = the tree (this checkout's
# tracked + untracked-unignored files, or <tree-ish>), its workflows replaced by
# .github/workflows/hosted-run.yml alone + the script as dev/run.sh, pushed as ci/dev-<lane> → that
# workflow installs Lean + bubblewrap, restores the lane's `.lake` caches + runs the script at the
# tree's root. Prints the script's output (stdout + stderr) once it ends, exits with its status,
# deletes the branch. Nothing is pushed unless tools/check-privacy.py --require clears that commit.
# Usage: tools/hosted-run.sh <script> [<tree-ish>]   FVDEP_HOSTED_LANE = the lane, [A-Za-z0-9._-]+
# (default: the checkout's directory name): one run per lane at a time, its caches its own.
# Exit: the script's status; 125 = no verdict (setup, push, run or log failed, the lane busy, a
# privacy hit or no denylist: named on stderr); 2 = usage. HUP, INT + TERM cancel the run + delete the branch.
set -uo pipefail

root="$(git -C "$(dirname -- "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)" || exit 2
lane="${FVDEP_HOSTED_LANE:-$(basename -- "$root")}"
if [[ $# -lt 1 || $# -gt 2 || ! -f "${1:-}" || ! "$lane" =~ ^[A-Za-z0-9._-]+$ ]]; then
    printf 'usage: tools/hosted-run.sh <script> [<tree-ish>]   (FVDEP_HOSTED_LANE = [A-Za-z0-9._-]+)\n' >&2
    exit 2
fi
script="$(realpath -- "$1")" tree="${2:-}" branch="ci/dev-$lane"
cd -- "$root" || exit 2
# shellcheck source=tools/ci-gate.sh
source tools/ci-gate.sh # gh_read, run_id, ci_await

fail() {
    printf 'hosted-run: %s\n' "$1" >&2
    exit 125
}

tmp="$(mktemp -d)" pushed="" run="" waiter=""
# The branch goes while it still names this run's commit; an unfinished run is cancelled first.
# shellcheck disable=SC2329  # run by the trap
finish() {
    local rc=$?
    trap '' HUP INT TERM
    [[ -z $waiter ]] || pkill -TERM -P "$waiter" 2>/dev/null
    [[ -z $waiter ]] || kill "$waiter" 2>/dev/null
    if [[ -n $pushed ]]; then
        [[ -z $run || -n ${ended:-} ]] || gh run cancel "$run" >/dev/null 2>&1
        git push -q --force-with-lease="refs/heads/$branch:$pushed" origin ":refs/heads/$branch" ||
            printf 'hosted-run: %s was not deleted\n' "$branch" >&2
    fi
    rm -rf -- "$tmp"
    exit "$rc"
}
trap finish EXIT
trap 'exit 129' HUP
trap 'exit 130' INT
trap 'exit 143' TERM

# The commit, through a scratch index: the real index + working tree stay untouched.
export GIT_INDEX_FILE="$tmp/index"
if [[ -n $tree ]]; then
    git read-tree "$tree^{tree}" || fail "no tree $tree"
else
    cp -- "$(env -u GIT_INDEX_FILE git rev-parse --git-path index)" "$tmp/index" 2>/dev/null
    git add -A || fail 'the working tree cannot be read'
fi
workflow=.github/workflows/hosted-run.yml
if ! { git ls-files -z -- .github/workflows dev | git update-index -z --force-remove --stdin &&
    git update-index --add --cacheinfo "100644,$(git hash-object -w -- "$workflow"),$workflow" &&
    git update-index --add --cacheinfo "100755,$(git hash-object -w -- "$script"),dev/run.sh" &&
    given="$(git write-tree)"; }; then
    fail 'the pushed tree cannot be built'
fi
unset GIT_INDEX_FILE
git fetch -q origin main || fail 'origin/main cannot be fetched'
commit="$(git commit-tree "$given" -p "$(git rev-parse origin/main)" -m "hosted run ($lane); never merged")" ||
    fail 'the commit cannot be built'
python3 -I tools/check-privacy.py --require --commit "$commit" >&2 ||
    fail 'nothing pushed (privacy check)'

git push -q --force-with-lease="refs/heads/$branch:" origin "$commit:refs/heads/$branch" ||
    fail "$branch exists (another run of this lane, or a stopped one's leftover) or the push failed"
pushed="$commit"
run="$(run_id hosted-run "$commit" "$branch")"
[[ -n $run ]] || fail "no run appeared for $branch"
printf 'hosted-run: run %s, commit %s, tree %s\n' "$run" "${commit:0:7}" "$given" >&2
# In the background: a signal's trap runs at once in `wait`, only after a foreground command.
ci_await "$run" 14400 15 &
waiter=$!
wait "$waiter" || fail "run $run did not complete"
ended=1
# The script's output lies between two marks that name the commit, each on a line of its own; the log
# prefixes every line with the job, the step + a timestamp.
gh_read gh run view "$run" --log >"$tmp/log" || fail "the log of run $run is unreadable"
awk -v b="hosted-run $commit begins" -v e="hosted-run $commit ends: " '
    { sub(/^[^\t]*\t[^\t]*\t(\357\273\277)?[0-9TZ:.-]+ ?/, "") }
    !on && $0 == b { on = 1; next }
    # The empty line before the end mark is the workflow'"'"'s (it closes an unfinished last line).
    on && index($0, e) == 1 {
        if (held && last != "") print last
        rc = substr($0, length(e) + 1); on = 0; done = 1; next
    }
    on { if (held) print last; last = $0; held = 1 }
    END { if (!done || rc !~ /^[0-9]+$/) exit 125; print rc >"/dev/stderr" }' "$tmp/log" 2>"$tmp/rc" ||
    fail "run $run ended without the script's status (gh run view $run --log-failed)"
exit "$(tail -n 1 "$tmp/rc")"

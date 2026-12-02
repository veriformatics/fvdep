#!/usr/bin/env bash
# CI gate (.claude/rules/gate.md): the full gate on GitHub for the committed HEAD. Pushes it to
# ci/<unit>, waits for that commit's gate + codeql runs, and is green only when every shard job of
# tools/gate.sh completed with conclusion success (a missing, skipped, cancelled or timed-out job is
# red), the codeql run succeeded and code scanning holds no open alert on ci/<unit>. Prints the
# commit, its tree, each job's conclusion + wall-clock and the fan-out time; deletes the branch
# when green, and only while it still names the tested commit. Never pushes main.
# Usage: tools/ci-gate.sh <unit>. rc 0 = green, 1 = red (branch kept), 2 = no run to judge or an
# invalid call.
set -uo pipefail

# Jobs (arguments: tools/gate.sh `ci_jobs` — each shard, the probes shard's parts `probes k/N`)
# without exactly one job `gate (<job>)` of conclusion success in a `gh run view --json jobs`
# document (stdin-free: the document is $1). Probed with fixtures.
ci_missing() {
    local doc="$1"
    shift
    jq -r --args '
        . as $run | $ARGS.positional[]
        | . as $s | [$run.jobs[] | select(.name == "gate (\($s))" and .conclusion == "success")]
        | if length == 1 then empty else $s end' "$@" <<<"$doc"
}

# Waits for run $1 to report `completed` (deadline $2 s, pause $3 s between watches): `gh run watch`
# ends early on a transient API error (`failed to get jobs: HTTP 502`) while the run still runs ⇒ its
# exit status is never the verdict; the run's own status decides. rc 1 = still not completed at the
# deadline (no verdict). Probed with a stub `gh`.
ci_await() {
    local end=$((SECONDS + $2)) status=""
    while ((SECONDS < end)); do
        gh run watch "$1" --interval 15 >/dev/null
        status="$(gh run view "$1" --json status --jq .status)" && [[ "$status" == completed ]] &&
            return 0
        printf 'ci-gate: run %s not completed after its watch (status %s); watching again\n' "$1" \
            "${status:-unreadable}" >&2
        sleep "$3"
    done
    printf 'ci-gate: run %s did not complete within %s s\n' "$1" "$2" >&2
    return 1
}

# A read of the GitHub API, retried over transient errors (5 tries, 10 s apart).
gh_read() {
    local _
    for _ in 1 2 3 4 5; do
        "$@" && return 0
        sleep 10
    done
    return 1
}

# The id of workflow $1's run (.github/workflows/$1.yml) for commit $2 on branch $3, waiting up to
# $4 tries (default 180) 5 s apart = 15 min for it to appear. Each try reads both run lists — the
# repository's, filtered by workflow path, then the workflow's own: either has stayed empty for minutes
# while the run existed + ran (the workflow's list 5 min, the repository's 15 min).
run_id() {
    local id="" _
    for _ in $(seq "${4:-180}"); do
        id="$(gh api "repos/{owner}/{repo}/actions/runs?head_sha=$2&branch=$3&per_page=100" \
            --jq "[.workflow_runs[] | select(.path == \".github/workflows/$1.yml\")] | max_by(.id) | .id // empty")"
        [[ -n "$id" ]] && break
        id="$(gh api "repos/{owner}/{repo}/actions/workflows/$1.yml/runs?head_sha=$2&branch=$3&per_page=100" \
            --jq '[.workflow_runs[]] | max_by(.id) | .id // empty')"
        [[ -n "$id" ]] && break
        sleep 5
    done
    printf '%s' "$id"
}

main() {
    root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
    cd -- "$root" || exit 2
    [[ $# -eq 1 && "$1" =~ ^[A-Za-z0-9._-]+$ ]] || {
        printf 'usage: tools/ci-gate.sh <unit>   (unit = [A-Za-z0-9._-]+)\n' >&2
        exit 2
    }
    branch="ci/$1"
    # CI checks out the commit alone: an uncommitted edit would go untested yet look tested.
    if [[ -n "$(git status --porcelain)" ]]; then
        printf 'ci-gate: uncommitted changes; commit (or amend) first\n' >&2
        exit 2
    fi
    sha="$(git rev-parse HEAD)" || exit 2
    tree="$(git rev-parse 'HEAD^{tree}')" || exit 2
    mapfile -t shards < <(bash -c 'source tools/gate.sh; ci_jobs')
    [[ ${#shards[@]} -gt 0 ]] || {
        printf 'ci-gate: tools/gate.sh names no shard\n' >&2
        exit 2
    }
    git push -f -q origin "HEAD:refs/heads/$branch" || exit 2

    gate_id="$(run_id gate "$sha" "$branch")"
    codeql_id="$(run_id codeql "$sha" "$branch")"
    if [[ -z "$gate_id" || -z "$codeql_id" ]]; then
        printf 'ci-gate: no gate (%s) or codeql (%s) run for %s on %s within 15 min\n' \
            "${gate_id:-none}" "${codeql_id:-none}" "${sha:0:7}" "$branch" >&2
        exit 2
    fi
    printf 'ci-gate: gate run %s · codeql run %s · commit %s · tree %s\n' "$gate_id" "$codeql_id" \
        "${sha:0:7}" "$tree"

    # No verdict without a completed run (branch kept): a CI job's own timeout ends a run within 4 h.
    ci_await "$gate_id" 14400 15 || exit 2
    ci_await "$codeql_id" 14400 15 || exit 2
    jobs="$(gh_read gh run view "$gate_id" --json headSha,conclusion,jobs)" || {
        printf 'ci-gate: run %s unreadable\n' "$gate_id" >&2
        exit 2
    }
    gate_rc=1
    [[ "$(jq -r .conclusion <<<"$jobs")" == success ]] && gate_rc=0
    codeql="$(gh_read gh run view "$codeql_id" --json conclusion --jq .conclusion)" || {
        printf 'ci-gate: run %s unreadable\n' "$codeql_id" >&2
        exit 2
    }
    codeql_rc=1
    [[ "$codeql" == success ]] && codeql_rc=0
    jq -r '
        def secs: if .completedAt and .startedAt then ((.completedAt | fromdate) - (.startedAt | fromdate) | tostring) + "s" else "?" end;
        (.jobs[] | "\(.name) \(.conclusion // .status) \(secs)"),
        ([.jobs[] | select(.name | startswith("gate")) | select(.completedAt and .startedAt)] |
            if length > 0 then "gate fan-out \((map(.completedAt | fromdate) | max) - (map(.startedAt | fromdate) | min))s" else empty end)' <<<"$jobs"
    missing="$(ci_missing "$jobs" "${shards[@]}")"
    head_sha="$(jq -r .headSha <<<"$jobs")"
    alerts="$(gh api "repos/{owner}/{repo}/code-scanning/alerts?ref=refs/heads/$branch&state=open&per_page=100" \
        --jq 'length' 2>&1)" || alerts="unreadable ($alerts)"
    printf 'codeql: run rc %d, open alerts on %s: %s\n' "$codeql_rc" "$branch" "$alerts"
    if [[ $gate_rc -ne 0 || -n "$missing" || "$head_sha" != "$sha" || $codeql_rc -ne 0 ||
        "$alerts" != 0 ]]; then
        printf 'ci-gate: red (gate run not success: %d; shards without a successful job: %s; run commit %s; codeql not success: %d; open alerts %s); %s kept (gh run view %s --log-failed)\n' \
            "$gate_rc" "${missing//$'\n'/ }" "${head_sha:0:7}" "$codeql_rc" "$alerts" "$branch" "$gate_id" >&2
        exit 1
    fi
    if git push -q --force-with-lease="refs/heads/$branch:$sha" origin ":refs/heads/$branch"; then
        printf 'ci-gate: green; %s deleted\n' "$branch"
    else
        printf 'ci-gate: green, but %s was not deleted (it no longer names %s?)\n' "$branch" "${sha:0:7}" >&2
    fi
}

# Sourcing exposes ci_missing + ci_await without pushing (tools/gate-probe.sh).
if [[ "${BASH_SOURCE[0]}" == "${0}" ]]; then
    main "$@"
fi

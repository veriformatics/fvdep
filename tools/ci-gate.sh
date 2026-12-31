#!/usr/bin/env bash
# CI gate (.claude/rules/gate.md): the full gate on GitHub for the committed HEAD. Pushes it to
# ci/<unit>, waits for that commit's gate + codeql runs, and is green only when every shard job of
# tools/gate.sh completed with conclusion success (a missing, skipped, cancelled or timed-out job is
# red), the codeql run succeeded and code scanning holds no open alert on ci/<unit>. Prints the
# commit, its tree, each job's conclusion + wall-clock and the fan-out time; deletes the branch
# when green, and only while it still names the tested commit. Never pushes main. Before the push:
# every completed run of the weekly fuzz campaign on main that did not succeed holds a ruling row in
# tests/fuzz/RUNS.tsv (`fuzz_watch`), else nothing is pushed.
# Usage: tools/ci-gate.sh <unit> | --commit <sha>. rc 0 = green, 1 = red (branch kept) or an unruled red
# campaign, 2 = no run to judge, an unreadable campaign list or ledger, or an invalid call. --commit =
# the same verdict on a commit that main holds, nothing pushed (release.yml asks for it).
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
        gh run watch "$1" --interval 60 >/dev/null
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

# The weekly campaign (.github/workflows/fuzz.yml: schedule + dispatch, from main alone) reaches the
# unit flow here: every completed run of it on main that did not succeed needs a ruling row in
# tests/fuzz/RUNS.tsv (run id, its conclusion, the ruling) before any unit's CI gate. $1 = the run list
# as `gh api --paginate` prints it (its pages' JSON objects in a row; stdin-free: probed with
# fixtures), $2 = the ledger. Prints one line per run without a matching row (id, conclusion, event,
# date, commit). No complete run list (no page, a page without its runs or count, fewer runs than the
# count) or a ledger row outside its format = jq's error (exit ≠ 0: no verdict).
fuzz_unrecorded() {
    jq -r -s --rawfile ledger "$2" '
        if length == 0 or any(.[]; (.workflow_runs | type) != "array" or (.total_count | type) != "number")
        then error("no fuzz.yml run list") else . end
        | [.[].workflow_runs[]] as $runs
        | if ($runs | length) < .[0].total_count
          then error("the run list holds \($runs | length) of \(.[0].total_count) runs") else . end
        | ($ledger | split("\n") | map(select(test("^(#|$)") | not))
            | map(if test("^[0-9]+\t[a-z_]+\t[^\t]+$") then split("\t") | {key: .[0], value: .[1]}
                  else error("tests/fuzz/RUNS.tsv: a row outside its format: \(.)") end)
            | from_entries) as $known
        | $runs[]
        | select(.head_branch == "main" and .status == "completed" and .conclusion != "success")
        | select($known[.id | tostring] != .conclusion)
        | "\(.id) \(.conclusion) \(.event) \(.created_at) \(.head_sha[0:7])"' <<<"$1"
}

# fuzz_unrecorded over GitHub's list: rc 0 = every red campaign ruled, 1 = one without a row (named,
# with the command reading its inputs), 2 = the list or the ledger unreadable (no verdict: never
# clean).
fuzz_watch() {
    local doc missing
    if ! doc="$(gh_read gh api --paginate "repos/{owner}/{repo}/actions/workflows/fuzz.yml/runs?branch=main&per_page=100")" ||
        ! missing="$(fuzz_unrecorded "$doc" tests/fuzz/RUNS.tsv)"; then
        printf 'ci-gate: the fuzz.yml run list or tests/fuzz/RUNS.tsv is unreadable; no verdict on the weekly campaigns\n' >&2
        return 2
    fi
    [[ -z $missing ]] && return 0
    printf 'ci-gate: red fuzz.yml campaigns on main without a ruling in tests/fuzz/RUNS.tsv (their inputs: gh run download <id> -n fuzz-<target>; pin + fix them: .claude/rules/checks.md):\n%s\n' \
        "$missing" >&2
    return 1
}

# The id of workflow $1's run (.github/workflows/$1.yml) for commit $2 on branch $3, waiting up to
# $4 tries (default 180) 5 s apart = 15 min for it to appear. Each try reads both run lists — the
# repository's, filtered by workflow path, then the workflow's own: either has stayed empty for minutes
# while the run existed + ran (the workflow's list 5 min, the repository's 15 min). A failed read prints
# GitHub's error document on stdout (a workflow main does not hold yet: 404) → a number alone is an id.
run_id() {
    local id="" _
    for _ in $(seq "${4:-180}"); do
        id="$(gh api "repos/{owner}/{repo}/actions/runs?head_sha=$2&branch=$3&per_page=100" \
            --jq "[.workflow_runs[] | select(.path == \".github/workflows/$1.yml\")] | max_by(.id) | .id // empty")"
        [[ $id =~ ^[0-9]+$ ]] && break
        id="$(gh api "repos/{owner}/{repo}/actions/workflows/$1.yml/runs?head_sha=$2&branch=$3&per_page=100" \
            --jq '[.workflow_runs[]] | max_by(.id) | .id // empty')"
        [[ $id =~ ^[0-9]+$ ]] && break
        id=""
        sleep 5
    done
    printf '%s' "$id"
}

# What a push needs of the checkout (cwd): no uncommitted change (CI checks out the commit alone: an
# uncommitted edit would go untested yet look tested) + no personal label in its files or in a reachable
# commit's message (tools/check-privacy.py over this host's denylist; no denylist = no push). rc 0 =
# ready, 1 = a label, 2 = a dirty tree or no verdict. Probed.
ci_ready() {
    local rc
    if [[ -n "$(git status --porcelain)" ]]; then
        printf 'ci-gate: uncommitted changes; commit (or amend) first\n' >&2
        return 2
    fi
    python3 -I tools/check-privacy.py --require >&2
    rc=$?
    [[ $rc -eq 0 ]] || printf 'ci-gate: nothing pushed (privacy check rc %d)\n' "$rc" >&2
    return "$rc"
}

# The verdict on commit $1 of branch $2 from its gate run $3 + its codeql run $4, both awaited; the rest = the jobs that must
# have succeeded (tools/gate.sh `ci_jobs`). Prints each job + its wall-clock. rc 0 = green, 1 = red, named, 2 = no verdict (a
# run that did not complete: a CI job's own timeout ends one within 4 h; an unreadable one). Probed.
ci_judge() {
    local sha="$1" branch="$2" gate_id="$3" codeql_id="$4" jobs gate_rc=1 codeql codeql_rc=1 missing head_sha alerts
    shift 4
    ci_await "$gate_id" 14400 15 || return 2
    ci_await "$codeql_id" 14400 15 || return 2
    jobs="$(gh_read gh run view "$gate_id" --json headSha,conclusion,jobs)" || {
        printf 'ci-gate: run %s unreadable\n' "$gate_id" >&2
        return 2
    }
    [[ "$(jq -r .conclusion <<<"$jobs")" == success ]] && gate_rc=0
    codeql="$(gh_read gh run view "$codeql_id" --json conclusion --jq .conclusion)" || {
        printf 'ci-gate: run %s unreadable\n' "$codeql_id" >&2
        return 2
    }
    [[ "$codeql" == success ]] && codeql_rc=0
    jq -r '
        def secs: if .completedAt and .startedAt then ((.completedAt | fromdate) - (.startedAt | fromdate) | tostring) + "s" else "?" end;
        (.jobs[] | "\(.name) \(.conclusion // .status) \(secs)"),
        ([.jobs[] | select(.name | startswith("gate")) | select(.completedAt and .startedAt)] |
            if length > 0 then "gate fan-out \((map(.completedAt | fromdate) | max) - (map(.startedAt | fromdate) | min))s" else empty end)' <<<"$jobs"
    missing="$(ci_missing "$jobs" "$@")"
    head_sha="$(jq -r .headSha <<<"$jobs")"
    alerts="$(gh api "repos/{owner}/{repo}/code-scanning/alerts?ref=refs/heads/$branch&state=open&per_page=100" \
        --jq 'length' 2>&1)" || alerts="unreadable ($alerts)"
    printf 'codeql: run rc %d, open alerts on %s: %s\n' "$codeql_rc" "$branch" "$alerts"
    [[ $gate_rc -ne 0 || -n "$missing" || "$head_sha" != "$sha" || $codeql_rc -ne 0 || "$alerts" != 0 ]] || return 0
    printf 'ci-gate: red (gate run not success: %d; shards without a successful job: %s; run commit %s; codeql not success: %d; open alerts %s): gh run view %s --log-failed\n' \
        "$gate_rc" "${missing//$'\n'/ }" "${head_sha:0:7}" "$codeql_rc" "$alerts" "$gate_id" >&2
    return 1
}

# --commit: ci_judge over the runs that commit $1 had on main; the rest = the jobs, as there. Probed.
ci_commit() {
    local sha="$1" gate_id codeql_id
    shift
    gate_id="$(run_id gate "$sha" main 3)"
    codeql_id="$(run_id codeql "$sha" main 3)"
    if [[ -z "$gate_id" || -z "$codeql_id" ]]; then
        printf 'ci-gate: no gate (%s) or codeql (%s) run for %s on main\n' "${gate_id:-none}" "${codeql_id:-none}" "${sha:0:7}" >&2
        return 2
    fi
    ci_judge "$sha" main "$gate_id" "$codeql_id" "$@" || return $?
    printf 'ci-gate: commit %s of main is green\n' "${sha:0:7}"
}

main() {
    local root branch sha tree gate_id codeql_id
    local -a shards
    root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
    cd -- "$root" || exit 2
    mapfile -t shards < <(bash -c 'source tools/gate.sh; ci_jobs')
    [[ ${#shards[@]} -gt 0 ]] || {
        printf 'ci-gate: tools/gate.sh names no shard\n' >&2
        exit 2
    }
    if [[ $# -eq 2 && "$1" == --commit && "$2" =~ ^[0-9a-f]{40}$ ]]; then
        ci_commit "$2" "${shards[@]}"
        exit
    fi
    [[ $# -eq 1 && "$1" =~ ^[A-Za-z0-9._][A-Za-z0-9._-]*$ ]] || {
        printf 'usage: tools/ci-gate.sh <unit> | --commit <sha>   (unit = [A-Za-z0-9._-]+, no "-" first)\n' >&2
        exit 2
    }
    branch="ci/$1"
    ci_ready || exit $?
    sha="$(git rev-parse HEAD)" || exit 2
    tree="$(git rev-parse 'HEAD^{tree}')" || exit 2
    # A red weekly campaign on main without a ruling stops every unit here (nothing pushed).
    fuzz_watch || exit $?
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

    ci_judge "$sha" "$branch" "$gate_id" "$codeql_id" "${shards[@]}" || exit $? # the branch stays
    if git push -q --force-with-lease="refs/heads/$branch:$sha" origin ":refs/heads/$branch"; then
        printf 'ci-gate: green; %s deleted\n' "$branch"
    else
        printf 'ci-gate: green, but %s was not deleted (it no longer names %s?)\n' "$branch" "${sha:0:7}" >&2
    fi
}

# Sourcing exposes its functions without a push (tools/gate-probe.sh).
if [[ "${BASH_SOURCE[0]}" == "${0}" ]]; then
    main "$@"
fi

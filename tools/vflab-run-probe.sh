#!/usr/bin/env bash
# Probes tools/vflab-run + tools/vflab-reclaim.sh from the desktop on the real host (contract U1
# R1–R6): the command's exit status comes back unchanged; a command ended by a signal, an OOM kill
# or the timeout never exits 0; arguments stay literal; the remote workspace path maps back to
# this worktree on both streams; the workspace holds exactly the worktree's file set; each unit's
# /tmp is its own; reclaim removes an orphaned fvdep workspace + keeps this one. Prints PROBE
# lines; exit = failures.
set -uo pipefail

root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
run="$root/tools/vflab-run"
host="${FVDEP_VFLAB:-vflab}"
missed=0

# check NAME DETAIL TEST… — TEST (a `test` expression) must hold.
check() {
    local name="$1" detail="$2"
    shift 2
    if "$@"; then
        printf 'PROBE %s: held (%s)\n' "$name" "$detail"
    else
        printf 'PROBE %s: FAILED (%s)\n' "$name" "$detail"
        missed=$((missed + 1))
    fi
}

"$run" bash -c 'exit 7' >/dev/null 2>&1
rc=$?
check exit-status "rc $rc, want 7" test "$rc" -eq 7

for sig in HUP INT TERM PIPE KILL XFSZ; do
    "$run" bash -c "kill -$sig \$\$" >/dev/null 2>&1
    rc=$?
    check "signal-$sig" "rc $rc, want nonzero" test "$rc" -ne 0
done

FVDEP_VFLAB_MEMORY=64M "$run" python3 -I -c 'b = bytearray(512 * 1024 * 1024)' >/dev/null 2>&1
rc=$?
check oom "rc $rc, want nonzero" test "$rc" -ne 0

FVDEP_VFLAB_TIMEOUT=2 "$run" sleep 30 >/dev/null 2>&1
rc=$?
check timeout "rc $rc, want nonzero" test "$rc" -ne 0

# Malformed settings stop before any remote action (2); unchecked, each would exit 0 (no
# deadline), split the remote command line or hand ssh an option (125).
for bad in timeout-zero:FVDEP_VFLAB_TIMEOUT=0 'timeout-shell:FVDEP_VFLAB_TIMEOUT=60;true' \
    memory-infinity:FVDEP_VFLAB_MEMORY=infinity 'memory-space:FVDEP_VFLAB_MEMORY=1G x' \
    host-option:FVDEP_VFLAB=-oProxyCommand=true; do
    env "${bad#*:}" "$run" true >/dev/null 2>&1
    rc=$?
    check "setting-${bad%%:*}" "${bad#*:}: rc $rc, want 2" test "$rc" -eq 2
done

# A MemoryMax at or above the slice's cap is refused on the host (125, naming it): an OOM must
# stay inside the unit, never reach fvapi's processes in the shared slice.
err="$(FVDEP_VFLAB_MEMORY=64T "$run" true 2>&1 >/dev/null)"
rc=$?
named=0
grep -q 'is not below the cap of' <<<"$err" && named=1
check memory-above-slice "rc $rc, named $named, want 125 + 1" test "$rc" -eq 125 -a "$named" -eq 1

# shellcheck disable=SC2016
literal='$HOME $$ ${PATH}'
out="$("$run" printf '%s' "$literal" 2>/dev/null)"
check literal-argv "output \"$out\"" test "$out" = "$literal"

out="$("$run" pwd 2>/dev/null)"
check path-map-stdout "output \"$out\"" test "$out" = "$root"

out="$("$run" bash -c 'pwd >&2' 2>&1 >/dev/null | grep -v '^vflab-run: ')"
check path-map-stderr "output \"$out\"" test "$out" = "$root"

err="$("$run" true 2>&1 >/dev/null)"
check resource-summary "stderr \"$err\"" grep -q '^vflab-run: Finished with result: success; .*Memory peak' <<<"$err"

# Workspace = exactly the worktree's file set: a deleted tracked file + a deleted untracked file
# disappear, an ignored file never uploads, executable bits + symlinks survive.
printf 'stale\n' >"$root/probe-stale.txt"
"$run" test -e probe-stale.txt >/dev/null 2>&1
rc=$?
rm -f "$root/probe-stale.txt"
"$run" test ! -e probe-stale.txt >/dev/null 2>&1
rc2=$?
check deleted-untracked "present rc $rc, after deletion rc $rc2" test "$rc$rc2" = 00
mv "$root/LICENSE" "$root/.probe-LICENSE"
trap 'mv -n "$root/.probe-LICENSE" "$root/LICENSE" 2>/dev/null' EXIT
"$run" test ! -e LICENSE >/dev/null 2>&1
rc=$?
mv "$root/.probe-LICENSE" "$root/LICENSE"
check deleted-tracked "rc $rc, want 0 (LICENSE absent remotely while deleted here)" test "$rc" -eq 0
mkdir -p "$root/.scratch"
printf 'canary\n' >"$root/.scratch/probe-canary"
"$run" test ! -e .scratch/probe-canary >/dev/null 2>&1
rc=$?
rm -f "$root/.scratch/probe-canary"
check ignored-file "rc $rc, want 0 (absent remotely)" test "$rc" -eq 0
# The gate's step ledger (.gate/) outlives the reset, like the caches.
"$run" bash -c 'mkdir -p .gate && printf kept >.gate/probe-kept' >/dev/null 2>&1
"$run" test -e .gate/probe-kept >/dev/null 2>&1
rc=$?
"$run" rm -f .gate/probe-kept >/dev/null 2>&1
check ledger-kept "rc $rc, want 0 (kept across runs)" test "$rc" -eq 0
# A killed gate leaves its probe copies in .gate/ (its exit trap never runs): the next run drops them.
"$run" bash -c 'mkdir -p .gate/probe.left/tmp.a && printf left >.gate/probe.left/tmp.a/f' >/dev/null 2>&1
"$run" test ! -e .gate/probe.left >/dev/null 2>&1
rc=$?
check probe-copies "rc $rc, want 0 (a killed gate's copies gone)" test "$rc" -eq 0
printf '#!/bin/sh\n' >"$root/probe-exec.sh"
chmod +x "$root/probe-exec.sh"
ln -s probe-exec.sh "$root/probe-link"
"$run" bash -c 'test -x probe-exec.sh && test -L probe-link' >/dev/null 2>&1
rc=$?
rm -f "$root/probe-exec.sh" "$root/probe-link"
check exec-bit-symlink "rc $rc, want 0" test "$rc" -eq 0
# A `.lake/` cache persists in a directory of the worktree's file set alone (rsync's perishable
# filter): a remote directory outside the set (a run's leftover, e.g. an interrupted suite's
# fixture) goes at the next sync, its `.lake/` included, with no notice on either stream — the
# command's stdout comes back alone (`tools/ledger-doc.sh` + `tools/update-index.sh` write it as their
# file). Unfixed, rsync keeps the stale directory + prints `cannot delete non-empty directory`.
"$run" bash -c 'mkdir -p probe-stale-dir/.lake tests/.lake && printf kept >probe-stale-dir/.lake/kept &&
    printf kept >tests/.lake/probe-kept' >/dev/null 2>&1
errf="$(mktemp)"
out="$("$run" printf only 2>"$errf")"
rc=$?
err="$(grep -v '^vflab-run: ' "$errf")"
rm -f "$errf"
check sync-stdout "rc $rc, stdout \"$out\", stderr \"$err\", want 0 + only + none" \
    test "$rc" -eq 0 -a "$out" = only -a -z "$err"
# shellcheck disable=SC2016
"$run" bash -c 'r=0; test ! -e probe-stale-dir || r=3; test -e tests/.lake/probe-kept || r=4
    rm -rf probe-stale-dir tests/.lake; exit $r' >/dev/null 2>&1
rc=$?
check sync-perishable "rc $rc, want 0 (the stale directory gone, a listed directory's .lake/ kept)" \
    test "$rc" -eq 0

# An edit that keeps a file's size + its mtime's second reaches the run (the sync compares bytes),
# and a killed run's leftover index.lock in the workspace's repository blocks nothing.
printf 'old\n' >"$root/probe-bytes"
touch -d @1700000000 "$root/probe-bytes"
"$run" bash -c 'touch .git/index.lock' >/dev/null 2>&1
printf 'new\n' >"$root/probe-bytes"
touch -d @1700000000 "$root/probe-bytes"
out="$("$run" cat probe-bytes 2>/dev/null)"
rc=$?
rm -f "$root/probe-bytes"
check sync-bytes "rc $rc, read \"$out\", want 0 + new" test "$rc" -eq 0 -a "$out" = new

# Runs of one worktree serialize: two 3 s runs take ≥ 6 s together.
start=$SECONDS
"$run" sleep 3 >/dev/null 2>&1 &
p1=$!
"$run" sleep 3 >/dev/null 2>&1 &
p2=$!
wait "$p1"
r1=$?
wait "$p2"
r2=$?
took=$((SECONDS - start))
check same-worktree-serial "rcs $r1 $r2, ${took}s, want 0 0 + ≥ 6 s" test "$r1$r2" = 00 -a "$took" -ge 6

# A linked worktree gets its own fvdep- workspace (its path maps back to it); once the worktree is
# gone, reclaim removes that workspace and keeps this worktree's.
wt_tmp="$(mktemp -d)"
wt="$wt_tmp/probe-wt"
git -C "$root" worktree add -q --detach "$wt" HEAD
mkdir -p "$wt/tools"
cp "$run" "$wt/tools/vflab-run"
out="$("$wt/tools/vflab-run" pwd 2>/dev/null)"
rc=$?
wt_id="fvdep-probe-wt-$(printf '%s' "$wt" | sha256sum | cut -c1-8)"
git -C "$root" worktree remove --force "$wt"
rmdir "$wt_tmp"
check linked-worktree "rc $rc, output \"$out\"" test "$rc" -eq 0 -a "$out" = "$wt"
own_id="fvdep-$(basename -- "$root" | tr -c 'A-Za-z0-9._\n-' _)-$(printf '%s' "$root" | sha256sum | cut -c1-8)"
reclaim="$(bash "$root/tools/vflab-reclaim.sh" 2>&1)"
left="$(ssh -o BatchMode=yes "$host" "ls -d ~/gate/ws/$wt_id ~/gate/ws/$own_id 2>/dev/null | xargs -r -n1 basename")"
check reclaim "removed $wt_id, kept $own_id: left [$left]" test "$left" = "$own_id"
[[ "$left" == "$own_id" ]] || printf '%s\n' "$reclaim" | sed 's/^/    reclaim: /'

# A workspace recorded for another path is refused (exit 125), then restored.
ssh -o BatchMode=yes "$host" "printf '/elsewhere\n' >~/gate/ws/$own_id.origin"
"$run" true >/dev/null 2>&1
rc=$?
ssh -o BatchMode=yes "$host" "printf '%s\n' '$root' >~/gate/ws/$own_id.origin"
check origin-collision "rc $rc, want 125" test "$rc" -eq 125

# A failing output filter never yields green: an `awk` that exits 1 → 125.
fake="$(mktemp -d)"
printf '#!/bin/sh\ncat >/dev/null\nexit 1\n' >"$fake/awk"
chmod +x "$fake/awk"
PATH="$fake:$PATH" "$run" true >/dev/null 2>&1
rc=$?
rm -rf "$fake"
check filter-failure "rc $rc, want 125" test "$rc" -eq 125

# Each unit = its own PID namespace: PID 1 = flock, no kernel thread visible (the host's namespace
# shows kthreadd); a copy without PrivatePIDs fails closed (125, naming it) before its command runs.
# shellcheck disable=SC2016
"$run" bash -c 'test "$(cat /proc/1/comm)" = flock && ! grep -qx kthreadd /proc/[0-9]*/comm' \
    >/dev/null 2>&1
rc=$?
check pid-namespace "rc $rc, want 0" test "$rc" -eq 0
# Every process of a unit starts with RLIMIT_CORE = 1: the kernel skips a `core_pattern` pipe
# (vflab: apport, as root) at that limit alone.
"$run" python3 -I -c 'import resource, sys; sys.exit(resource.getrlimit(resource.RLIMIT_CORE) != (1, 1))' \
    >/dev/null 2>&1
rc=$?
check core-limit "rc $rc, want 0" test "$rc" -eq 0
# An orphan (a grandchild whose parent exits first) leaves no zombie: the job's shell (PID 2, the
# unit's child subreaper) reaps it. Without that the unit's PID 1 (flock) keeps every orphan as a
# zombie until the run ends, each a task of the shared slice.
# shellcheck disable=SC2016
"$run" bash -c 'bash -c "(sleep 0.3 &); exit 0"; sleep 1; test "$(ps -eo stat= | grep -c "^Z")" -eq 0' \
    >/dev/null 2>&1
rc=$?
check orphan-reaped "rc $rc, want 0" test "$rc" -eq 0
# Each unit's /tmp = a tmpfs of its own (TemporaryFileSystem: size = the unit's MemoryMax, 1 Mi
# inodes): the host's /tmp (one tmpfs, a per-user quota shared by every session of the login)
# shows the job none of its files + keeps none of the job's after the unit, a normal exit or a
# SIGKILL alike. Unfixed, a host file shows (exit 3, 4) + the killed job's file stays on the host.
tag="fvdep-probe-tmp-$(od -An -N6 -tx1 /dev/urandom | tr -d ' \n')"
ssh -o BatchMode=yes "$host" "touch /tmp/$tag.host"
# shellcheck disable=SC2016
out="$(FVDEP_VFLAB_MEMORY=512M "$run" bash -c 'test -z "$(ls -A /tmp)" || exit 3
    test ! -e "/tmp/$1.host" || exit 4
    touch "/tmp/$1.exit" || exit 5
    df -B1 --output=size,itotal /tmp | tail -1 | tr -s " " | sed "s/^ //"' vflab-run-probe "$tag" \
    2>/dev/null)"
rc=$?
check private-tmp "rc $rc, stdout \"$out\", want 0 + \"536870912 1048576\"" \
    test "$rc" -eq 0 -a "$out" = "536870912 1048576"
# shellcheck disable=SC2016
out="$("$run" bash -c 'touch "/tmp/$1.kill" && echo wrote && kill -KILL $$' vflab-run-probe "$tag" \
    2>/dev/null)"
rc=$?
left="$(ssh -o BatchMode=yes "$host" "cd /tmp && ls -d $tag.exit $tag.kill 2>/dev/null; rm -f $tag.host $tag.exit $tag.kill")"
check private-tmp-left "killed rc $rc, stdout \"$out\", left on the host [$left], want nonzero + wrote + none" \
    test "$rc" -ne 0 -a "$out" = wrote -a -z "$left"
mkdir -p "$root/.scratch"
nopid="$root/.scratch/probe-vflab-run-nopidns"
grep -v -- '--property=PrivatePIDs=yes' "$run" >"$nopid"
chmod +x "$nopid"
err="$("$nopid" bash -c 'mkdir -p .gate && touch .gate/probe-nopidns-ran' 2>&1 >/dev/null)"
rc=$?
rm -f "$nopid"
named=0
grep -q 'is not in its own PID namespace' <<<"$err" && named=1
# shellcheck disable=SC2016
"$run" bash -c 'test ! -e .gate/probe-nopidns-ran; r=$?; rm -f .gate/probe-nopidns-ran; exit $r' \
    >/dev/null 2>&1
absent=$?
check pidns-fail-closed "rc $rc, named $named, ran-absent rc $absent, want 125 + 1 + 0" \
    test "$rc" -eq 125 -a "$named" -eq 1 -a "$absent" -eq 0

printf 'vflab-run-probe: %d probe(s) failed\n' "$missed"
exit "$missed"

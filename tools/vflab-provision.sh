#!/usr/bin/env bash
# Provisions vflab for fvdep's persistent data (docs/rulings/U13.md; contract U13 H) from the desktop.
# Idempotent: each piece missing or off its stated state is set + printed; the rest stays as is.
# Host maintenance → announce it to the fvapi session first (CLAUDE.local.md).
# ZFS dataset data/fvdep at /srv/data/fvdep (child of the encrypted pool `data`, under its key),
# quota 64G = fvdep's bound on the pool it shares with fvapi; growth/ = SSH login user 0750, the
# state root of fvdep-grow (FVDEP_GROWTH_STATE's default); sys-test/ = SSH login user 0700, the ZFS
# root of tests/sys (case F.filesystem.zfs; runs without sudo).
# Usage: tools/vflab-provision.sh   FVDEP_VFLAB = ssh target (default vflab). rc 0 = provisioned.
set -euo pipefail

host="${FVDEP_VFLAB:-vflab}"
[[ -n "$host" && "$host" != -* ]] || {
    printf 'vflab-provision: FVDEP_VFLAB=%q: want an ssh host\n' "$host" >&2
    exit 2
}

# Runs as root on vflab.
remote="$(
    cat <<'REMOTE'
set -euo pipefail
say() { printf 'vflab-provision: %s\n' "$*"; }
if ! zfs list -H -o name data/fvdep >/dev/null 2>&1; then
    zfs create -o quota=64G data/fvdep
    say 'created dataset data/fvdep (quota 64G)'
fi
if [ "$(zfs get -H -o value quota data/fvdep)" != 64G ]; then
    zfs set quota=64G data/fvdep
    say 'set the quota of data/fvdep to 64G'
fi
[ "$(zfs get -H -o value mountpoint data/fvdep)" = /srv/data/fvdep ] &&
    [ "$(zfs get -H -o value mounted data/fvdep)" = yes ] ||
    { say 'data/fvdep is not mounted at /srv/data/fvdep'; exit 1; }
install -d -o "${SUDO_UID:?}" -g "${SUDO_GID:?}" -m 0750 /srv/data/fvdep/growth
install -d -o "${SUDO_UID:?}" -g "${SUDO_GID:?}" -m 0700 /srv/data/fvdep/sys-test
say "data/fvdep quota $(zfs get -H -o value quota data/fvdep), used $(zfs get -H -o value used data/fvdep);" \
    "$(stat -c '%n %U:%G %a' /srv/data/fvdep/growth /srv/data/fvdep/sys-test | paste -sd ';')"
REMOTE
)"
ssh -o BatchMode=yes "$host" "sudo bash -c $(printf '%q' "$remote") vflab-provision" </dev/null

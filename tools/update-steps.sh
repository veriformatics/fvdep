#!/usr/bin/env bash
# Makes the records of steps/ again on vflab + writes their bytes into this worktree. Gate stages `statements` +
# `steps` check them. Run from the desktop: bash tools/update-steps.sh [statements | <step>…]
#   statements = that record alone (the statements' definitions + needs, a minute);
#   <operation>@<version>/<slug>… = also proven.json + examples.json, these steps alone judged, the other rows kept;
#   no argument = every step judged (ten minutes and more).
set -euo pipefail

root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
names=(statements proven examples)
# shellcheck disable=SC2016  # the remote shell expands "$@"
make='python3 -I steps/sentences.py --write && python3 -I steps/record.py --write "$@"'
if [[ "${1:-}" == statements ]]; then
    names=(statements)
    make='python3 -I steps/sentences.py --write'
fi
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
"$root/tools/vflab-run" bash -c "{ (cd tool && lake build «fvdep-cli» «fvdep-step» «fvdep-parse») &&
    (cd steps && lake build) && $make; } >&2 && tar -cf - -C steps records" steps "$@" >"$tmp/out.tar"
tar -xf "$tmp/out.tar" -C "$tmp"
mkdir -p -- "$root/steps/records"
for name in "${names[@]}"; do
    cat -- "$tmp/records/$name.json" >"$root/steps/records/$name.json"
done

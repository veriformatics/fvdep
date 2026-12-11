#!/usr/bin/env bash
# Regenerates index.json + lifecycle-v1.json (contracts U4 C1 + U11 A3: `fvdep index` at the repo
# root) on vflab + writes their bytes into this worktree: a file made in the vflab workspace alone dies
# at the next tools/vflab-run sync. Gate stage `index` checks both. Run from the desktop:
# bash tools/update-index.sh
set -euo pipefail

root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
"$root/tools/vflab-run" bash -c '(cd tool && lake build «fvdep-cli» >&2) &&
    tool/.lake/build/bin/fvdep index >&2 && tar -cf - index.json lifecycle-v1.json' >"$tmp/out.tar"
tar -xf "$tmp/out.tar" -C "$tmp" index.json lifecycle-v1.json
cat -- "$tmp/index.json" >"$root/index.json"
cat -- "$tmp/lifecycle-v1.json" >"$root/lifecycle-v1.json"

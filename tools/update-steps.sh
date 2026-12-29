#!/usr/bin/env bash
# Makes the committed record of steps/ again on vflab + writes its bytes into this worktree: records/statements.json,
# the definitions of each contract's statement + the proofs that it needs its parts (gate stage `statements` compares
# it). Run from the desktop: bash tools/update-steps.sh statements (under a minute, warm).
set -euo pipefail

root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
"$root/tools/vflab-run" bash -c '{ (cd steps && lake build Statements statements) &&
    python3 -I steps/sentences.py --write; } >&2 && tar -cf - -C steps records' >"$tmp/out.tar"
tar -xf "$tmp/out.tar" -C "$tmp"
mkdir -p -- "$root/steps/records"
cat -- "$tmp/records/statements.json" >"$root/steps/records/statements.json"

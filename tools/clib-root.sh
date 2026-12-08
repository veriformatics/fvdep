#!/usr/bin/env bash
# The launch abi example's closure C (contract docs/contracts/U9-clib.md C1, N): phase 1 of
# `base64.encode` (examples/launch/fvdep-abi.toml) through `fvdep-dev phase check` on FVDEP_CACHE,
# then the implementation's phase-1 C + each cache entry's C at its module path below <out>/c (the
# layout U9-D1's seams read). FVDEP_CACHE must start empty: every entry's C below it joins the root.
# Shared by tools/clib-native.sh (P2's qualification) + tests/workflow/cases.py (W.clib.*).
# Usage (repository root, fvdep-dev built): FVDEP_CACHE=<empty dir> bash tools/clib-root.sh <out>
set -euo pipefail
# Its phase check runs fvdep-step ⇒ a PID namespace of the job's own (.claude/rules/sandbox.md).
bash tools/pidns-check.sh || exit 2
out=$1
: "${FVDEP_CACHE:?FVDEP_CACHE names the (empty) cache}"
mkdir -p "$out"
dev=$PWD/tool/.lake/build/bin/fvdep-dev
"$dev" phase check examples/launch base64.encode --library . \
  --spec-module Fvdep.Base64.Encode.V1_0_0 --spec Fvdep.Base64.Encode.V1_0_0.encode \
  --abi-module Fvdep.Abi.V1_0_0 --abi Fvdep.Abi.V1_0_0.encoder \
  --manifest examples/launch/fvdep-abi.toml --artifacts "$out/art" --profile \
  > "$out/phase.log"
mkdir -p "$out/c"
(cd "$out/art/phase1" && find . -name '*.c' -exec cp --parents {} "$out/c/" \;)
find "$FVDEP_CACHE/build/v1/entries" -name '*.c' | while read -r f; do
  rel=$(printf '%s\n' "$f" | sed -E 's#^.*/entries/[0-9a-f]+/##')
  mkdir -p "$out/c/$(dirname "$rel")"
  cp "$f" "$out/c/$rel"
done

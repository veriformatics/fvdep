#!/usr/bin/env bash
# P2's qualification (contract docs/contracts/U9-clib.md P2): the launch abi example's closure built
# by the shipped recipe (fvdep-dev clib recipe) outside the sandbox, traced per process. Prints the
# native manifest's entries; --check compares them with tool/FvdepCore/CLib/Native.lean (rc 1 on a
# difference). On vflab: tools/vflab-run bash tools/clib-native.sh --check
set -euo pipefail
mode=print
if [ "$#" -gt 0 ]; then mode=$1; fi
root=$(pwd)
toolchain=$(cd tool && lean --print-prefix)
scratch=$(mktemp -d)
trap 'chmod -R u+w "$scratch"; rm -rf "$scratch"' EXIT
dev=$root/tool/.lake/build/bin/fvdep-dev
FVDEP_CACHE=$scratch/cache "$dev" phase check examples/launch base64.encode --library . \
  --spec-module Fvdep.Base64.Encode.V1_0_0 --spec Fvdep.Base64.Encode.V1_0_0.encode \
  --abi-module Fvdep.Abi.V1_0_0 --abi Fvdep.Abi.V1_0_0.encoder \
  --manifest examples/launch/fvdep-abi.toml --artifacts "$scratch/art" --profile \
  > "$scratch/phase.log"
mkdir -p "$scratch/c"
(cd "$scratch/art/phase1" && find . -name '*.c' -exec cp --parents {} "$scratch/c/" \;)
find "$scratch/cache/build/v1/entries" -name '*.c' | while read -r f; do
  rel=$(printf '%s\n' "$f" | sed -E 's#^.*/entries/[0-9a-f]+/##')
  mkdir -p "$scratch/c/$(dirname "$rel")"
  cp "$f" "$scratch/c/$rel"
done
FVDEP_CACHE=$scratch/cache "$dev" clib recipe --impl Launch.Base64Abi.encode \
  --abi Fvdep.Abi.V1_0_0.encoder --id base64.encode "$scratch/c" > "$scratch/cmds.jsonl"
python3 -I tools/clib-native.py "$toolchain" "$scratch" "$root/c/clib" "$mode" \
  "$root/tool/FvdepCore/CLib/Native.lean"

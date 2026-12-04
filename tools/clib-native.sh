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
FVDEP_CACHE=$scratch/cache bash tools/clib-root.sh "$scratch"
FVDEP_CACHE=$scratch/cache "$dev" clib recipe --impl Launch.Base64Abi.encode \
  --abi Fvdep.Abi.V1_0_0.encoder --id base64.encode "$scratch/c" > "$scratch/cmds.jsonl"
python3 -I tools/clib-native.py "$toolchain" "$scratch" "$root/c/clib" "$mode" \
  "$root/tool/FvdepCore/CLib/Native.lean"

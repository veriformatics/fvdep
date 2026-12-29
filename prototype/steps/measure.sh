#!/usr/bin/env bash
# Builds + checks every step on vflab, measures the binary on an idle pool host, rebuilds web/data.js.
# Usage: bash prototype/steps/measure.sh   (from anywhere in the repository)
set -euo pipefail
cd "$(git -C "$(dirname -- "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)"
here=prototype/steps
trap 'rm -f "$here"/bench.b64 "$here"/bench.bin' EXIT
FVDEP_VFLAB_MEMORY=${FVDEP_VFLAB_MEMORY:-10G} tools/vflab-run bash -c 'set -euo pipefail
    cd prototype/steps
    lake build -q bench Steps.Proofs >&2
    lake env lean --run Audit.lean' >"$here/audit.jsonl"
tools/vflab-run base64 -w0 "$here/.lake/build/bin/bench" >"$here/bench.b64"
base64 -d "$here/bench.b64" >"$here/bench.bin"
rm "$here/bench.b64"
chmod +x "$here/bench.bin"
# The pool host must run this build: offload leaves a gitignored file behind without a word.
offload run -- bash -c '[[ "$(sha256sum <"$1")" == "$2" ]]' _ "$here/bench.bin" \
    "$(sha256sum <"$here/bench.bin")" >&2
offload run -- python3 -I "$here/measure.py" "$here/bench.bin" >"$here/measured.tsv"
python3 "$here/build.py"

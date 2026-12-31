#!/usr/bin/env bash
# Stage `packages` (contract docs/contracts/U28-packages.md T): the two npm packages. projects.py = their projects judged +
# built by the shipped CLI, their tarballs made by the packer; run.py = the blind suite over those tarballs, installed in
# Node, in the oldest Node that is supported, in Chrome + Firefox where the host has them, under TypeScript + a bundler.
# --case <id> = one case of run.py; the packer's own cases (K) read no tarball + run no fvdep: nothing is built for them.
# Its steps run fvdep-step → a PID namespace of the job's own (pidns-check).
set -euo pipefail
root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd)
cd -- "$root"
only=
[[ ${1:-} != --case ]] || only=${2:?--case needs an id}
real=1
case $only in K1.pack | K1.write | K2.* | K3.*) real= ;; esac
bash tools/pidns-check.sh || exit 2
mkdir -p .gate
log=$root/.gate/packages-build.log
if ! { bash tools/fetch-tools.sh node node-oldest typescript esbuild &&
    { [[ -z $real ]] || (cd tool && lake build «fvdep-cli» «fvdep-step» «fvdep-parse»); }; } >"$log" 2>&1; then
    tail -n 60 "$log" >&2
    exit 2
fi
tarballs=$(mktemp -d)
trap 'rm -rf -- "$tarballs"' EXIT
rc=0
if [[ -n $real ]]; then
    python3 -I tests/packages/projects.py --fvdep tool/.lake/build/bin/fvdep --npm .tools/node/bin/npm \
        --out "$tarballs" || rc=1
fi
python3 -I tests/packages/run.py --merged --tarballs "$tarballs" --packer packages/pack.py \
    --esbuild .tools/esbuild/bin/esbuild ${only:+--case "$only"} || rc=1
exit "$rc"

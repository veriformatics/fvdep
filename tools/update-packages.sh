#!/usr/bin/env bash
# Makes the lock + the build record of the npm packages again on vflab (packages/pack.py --write; the library as stage `packages`
# takes it: the pinned commit out of this checkout's history, so one that is not pushed yet serves too) + writes their bytes into
# this worktree; the tarballs → .gate/packages/. The stage checks lock + record. For a version that npm has: another lock, record or tarball = a new version. Run from the desktop:
# bash tools/update-packages.sh [--tarballs] [<directory>…]
#   --tarballs = the committed lock + record stay: the tarballs alone; no directory = every package.
set -euo pipefail

root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
write=--write
if [[ "${1:-}" == --tarballs ]]; then
    write=
    shift
fi
names=("$@")
if ((${#names[@]} == 0)); then
    for file in "$root"/packages/*/package.json; do names+=("$(basename -- "$(dirname -- "$file")")"); done
fi
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
# shellcheck disable=SC2016  # the remote shell expands them
make='write=$1; shift; out=$(mktemp -d); export FVDEP_CACHE=$(mktemp -d)
url=$(python3 -I tests/packages/projects.py --library "$out.git") || exit
[[ -z $url ]] || export FVDEP_LIBRARY_URL=$url
{ (cd tool && lake build «fvdep-cli» «fvdep-step» «fvdep-parse») && bash tools/fetch-tools.sh node &&
    for name in "$@"; do
        python3 -I packages/pack.py "$name" --fvdep tool/.lake/build/bin/fvdep --npm .tools/node/bin/npm --out "$out" $write || exit
        cp -- "packages/$name/$name.wasm.json" "packages/$name/proof/fvdep.lock" "$out" && mv -- "$out/fvdep.lock" "$out/$name.lock"
    done; } >&2 && tar -cf - -C "$out" .'
"$root/tools/vflab-run" bash -c "$make" packages "$write" "${names[@]}" >"$tmp/out.tar"
mkdir -p -- "$tmp/out" "$root/.gate/packages"
tar -xf "$tmp/out.tar" -C "$tmp/out"
for name in "${names[@]}"; do
    cat -- "$tmp/out/$name.lock" >"$root/packages/$name/proof/fvdep.lock"
    cat -- "$tmp/out/$name.wasm.json" >"$root/packages/$name/$name.wasm.json"
done
cp -- "$tmp"/out/*.tgz "$root/.gate/packages/"
sha256sum "$root"/.gate/packages/*.tgz | sed "s#$root/##"

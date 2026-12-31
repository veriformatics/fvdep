#!/usr/bin/env bash
# Puts tested tarballs into npm's waiting area (contract docs/contracts/U29-release.md R4; .github/workflows/release.yml): the
# given bytes, no build, no script. SUMS = what `sha256sum <folder>/*.tgz` said where the tests ran over them: another set of
# files or other bytes → exit 1, nothing asked of npm. npm = the one on PATH (11.15.0 or later); in the release job it takes
# GitHub's identity.
# Usage: SUMS=<lines> bash tools/stage-packages.sh [--dry-run] <folder> all | <directory>
set -euo pipefail
dry=()
if [[ ${1:-} == --dry-run ]]; then
    dry=(--dry-run)
    shift
fi
if (($# != 2)) || [[ ! $2 =~ ^[a-z0-9-]+$ || -z ${SUMS:-} ]]; then
    printf 'usage: SUMS=<lines> tools/stage-packages.sh [--dry-run] <folder> all | <directory>\n' >&2
    exit 2
fi
shopt -s nullglob
all=("$1"/*.tgz) files=("$1"/veriformatics-"$2"-[0-9]*.tgz)
[[ $2 != all ]] || files=("${all[@]}")
if ((${#files[@]} == 0)); then
    printf 'stage-packages: no tarball of %s in %s\n' "$2" "$1" >&2
    exit 1
fi
if ! diff <(printf '%s\n' "$SUMS") <(sha256sum -- "${all[@]}") >&2; then
    printf 'stage-packages: %s does not hold exactly the tarballs that were tested\n' "$1" >&2
    exit 1
fi
for file in "${files[@]}"; do
    npm stage publish "$(realpath -- "$file")" --access public --ignore-scripts "${dry[@]}"
done

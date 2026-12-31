#!/usr/bin/env bash
# Once per new npm package (contract docs/contracts/U29-release.md P1), a maintainer signed in to npm, the security key at hand:
# the name comes to be (npm makes the public placeholder 0.0.0-stage; the stand-in version that is staged for it is never
# approved), then npm trusts .github/workflows/release.yml of this repository to stage its versions, nothing else.
# npm = the pinned one; its sign-in = $npm_config_userconfig. Usage: bash tools/name-package.sh [--dry-run] <directory>…
set -euo pipefail
root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd -- "$root"
dry=()
if [[ ${1:-} == --dry-run ]]; then
    dry=(--dry-run)
    shift
fi
(($# > 0)) || {
    printf 'usage: tools/name-package.sh [--dry-run] <directory>...\n' >&2
    exit 2
}
bash tools/fetch-tools.sh node >&2
export PATH="$root/.tools/node/bin:$PATH"
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
for directory in "$@"; do
    mkdir -- "$tmp/$directory"
    jq '{name, version: "0.0.0-name", description: "Not a release: it holds the name until the first one.", license, repository}' \
        "packages/$directory/package.json" >"$tmp/$directory/package.json"
    (cd -- "$tmp/$directory" && npm stage publish --tag name --access public --ignore-scripts "${dry[@]}")
    name="$(jq -r .name "packages/$directory/package.json")"
    for attempt in 1 2 3 0; do # the placeholder can take a moment to appear
        npm trust github "$name" --repo veriformatics/fvdep --file release.yml --env npm --allow-stage-publish --yes "${dry[@]}" && break
        ((attempt > 0)) || exit 1
        sleep 10
    done
done

#!/usr/bin/env bash
# After a release (contract docs/contracts/U29-release.md P4): npm serves the tarball that run <run> of release.yml tested, byte
# for byte; npm's signatures hold; its statement of origin names that run + its commit. Then the version's row for
# packages/released.tsv on stdout. Network; gh signed in. Usage: bash tools/released.sh <directory> <version> <run>
set -euo pipefail
root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd -- "$root"
if (($# != 3)) || [[ ! $1 =~ ^[a-z0-9-]+$ || ! $2 =~ ^[0-9]+\.[0-9]+\.[0-9]+$ || ! $3 =~ ^[0-9]+$ ]]; then
    printf 'usage: tools/released.sh <directory> <version> <run>\n' >&2
    exit 2
fi
name="@veriformatics/$1" file="veriformatics-$1-$2.tgz"
bash tools/fetch-tools.sh node >&2
tmp="$(mktemp -d)"
trap 'rm -rf -- "$tmp"' EXIT
export PATH="$root/.tools/node/bin:$PATH" npm_config_userconfig=/dev/null npm_config_cache="$tmp/cache" \
    npm_config_update_notifier=false

gh run download "$3" -n tarballs -D "$tmp/run"
npm pack --ignore-scripts --pack-destination "$tmp" "$name@$2" >&2
cmp -- "$tmp/run/$file" "$tmp/$file"

mkdir -- "$tmp/app"
printf '{"private":true}\n' >"$tmp/app/package.json"
(cd -- "$tmp/app" && npm install --ignore-scripts --no-audit --no-fund "$name@$2" && npm audit signatures) >&2

commit="$(gh run view "$3" --json headSha --jq .headSha)"
curl -fsS --retry 3 --max-time 60 -o "$tmp/origin.json" "https://registry.npmjs.org/-/npm/v1/attestations/${name/\//%2f}@$2"
if ! jq -e --arg commit "$commit" --arg run "$3" 'any(.attestations[];
        .predicateType == "https://slsa.dev/provenance/v1" and (.bundle.dsseEnvelope.payload | @base64d | fromjson | .predicate |
            .buildDefinition.resolvedDependencies[0].digest.gitCommit == $commit and
            (.runDetails.metadata.invocationId | contains("/actions/runs/\($run)/"))))' "$tmp/origin.json" >/dev/null; then
    printf 'released: the statement of origin of %s@%s names another commit than %s or another run\n' "$name" "$2" "$commit" >&2
    exit 1
fi
python3 -I packages/summary.py --row "$tmp/$file" "$commit"

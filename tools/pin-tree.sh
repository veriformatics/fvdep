#!/usr/bin/env bash
# Re-pins one tool tree in tools/trees.lock to a release (U9 G5): its linux-x86_64 archives + each
# one's sha256 from the publisher's own record — node: nodejs.org's SHASUMS256.txt; pnpm: the digest
# GitHub records for the release asset; rust: the release's channel manifest (rustc, cargo + rust-std
# for x86_64-unknown-linux-gnu, `.tar.xz`); typescript + esbuild: npm's SHA-512 of the package that
# holds the program's binary. Every record is read over HTTPS; no signature is checked (as tools/pin-tool.sh).
# A Renovate PR bumps the version column alone; this rewrites the tree's lines. node-oldest = the
# lowest Node that fvdep's WebAssembly packages say they run in: no PR moves it.
# Usage: tools/pin-tree.sh <node|node-oldest|pnpm|rust|typescript|esbuild> <version>
set -euo pipefail

root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
lock="$root/tools/trees.lock"
usage='usage: pin-tree.sh <node|node-oldest|pnpm|rust|typescript|esbuild> <version>'
name="${1:?$usage}"
version="${2:?$usage}"

case "$name" in
    node | node-oldest)
        file="node-v$version-linux-x64.tar.xz"
        sum="$(curl -fsSL "https://nodejs.org/dist/v$version/SHASUMS256.txt" |
            awk -v f="$file" '$2 == f { print $1 }')"
        lines="$name $version linux-x86_64 $sum https://nodejs.org/dist/v$version/$file"
        want=1
        ;;
    typescript | esbuild)
        if [[ "$name" == esbuild ]]; then package='@esbuild/linux-x64'; else package='@typescript/typescript-linux-x64'; fi
        url="https://registry.npmjs.org/$package/-/${package#*/}-$version.tgz"
        archive="$(mktemp)"
        trap 'rm -f "$archive"' EXIT
        curl -fsSL -o "$archive" "$url"
        record="$(curl -fsSL "https://registry.npmjs.org/${package/\//%2f}/$version" | jq -r .dist.integrity)"
        if [[ "$record" != "sha512-$(openssl dgst -sha512 -binary "$archive" | base64 -w0)" ]]; then
            printf 'pin-tree: the archive of %s %s is not the one that npm records\n' "$name" "$version" >&2
            exit 1
        fi
        lines="$name $version linux-x86_64 $(sha256sum "$archive" | cut -d' ' -f1) $url"
        want=1
        ;;
    pnpm)
        lines="$(curl -fsSL "https://api.github.com/repos/pnpm/pnpm/releases/tags/v$version" |
            jq -r --arg v "$version" '.assets[] | select(.name == "pnpm-linux-x64.tar.gz")
                | "pnpm \($v) linux-x86_64 \(.digest | sub("^sha256:"; "")) \(.browser_download_url)"')"
        want=1
        ;;
    rust)
        lines="$(curl -fsSL "https://static.rust-lang.org/dist/channel-rust-$version.toml" |
            python3 -I -c '
import sys, tomllib
m = tomllib.loads(sys.stdin.read())
for pkg in ("rustc", "cargo", "rust-std"):
    t = m["pkg"][pkg]["target"]["x86_64-unknown-linux-gnu"]
    print("rust", sys.argv[1], "linux-x86_64", t["xz_hash"], t["xz_url"])
' "$version")"
        want=3
        ;;
    *)
        printf '%s\n' "$usage" >&2
        exit 2
        ;;
esac

if [[ "$(grep -c . <<<"$lines")" -ne $want ]] ||
    ! awk -v v="$version" 'NF != 5 || $4 !~ /^[0-9a-f]{64}$/ || index($5, v) == 0 || $5 !~ /^https:\/\// { bad = 1 }
        END { exit bad }' <<<"$lines"; then
    printf 'pin-tree: expected %d archive line(s) for %s %s, found:\n%s\n' "$want" "$name" "$version" "$lines" >&2
    exit 1
fi
# Comments first, then the trees by name; a tree's lines keep their order (= its install order).
{
    grep '^#' "$lock"
    { grep -v -e '^#' -e "^$name " "$lock" || true; printf '%s\n' "$lines"; } | sort -s -k1,1
} >"$lock.new"
mv "$lock.new" "$lock"
printf 'pin-tree: %s pinned to %s\n' "$name" "$version"

#!/usr/bin/env bash
# Installs the binaries pinned in tools/tools.lock (the scanners + elan-init, CI's Lean installer:
# tools/install-lean.sh) into .tools/bin/ + each tree pinned in tools/trees.lock that a caller names
# (Node, pnpm, Rust: U9 G5) into .tools/<name>/, verifying each download's sha256 before installing it.
# A download is an archive (.tar.gz, .zip) holding the binary, or the binary itself.
# Idempotent: a binary is kept only when its stamp names the pinned version + download digest AND
# the installed executable still hashes to the digest recorded at install (a changed cached binary
# is reinstalled from the verified download). Gate stages call the installed path, so an ambient
# same-named executable never stands in; a tree likewise (its digest = its files, links + modes).
# Usage: tools/fetch-tools.sh [name...] (default: every pinned binary; a tree is installed only when
# named).
set -euo pipefail

root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
bin="$root/.tools/bin"
cache="$root/.tools/cache"
mkdir -p "$bin" "$cache"

case "$(uname -s)-$(uname -m)" in
    Linux-x86_64) platform=linux-x86_64 ;;
    Linux-aarch64 | Linux-arm64) platform=linux-aarch64 ;;
    Darwin-x86_64) platform=darwin-x86_64 ;;
    Darwin-arm64) platform=darwin-aarch64 ;;
    *)
        printf 'fetch-tools: unsupported platform %s-%s\n' "$(uname -s)" "$(uname -m)" >&2
        exit 2
        ;;
esac

sha256() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum "$1" | cut -d' ' -f1
    else
        shasum -a 256 "$1" | cut -d' ' -f1
    fi
}

# An absent trees.lock = no trees (a probe's copy of this script carries tools.lock alone).
trees="$root/tools/trees.lock"
[[ -f "$trees" ]] || trees=/dev/null

# `tools/pin-tool.sh` + `tools/pin-tree.sh` rewrite every line of a tool; one line's version alone (a
# Renovate edit) labels the old release's download with the new version, and its digest still matches.
# A URL spells a version's build metadata (`+`) as `%2B` (crates.io).
awk '!/^#/ && NF == 5 {
    if (($1 in v) && v[$1] != $2) { printf "fetch-tools: %s lines name versions %s and %s; re-pin with tools/pin-tool.sh\n", $1, v[$1], $2; bad = 1 }
    v[$1] = $2
    u = $2; gsub(/\+/, "%2B", u)
    if (index($5, $2) == 0 && index($5, u) == 0) { printf "fetch-tools: %s %s: %s does not name version %s\n", $1, $3, $5, $2; bad = 1 }
} END { exit bad }' "$root/tools/tools.lock" "$trees" >&2 || exit 1

# DOWNLOAD = DIGEST's bytes, fetched from URL unless the cached copy already matches; else exit 1.
fetch() { # name download url digest
    local got
    if [[ ! -f "$2" || "$(sha256 "$2")" != "$4" ]]; then
        # Bounded: a server that stalls mid-transfer fails the fetch (tools/install-lean.sh retries).
        # --retry-all-errors: curl's own transient set skips a nonstandard status (a CDN's 618);
        # --retry 7 = 1 + 2 + … + 64 s ≈ 2 min of backoff (a burst of HTTP 500s outlasted 3's 7 s);
        # --max-time resets on each retry ⇒ --retry-max-time bounds the retries (≈ 600 s per download).
        curl -fsSL --retry 7 --retry-all-errors --retry-max-time 300 \
            --connect-timeout 30 --max-time 300 -o "$2.part" "$3"
        mv "$2.part" "$2"
    fi
    got="$(sha256 "$2")"
    if [[ "$got" != "$4" ]]; then
        printf 'fetch-tools: %s sha256 mismatch: got %s, pinned %s\n' "$1" "$got" "$4" >&2
        rm -f "$2"
        exit 1
    fi
}

# A tree's digest: its names, contents, link targets + modes (owners + times left out).
tree_digest() {
    tar -C "$1" --sort=name --format=gnu --owner=0 --group=0 --numeric-owner --mtime=@0 -cf - . |
        sha256sum | cut -d' ' -f1
}

# NAME's archives (trees.lock order) verified, then installed into a fresh .tools/NAME (built beside
# it, renamed into place); kept while its stamp names the pinned version + every archive digest AND
# the tree still digests to the value recorded at install. Unpacking happens under .tools/cache:
# vflab's /tmp is a tmpfs, charged to the run's memory.
install_tree() {
    local name="$1" dir="$root/.tools/$1" stamp="$root/.tools/.$1.stamp" pins want s_want s_tree
    local version digest url download work top
    pins="$(awk -v n="$name" -v p="$platform" '!/^#/ && NF == 5 && $1 == n && $3 == p' "$trees")"
    if [[ -z "$pins" ]]; then
        printf 'fetch-tools: no pinned tool matches %s %s\n' "$platform" "$name" >&2
        exit 1
    fi
    want="$(awk '{ printf "%s%s", (NR == 1 ? $2 " " : ","), $4 }' <<<"$pins")"
    if [[ -d "$dir" && -f "$stamp" ]]; then
        { IFS= read -r s_want && IFS= read -r s_tree; } <"$stamp" || true
        if [[ "${s_want:-}" == "$want" && "$(tree_digest "$dir")" == "${s_tree:-}" ]]; then
            return 0
        fi
    fi
    rm -rf "$dir" "$dir.new"
    mkdir -p "$dir.new"
    while read -r _ version _ digest url; do
        download="$cache/$name-$version-$(basename "$url")"
        fetch "$name" "$download" "$url" "$digest"
        work="$(mktemp -d "$cache/unpack.XXXXXX")"
        chmod 0755 "$work"
        case "$download" in
        # A ZIP: a Python wheel. `zipfile` keeps every member under WORK + writes no link.
        *.whl | *.zip) python3 -I -m zipfile -e "$download" "$work" ;;
        *) tar -xf "$download" -C "$work" ;;
        esac
        top="$(find "$work" -mindepth 1 -maxdepth 1)"
        if [[ "$(grep -c . <<<"$top")" -eq 1 && -d "$top" && ! -L "$top" ]]; then
            mv "$top" "$work.top"
            rmdir "$work"
            mv "$work.top" "$work"
        fi
        if [[ "$name" == rust || "$name" == profile-rust ]]; then
            "$work/install.sh" --prefix="$dir.new" --disable-ldconfig >/dev/null
        else
            cp -a "$work/." "$dir.new/"
        fi
        rm -rf "$work"
    done <<<"$pins"
    mv "$dir.new" "$dir"
    printf '%s\n%s\n' "$want" "$(tree_digest "$dir")" >"$stamp"
    printf 'fetch-tools: %s %s installed\n' "$name" "${want%% *}"
}

# The named trees apart from the named binaries; no name = every binary, no tree.
wanted=()
named_trees=()
for name in "$@"; do
    if awk -v n="$name" '!/^#/ && NF == 5 && $1 == n { f = 1 } END { exit !f }' "$trees"; then
        named_trees+=("$name")
    else
        wanted+=("$name")
    fi
done
# One installer of a tree at a time (stages run at once): a second one waits, then finds its stamp.
for name in "${named_trees[@]}"; do
    (
        ! command -v flock >/dev/null 2>&1 || flock 9
        install_tree "$name"
    ) 9>"$root/.tools/.$name.lock"
done
[[ $# -gt 0 && ${#wanted[@]} -eq 0 ]] && exit 0

seen=()
found=0
while read -r name version plat digest url; do
    [[ -z "$name" || "$name" == \#* || "$plat" != "$platform" ]] && continue
    if [[ ${#wanted[@]} -gt 0 && ! " ${wanted[*]} " =~ \ $name\  ]]; then
        continue
    fi
    found=$((found + 1))
    seen+=("$name")
    stamp="$bin/.$name.stamp"
    if [[ -x "$bin/$name" && -f "$stamp" ]]; then
        read -r s_version s_digest s_installed <"$stamp" || true
        if [[ "$s_version $s_digest" == "$version $digest" &&
            "$(sha256 "$bin/$name")" == "${s_installed:-}" ]]; then
            continue
        fi
    fi
    download="$cache/$name-$version-$(basename "$url")"
    fetch "$name" "$download" "$url" "$digest"
    work="$(mktemp -d)"
    case "$url" in
        *.zip) unzip -q "$download" -d "$work" ;;
        *.tar.gz | *.tgz) tar -xzf "$download" -C "$work" ;;
        *) cp "$download" "$work/$name" ;;
    esac
    member="$(find "$work" -type f -name "$name" | head -n 1)"
    if [[ -z "$member" ]]; then
        printf 'fetch-tools: %s download holds no %s binary\n' "$name" "$name" >&2
        rm -rf "$work"
        exit 1
    fi
    install -m 0755 "$member" "$bin/$name"
    rm -rf "$work"
    printf '%s %s %s\n' "$version" "$digest" "$(sha256 "$bin/$name")" >"$stamp"
    printf 'fetch-tools: %s %s installed\n' "$name" "$version"
done <"$root/tools/tools.lock"

if [[ $found -eq 0 ]]; then
    printf 'fetch-tools: no pinned tool matches %s %s\n' "$platform" "${wanted[*]:-}" >&2
    exit 1
fi
for name in "${wanted[@]}"; do
    if [[ ! " ${seen[*]} " =~ \ $name\  ]]; then
        printf 'fetch-tools: no pinned tool matches %s %s\n' "$platform" "$name" >&2
        exit 1
    fi
done

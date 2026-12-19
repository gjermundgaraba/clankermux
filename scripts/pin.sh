#!/usr/bin/env bash
set -euo pipefail
version=${1:?usage: scripts/pin.sh <libghostty-vt release, e.g. 1.1.0>}
root=$(cd "$(dirname "$0")/.." && pwd)
pin="$root/vendor/pin.json"
base="https://release.files.ghostty.org/libghostty-vt/$version"
tarball="libghostty-vt-$version.tar.gz"
ghostty_release_key=RWQlAjJC23149WL2sEpT/l0QKy7hMIFhYdQOFy0Z7z7PbneUgvlsnYcV

command -v jq >/dev/null || { echo "jq is required to update $pin" >&2; exit 1; }
recorded=
if [ -e "$pin" ]; then
    recorded=$(jq -ers --arg version "$version" '
        if length == 1 and (.[0].version | test("\\A[^[:space:]]+\\z"))
                       and (.[0].sha256 | test("\\A[0-9a-f]{64}\\z"))
        then .[0] | if .version == $version then .sha256 else "" end
        else error("invalid vendor/pin.json") end
    ' "$pin")
fi

tmp=$(mktemp -d "$root/.pin.XXXXXX")
trap '[ -e "$tmp/old" ] || rm -rf "$tmp"' EXIT

for f in SHA256SUMS SHA256SUMS.minisig "$tarball"; do
    curl -fsSL -o "$tmp/$f" "$base/$f"
done
minisign -Vq -P "$ghostty_release_key" -m "$tmp/SHA256SUMS"
sum=$(shasum -a 256 "$tmp/$tarball" | cut -d' ' -f1)
listed=$(awk -v f="$tarball" '$2 == f { print $1 }' "$tmp/SHA256SUMS")
if [ "$listed" != "$sum" ]; then
    echo "sha256 of $tarball is $sum, signed SHA256SUMS says ${listed:-nothing}" >&2
    exit 1
fi
if [ -n "$recorded" ] && [ "$recorded" != "$sum" ]; then
    echo "sha256 mismatch for $version: recorded $recorded, downloaded $sum" >&2
    exit 1
fi

mkdir "$tmp/tree"
tar -xzf "$tmp/$tarball" -C "$tmp/tree"
tree="$tmp/tree/libghostty-vt-$version"
lib=$(cat "$tree/LIB_VERSION")
if [[ -z "$lib" || "$lib" == *[[:space:]]* ]]; then
    echo "invalid LIB_VERSION in $tarball" >&2
    exit 1
fi
date=$(date -u +%Y-%m-%d)
jq -n --arg version "$version" --arg sha256 "$sum" --arg lib "$lib" --arg date "$date" \
    '{version: $version, sha256: $sha256, date: $date, engine: ("ghostty-vt@" + $lib)}' \
    > "$tmp/pin.json"
jq -er '"export const ENGINE = \(.engine | tojson);"' "$tmp/pin.json" > "$tmp/pin.ts"

vendor="$root/vendor/libghostty-vt"
mkdir -p "$root/vendor"
if [ -e "$vendor" ]; then
    mv "$vendor" "$tmp/old"
fi
if ! mv "$tree" "$vendor"; then
    if [ -e "$tmp/old" ]; then
        mv "$tmp/old" "$vendor"
    fi
    exit 1
fi
rm -rf "$tmp/old"
mv "$tmp/pin.json" "$pin"
mv "$tmp/pin.ts" "$root/web/packages/clankermux/src/engine/pin.ts"
cat "$pin"

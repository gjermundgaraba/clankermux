#!/usr/bin/env bash
set -euo pipefail
binary=${1:?usage: scripts/check-glibc.sh <binary> <max-glibc>}
max=${2:?usage: scripts/check-glibc.sh <binary> <max-glibc>}

if readelf -W --version-info "$binary" | grep -q 'GLIBC_PRIVATE'; then
    echo "$binary: references GLIBC_PRIVATE" >&2
    exit 1
fi

versions=$(
    {
        readelf -W --version-info "$binary"
        readelf -W --dyn-syms "$binary"
    } | grep -oE 'GLIBC_[0-9]+(\.[0-9]+)+' | sed 's/^GLIBC_//' | sort -Vu
)

if [ -z "$versions" ]; then
    echo "$binary: no GLIBC version symbols found" >&2
    exit 1
fi

highest=$(printf '%s\n' "$versions" | tail -n 1)
if [ "$(printf '%s\n%s\n' "$max" "$highest" | sort -V | tail -n 1)" != "$max" ]; then
    echo "$binary: requires GLIBC_$highest, maximum allowed is GLIBC_$max" >&2
    exit 1
fi

echo "$binary: max GLIBC_$highest (<= GLIBC_$max)"

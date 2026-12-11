#!/usr/bin/env bash
set -euo pipefail
target=${ZIG_CC_TARGET:?ZIG_CC_TARGET must be set}
zig=${ZIG:-zig}
args=()
for arg in "$@"; do
    case "$arg" in
        # cc-rs passes the Rust triple; rustc passes aarch64 and ld optimization flags zig cc rejects or warns on.
        --target=*|-Wl,--fix-cortex-a53-843419|-Wl,-O1) ;;
        *) args+=("$arg") ;;
    esac
done
exec "$zig" cc -target "$target" "${args[@]}"

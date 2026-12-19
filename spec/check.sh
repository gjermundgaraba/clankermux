#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PATH="$PWD/../.evidence/verify-clankermux-rust/lean/bin:$PATH"
pin=$(cat lean-toolchain)
if [[ $(lean --version) != "Lean (version ${pin##*:v},"* ]]; then
  echo "Use $pin to check the protocol" >&2
  exit 1
fi

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
out=$work
case ${1-} in
  ""|--write) ;;
  /*) out=$1 ;;
  *) echo "usage: spec/check.sh [--write | /absolute/scratch]" >&2; exit 2 ;;
esac
mkdir -p "$out/V2"
export LEAN_PATH=$out
lean -DwarningAsError=true -o "$out/V2/Finality.olean" V2/Finality.lean
lean -DwarningAsError=true --run Export.lean > "$work/finality.json" || {
  cat "$work/finality.json" >&2
  exit 1
}
if [[ ${1-} == --write ]]; then
  cp "$work/finality.json" V2/finality.json
else
  diff -u V2/finality.json "$work/finality.json"
fi

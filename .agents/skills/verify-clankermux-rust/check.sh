#!/usr/bin/env bash
set -euo pipefail
skill=$(cd "$(dirname "$0")" && pwd)
cd "$skill/../../.."
repo=$PWD
tools=$repo/.evidence/verify-clankermux-rust
if [[ ! -s $tools/leanpath ]]; then
  echo "Run $skill/setup.sh first" >&2
  exit 1
fi
export PATH="$tools/dist:$tools/lean/bin:$PATH"
read -r RUSTUP_TOOLCHAIN < "$tools/nightly"
export RUSTUP_HOME=$tools/rustup RUSTUP_TOOLCHAIN
export CARGO_TARGET_DIR=$tools/target LEAN_NUM_THREADS=3
out=$(mktemp -d "$tools/check.XXXXXX")
echo "Checking in $out"
export LEAN_PATH="$out:$tools/dist/backends/lean/.lake/build/lib/lean:$(cat "$tools/leanpath")"

proto=$(cargo build --locked --ignore-rust-version -p proto --message-format=json |
  jq -r 'select(.target.name == "proto") | .filenames[] | select(endswith(".rmeta"))')
test -f "$proto"
args=()
for dir in "$CARGO_TARGET_DIR"/debug/build/*/*/out; do
  args+=(-L "dependency=$dir")
done

cd "$out"
cp "$repo/crates/server/src/stream.rs" .
sha256sum stream.rs
cp "$skill"/{entry.rs,Proof.lean} .
mkdir Model
cp "$skill"/Model/{TypesExternal,FunsExternal}.lean Model/
charon rustc --preset aeneas --sysroot default --dest-file Model.llbc --start-from crate::roots -- \
  --crate-type lib --edition 2024 --extern "proto=$proto" "${args[@]}" entry.rs
aeneas -backend lean -split-files -dest Model Model.llbc > extraction.log 2>&1 || {
  tail -20 extraction.log
  exit 1
}
for name in TypesExternal Types FunsExternal Funs; do
  lean -DwarningAsError=true -o "Model/$name.olean" "Model/$name.lean"
done

for claim in initGood addMarkers addGood historyGood appendMarkers retained \
  historyBytes byteCursors byteWitness resizeWitness capacityWitness ringSplit readSlices readWitness; do
  echo "#print axioms $claim" >> Proof.lean
  echo "'$claim' depends on axioms: [propext, Classical.choice, Quot.sound]" >> expected
done
lean -DwarningAsError=true Proof.lean | tee audit.log
diff -u expected audit.log
cmp stream.rs "$repo/crates/server/src/stream.rs"

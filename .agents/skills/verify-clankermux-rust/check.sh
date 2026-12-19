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

cp crates/server/src/stream.rs crates/proto/src/limits.rs "$out/"
(cd "$out" && sha256sum stream.rs limits.rs)
limits_hash=$(sha256sum "$out/limits.rs" | cut -d' ' -f1)
proto=$(cargo rustc --lib --locked --ignore-rust-version -p proto --message-format=json -- \
  -Zalways-encode-mir -Cmetadata="$limits_hash" |
  jq -r 'select(.target.name == "proto") | .filenames[] | select(endswith(".rmeta"))')
test -f "$proto"
args=()
for dir in "$CARGO_TARGET_DIR"/debug/build/*/*/out; do
  args+=(-L "dependency=$dir")
done

cd "$out"
cp "$skill"/{entry.rs,Proof.lean} .
mkdir Model
cp "$skill"/Model/{TypesExternal,FunsExternal}.lean Model/
charon rustc --preset aeneas --sysroot default --dest-file Model.llbc \
  --start-from crate::roots --include proto::limits::cap -- \
  --crate-type lib --edition 2024 --extern "proto=$proto" "${args[@]}" entry.rs
aeneas -backend lean -split-files -dest Model Model.llbc > extraction.log 2>&1 || {
  tail -20 extraction.log
  exit 1
}
for name in TypesExternal Types FunsExternal Funs; do
  lean -DwarningAsError=true -o "Model/$name.olean" "Model/$name.lean"
done

for claim in initGood addMarkers addGood historyGood appendMarkers retained \
  historyBytes byteCursors byteWitness resizeWitness capacityWitness ringSplit readSlices readWitness \
  markerOrder seqPredicate markerCap seqAt markersAfter cursorWitness \
  historyMarkers latestSequence replayMarkers replayComplete replayWitness missingByteWitness; do
  echo "#print axioms $claim" >> Proof.lean
  axioms="propext, Classical.choice, Quot.sound"
  if [[ $claim == seqPredicate ]]; then axioms="propext, Quot.sound"; fi
  echo "'$claim' depends on axioms: [$axioms]" >> expected
done
lean -DwarningAsError=true Proof.lean | tee audit.log
diff -u expected audit.log
cmp stream.rs "$repo/crates/server/src/stream.rs"
cmp limits.rs "$repo/crates/proto/src/limits.rs"

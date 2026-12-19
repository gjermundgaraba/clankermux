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

cp crates/server/src/{stream,attach}.rs "$out/"
cp -R crates/proto/src "$out/proto"
(cd "$out" && sha256sum stream.rs attach.rs proto/{limits,frame,message}.rs && python3 "$skill/turn.py")
proto_hash=$(cd "$out" && sha256sum proto/*.rs | sha256sum | cut -d' ' -f1)
proto=$(cargo rustc --lib --locked --ignore-rust-version -p proto --message-format=json -- \
  -Zalways-encode-mir -Cmetadata="$proto_hash" |
  jq -r 'select(.target.name == "proto") | .filenames[] | select(endswith(".rmeta"))')
test -f "$proto"
args=()
for dir in "$CARGO_TARGET_DIR"/debug/build/*/*/out; do
  args+=(-L "dependency=$dir")
done

cd "$out"
cp "$skill"/{entry.rs,Proof.lean,Frames.lean,Batch.lean} .
mkdir Model
cp "$skill"/Model/{TypesExternal,FunsExternal}.lean Model/
charon rustc --preset aeneas --sysroot default --dest-file Model.llbc \
  --start-from crate::roots --include core::option::_::branch --include proto::limits::cap \
  --include proto::frame::OUTPUT_OFFSET_LEN -- \
  --crate-type lib --edition 2024 --extern "proto=$proto" "${args[@]}" entry.rs
aeneas -filter-trait-methods -backend lean -split-files -dest Model Model.llbc > extraction.log 2>&1 || {
  tail -20 extraction.log
  exit 1
}
for name in TypesExternal Types FunsExternal Funs; do
  lean -DwarningAsError=true -o "Model/$name.olean" "Model/$name.lean"
done

lean -DwarningAsError=true -o Proof.olean Proof.lean
lean -DwarningAsError=true -o Frames.olean Frames.lean
for claim in initGood addMarkers addGood historyGood appendMarkers retained \
  historyBytes byteCursors byteWitness resizeWitness capacityWitness ringSplit readSlices readWitness \
  markerOrder seqPredicate markerCap seqAt markersAfter cursorWitness \
  historyMarkers latestSequence replayMarkers replayComplete replayWitness missingByteWitness \
  frameLimits iteratorView iteratorTake peekOffset exitCopies drainMarkers pullOutput frameStep \
  FrameExample.linkedSteps FrameExample.exitStep \
  batchUnique replayBatch FrameExample.batchWitness \
  constructSuccess appendSuccess markerSuccess ownedRead byteBefore copyWitness pageWitness; do
  echo "#print axioms $claim" >> Batch.lean
  axioms="propext, Classical.choice, Quot.sound"
  if [[ $claim == seqPredicate || $claim == exitCopies ]]; then axioms="propext, Quot.sound"; fi
  echo "'$claim' depends on axioms: [$axioms]" >> expected
done
lean -DwarningAsError=true Batch.lean | tee audit.log
diff -u expected audit.log
cmp stream.rs "$repo/crates/server/src/stream.rs"
cmp attach.rs "$repo/crates/server/src/attach.rs"
diff -qr proto "$repo/crates/proto/src"
